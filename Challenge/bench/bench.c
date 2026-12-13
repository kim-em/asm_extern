/*
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison

The benchmark of example 3: it times one routine `float ROUTINE(float)`, linked from a separate
object (so the call is a real call to an external symbol), under a fixed protocol:

- the process is pinned to one CPU (`--cpu`, default 2), and the MXCSR must be in its default
  mode (round to nearest, all exceptions masked, no FTZ, no DAZ);
- the inputs are N = 4096 binary32 values drawn once by splitmix64, from a fixed starting state,
  from the distribution `--dist` (bit patterns uniform over the encodings of a set of values):
    `finite`    every finite value, both signs (the primary distribution for `cbrt`),
    `positive`  every positive normal value (the primary distribution for `rsqrt`);
- throughput: the routine is called on every input in turn, independently, and the results are
  combined into a checksum; latency: each call's argument depends on the previous call's result
  (the input's bits, XORed with the result's bits ANDed with a zero the compiler cannot see), so
  the calls run one after another. The dependency costs the same few instructions for every
  routine;
- one sample is P = 64 passes over the inputs; W = 8 samples are run first as warm-up and
  discarded, then R = 101 samples are timed with `clock_gettime(CLOCK_MONOTONIC)`;
- the statistic is the median over the samples of the time per call, in nanoseconds, with the
  first and third quartiles as a measure of noise. With `--ghz F` (the CPU's fixed frequency, in
  GHz) it is also given in cycles.

`--dump FILE` also writes every input and the routine's output on it, as two hexadecimal bit
patterns per line, for an independent check of the outputs.

  cc -O2 -std=c11 -DROUTINE=asm_extern_cbrt -o bench bench.c routine.o
  ./bench [--dist finite|positive] [--cpu N] [--ghz F] [--dump FILE]
*/
#define _GNU_SOURCE
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <xmmintrin.h>

#ifndef ROUTINE
#error "define ROUTINE, the symbol of the routine to time"
#endif

float ROUTINE(float);

#define STR(x) #x
#define NAME(x) STR(x)

#define N 4096
#define P 64
#define W 8
#define R 101

static float of_bits(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }
static uint32_t to_bits(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }

/* splitmix64, from a fixed starting state. */
static uint64_t state = 0x2026;
static uint64_t next(void) {
  uint64_t z = (state += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

/* A bit pattern uniform over the encodings of the distribution `dist`. */
static uint32_t draw(const char *dist) {
  for (;;) {
    uint32_t b = (uint32_t)next();
    uint32_t e = (b >> 23) & 0xff;
    if (strcmp(dist, "finite") == 0) {
      if (e != 0xff) return b;
    } else {
      b &= 0x7fffffffu;
      if (e != 0 && e != 0xff) return b;
    }
  }
}

static uint32_t in[N];
static volatile uint32_t zero = 0;
static volatile uint32_t sink;

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec * 1e9 + (double)t.tv_nsec;
}

/* One throughput sample: ns per call. */
static double throughput(void) {
  uint32_t acc = 0;
  double t0 = now();
  for (int p = 0; p < P; p++)
    for (int i = 0; i < N; i++) acc ^= to_bits(ROUTINE(of_bits(in[i])));
  double t1 = now();
  sink = acc;
  return (t1 - t0) / ((double)P * N);
}

/* One latency sample: ns per call. */
static double latency(void) {
  uint32_t z = zero, dep = 0;
  double t0 = now();
  for (int p = 0; p < P; p++)
    for (int i = 0; i < N; i++) dep = to_bits(ROUTINE(of_bits(in[i] ^ dep))) & z;
  double t1 = now();
  sink = dep;
  return (t1 - t0) / ((double)P * N);
}

static int cmp(const void *a, const void *b) {
  double x = *(const double *)a, y = *(const double *)b;
  return (x > y) - (x < y);
}

static void report(const char *what, double (*sample)(void), double ghz) {
  static double t[R];
  for (int k = 0; k < W; k++) sample();
  for (int k = 0; k < R; k++) t[k] = sample();
  qsort(t, R, sizeof t[0], cmp);
  double q1 = t[R / 4], med = t[R / 2], q3 = t[(3 * R) / 4];
  printf("%-10s median %.3f ns/call (quartiles %.3f, %.3f)", what, med, q1, q3);
  if (ghz > 0) printf(", %.2f cycles", med * ghz);
  printf("\n");
}

int main(int argc, char **argv) {
  const char *dist = "finite", *dump = NULL;
  int cpu = 2;
  double ghz = 0;
  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--dist") == 0 && i + 1 < argc) dist = argv[++i];
    else if (strcmp(argv[i], "--cpu") == 0 && i + 1 < argc) cpu = atoi(argv[++i]);
    else if (strcmp(argv[i], "--ghz") == 0 && i + 1 < argc) ghz = atof(argv[++i]);
    else if (strcmp(argv[i], "--dump") == 0 && i + 1 < argc) dump = argv[++i];
    else {
      fprintf(stderr, "usage: %s [--dist finite|positive] [--cpu N] [--ghz F] [--dump FILE]\n",
              argv[0]);
      return 2;
    }
  }
  if (strcmp(dist, "finite") != 0 && strcmp(dist, "positive") != 0) {
    fprintf(stderr, "bench: unknown distribution %s\n", dist);
    return 2;
  }
  cpu_set_t set;
  CPU_ZERO(&set);
  CPU_SET(cpu, &set);
  if (sched_setaffinity(0, sizeof set, &set) != 0) {
    perror("bench: sched_setaffinity");
    return 1;
  }
  if ((_mm_getcsr() & 0xffc0) != 0x1f80) {
    fprintf(stderr, "bench: the MXCSR is not in its default mode\n");
    return 1;
  }
  for (int i = 0; i < N; i++) in[i] = draw(dist);
  if (dump) {
    FILE *f = fopen(dump, "w");
    if (!f) { perror("bench: --dump"); return 1; }
    for (int i = 0; i < N; i++) fprintf(f, "%08x %08x\n", in[i], to_bits(ROUTINE(of_bits(in[i]))));
    fclose(f);
  }
  printf("routine %s, distribution %s, CPU %d, %d inputs, %d samples of %d passes\n",
         NAME(ROUTINE), dist, cpu, N, R, P);
  report("throughput", throughput, ghz);
  report("latency", latency, ghz);
  return 0;
}
