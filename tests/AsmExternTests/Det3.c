#include <stdint.h>

/* The determinant of the 3x3 matrix [a b c; d e f; g h i], modulo 2^64. With nine arguments, the
   last three are passed on the stack, and clang keeps two of the products in the callee-saved
   registers rbx and r14, which it saves with push and restores with pop. */
uint64_t det3(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, uint64_t f,
              uint64_t g, uint64_t h, uint64_t i) {
  return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
}
