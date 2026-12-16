#include <stdint.h>

double pick(uint64_t b) { return b & 1 ? 1.5 : 0.25; }
