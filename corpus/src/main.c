#include "sample.h"

/* The compiler calls these for arrays. */
void *memset(void *to, int v, __SIZE_TYPE__ n) {
    for (u8 *p = to; n; n--) *p++ = (u8)v;
    return to;
}

void *memcpy(void *to, const void *from, __SIZE_TYPE__ n) {
    const u8 *q = from;
    for (u8 *p = to; n; n--) *p++ = *q++;
    return to;
}

START {
    EXIT(self_test());
}
