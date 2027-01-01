/* R2-Q5 lowU_exact/cmerge.c : EXACT level-2 merge counts (SPEC.md), C port of mlib.py (same definition, same lemma).
 * merged(v,Q) <=> exists n' < a*Q with phi(n') = N = v*(Q-1)   (Q | a  -> merged, flag inv).
 * Fast path: witnesses n' = l(t)*y, t <= 1e8 totient (l(t) from Lt.bin = t1e8.npz), t | N, t != v, y = N/t + 1 prime,
 *            y does not divide l(t), l(t)*y < aQ.  Exhaustive unless F1 / F2 / F3 (SPEC sec 4); flagged undecided -> exact DFS.
 * Loop order: Q outer (Q-1 factored once by trial division), bottoms inner.  Resumable checkpoint every CK primes.
 * usage: cmerge Q.bin bins.bin bottoms.bin Lt.bin out.bin [CK]
 *   Q.bin int64[n] primes ascending; bins.bin uint8[n]; bottoms.bin int64[2*nb] (v,a); Lt.bin int32[1e8+1]
 *   out.bin: int64 magic 417417, nb, nbins(200), next_i, n ; int64 C[nb*200] ; double M[nb*200] ; int64 F[nb*5]
 *            F = inv, slow(DFS calls), F1, F2, F3 counts.                                                          */
/* no libc headers ship with the Lean toolchain: minimal declarations of the msvcrt functions used */
typedef unsigned long long size_t; typedef struct _iobuf FILE; typedef long clock_t;
typedef unsigned long long uint64_t; typedef long long int64_t; typedef unsigned int uint32_t; typedef int int32_t; typedef unsigned char uint8_t;
FILE *fopen(const char *, const char *); size_t fread(void *, size_t, size_t, FILE *); size_t fwrite(const void *, size_t, size_t, FILE *);
int fclose(FILE *); int fseek(FILE *, long, int); long long _ftelli64(FILE *); int printf(const char *, ...); int fflush(FILE *);
int _snprintf(char *, size_t, const char *, ...); void *malloc(size_t); void *calloc(size_t, size_t); void *realloc(void *, size_t);
void *memset(void *, int, size_t); void exit(int); int remove(const char *); int rename(const char *, const char *);
void qsort(void *, size_t, size_t, int (*)(const void *, const void *)); long long _atoi64(const char *); clock_t clock(void);
#define SEEK_SET 0
#define SEEK_END 2
#define CLOCKS_PER_SEC 1000
typedef uint64_t u64; typedef unsigned __int128 u128; typedef int64_t i64;
#define TMAX 100000000ULL
#define NB 200
static uint8_t *sv; static u64 XS;                 /* odd sieve: bit i <-> 2i+1 prime, 2i+1 <= XS */
static uint32_t *pr; static int npr;               /* primes <= 2e5 for trial division */
static int32_t *Lt; static uint8_t *tb;            /* l(t), totient bitset */
static int isp_small(u64 n) { if (n < 2) return 0; if (n == 2) return 1; if (!(n & 1)) return 0; u64 i = n >> 1; return (sv[i >> 3] >> (i & 7)) & 1; }
static u64 mulm(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }
static u64 powm(u64 a, u64 e, u64 m) { u64 r = 1; a %= m; while (e) { if (e & 1) r = mulm(r, a, m); a = mulm(a, a, m); e >>= 1; } return r; }
static int isprime64(u64 n) {
    if (n <= XS) return isp_small(n);
    static const u64 sp[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    for (int i = 0; i < 15; i++) if (n % sp[i] == 0) return 0;
    u64 d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
    static const u64 B7[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};   /* deterministic for n < 2^64 */
    for (int i = 0; i < 7; i++) {
        u64 a = B7[i] % n; if (a == 0) continue;
        u64 x = powm(a, d, n); if (x == 1 || x == n - 1) continue;
        int ok = 0; for (int r = 1; r < s; r++) { x = mulm(x, x, n); if (x == n - 1) { ok = 1; break; } }
        if (!ok) return 0;
    }
    return 1;
}
typedef struct { u64 p[64]; int e[64]; int k; } fac_t;
static void factor(u64 n, fac_t *f) {
    f->k = 0;
    for (int i = 0; i < npr; i++) {
        u64 p = pr[i]; if (p * p > n) break;
        if (n % p == 0) { int e = 0; while (n % p == 0) { n /= p; e++; } f->p[f->k] = p; f->e[f->k++] = e; }
    }
    if (n > 1) {
        if ((u64)pr[npr - 1] * pr[npr - 1] < n && !isprime64(n)) { printf("factor: cofactor %llu not prime\n", (unsigned long long)n); exit(3); }
        f->p[f->k] = n; f->e[f->k++] = 1;
    }
}
static void merge(const fac_t *a, const fac_t *b, fac_t *o) {
    int i = 0, j = 0; o->k = 0;
    while (i < a->k || j < b->k) {
        if (j >= b->k || (i < a->k && a->p[i] < b->p[j])) { o->p[o->k] = a->p[i]; o->e[o->k++] = a->e[i++]; }
        else if (i >= a->k || b->p[j] < a->p[i]) { o->p[o->k] = b->p[j]; o->e[o->k++] = b->e[j++]; }
        else { o->p[o->k] = a->p[i]; o->e[o->k++] = a->e[i++] + b->e[j++]; }
    }
}
/* ---- fast witness search over divisors t <= TMAX of N */
static u64 gN, gB, gv; static int gf3;
static const fac_t *gF;
static int wit(int idx, u64 t) {
    if (idx == gF->k) {
        if (t == gv || !((tb[t >> 3] >> (t & 7)) & 1)) return 0;
        u64 s = gN / t, y = s + 1; u64 L = (u64)Lt[t];
        if ((u128)L * y >= gB) return 0;
        if (y <= L && L % y == 0) { gf3 = 1; return 0; }
        return isprime64(y);
    }
    u64 p = gF->p[idx]; u64 x = t;
    for (int e = 0; e <= gF->e[idx]; e++) {
        if (wit(idx + 1, x)) return 1;
        if (x > TMAX / p) break;
        x *= p;
    }
    return 0;
}
/* ---- exact DFS: exists m < B with phi(m) = N */
static u64 *cand; static int nc, capc;
static void alld(const fac_t *F, int idx, u64 d) {
    if (idx == F->k) {
        if ((d == 1 || !(d & 1)) && isprime64(d + 1)) { if (nc == capc) { capc *= 2; cand = realloc(cand, capc * sizeof(u64)); } cand[nc++] = d + 1; }
        return;
    }
    u64 x = d; for (int e = 0; e <= F->e[idx]; e++) { alld(F, idx + 1, x); if (e < F->e[idx]) x *= F->p[idx]; }
}
static int cmpd(const void *a, const void *b) { u64 x = *(const u64 *)a, y = *(const u64 *)b; return x < y ? 1 : (x > y ? -1 : 0); }
static int rec(u64 M, u64 B, int start) {
    if (M == 1) return B > 1;
    if (M & 1) return 0;
    if (M + 1 >= B) return 0;
    for (int i = start; i < nc; i++) {
        u64 p = cand[i]; if (M % (p - 1)) continue;
        u64 M1 = M / (p - 1), pk = p;
        for (;;) {
            if (pk < B && rec(M1, (B - 1) / pk + 1, i + 1)) return 1;
            if (M1 % p) break;
            M1 /= p; if (pk > B / p) break; pk *= p;
        }
    }
    return 0;
}
static int exists_below(const fac_t *F, u64 N, u64 B) { nc = 0; alld(F, 0, 1); qsort(cand, nc, sizeof(u64), cmpd); return rec(N, B, 0); }
static void *rd(const char *fn, size_t *sz) {
    FILE *f = fopen(fn, "rb"); if (!f) { printf("cannot open %s\n", fn); exit(2); }
    fseek(f, 0, SEEK_END); long long n = _ftelli64(f); fseek(f, 0, SEEK_SET);
    void *b = malloc(n); if (!b || fread(b, 1, n, f) != (size_t)n) { printf("read %s\n", fn); exit(2); }
    fclose(f); *sz = (size_t)n; return b;
}
int main(int argc, char **argv) {
    if (argc < 6) { printf("usage\n"); return 1; }
    long long CK = argc > 6 ? _atoi64(argv[6]) : 200000;
    size_t sz; i64 *Q = rd(argv[1], &sz); i64 n = sz / 8; uint8_t *bins = rd(argv[2], &sz); if ((i64)sz != n) return 4;
    i64 *bt = rd(argv[3], &sz); int nb = (int)(sz / 16); Lt = rd(argv[4], &sz); if (sz != 4 * (TMAX + 1)) { printf("Lt size\n"); return 4; }
    tb = calloc(TMAX / 8 + 1, 1); for (u64 t = 1; t <= TMAX; t++) if (Lt[t] > 0) tb[t >> 3] |= 1 << (t & 7);
    XS = 2147483647ULL; u64 ns = XS / 2 + 1; sv = malloc(ns / 8 + 1); memset(sv, 0xff, ns / 8 + 1); sv[0] &= ~1;
    for (u64 i = 1; (2 * i + 1) * (2 * i + 1) <= XS; i++) if ((sv[i >> 3] >> (i & 7)) & 1) { u64 p = 2 * i + 1; for (u64 j = (p * p) >> 1; j < ns; j += p) sv[j >> 3] &= ~(1 << (j & 7)); }
    pr = malloc(sizeof(uint32_t) * 20000); npr = 0; pr[npr++] = 2; for (u64 p = 3; p <= 200000; p += 2) if (isp_small(p)) pr[npr++] = (uint32_t)p;
    capc = 1 << 12; cand = malloc(capc * sizeof(u64));
    fac_t *fv = malloc(sizeof(fac_t) * nb); u64 *pv = malloc(8 * nb);
    for (int b = 0; b < nb; b++) {
        u64 v = (u64)bt[2 * b], a = (u64)bt[2 * b + 1];
        if (v > 17000000000ULL || (u128)a * (u64)Q[n - 1] >= ((u128)1 << 63) || (u128)v * (u64)Q[n - 1] >= ((u128)1 << 63)) { printf("bottom %d too big\n", b); return 5; }
        if (v > 1) factor(v, &fv[b]); else fv[b].k = 0;
        pv[b] = fv[b].k ? fv[b].p[fv[b].k - 1] : 1;
    }
    i64 *C = calloc((size_t)nb * NB, 8); double *M = calloc((size_t)nb * NB, 8); i64 *FL = calloc((size_t)nb * 5, 8); i64 start = 0;
    { FILE *f = fopen(argv[5], "rb");
      if (f) { i64 h[5]; if (fread(h, 8, 5, f) == 5 && h[0] == 417417 && h[1] == nb && h[4] == n) {
                 fread(C, 8, (size_t)nb * NB, f); fread(M, 8, (size_t)nb * NB, f); fread(FL, 8, (size_t)nb * 5, f); start = h[3]; }
               fclose(f); } }
    printf("n %lld nb %d resume at %lld\n", (long long)n, nb, (long long)start);
    char tmp[4096]; _snprintf(tmp, sizeof tmp, "%s.tmp", argv[5]);
    clock_t c0 = clock(); fac_t fq, fN;
    for (i64 i = start; i < n; i++) {
        u64 q = (u64)Q[i]; factor(q - 1, &fq); u64 pq = fq.p[fq.k - 1]; int bi = bins[i]; double wq = 1.0 / (double)q;
        for (int b = 0; b < nb; b++) {
            u64 v = (u64)bt[2 * b], a = (u64)bt[2 * b + 1]; int mer = 0;
            if (a % q == 0) { mer = 1; FL[5 * b]++; }
            else {
                merge(&fv[b], &fq, &fN); gN = v * (q - 1); gB = a * q; gv = v; gf3 = 0; gF = &fN;
                mer = wit(0, 1);
                if (!mer) {
                    u64 PN = pq > pv[b] ? pq : pv[b];
                    int F1 = (u128)(PN - 1) * TMAX < gN;
                    int F2 = ((u128)PN * PN < gB) && ((gN / PN) % (PN - 1) == 0);
                    FL[5 * b + 2] += F1; FL[5 * b + 3] += F2; FL[5 * b + 4] += gf3;
                    if (F1 || F2 || gf3) { FL[5 * b + 1]++; mer = exists_below(&fN, gN, gB); }
                }
            }
            if (mer) { C[(size_t)b * NB + bi]++; M[(size_t)b * NB + bi] += wq; }
        }
        if ((i + 1) % CK == 0 || i + 1 == n) {
            FILE *f = fopen(tmp, "wb"); i64 h[5] = {417417, nb, NB, i + 1, n};
            fwrite(h, 8, 5, f); fwrite(C, 8, (size_t)nb * NB, f); fwrite(M, 8, (size_t)nb * NB, f); fwrite(FL, 8, (size_t)nb * 5, f); fclose(f);
            remove(argv[5]); rename(tmp, argv[5]);
            printf("  %lld / %lld primes (Q = %llu)  %.0f s\n", (long long)(i + 1), (long long)n, (unsigned long long)q, (double)(clock() - c0) / CLOCKS_PER_SEC); fflush(0);
        }
    }
    printf("done\n"); fflush(0); return 0;
}
