# low_range_exact: exact level-2 merge mass for Q ≤ 2.5e8 (31 Dec 2026 to 1 Jan 2027)

Labels: CERTIFIED (exact computation / exact rational check), EVIDENCE, CONJECTURE.

## Result

Exact tables exist for the top 37 bottoms (73% of the low-U deletion mass). With them in the nominal, δ_max rises for both variants, and both certificates pass the exact check.

- **Definition** (SPEC.md §2): (v, Q) is merged iff some n′ < l(v)·Q has φ(n′) = v(Q−1). This covers every exchange and every re-split.
- **Computed set:** the top 37 bottoms, v ≤ 216. Over (3500, 2.5e8] there are 13,678,829 primes, so about 5.1e8 pairs.
- **Certificate check:** check_certificate exact PASS for both A and N (../certificates_final.json).
- **Numbers at h0 = 28, tail-fixed:**

| Variant | δ_max (before → after) | ε certified | margin | room at δ = 1/100 (before → after) | room at δ = 1/200 |
|---|---|---|---|---|---|
| A (central) | 0.0186 → **0.0221** | 0.0217 | 0.9818 | 2.26e-8 → **3.03e-8** (S 7.99e-7) | 4.27e-8 |
| N (most conservative) | 0.0108 → **0.0139** | 0.0135 | 0.9770 | 2.4e-9 → **1.13e-8** (S 9.03e-7) | 2.57e-8 |

- **Why δ_max improves:** the total low-U mass barely changes (calibrated 0.2525 → exact 0.2535, A). The gain comes from two things:
  - the exact U-profile;
  - exact cells carry no HL error.
- **Share of the deletion |KQ| mass:** exact 0.254 against 0.749 still carrying the E417 tolerance δ (A). The δ-class holds everything at U > 2.91, the level-3 and family rows, and the bottoms beyond #37.

## The interval route (rigorous, no computation) FAILS

- The treatment: put q ∈ [0, 1] on every low cell of a bottom that was not computed, with the midpoint as nominal and relative error 1.
- With NO exact bottoms, δ_max is negative: it fails even at δ = 0.
- Proxy estimate (calibrated q standing in for the exact values):
  - N = 290 exact bottoms still fails;
  - N = 1000 gives 0.0075;
  - N = 2817 gives 0.0129.
- So the interval route needs about 1500–2000 exact bottoms, with v up to 3e9. That is not feasible. The bottoms beyond #37 therefore stay in E417 with the calibrated value.

## Validation

All of the following are CERTIFIED cross-checks:

1. mlib.py (numpy fast exact method) against an independent least-preimage φ-sieve: v ≤ 100, Q < 2e4, 65,601 pairs, 0 mismatches (brute_v100_Q2e4.log).
2. cmerge.c (C) against numpy:
   - overlap (3500, 2e5] × 93 bottoms (1.63e6 pairs);
   - the top 10 bottoms over the full (3500, 2.5e8] (1.37e8 pairs);
   - spot bins for bottoms #20, #29 and #36.

   The merged counts agree EXACTLY after one fix on the numpy side: its scalar isprime_int rejected n = 41, because 41 is one of its Miller–Rabin bases, so its DFS missed rare merges such as v = 164, Q = 16811, where 41⁴ is a preimage. C was right in every case.

## Files

| File | Purpose |
|---|---|
| SPEC.md | definition and output format |
| build_base.py | sieve, primes, P+(Q−1), Lt |
| export_bottoms.py | bottom list |
| mlib.py, run_shard.py, brute_check.py | numpy reference |
| cmerge.c / cmerge.exe | C engine; same algorithm, plus the Q-outer loop |
| prep_c.py, read_c.py | C input/output |
| cmp_shards.py | exact comparison of shards |
| merge_lo.py | sums shards into one (3500, QTOP] table |
| mark_low_range.py | writes the exact cells (class 2) into the nominal, plus the interval class for the check above; rest=H keeps the other bottoms calibrated |
| check_certificate_classes.py | copy of the certificate script i8_z.py with per-cell error classes: 0 → δ, 1 → 1, 2 → 0. Control: it reproduces 0.01861 (A) and 0.01080 (N) with no classes |
| apply_exact.py | the earlier variant, superseded by mark_low_range.py |

Data:
- ../data/exact37_Q2.5e8.npz: the exact table.
- cfam_{A,N}_ex37.npz (on Zenodo): the new nominals.
- ../certificates_final.json: the certificates.

**Compile command** (Lean's bundled clang; no libc headers, so cmerge.c declares its msvcrt prototypes itself):

```
clang -O2 -nostdinc --sysroot=<toolchain> -L <toolchain>\lib -fuse-ld=lld -o cmerge.exe cmerge.c
```

**Stalls:** on 31 Dec the 290-bottom runs stalled for about 26,000 s (probably machine sleep). The checkpoints made this safe. Those runs were then stopped by the workload cut, and their partial checkpoints were not used. The top-37 runs took about 10 min per half.
