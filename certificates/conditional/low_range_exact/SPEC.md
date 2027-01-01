# low_range_exact SPEC: exact level-2 merge mass below log log Q = 3

31 Dec 2026. The helpers implement this independently. The folder `low_range_exact\` is called "here" below.

Rules:
- Python 3 with numpy.
- RAM ≤ 4 GB per worker.
- Write outputs only to `low_range_exact\<your name>\`.
- The result is CERTIFIED: exact integer arithmetic and deterministic primality tests. No sampling, no heuristics.

## 1. Inputs (already here)

**`bottoms_v.npz`** holds the 9263 distinct bottoms of the nominal's level-2 deletion rows, sorted by DECREASING low-U mass:
- `v`: the bottom, a totient;
- `a`: the least preimage l(v), exact;
- `lowmass`: the HL deletion mass at U < 3. It is used only for ordering and for reporting coverage.
- `cum`: the cumulative share of `lowmass`. The top 4 bottoms carry 42%, the top 100 carry 81%, the top 1000 carry 92%.
- Process bottoms in this order, heaviest first, and report how far down the list you got.

`bottoms.npz` is the same data per nominal row. Only the weighting step needs it.

**Base tables** (built by `build_base.py`; you may use them or rebuild your own):

| File | Contents |
|---|---|
| `isp_odd.npy` | bool; entry i says whether 2i+1 is prime, for 2i+1 ≤ X |
| `Q.npy` | all primes in (Z, X], ascending |
| `lpfQ1.npy` | P+(Q−1), the largest prime factor of Q−1 |
| `Lt.npy` | int32; Lt[t] = l(t) for totients t ≤ 1e8, and 0 for non-totients |

- Constants: Z = 3500 and X = floor(e^{e^3}) = 528491311.
- Lt.npy is built from `erdos417\Y2_model\t1e8.npz` (arrays u = totients ≤ 1e8, ell = least preimage). For an INDEPENDENT implementation, recompute what you need from scratch, or at least spot-check it.

## 2. The quantity

For each bottom v (with a = l(v)) and each prime Q with Z < Q ≤ X, let N = v·(Q−1).

**Definition (true merge).** (v, Q) is MERGED iff there is an integer n′ < a·Q with φ(n′) = N.
- This means a·Q is not the least preimage of N.
- Special case: if Q divides a, then a·Q is not a preimage of N, so the representation does not exist. Count it as MERGED and record it in the flag count `inv`.

This one definition contains:
- every exchange n′ = l(t)·Q′ (all t, f_t of either sign, the +1 terms exact);
- every re-split (n′ with two or more large primes);
- every other preimage.

There is nothing else to add.

**Weight.** Each prime Q carries weight 1/Q (float64).

**Bins.** Use b(Q) = floor((ln(ln Q) − 2.0) / 0.005), computed in float64 with numpy. This gives 200 bins covering U ∈ [2.0, 3.0). Primes Q > 3500 land in bins 19 to 199.

## 3. Output format

Write one file per shard, `<name>\shard_<Qlo>_<Qhi>_<k>.npz`, with these arrays:

| Array | Meaning |
|---|---|
| `Qlo`, `Qhi` | the range covered: Qlo < Q ≤ Qhi |
| `v` | (n,) the bottoms done, in `bottoms_v` order |
| `M` | (n, 200) float64; for each bin, Σ 1/Q over MERGED Q in the bin and in the range |
| `C` | (n, 200) int64; the number of merged Q per bin, used for the exact cross-check |
| `T` | (200,) float64; Σ 1/Q over ALL primes in the bin and in the range |
| `TC` | (200,) int64; the number of primes per bin |
| `nflag` | (n, 4) int64; counts of [inv, pairs decided by the slow exact path, F1, F2] (see §4) |
| `secs` | (n,) wall time per bottom |

- Make the shards resumable: save after every bottom or every few bottoms, and on restart skip the v already present.
- Also write `<name>\sample_<Qlo>_<Qhi>.npz` with arrays v, Q and merged (0/1): about 2000 random (v, Q) pairs from your range, drawn from the top 300 bottoms, using numpy default_rng(417). Other implementations check against this sample.

**Overlap range for cross-validation.** Every worker also computes Q ∈ (3500, 2e5] for the top 300 bottoms, as its own shard. The C arrays must agree EXACTLY between independent implementations.

**Assigned ranges:**

| Worker | Q range |
|---|---|
| run 1 | (3500, 1e7] |
| run 2 | (1e7, 1e8] |
| run 3 | (1e8, X] |

## 4. A fast exact method (optional; used by `mlib.py`, which is not included)

**Witness search.** Search for witnesses n′ = l(t)·y where:
- t ≤ 1e8 is a totient with t ≠ v and t | N;
- y = N/t + 1 is prime;
- gcd(l(t), y) = 1;
- l(t)·y < a·Q.

Any witness found is a valid YES.

Parametrisation: w | v, g = v/w, t′ | Q−1, t = g·t′, k = (Q−1)/t′, y = w·k + 1. The inequality is equivalent to k·(a·t′ − l(t)·w) > l(t) − a.

**Lemma (exhaustiveness).** Let n′ < aQ with φ(n′) = N, and let y = P+(n′).

1. If y² | n′, then y | N, and every prime of N is ≤ y. So y = P+(N), with y² < aQ and y(y−1) | N.
   - **Flag F2** is raised when P+(N)² < aQ and (P+(N) − 1) divides N/P+(N).
2. If instead y ∥ n′, then t := φ(n′/y) = N/(y−1).
   - If t > 1e8, then y − 1 < N/1e8. Since every prime of N is ≤ y, P+(N) < N/1e8 + 1.
   - **Flag F1** is raised when (P+(N) − 1)·1e8 < N, with P+(N) = max(P+(v), P+(Q−1)).
3. Otherwise n′/y is a preimage of t coprime to y. So l(t) ≤ n′/y, and l(t)·y < aQ.
   - The witness (t, y) is therefore found, unless y | l(t).
   - **Flag F3**: y | l(t) and l(t)·y < aQ.

So: if no witness is found and no flag is raised, the pair is NOT merged. Flagged pairs with no witness are decided by the exact DFS `exists_preimage_below(N, aQ)`, which searches for m < B with φ(m) = N. The DFS runs over primes p with (p−1) | N in decreasing order, with powers, pruning when M + 1 ≥ B.

**Primality.**
- y ≤ X: bitmap lookup.
- Larger y: deterministic Miller–Rabin. Bases 2 to 23 are enough for n < 3.8e18. Bases 2 to 41 are enough for n < 3.3e24.
- Watch for int64 overflow. N can exceed 2^63 when v > 1.7e10, which affects only a few tail bottoms. Use Python ints there, or skip them and report it.

**Validation every implementation should do.** Run a direct brute-force check on small cases: compute L(N) by full inverse-totient enumeration for Q < 2e4 and v ≤ 100, and compare it with your fast method.

## 5. What the certificate does with the output (for information)

- Merge the shards, summing M, C, T and TC over the Q ranges.
- For each nominal row, at each grid point U_j = Db + 0.1·j with UC ≤ U_j < 3 (UC = ln ln 3500), set q_ex = Σ M / Σ T over the fine bins whose centres lie in [U_j − 0.05, U_j + 0.05) ∩ [UC, 3).
  - Grid points with U_j < UC stay at 0, as in the nominal.
- Replace KQ0[j] and KQ1[j] by k0(w_j)·q_ex and k1(w_j)·q_ex. Update d0 and d1 by the same ratio, as in l2cal_cz.py. Rows at U ≥ 3 keep the calibrated values.
- Bottoms not reached keep the calibrated HL value, and their share is reported. Then follow the pipeline:
  asm3_cz → add_family_tail → i8_z → check_certificate (A and N, h0 = 28).
