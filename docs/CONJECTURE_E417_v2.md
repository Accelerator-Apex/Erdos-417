# Conjecture E417: the totient merge conjecture (v2, simplified)

Coordinator, 31 Dec 2026. This replaces the v1 draft (`CONJECTURE_E417.md`, kept for its history). Labels: PROVED, EVIDENCE, CONJECTURE.

## In one sentence

How often a totient value v·(Q − 1), with Q prime, has a second, cheaper preimage is exactly what the Bateman–Horn heuristic predicts, to within 1%, for primes Q in one fixed range.

## Why this is the thing to conjecture

V/V′ changes with the phase only through **merges**: two different preimage structures giving the same totient value.

Merges need prime patterns. Our results pin this down:
- **The bound barrier (PROVED):** with merges switched off, our formula for R becomes the harmonic world, which does not depend on the phase.
- **Theorem B (PROVED):** knowing these merge counts to relative accuracy ε is exactly what decides #417 in our framework. It works if ε is below a threshold, and fails otherwise.

So the conjecture is a statement about merge counts and nothing else.

## The statement

**The basic event.** Fix a totient v (the "bottom") and a prime Q. Say Q **merges with v** if the number v·(Q − 1) can also be written in one of these ways:

1. **Exchange:** v·(Q − 1) = t·(Q′ − 1), with Q′ a prime different from Q, t a totient, and t's least preimage cheaper than v's (f_t > f_v).
2. **Re-split:** Q − 1 = c·e·e′, with e + 1 and e′ + 1 both prime, and the resulting preimage cheaper.

Event 1 is the central case. It asks whether Q′ = (v/t)(Q − 1) + 1 is prime, i.e. it is a **Sophie Germain–type pair (Q, rQ − r + 1)** with multiplier r = v/t.

**Conjecture E417(ε).** For every bottom v in the certificate's finite list, and every interval I of log log Q of length at least δ0 inside the window U₀ ≤ log log Q ≤ U₁:

  Σ_{Q prime, log log Q ∈ I, Q merges with v} 1/Q = (1 + θ) · r(v, I),  with |θ| ≤ ε,

where **r(v, I) is the certificate's per-cell rate** (the calibrated merge rate used in the nominal). **Evidence that r ≈ Bateman–Horn:** the calibrated rates agree with the Bateman–Horn prediction BH(v, I) to 1–2% for single exchanges and 5–7% for re-split unions wherever this was measured (Q9-0, E417_HJ.md). So E417 is, in effect, a Bateman–Horn statement, but it is stated against r, which is what the certificate uses.

Here **BH(v, I)** is the Bateman–Horn prediction for the same "merges" event: the probability that at least one exchange or re-split occurs, computed with the usual singular-series factors. The same statement is made at levels 3 and up, with Q replaced by the higher primes of the chain.

**Parameters**, from the 31 Dec tail-fixed certificate:

| Parameter | Value |
|---|---|
| ε needed | any ε < 0.0221 (central A); ε < 0.0139 at the most conservative corner N (1 Jan 2027, after the exact low-range count). δ = 1/100 passes both, with room 3.03e-8 (A) and 1.13e-8 (N) |
| Window | every bottom for Q ≥ 2.5·10⁸ (log log Q ≥ 2.962), up to the top of OpenAI's level-2 band (Q ≈ 10^912); and, for Q < 2.5·10⁸, only the bottoms OUTSIDE the 37 heaviest (about 27% of the low-range merge mass). The 37 heaviest bottoms below 2.5·10⁸ are counted EXACTLY (CERTIFIED) |
| δ0 | the box size used in the certificate |
| Bottoms | the finite cut-Z bottom list (Z = 3500) |

Below U₀ = 2.962 (Q < 2.5·10⁸), merge counts are a **finite computation** and should be computed exactly rather than conjectured. That piece carries 58% of the merge mass, so moving it out of the conjecture is a large simplification.

## What it gives (PROVED from named inputs)

**E417(ε) + I6 (non-parity part) + the I8 certificates ⇒ lim V/V′ does not exist.**

I6's open non-parity items are Hypothesis FCM (flat chains), the band reduction, b1 (deep tail collisions), O1e/O1f, the model-to-primes transfer X1–X6, and O3b. None of them is parity-blocked. E417 is the only parity-type input.

- The certificate step is checked in Lean (`I8T_Tailfix.lean`).
- The skeleton is in Lean (`theorem1_final2`; E417 is its hypothesis `hHL`).

## How it differs from the twin prime conjecture

| | Twin primes | E417 |
|---|---|---|
| Pattern | (p, p + 2) | (Q, rQ − r + 1) for finitely many multipliers r, plus re-splits |
| Kind of statement | infinitely many | **counts to within 1–2% on a fixed finite range** |
| Implies the other? | no | no |
| Finite? | no | yes, so decidable in principle; but the range reaches about 10^912 |
| Provable by sieves? | no (parity) | no (parity; Theorem B (iii)) |
| Decided by BV/GRH-level statistics? | no | no (fake-worlds theorem, PROVED at model level) |

E417 is a special case of a quantitative Bateman–Horn conjecture, not a consequence of the twin prime conjecture.

## Evidence (Q9-0, 31 Dec; EVIDENCE)

| Pattern | Exact count against Bateman–Horn |
|---|---|
| Single exchanges | within **1–2%** for log log Q ≥ 2.5 |
| Re-split unions | 0.94–1.02, inside the ±6–7% statistical error |

- No deviation from Bateman–Horn has been seen.
- It has **not** been confirmed at 2% inside the window, where data are thin (about 12k rows at log log Q ≈ 4.15 to 5).
- The earlier 20–35% "gaps" came from comparing against a simplified product formula over one family, not from Bateman–Horn failing.

## What is still required (only these)

1. **Compute the merge mass below U₀ = 3 exactly.** Q < 5·10⁸ is feasible. This removes 58% of the mass from the conjecture.
2. **Pin down BH(v, I) as one explicit formula** (the singular series for exchanges and re-splits), in a one-page appendix.
3. **Re-derive δ_max with the exact low part** in place of the calibration, which gives the final ε.

Not required, and dropped: kernel data checks for the superseded 19/16 bound, a Lean proof of the conjecture (it is a conjecture), and larger-y bound work.


## Update 1 Jan 2027 (final audit)
- The window and ε are as in the parameter table: ε = 1/100 < δ_max (0.0221 A, 0.0139 N). The exact cells are the 37 heaviest bottoms below 2.5·10⁸, with error 0.
- 'What is still required': item 1 is done for the 37 heaviest bottoms (the interval route for the rest fails); item 3 is done. Item 2 (the explicit BH formula) remains, for the write-up only.
- The conditional theorem's full premise list is in README §0 (E417, FCM and small named items).

## Merge event: complete definition (1 Jan 2027; this removes premise O1e)
E417 uses the COMPLETE merge event of SPEC.md: **(v, Q) merges iff some n′ < l(v)·Q has φ(n′) = v(Q − 1)**, where l(v) is v's least preimage.
- This covers every exchange (all t, exact +1 terms) and every re-split at once.
- So no family list has to be complete, and the old premise O1e disappears.
- This is exactly the event the exact C count computes. At low U, the calibrated and exact masses differ by 0.4% (Q9-0).
