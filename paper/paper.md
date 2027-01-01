# Erdős Problem #417: an improved upper bound, a barrier for upper-bound methods, and a conditional answer

Samyak Sharma

Draft of January 2027. This paper has not been peer reviewed.

## Abstract

Let V(x) be the number of totients up to x, which are the values of Euler's function φ, and let V′(x) be the number of distinct values φ(n) with n ≤ x. Erdős asked whether V(x)/V′(x) has a limit, and whether such a limit is greater than 1. Both questions are still open, and this paper builds on OpenAI's asymptotic formula for the number of totients (September 2026) and on its Lean formalisation. It proves in Lean that V′(x)/V(x) − R(θ(x)) tends to 0 for an explicit ratio R of OpenAI's phase coefficients, so that the limit exists if and only if R is constant. The same Lean proof shows that any limit is greater than 1, and it does not need any hypotheses beyond OpenAI's formalised theorem. The mathematics of this reduction appeared earlier in writing, and this paper contributes the machine check. It also proves in Lean that V′ is regularly varying. With Josepho's comparison method and 385 weights found by linear programming, this paper certifies limsup V/V′ < 1.182926, which improves Josepho's 1.187406707 and, like his bound, depends on his deduction from OpenAI's estimates. It then proves that no argument of this upper-bound type can go below 1.1587294 at smoothness level y = 257. Finally, it shows that a finite-window conjecture of Bateman-Horn type on prime patterns (Conjecture E417), together with a flat-chain mass hypothesis (Hypothesis FCM) and a short list of smaller premises, implies that V/V′ has no limit. Lean checks the implication and all of its certificate arithmetic, but the premises remain unproved.

## 1. Introduction

For x ≥ 1, let V(x) be the number of integers v ≤ x with v = φ(n) for some n, and let V′(x) be the number of distinct values φ(n) with 1 ≤ n ≤ x. As φ(n) ≤ n, every value counted by V′(x) is at most x, so V′(x) ≤ V(x). Erdős asked two questions, which are Problem #417 in the Erdős problems list. The first asks whether V(x)/V′(x) tends to a limit, and the second asks whether that limit is greater than 1 if it exists. The formal-conjectures repository of Google DeepMind states both parts in Lean.

Ford showed that V(x) and V′(x) have the same order of magnitude, so the ratio stays bounded. In September 2026, OpenAI published an asymptotic formula for V(x) with a bounded coefficient that depends on a phase θ(x) in [0, 1), together with a Lean formalisation of the proof [1]. Their paper does not discuss Problem #417, but several authors used it soon after. The Plasma AI wiki reduced part (i) to whether a ratio of OpenAI's coefficients is constant, and showed that any limit is greater than 1 [2]. Shimizu gave the same reduction with unconditional bounds 1 < liminf V/V′ ≤ limsup V/V′ < ∞ [3]. Henriksson proved 1 < liminf V/V′ < 1.393498 [5], and Josepho, working with ChatGPT, proved limsup V/V′ ≤ 1.187406707 from OpenAI's estimates [4]. Apart from OpenAI's own theorem, the searches in Section 11 found no Lean proof of any of these results.

Section 3 gives a Lean proof of the reduction and of part (ii) in its conditional form, and Section 4 proves the bound limsup V/V′ < 1.182926. Section 5 shows that upper-bound methods of Josepho's type cannot reach below about 1.1587, while Sections 6 to 8 give a conditional negative answer to part (i). Sections 9 to 11 state what remains open, how the project worked, including its use of AI tools, and what the novelty searches found.

Each claim carries one of six labels. LEAN means the Lean 4 kernel checked it with only the standard axioms propext, Classical.choice and Quot.sound, and with no sorry. PROVED means a written proof that no machine checked. CERTIFIED means an exact computation in integer or rational arithmetic, or in floating point with an explicit rounding margin, which at least two independent programs or runs reproduced. EVIDENCE means numerical or model-level support without a proof, CONJECTURE means a statement this paper does not prove, and OPEN means that no one has a proof yet.

## 2. Results

Table 1 lists the results and the status of each one. The Lean files are in the lean/ folder of the repository that accompanies this paper, and the scripts are in certificates/.

Table 1 Results and their status

| | Result | Status |
|---|---|---|
| R1 | V′/V − R(θ(x)) tends to 0 with R(s) = A(f₀; s)/A(1; s), so the limit exists if and only if R is constant on [0, 1) | LEAN (mathematics first given by Plasma AI and by Shimizu) |
| R2 | Any limit of V/V′ is greater than 1 | LEAN |
| R3 | The exact statements of the formal-conjectures repository: part (i) holds if and only if R is constant, and any limit of their ratio is greater than 1 | LEAN |
| R4 | The limit points of V/V′ form the closed interval [liminf, limsup], and R is continuous on the circle | LEAN (statements first given by Plasma AI) |
| R5 | V′ is regularly varying, so V′(cx)/V′(x) tends to c for every fixed c > 0 | LEAN |
| R6 | limsup V/V′ < 1.182926 | CERTIFIED, depending on Josepho's deduction from OpenAI's estimates |
| R7 | No proof of the class C(y) gives a bound below 1.1587294 at y = 257 | PROVED, with CERTIFIED values |
| R8 | Conjecture E417, Hypothesis FCM and the listed premises together imply that V/V′ has no limit | PROVED from named premises, with the certificate arithmetic in LEAN |

The root file of the Lean project imports 63 modules of this work on top of OpenAI's files. The project builds with exit code 0 in 9,989 jobs, and every one of its 695 axiom checks returns a subset of the three standard axioms. The only sorry warnings in the build log come from an upstream library, PrimeNumberTheoremAnd, and none of the theorems here depends on them, as the axiom checks show.

## 3. The reduction and part (ii)

OpenAI's formula counts totients with a given least-preimage structure as T(x)(A(f; θ(x)) + o(1)), where θ(x) in [0, 1) is a phase and A(f; ·) is a coefficient built from a weight f. The weight f = 1 gives V(x), while a weight f₀ defined from the least preimage gives V′(x). So V′(x)/V(x) − R(θ(x)) tends to 0, where R(s) = A(f₀; s)/A(1; s). As θ(x) takes every value in [0, 1) along suitable sequences of x, the ratio V/V′ has a limit if and only if R is constant (R1). R is continuous on the circle, so the limit points of V/V′ fill the interval between 1/max R and 1/min R (R4), and any limit is greater than 1 (R2). The theorem erdos417_unconditional in Unconditional.lean proves R1 and R2, with no hypotheses beyond OpenAI's formalised theorem.

The Plasma AI wiki and Shimizu's note gave this reduction in writing before this work, as results that depend on OpenAI's formula [2, 3]. This paper claims only the Lean proof of it. The formal-conjectures statement of part (ii) also says that the limit exists, which is part (i), so this paper does not claim that statement. It proves the conditional form instead (R3, FC_Erdos417.lean). The regular variation of V′ (R5, VpRegularProof.lean) follows from the same asymptotic, but neither earlier source states it.

## 4. The upper bound 1.182926

Josepho's method compares the least preimage of a totient v with the least preimages of v/t for small dilations t [4]. It writes the expected loss U of a random totient as a linear function of a finite set of states, which are the y-smooth parts of least preimages, and it bounds U by weak duality, using minimality, exchange comparisons between dilated values, a scale law, a star row for states above a cutoff D, and a bound P_y for the rough part. The final bound is limsup V/V′ ≤ 1/(1 − U).

This paper keeps y = 257 and raises the cutoff from Josepho's D = 10⁹ to D = 10¹¹. A linear program with row and column generation found 385 non-negative selector weights, and a sharper rough term replaced Josepho's. It sums 1/(p − 1)² over the primes 257 < p < 10⁸ and adds 1/(10⁸ − 1) for the rest, which gives P_y = 0.000585027452, and two separate scripts checked this value. Two independent exact evaluators then computed U. The first, eval_exact.py, uses Python fractions only, and the second, eval_fast.py, uses integer sums with an exact final step. They agree, and they give U = 0.154638104065326695298418447487 after rounding up at 10⁻³⁰, so 1/(1 − U) = 1.182925330333645.

Theorem 1 (CERTIFIED). limsup V(x)/V′(x) < 1.182926.

The bound depends on Josepho's deduction from OpenAI's estimates in the same way that his own bound does. The same weights at D = 10¹² give 1.18285555, but only one evaluator has checked that value, so it is EVIDENCE. For a single dilation t, Josepho's downward rows together with the upward rows are exactly the Hall conditions of the coupling between v and v/t, so adding more rows at one scale cannot improve the bound. The one-scale linear program stops improving near 1.181 to 1.183 at y = 257 (EVIDENCE).

Lean already contains the deduction step of this method. JO_Main.lean proves the bound from the rows, the star row, Henriksson's inequality, the rough bound and a dual certificate, and JO_Headline.lean proves Josepho's 1.187406707 from two named numeric hypotheses. The bound 1.182926 is not in Lean yet, because the Lean kernel has not yet checked its numeric certificate over all states up to D = 10¹¹.

## 5. A barrier for upper-bound methods

A proof belongs to the class C(y) if it bounds limsup V/V′ by 1/(1 − U), where U bounds the expected loss of the y-smooth state plus a rough term, and if it uses only linear constraints of five kinds: minimality inside the smooth part, exchange comparisons between dilated values, the scale law ν(qA) ≤ ν(A)/q with equality when qA lies inside the totients, upper-bound counts (caps, the star row, rough bounds of P_y type and a relative cap), and telescoping rows. The class contains Josepho's method and the method of Section 4. It excludes any statement about the joint law of the smooth state and the rough part, and any lower bound for counts of prime patterns.

The harmonic world W_H(y) gives every state φ(a) with a y-smooth the weight κ/e, where e = φ(a), and it gives an independent rough part with no merges. Every constraint of C(y) holds in this world, including the star row at every cutoff, because of Lemma STAR-H, which states that the sum of 1/d over states d > D is at most B(D)/κ. So weak duality gives U ≥ α_H(y) for every certificate in C(y), where α_H(y) is the expected loss in the harmonic world.

Theorem 2 (PROVED, with CERTIFIED values). No proof in C(y) gives a bound below 1/(1 − α_H(y)). In particular, the barrier is at least 1.1587294 at y = 257, 1.1543928 at y = 509, 1.1505838 at y = 1021 and 1.1459523 at y = 2053.

An independent check of this theorem found two points to correct, and the proof here includes both. The first is that a world cut off at a finite D breaks one real constraint, so the proof uses the world with no cutoff and drops an earlier claim that the barrier is the maximum over D. The second is that the scale law holds as an inequality in general. Theorem 1 sits 0.024 above the barrier at y = 257. As the barrier falls when y grows, it does not rule out bounds near 1.18 from larger y. Going below the barrier for a fixed y needs lower bounds on merges, which are lower bounds for prime patterns, and sieve methods cannot give these because of the parity problem.

## 6. A conditional negative answer to part (i)

The ratio depends on the phase only through merges, which happen when two different preimage structures give the same totient, so that the least preimage is cheaper than the structure suggests. With merges switched off, R becomes the ratio of the harmonic world, and that ratio does not depend on the phase (PROVED). Merges need prime patterns such as the pair (Q, rQ − r + 1), which is why a conjecture about prime patterns enters the argument.

The argument fixes a nominal table of merge rates and a certificate for it. The cut is at level h0 = 28, the bottom cut is at Z = 3500, the table includes a correction for the missing family tail, and the certificate counts the 37 heaviest bottoms exactly for primes Q < 2.5·10⁸. This paper uses two versions of the table, a central version A and a most conservative version N. The certificate then states that if the true merge counts stay within a relative tolerance δ of the table, and the remaining error terms stay below a room R(δ), then R cannot be constant. Table 2 gives the largest tolerance δ_max each version allows and the room at two tolerances.

Table 2 Certificate values for the two nominal tables

| Version | δ_max | Room at δ = 1/100 | Room at δ = 1/200 | d_crit |
|---|---|---|---|---|
| A (central) | 0.0221 | 3.03·10⁻⁸ | 4.27·10⁻⁸ | 1.086·10⁻⁷ |
| N (most conservative) | 0.0139 | 1.13·10⁻⁸ | 2.57·10⁻⁸ | 1.105·10⁻⁷ |

The exact checker check_certificate passes both certificates (CERTIFIED arithmetic on a nominal table that is itself EVIDENCE). I8T_Ex37.lean proves the implication with these constants for both versions, and its six theorems use only the standard axioms (LEAN). The exact count of the 37 heaviest bottoms covers 73% of the merge mass below 2.5·10⁸ and about 25% of the whole deletion mass. Three independent programs agree on it, and a brute-force φ sieve found no mismatch in 65,601 pairs.

Theorem 3 (PROVED from named premises). For version A, suppose that Conjecture E417 holds with ε = 1/100 (Section 7), that Hypothesis FCM holds (Section 8), and that four smaller premises hold. These are H_MON, which states that the model mass of the flat-chain classes does not increase with the position of the top prime, the E(4) transfer at levels 2 to 4, and the bound on the b1′ allocation fluctuation described below. The fourth premise accepts the listed EVIDENCE rows, which are the tail of the H_2F error for k ≥ 27 and the nominal table itself. Then lim V(x)/V′(x) does not exist.

Several error rows have explicit values at h0 = 28. The transfer to primes costs 3.6·10⁻⁹ (PROVED, given Dusart's explicit prime bounds), the near-full part of the H_2F error for k = 22 to 26 costs 8.2·10⁻¹¹ (PROVED in the model), and the other rows cost less than 10⁻¹⁴. Together these use 3.7·10⁻⁹, which is 12.2% of the room of version A, and leave 2.66·10⁻⁸. The transfer of the flat-chain mass to primes (step 7) holds for every k ≥ 22, and Lean checks its final arithmetic in Step7_Closure.lean, Step7_Closure2.lean and Step7_Closure3.lean.

The b1′ allocation fluctuation is the largest remaining row. With upper-bound sieve estimates alone it costs about 2.2·10⁻⁸ at the worst phase. This estimate rests on an extension of the sieve lemma S to weights of at least 1, which is an upper-bound sieve argument that this paper has not written out, and on constants taken from an earlier nominal table at h0 = 16, so it is EVIDENCE. If it holds, version A still passes but leaves only about 4.5·10⁻⁹ for Hypothesis FCM. Version N does not pass with upper bounds alone, because 2.2·10⁻⁸ exceeds its remaining 7.6·10⁻⁹. A sharper estimate of 2.7·10⁻⁹ would let version N pass, but that estimate needs a two-sided input of parity type, which would then become part of Conjecture E417. This paper therefore states Theorem 3 for version A.

Three further premises are no longer needed. Junction independence of the depth law (H_J) follows from the product structure of OpenAI's weight in slack coordinates (PROVED), the density for failing levels (X1) follows from Lemma NS with Dusart's bounds (PROVED), and the completeness of the family list disappears because Conjecture E417 uses the complete merge event.

Theorem 3 does not prove that the limit fails to exist. It reduces that statement to Conjecture E417, which is of parity type, to Hypothesis FCM and to the smaller premises, and this paper proves none of them.

## 7. Conjecture E417

Fix a bottom v from the finite list of the certificate, with least preimage a, and a prime Q. The prime Q merges with v if some integer n′ < aQ has φ(n′) = v(Q − 1), so that aQ is not the least preimage of v(Q − 1). If Q divides a, the pair counts as merged too. This complete event covers every case, and two cases carry most of the mass. In an exchange, v(Q − 1) = t(Q′ − 1) for a prime Q′ ≠ Q and a totient t with a cheaper preimage, which asks whether (v/t)(Q − 1) + 1 is prime. In a re-split, Q − 1 = cee′ with e + 1 and e′ + 1 both prime, which gives a cheaper preimage with two large primes.

Conjecture E417(ε). For every bottom v in the finite list, and every box I of log log Q in the window below that lies outside the exactly counted cells, the sum of 1/Q over primes Q with log log Q in I that merge with v equals (1 + θ)r(v, I) with |θ| ≤ ε, where r(v, I) is the rate the certificate predicts for that cell. The same statement applies at levels 3 and above, with Q replaced by the higher primes of the chain.

Theorem 3 uses ε = 1/100, and any ε below δ_max from Table 2 would work. The window contains every bottom for Q ≥ 2.5·10⁸, up to the top of OpenAI's level-2 band near Q = 10⁹¹², and for Q < 2.5·10⁸ it contains only the bottoms outside the 37 heaviest, which carry about 27% of the merge mass below 2.5·10⁸.

The certificate's rates agree with the Bateman-Horn prediction wherever this paper measured both. Single exchanges match within 1 to 2% for log log Q ≥ 2.5, and unions of re-splits give ratios between 0.94 and 1.02 against the Bateman-Horn union, inside a statistical error of 6 to 7% (EVIDENCE). Inside the window the data are thin, with about 12,000 rows for log log Q between 4.15 and 5, so agreement at 2% there is not confirmed. The conjecture uses the certificate's calibrated rate and not the Bateman-Horn rate itself, because the certificate's arithmetic runs on the calibrated rate.

Conjecture E417 is not the twin prime conjecture and neither statement implies the other. The twin prime conjecture says that infinitely many pairs (p, p + 2) exist, while Conjecture E417 states counts within 1% on one fixed finite range for the patterns (Q, rQ − r + 1) with finitely many multipliers r, together with the re-splits. As the range is finite, a computation could decide it in principle, but the range reaches about 10⁹¹². Sieve methods cannot prove either statement, because both need a lower bound for a prime pattern.

## 8. Hypothesis FCM

For k ≥ 22, let D_k be the set of totients v with a preimage whose highest failing wall is at label k, with every wall from 7 to k − 4 failing and every wall above k holding. The hard part of D_k is the set of chains with a rough bottom, where the least preimage is rough and the weight f is close to 1. Let δ_k be the value mass of D_k relative to N, and let w_k(28) be the depth weight, which is 1.15·10⁻⁴ for k = 22, 2.5·10⁻³ for k = 23 and 2.1·10⁻² for k = 24, and tends to 1 as k grows.

Hypothesis FCM. The sum over k ≥ 22 of 1.567 w_k(28) δ_k is at most 2.66·10⁻⁸ for version A.

If the b1′ estimate of Section 6 holds, the allowance falls to about 4.5·10⁻⁹. Table 3 gives the largest δ_k each version allows when one value of k takes the whole allowance.

Table 3 Largest value mass δ_k allowed for each k

| k | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---|---|---|---|---|---|
| A (allowance 2.66·10⁻⁸) | 1.9·10⁻⁶ | 8.7·10⁻⁸ | 1.06·10⁻⁸ | 2.6·10⁻⁹ | 9.5·10⁻¹⁰ | 4.7·10⁻¹⁰ |
| N (allowance 7.6·10⁻⁹) | 5.4·10⁻⁷ | 2.5·10⁻⁸ | 3.0·10⁻⁹ | 7.4·10⁻¹⁰ | 2.7·10⁻¹⁰ | 1.3·10⁻¹⁰ |

Hypothesis FCM is a quantitative statement and it is not of parity type. The milder part of D_k, where the remainder is at most about 4 times its band, fits the allowance in the model. The chains with a rough bottom are open, because every proved upper bound counts them by tuples and the tuple measure diverges. A second route avoids the mass bound and is complete except for an equidistribution step, but a test on exact data for v ≤ 10⁸ found a correlation of 21 to 35% between multiplicity and junction phase, so the data do not support that step.

## 9. What remains open

Part (i) remains open. Within the model of this paper, prime statistics at the level of Bombieri-Vinogradov or the generalised Riemann hypothesis cannot decide it, because a modified set of primes that matches all such statistics can make R constant (PROVED at model level). This barrier assumes that OpenAI's proof and the representation here use the primes only through statements of those kinds, and nobody has checked that line by line.

The conditional answer has four limitations. The first limitation, and the one that most weakens Theorem 3, is that Conjecture E417 is of parity type, so current sieve methods cannot prove it. Hypothesis FCM is also open, and the b1′ estimate may shrink its allowance by a factor of about 6. H_MON and the E(4) transfer rest on EVIDENCE with margins of about 140 times, as a float grid supports H_MON and a Monte Carlo estimate gives the E(4) transfer a factor of about 4.1. Finally, the nominal table is itself EVIDENCE, so the certificate's arithmetic is exact only for that table.

Theorem 1 could move into Lean in a few days of work, because the deduction is already in Lean and only the numeric certificate remains, and the kernel check of that certificate is mainly a long computation. Below the barrier of Theorem 2, progress needs lower bounds for prime patterns. A calibrated model predicts that V/V′ oscillates between about 1.13 and 1.14 (EVIDENCE), while public exact data stop at V/V′ = 1.101736 at x = 10¹¹.

## 10. Method and the use of AI

I directed and guided the use of Claude, an AI system made by Anthropic, for computation and for assistance in proving the results in this paper. I chose the problem, set the direction of each stage, decided which routes to follow and which to drop, and decided what this paper claims. Claude ran as several agents that wrote and ran the Python and C programs, searched for proofs, wrote the Lean files and checked each other's work. I take responsibility for every claim here, and Claude is not an author.

The results do not depend on trusting the AI output, because the Lean kernel checks every claim labelled LEAN with only the standard axioms, and the repository includes the build and an automatic axiom check. At least two independent programs reproduce every claim labelled CERTIFIED, in exact arithmetic or with an explicit rounding margin. A separate agent audited the conditional theorem against the files that support it, and that audit changed several statements in this paper, including the units of the transfer row, the target rate of Conjecture E417 and the list of premises. Each classical sieve constant in the paper matches its original source, which the project checked against the papers themselves. No person other than the author has yet checked this work.

## 11. Novelty

Searches of OpenAlex, Crossref, arXiv, Zenodo, GitHub, MathOverflow, the formal-conjectures repository, the Plasma AI wiki, the Erdős Ledger, Left to Solve and lean4human, and general web searches, on 1 January 2027, did not find the bound 1.182926, the barrier of Theorem 2, the conditional answer of Theorem 3, or the regular variation of V′. The same searches did not find a Lean proof of the reduction, whose mathematics appears in [2] and [3]. The best public upper bound found was Josepho's 1.187406707, and every status source read listed Problem #417 as open.

## Acknowledgements

This work uses OpenAI's asymptotic formula and its Lean formalisation [1], the written reduction of the Plasma AI wiki [2] and of Shimizu [3], and Josepho's comparison method [4]. Henriksson [5], LeanMeanBean and the Erdős Problem a Day project gave earlier bounds and computations.

## References

1. OpenAI. An asymptotic formula for the number of totients. 25 September 2026, with its Lean formalisation in the openai/math repository.
2. Plasma AI wiki, erdosproblems.ai. Problem page E0417, lemmas L43 and L65, Proposition 417.2 and Theorem 417.3.
3. S. Shimizu. Erdős Problem #417: unconditional bounds for V(x)/V′(x), and a conditional reformulation of the limit question. Zenodo 25676211, 27 December 2026.
4. Josepho. github.com/josepho-erdos/erdos-417-totient-bound, 30 December 2026.
5. A. Henriksson. A harmonic bound for the ratio of two distinct-totient counts. Zenodo 24859435, 5 December 2026.
6. Google DeepMind. formal-conjectures, FormalConjectures/ErdosProblems/417.lean.
7. H. L. Montgomery and R. C. Vaughan. The large sieve. Mathematika 20 (1973), 119 to 134. doi:10.1112/S0025579300004708.
8. J. H. van Lint and H.-E. Richert. On primes in arithmetic progressions. Acta Arithmetica 11 (1965), 209 to 216. doi:10.4064/aa-11-2-209-216.
9. P. Dusart. Estimates of some functions over primes without R.H. arXiv:1002.0442, 2010.
10. D. R. Heath-Brown. Lectures on sieves. arXiv:math/0209360, 2002.
11. H. Riesel and R. C. Vaughan. On sums of primes. Arkiv för Matematik 21 (1983), 45 to 74. doi:10.1007/BF02384300.
