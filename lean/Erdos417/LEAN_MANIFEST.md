# Erdős #417 Lean manifest (Chopper, 25 Dec 2026)

Project: `lean/` (Lean 4.34.1, Mathlib d13f23b, PrimeNumberTheoremAnd c39a751).
OpenAI's proof is in `OAI/`; our files are in `Erdos417/`. The root file `Erdos417.lean` imports all of them
(`lake build Erdos417`). All `#print axioms` give exactly `[propext, Classical.choice, Quot.sound]` (no sorryAx).

What the hypothesis sources mean:
- **PROVED in Lean**: the theorem has no hypothesis beyond its definitions.
- **numeric certificate**: a number from an exact or ball-arithmetic computation, entered as a hypothesis.
- **paper**: a mathematical input proved on paper (THEOREM_HL, I6, ...), entered as a hypothesis.
- **HL hypothesis**: the Hardy–Littlewood interval hypothesis HL_∪ (open; parity-blocked).

## A. Unconditional reduction

| File | Main theorems | What it proves | Hypotheses (source) | Depends on |
|---|---|---|---|---|
| Final.lean | `erdos417_of_L73`, `V'_eq_V_sub_sum` | On OpenAI's own definitions: if Lemma 7.3 holds, then V′/V − R(θ(x)) → 0, lim V/V′ exists iff R is constant on [0,1), and any such limit is > 1. | `HypL73` (discharged in Unconditional.lean); OpenAI's theorems and `lam_pos` (PROVED in Lean, OAI) | OAI UnconditionalMain, Renewal |
| L73.lean | `lemma_7_3` | Lemma 7.3 of OpenAI's paper: for every ε > 0 there is C with #{v ≤ x : ℓ(v) > Cv} ≤ εV(x) for large x. | none (PROVED in Lean, from OAI's library) | OAI UnconditionalMain, BasicExceptionCount, LeastPrefix, FullPrefixRatio |
| Unconditional.lean | `hypL73`, `erdos417_unconditional` | The reduction with no hypotheses: V′/V − R(θ) → 0; lim V/V′ exists ⇔ R constant on [0,1); any limit is > 1. | none (PROVED in Lean) | Final, L73 |
| F0.lean | `weighted_totient_asymptotic_zero`, `A_f0_exists`, `R_eq_A_f0_div`, `Ssum_eq` | Gap (c): OpenAI's weighted asymptotic also holds at k = 0, so R = A(f₀)/A(1) on [0,1). | none (PROVED in Lean) | Unconditional, OAI WeightedPrimeCount |
| Reduction.lean | (old version of Final) | Agent D's first reduction, on copied definitions, with OpenAI's results as hypotheses. Superseded by Final.lean; nothing imports it. | `HypTA`, `HypWTA`, `HypOneTwo`, `HypL73` (paper/OAI, as hypotheses) | Mathlib only |

## B. The bound limsup V/V′ ≤ 1.1992347

| File | Main theorems | What it proves | Hypotheses (source) | Depends on |
|---|---|---|---|---|
| Bound.lean | `limsup_bound_of_R_lower`, `limsup_bound_of_A_f0_lower`, `doubling_transport` | A lower bound R ≥ c > 0 on [0,1) (or A(f₀)/A(1) ≥ c) gives V/V′ ≤ 1/c + ε eventually; doubling a coprime block of ℓ(v) gives a preimage of 2v. | `R ≥ c` (input from the LP, numeric certificate) | F0 |
| BoundLemmas.lean | `unitary_membership`, `pull_back`, `two_mul_isTotient`, `layer_step` | The pointwise facts the LP uses: v ∈ φ(a₁)·T, the pull-back ℓ(φ(r)) = r, 2T ⊆ T, and the layer step. | none (PROVED in Lean) | OAI Basic |
| Competition.lean | `competition_lemma` | If ℓ(v) = q·p·c with primes 3 ≤ q < p coprime to c, then (q−1)(p−1)+1 is not a prime coprime to c. | none (PROVED in Lean) | OAI Basic |
| Dilation.lean | `dilation_count`, `dilation_share` | Scale averaging: #{v ≤ x : k ∣ v, P(v/k)} = #{u ≤ x/k : P u}, and its share of V(x) is (1/k)·(share at x/k) + o(1). | none (PROVED in Lean) | Final |
| WeakDuality.lean | `weak_duality`, `final_arith`, `final_bound`, `bound_from_dual` | LP weak duality; if the dual value is ≤ 0.1640837067 and 1.5T ≤ 0.0020510987, then 1/(1 − LP − 1.5T) < 1.1992347. | dual objective ≤ LP_up and T15 ≤ T15_up (numeric certificate: C-3PO jcert3, floats rounded up; the LP matrix is not in Lean) | Mathlib |

## C. Conditional NO (Theorem 1) and its inputs

| File | Main theorems | What it proves | Hypotheses (source) | Depends on |
|---|---|---|---|---|
| WPrime.lean | `eq_zero_of_fourierCoeff_eq_zero`, `coeff_prop_iff`, `lemma2b`, `lemma2b_k01`, `lemmaW` | Lemma 2b/W′: if R = P₀/P₁ with P₀, P₁ continuous on the circle and P₁ ≠ 0, then R is constant ⇔ c_k(P₀) = ρ c_k(P₁) for all k (ρ real). | RRep-type data (P₀, P₁, `R = P₀/P₁`) as arguments (paper: Lemma 2a) | Mathlib Fourier |
| Theorem1Logic.lean (SUPERSEDED by V2: its `StructBounds` is unsatisfiable for nonzero tails) | `step12`, `step3`, `step4`, `theorem2`, `lemma7`, `theorem1` | Theorem 1: under RRep, I6Rep, StructBounds, HLBounds and I8, R is not constant and lim V/V′ does not exist. Theorem 2: from I6 alone, R constant forces a large deviation moment ‖Λ(ρ₀)‖. | `RRep` (paper, Lemma 2a); `I6Rep` (paper, I6); `StructBounds` (paper, Lemma 7* and the tails); `HLBounds` (HL hypothesis, through Lemma S); `I8` (numeric certificate). D, E_k, Par_k and t_k are free functions in Lean: their meaning is not formalised. | Unconditional, WPrime |
| CertI8.lean | `i8_of_bounds`, `i8_of_consts`, `H16Union.{arith,i8,theorem1_numeric}`, `H12Mixed.{arith,i8,theorem1_numeric}` | I8 follows from bounds on the TestData fields and one scalar inequality. There are two **numeric instances for the current nominal**, with constants copied exactly from `000_check/I8_corr.json` (0-0-0): h0 = 16 union at δ ≈ 0.027 (lhs/rhs 0.9930) and h0 = 12 mixed at δ ≈ 0.0148 (lhs/rhs 0.9954). `norm_num` checks each scalar inequality exactly. | field bounds (numeric certificate, model EVIDENCE). **Caveats:** (1) T0 = T1 = 0 because the nominal is truncated, so the real tails are NOT included; `cT0`, `cT1` are separate defs to swap from `DO_I6/T_corr.json`. (2) B0 = SA0 = Sw = Str0 = Str1 = 0 come from e_bin = 0. (3) The numbers are a float evaluation with 1e-8 inflation, not interval arithmetic. (4) Within model uncertainty the k=1 signal can vanish (0-0-0), so these instances are NOT a proof of I8 for the true primes. Regenerate the file with `erdos417/Chopper_lean/gen_certi8.py`. | Theorem1Logic |
| Theorem1LogicV2.lean | `R_mem_Icc`, `step12V2`, `step3V2`, `theorem2V2`, `lemma7V2`, `theorem1V2`, `structBoundsV2_of_old` | **Corrected Theorem 1.** The old `StructBounds` asks ‖t_k(ρ)‖ ≤ T_k for EVERY real ρ. The real tails are affine in ρ, so for nonzero tails that is unsatisfiable (found by D-O), and the old `theorem1` could never apply to real data. V2 requires every bound only for ρ ∈ [0,1]. `R_mem_Icc` proves 0 ≤ R ≤ 1 on [0,1) with no hypotheses (R is a limit of V′/V ∈ [0,1]), so the ρ₀ of Lemma 2b, which is the constant value of R, lies in [0,1]. No circularity. | `RRep`, `I6Rep` (paper); `StructBoundsV2` (paper, on [0,1]); `HLBoundsV2` (HL hypothesis, on [0,1]); `I8` (numeric certificate) | F0, Theorem1Logic |
| CertI8V2.lean | `H16Union.theorem1V2_numeric`, `H12Mixed.theorem1V2_numeric`, `H16UnionTail.arith_fails`, `H12MixedTail.arith_fails` | Theorem 1 V2 with the numeric I8 instances (truncated nominal, tails 0; same four caveats as CertI8). With D-O's tails added (Z = 3500: T₀ = 2111769/10⁹, T₁ = 1041069/(2·10¹⁴)), `norm_num` proves that (★★_ε) **FAILS** for both: lhs/rhs = 1.119 (h16 union) and 1.480 (h12 mixed). The combination is also inconsistent: the I8 numbers come from the cut-1e8 nominal and the tails from the cut-3500 nominal. | as CertI8 | CertI8, Theorem1LogicV2 |
| I6Structure.lean | `I6Data`, `toTestData`, `D_affine`, `i6RepA_of_data`, `main0_eq`, `t0_eq_paper` | **I6RepA PROVED** for the TestData built from a finite atom list (w_a = A_aΞ₀, z_a = A_aΞ₁, W, S₁ = ωκW, ρ̂, D, δ-sums), with the tails defined as the remainder of OpenAI's true coefficients. `t0_eq_paper` shows this remainder is the paper's tail whenever the paper's (I6) holds with f-free δ. So all the content of I6 is in the bounds. | ROT: γ₀ ≠ −1, (1+γ₁)ω ≠ 0, S₁ = ωκW (paper/numeric) | Theorem1A |
| I6Bounds.lean | `sInt_comb`, `parity_affine`, `E0_bound`, `E1_bound`, `structBoundsV2_of_data`, `hlBoundsV2_of_data`, `theorem1_of_I6pieces` | **StructBoundsV2 PROVED** from per-atom δ bounds and the tail bounds. **HLBoundsV2 PROVED** from HL_∪ per family via `LemmaSCut.lemmaS`. `theorem1_of_I6pieces` gives NO from ROT + DELTA + TAIL + KREG + HL + LINK + POS + I8, with no I6RepA, StructBoundsV2 or HLBoundsV2 hypothesis. The table of open pieces is in the docstring. | DELTA (paper C1–C3), TAIL (O2 OPEN, C4, b1', O3b), KREG (paper I6(d)), HL (HL hypothesis), LINK (O1e OPEN), POS and I8 (numeric) | I6Structure, LemmaSCut |
| I6Tail.lean | `tail_bound_of_split` | Splits the tail into four sources, t = tc + ts + td + tb, and bounds the bottom part by the computable Lemma BC double sum (`bc_tail_le`). | the bounds on tc (O2 OPEN), ts (C4), td (b1'), and Lemma TL for tb | LemmaBC |
| KernelReg.lean | `lip_sum`, `lip_of_deriv`, `I6Configs.toFamilies`, `I6Configs.regular_toFamilies` | **KREG PROVED.** Builds the parity families from configuration sums K = Σ_π φ_π X_{π,k} (THEOREM_HL §2(d)) and proves `F.Regular` from per-configuration continuity and Lipschitz bounds M_{π,k}. | the per-configuration Lipschitz or derivative bounds (paper/numeric) | I6Bounds |
| LemmaXCore.lean | `harmonic_div_le`, `lemmaX_core`, `card_le` | Lemma X′ (piece ts), union-bound core: a per-pair mass ≤ cM̄/A gives a total ≤ cM̄·N_g(T)(1+ln T), with N_g ≤ min(T, τ(v)). | the per-pair bound from 21B Lemmas 6.4 and 6.2 (PROVED-EXT); the final numbers are not in Lean | Mathlib |
| Bonferroni.lean | `bonferroni2` | 21B Lemma 5.3 at degree 2 (piece DELTA, item C2): S₁ − S₂ ≤ μ(∪F_i) ≤ S₁. | none (PROVED) | Mathlib |
| C1Mertens.lean | `dusart_u`, `eD_anti`, `interval_mass`, `telescope`, `box_mass` | Piece DELTA, item C1: band mass \|μ((a,b]) − (b−a)\| ≤ 2e(a), the telescoping step, and 21B Lemma 3.1 for G ≡ 1 on full boxes. | `DusartHyp` (CITED: Dusart 2018 Thm 5.6, x ≥ 10372) | LemmaZReduction |
| ExpThresholds.lean | `one_side`, `lemma52` | Piece DELTA, item C2: 21B Lemma 5.2, \|log P(t) − log P(t′)\| ≤ Σ_h D_h, uniform in \|W\|. | `ShiftLaw` (21B Lemma 5.1, memorylessness: paper), monotonicity, P > 0 | Mathlib |
| LemmaSCore.lean | `lemmaS_core`, `affine_bound` | The finite summation step of Lemma S, and A(K^ρ) ≤ A(K^ρ̂) + \|ρ−ρ̂\|·A(K₁). | per-interval facts as arguments (supplied by LemmaSCut) | Mathlib |
| LemmaSCut.lean | `piece_bound`, `lemmaS`, `lemmaS_C1` | Lemma S in full measure form: if \|N(I) − H(I)\| ≤ εH(I) on half-open intervals of length ≥ δ in (a,b], then ‖∫G dN − ∫G dH‖ ≤ ε∫‖G‖dH + 4(1+ε)δM·H((a,b]) for M-Lipschitz (or ‖G′‖ ≤ M) G. | HL on intervals (HL hypothesis, as an argument); N, H finite measures | Mathlib |
| SieveCore.lean | `pair_card_le_sifted`, `roots_card_two`, `roots_card_eq`, `roots_card_zero_left`, `roots_card_le_two`, `remainder_le`, `rankin_tail`, `partial_summation_identity`, `selberg_combination` | The elementary parts of Lemma S2 (two-form Selberg bound): sifting reduction, local root counts ν(l) ∈ {1, 2}, remainder bound, Rankin tail, final combination. | Selberg's inequality `hSelberg` (paper/textbook: Halberstam–Richert Thm 3.2) | Mathlib |
| LemmaBC.lean | `lemmaBC`, `lemmaBC_Z`, `bc_sum_le`, `bc_tail_le` | Block convolution: V_{S1∪S2} ⊆ V_{S1}·V_{S2}, and the resulting bound on tail sums of 1/v. | none (PROVED in Lean) | Mathlib |
| MatchingM.lean | `split_unique`, `M2_exists`, `M2_unique`, `M3_configs`, `M3_values` | Lemma M: unique three-way factorisation n = n_b·n_c·n_w by prime size, and the bookkeeping identities. | none (PROVED in Lean) | LemmaBC |
| Rigidity.lean | `prime_sub_one_dvd_totient`, `totient_rigidity`, `swap_lemma`, `ell_two_mul_le_three/two/four` | The rigidity and swap lemmas for least preimages, and the chain bounds ℓ(2v) ≤ 2, 3 or 4·ℓ(v). | none (PROVED in Lean) | OAI Basic |
| LemmaZReduction.lean | `primeRecipSum_const`, `lemmaZ_reduction` | Lemma Z reduction: between consecutive primes p < q, \|Σ_{p'≤x}1/p' − lnln x − B\| ≤ max of its values at p and at the right limit q. The numerical evaluation is not in Lean. | none (PROVED in Lean); B arbitrary | Mathlib |

## Not in Lean (outside the tree)
I6 itself (the representation and its explicit sizes), HL_∪ (open), S2's analytic bound (it needs Selberg's inequality), the LP matrix and dual certificate (checked by exact reruns, not in Lean), Lemma Z's numbers and an enclosure of the Meissel–Mertens constant B, the real tails T0 and T1 (pending `DO_I6/T_corr.json`), and an interval-arithmetic version of the I8 numbers.

## Build status
- The root module `Erdos417` (all files above) built with lake, exit 0 for that module (25 Dec, 02:36 UTC).
- The library target `lake build Erdos417` also compiles every `Erdos417/*.lean` matched by the glob. It FAILED only on `BoundMiddle.lean` (agent BD-1's work in progress, not imported by the root): `Unknown identifier div_add_div_same` at line 74.

## D. Tails (D-O, 25 Dec 2026)

| File | Main theorems | What it proves | Hypotheses (source) | Depends on |
|---|---|---|---|---|
| TailBound.lean | `tl_finite`, `tl_tsum`, `tl_k1`, `T_eq_h16`, `T_eq_h12` | Lemma TL′: with f_v ∈ [0,1], ‖y_v‖ ≤ H and omitted mass ≤ r, ‖t(ρ)‖ ≤ rH on ρ ∈ [0,1]; for k = 1, ‖t₁‖ ≤ r(Ŝ₁ + δP₁). T₀ = s·r·X₀ and T₁ = s·r·(Ŝ₁ + δP₁) equal CertI8Z's `cT0`, `cT1` exactly (norm_num). | per-atom ‖u‖ ≤ Ŝ₁ (from TailLayer) and ‖e‖ ≤ δP₁ (HL_∪⁺); X₀, Ŝ₁, P₁ (float, 1% inflation) | CertI8Z |
| TailBoundBC.lean | `mass_le_of_BC` | If the Lemma BC right-hand side is ≤ r for every truncation, then every finite V ⊆ V_Z has Σ_{v>B} 1/v ≤ r. | `hBC` (the computation) | LemmaBC |
| TailBCData.lean, TailBoundBCNum.lean | `bc_generic`, `num_check`, `bc_3500_1e13` | R_3500(10¹³) ≤ 249/10⁵ from 1352-bucket data: Σ SI·WI ≤ N is checked by `decide`, and the final step by norm_num. | 4 count hypotheses: V_1000 bucket masses, R_1000(10¹³) ≤ 0.0013378920, Gonk W2 bounds, Euler product E₂ (numeric certificate, `DO_I6/tailZ/bc_z_dump.py`, `mk_bc_lean.py`) | TailBoundBC |
| TailLayer.lean | `abel_layer`, `factM_discrete` | Abel/layer inequality: 0 ≤ g nondecreasing ≤ M and all tail sums ≤ H give ‖Σ g K‖ ≤ MH. Hence Fact M (q^HL nonincreasing in [0,1]) gives ‖u‖ ≤ Ŝ₁ on a grid. | none (PROVED) | Mathlib |
| FactM.lean | `qHL_antitone`, `qHL_mem`, `factM_HL` | Fact M from the model formula: q^HL(u) = 1 − Σ_m w_m Π_t (1 − min(1, c/max(e^u+ℓ,1))) is nonincreasing and lies in [0,1]; so on any monotone grid ‖Σ(1−q^HL)K‖ ≤ Ŝ₁ (discharges `hu` of `tl_k1`). | w ≥ 0, Σw = 1, c ≥ 0 (PROVED otherwise) | TailLayer |
