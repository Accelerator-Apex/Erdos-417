import Erdos417.JO_Main
import Erdos417.JO_Rough
import Erdos417.BoundH5_Henriksson
import Erdos417.JO_TCore

/-!
# Josepho's bound `limsup V/V′ ≤ 1.187406707 < 19/16` (Erdős #417): the headline instance

Argument and certificate by **Josepho** (mathematics, code and draft by ChatGPT, OpenAI GPT-6 in Codex),
`github.com/josepho-erdos/erdos-417-totient-bound` (WRITEUP.md §6, note.typ §5, 30 Dec 2026):
`y = 257`, `D = 10^9`, `α = 154625/10^6`, the 50 triples `(t, j, 10^6 w)` below.
Lean formalisation K-2SO (30 Dec 2026), on the Duet/OAI tree.

PROVED inputs used here: `jo_limsup_le` (JO_Main), `roughBound_one_sub_rho` (JO_Rough),
`henriksson5_holds` (thread B, BoundH5_Henriksson), `V'Regular_holds` (VpRegularProof).

Remaining **named hypotheses** of `limsup_lt_19_16_josepho`:
* `hstar` — Josepho's §5 ("crossing the cutoff"): the window share of totients whose `S`-type is not in
  `joSt` (i.e. exceeds `10^9`) is at most `B = 0.000610328818840238`. Analytic (a Tannery argument over
  prefixes `(p, d, j)` with the uniform bound `V(y/k) ≪ k^{-1/2} V(y)`) plus the finite `z(p,d)` table.
* `hfin` — the numeric certificate: Josepho's dual value (5), `α + Σ_d max(E(d),0)/d + (1−α+C)B`, over the
  283,995 states, is at most `0.157234357637182520`. It needs the exact least `S`-smooth preimages `mS S d`;
  CERTIFIED outside Lean by K-2SO's own exact-integer script `erdos417/K2SO/jo_cert.py` (value 0.15723435763394).
* `hT` — `T(S) = Σ_{p>257} 1/(p−1)² ≤ 0.000594215811250371` (numeric; K-2SO's script gives 0.00059421581124561).
-/

namespace OAI.TotientAsymptotic.Erdos417F

open Filter
open scoped Classical

-- `joS` (the primes up to `y = 257`) is defined in `JO_TCore`.

/-- the states: `S`-totients in `[1, 10^9]` -/
noncomputable def joSt : Finset ℕ := (Finset.Icc 1 (10 ^ 9)).filter (SPre joS)

/-- Josepho's 50 triples `(t, j, 10^6 w)` (note.typ §5). -/
def joTrip : List (ℕ × ℕ × ℕ) :=
  [(2,12,8883),(2,24,52300),(2,96,3799),(2,100,109089),(2,110,9040),
  (2,136,23384),(2,160,2173),(4,1,45672),(4,8,2706),(4,22,5933),
  (4,28,7284),(4,42,25599),(4,58,1442),(4,110,11702),(4,126,31150),
  (4,130,21393),(6,1,19235),(16,12,3740),(16,32,32770),(44,4,2860),
  (46,0,1229),(54,6,179532),(64,1,51181),(64,8,3365),(92,0,13949),
  (104,0,13887),(148,0,5991),(164,0,12153),(166,0,8456),(172,0,8258),
  (178,0,8010),(184,1,38479),(184,0,10488),(190,0,5007),(196,0,4901),
  (208,1,38819),(208,0,9513),(212,0,10014),(226,0,7379),(228,0,4428),
  (294,1,98961),(328,1,44610),(342,1,22470),(348,1,9134),(424,1,44587),
  (460,1,4011),(468,1,2152),(476,1,2824),(486,1,181902),(492,1,28554)]

def joTv (i : Fin 50) : ℕ := (joTrip.getD i.1 (1, 0, 0)).1
def joJv (i : Fin 50) : ℕ := (joTrip.getD i.1 (1, 0, 0)).2.1
noncomputable def joW (i : Fin 50) : ℝ := ((joTrip.getD i.1 (1, 0, 0)).2.2 : ℝ) / 10 ^ 6
noncomputable def joAlpha : ℝ := 154625 / 10 ^ 6
noncomputable def joBm : ℝ := 610328818840238 / 10 ^ 18

lemma joTv_pos : ∀ i, 0 < joTv i := by decide

/-- `1/(1 − U) < 1.187406707 < 19/16` for Josepho's total `U = 0.157828573448432891`. -/
theorem jo_final_arith :
    (1 : ℝ) / (1 - 157828573448432891 / 10 ^ 18) < 1187406707 / 10 ^ 9 ∧
      (1187406707 / 10 ^ 9 : ℝ) < 19 / 16 := by
  constructor <;> norm_num

/-- **Josepho's bound in Lean**: `∃ L < 1.187406707, eventually V(x)/V′(x) ≤ L`,
with the three named hypotheses of the module docstring. -/
theorem limsup_lt_1_187406707_josepho
    (hstar : RowValid (joX joS joSt) (fun k => if k = none then (1 : ℝ) else 0) joBm)
    (hfin : joDual joS joSt joTv joJv joW joAlpha joBm ≤ 157234357637182520 / 10 ^ 18)
    (hT : TsumRough joS ≤ 594215811250371 / 10 ^ 18) :
    ∃ L : ℝ, L < 1187406707 / 10 ^ 9 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L := by
  have hSt : ∀ d ∈ joSt, SPre joS d := fun d hd => (Finset.mem_filter.mp hd).2
  have hw : ∀ i, 0 ≤ joW i := fun i => by unfold joW; positivity
  have hC : 0 ≤ joCost joTv joW :=
    Finset.sum_nonneg fun i _ => div_nonneg (hw i) (Nat.cast_nonneg _)
  have hα0 : 0 ≤ joAlpha := by unfold joAlpha; norm_num
  have hα1 : joAlpha ≤ 1 + joCost joTv joW := by
    have : joAlpha ≤ 1 := by unfold joAlpha; norm_num
    linarith
  have hcert : joDual joS joSt joTv joJv joW joAlpha joBm + TsumRough joS ≤
      157828573448432891 / 10 ^ 18 := by linarith
  have hU : (157828573448432891 / 10 ^ 18 : ℝ) < 1 := by norm_num
  obtain ⟨h1, -⟩ := jo_final_arith
  have hε0 : 0 < ((1187406707 / 10 ^ 9 : ℝ) - 1 / (1 - 157828573448432891 / 10 ^ 18)) / 2 := by
    linarith
  refine ⟨1 / (1 - 157828573448432891 / 10 ^ 18) +
      ((1187406707 / 10 ^ 9 : ℝ) - 1 / (1 - 157828573448432891 / 10 ^ 18)) / 2, by linarith, ?_⟩
  exact jo_limsup_le hSt joTv_pos joW hw joAlpha hα0 hα1 joBm (TsumRough joS) _ hstar
    henriksson5_holds (roughBound_one_sub_rho joS) hcert hU _ hε0

/-- **`limsup_lt_19_16_josepho`**: `∃ L < 19/16, ∀ᶠ x in atTop, V x / V' x ≤ L`. -/
theorem limsup_lt_19_16_josepho
    (hstar : RowValid (joX joS joSt) (fun k => if k = none then (1 : ℝ) else 0) joBm)
    (hfin : joDual joS joSt joTv joJv joW joAlpha joBm ≤ 157234357637182520 / 10 ^ 18)
    (hT : TsumRough joS ≤ 594215811250371 / 10 ^ 18) :
    ∃ L : ℝ, L < 19 / 16 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L := by
  obtain ⟨L, hL, h⟩ := limsup_lt_1_187406707_josepho hstar hfin hT
  exact ⟨L, hL.trans jo_final_arith.2, h⟩

/-- **`limsup_lt_19_16_josepho_TCore`**: the same headline with `hT` discharged by `TsumRough_joS_le`
(JO_TCore, kernel-checked numeric bound). Remaining named hypotheses: `hstar`, `hfin`. -/
theorem limsup_lt_19_16_josepho_TCore
    (hstar : RowValid (joX joS joSt) (fun k => if k = none then (1 : ℝ) else 0) joBm)
    (hfin : joDual joS joSt joTv joJv joW joAlpha joBm ≤ 157234357637182520 / 10 ^ 18) :
    ∃ L : ℝ, L < 19 / 16 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L :=
  limsup_lt_19_16_josepho hstar hfin TsumRough_joS_le

theorem limsup_lt_1_187406707_josepho_TCore
    (hstar : RowValid (joX joS joSt) (fun k => if k = none then (1 : ℝ) else 0) joBm)
    (hfin : joDual joS joSt joTv joJv joW joAlpha joBm ≤ 157234357637182520 / 10 ^ 18) :
    ∃ L : ℝ, L < 1187406707 / 10 ^ 9 ∧ ∀ᶠ x : ℝ in atTop, V x / V' x ≤ L :=
  limsup_lt_1_187406707_josepho hstar hfin TsumRough_joS_le

end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.jo_final_arith
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_187406707_josepho
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_19_16_josepho
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_19_16_josepho_TCore
#print axioms OAI.TotientAsymptotic.Erdos417F.limsup_lt_1_187406707_josepho_TCore
