import Erdos417.CertI8X

/-!
# Room for a fixed-cut representation error in the ExactWorst_h16 certificate (R1-J5, 25 Dec 2026)

Source of the numbers: 4-LOM's room table (D/4LOM/BUDGET.md sec. 1-2, budget.py) and the exact rational
constants of `CertI8X.ExactWorst_h16` (from `LEP86_mass/I8_exact_worst.json`, certificate delta
`epsCert = 6398714350568001 / 2^58` (about 0.02220)).

* HL tolerance `δ`: the four parity constants scale linearly in `δ` (i8_z.py l.56, as 4-LOM reads it):
  `aAdv* δ = (δ / epsCert) * cAdv*`. This scaling is a MODELLING input; in Lean it only fixes which
  numbers the hypotheses `d.Advhat ≤ aAdvhat δ`, ... use.
* The fixed-cut error `tc` of `I6Tail.tail_bound_of_split` (hypothesis `hc`) adds 1:1 to the tail bounds,
  so `T₁ ≤ cT1 + Tc1`, `T₀ ≤ cT0 + Tc0`, where `cT1, cT0` are the certificate's tail constants
  (which had `tc = 0`) and `Tc1, Tc0` bound `‖tc‖` at `k = 1, 0`.
* The I8 left side is AFFINE in `(Tc1, Tc0)`: it grows by exactly `Tc1 + (|κ| + Advone/(W − B₀Sw − Adv₀one))·Tc0`.
  So the room is the half-plane `Tc1 + S·Tc0 ≤ R`. We certify rational `R` (slightly below the exact room)
  and `S` (slightly above the exact slope) by `norm_num` over `ℚ`:
  - `δ = 1/100`: `R = 2.377e-8` (exact 2.37742e-8), `S = 4.723e-7` (exact 4.72284e-7);
    alone: Tc1 ≤ 2.377e-8 raw k=1, or Tc0 ≤ 0.0503 raw k=0.
  - `δ = 1/200`: `R = 3.310e-8` (exact 3.31071e-8), `S = 4.278e-7` (exact 4.27764e-7);
    alone: Tc1 ≤ 3.310e-8, or Tc0 ≤ 0.0773.
* `theorem1A_room_d100`, `theorem1A_room_d200`: Theorem 1's conclusion for every fixed-cut error inside
  the half-plane. Same caveats as `CertI8X` (the nominal is EVIDENCE; float kernel sups; HL enters as a
  hypothesis through `HLBoundsV2`).
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace TestData
namespace ExactWorst_h16
namespace Room

-- ROOM-CORE-BEGIN
/-- The certificate's own HL tolerance (`epsilon_delta` in the JSON). -/
def epsCert : ℚ := 6398714350568001 / 288230376151711744

/-- Parity constants at HL tolerance `δ` (linear scaling of the certificate's constants). -/
def aAdvhat (δ : ℚ) : ℚ := δ / epsCert * cAdvhat
def aAdvone (δ : ℚ) : ℚ := δ / epsCert * cAdvone
def aAdv0hat (δ : ℚ) : ℚ := δ / epsCert * cAdv0hat
def aAdv0one (δ : ℚ) : ℚ := δ / epsCert * cAdv0one

/-- The scalar facts that certify the room `Tc1 + S·Tc0 ≤ R` at tolerance `δ`. -/
def ArithOK (δ R S : ℚ) : Prop :=
  0 < cW - cB0Sw - aAdv0one δ ∧ 0 ≤ aAdvone δ ∧
  cKappa + aAdvone δ / (cW - cB0Sw - aAdv0one δ) ≤ S ∧
  cStr1 + cStr0 + aAdvhat δ + ((cB0SA0 + aAdv0hat δ + cT0) / (cW - cB0Sw - aAdv0one δ)) * aAdvone δ
    + cT1 + cKappa * cT0 + R < cNormD

/-- Sanity check: at `δ = epsCert` the scaled constants are the certificate's own. -/
theorem aAdv_at_epsCert : aAdvhat epsCert = cAdvhat ∧ aAdvone epsCert = cAdvone ∧
    aAdv0hat epsCert = cAdv0hat ∧ aAdv0one epsCert = cAdv0one := by
  unfold aAdvhat aAdvone aAdv0hat aAdv0one epsCert cAdvhat cAdvone cAdv0hat cAdv0one
  norm_num

theorem arith_d100 : ArithOK (1 / 100) (2377 / 100000000000) (4723 / 10000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

theorem arith_d200 : ArithOK (1 / 200) (3310 / 100000000000) (4278 / 10000000000) := by
  unfold ArithOK aAdvhat aAdvone aAdv0hat aAdv0one epsCert
  unfold cStr1 cStr0 cAdvhat cAdvone cT1 cKappa cT0 cB0SA0 cAdv0hat cW cB0Sw cAdv0one cNormD
  norm_num

/-- **Generic room lemma (reals).** If the old I8 sum plus `R` is below `N`, the slope bound
`κ + B1/den ≤ S` holds and `Tc1 + S·Tc0 ≤ R` with `Tc0 ≥ 0`, then the I8 sum with `T1 + Tc1` and
`T0 + Tc0` in place of `T1`, `T0` is still below `N`. -/
theorem room_hfin (Str1 Str0 A1 B1 A0 B0SA0 B0Sw B0 T1 κ T0 W N Tc1 Tc0 R S : ℝ)
    (hTc0 : 0 ≤ Tc0) (hS : κ + B1 / (W - B0Sw - B0) ≤ S)
    (hR : Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0 + R < N)
    (hroom : Tc1 + S * Tc0 ≤ R) :
    Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
      + κ * (T0 + Tc0) < N := by
  have h3 : Tc0 * (κ + B1 / (W - B0Sw - B0)) ≤ S * Tc0 := by
    rw [mul_comm S]; exact mul_le_mul_of_nonneg_left hS hTc0
  calc Str1 + Str0 + A1 + ((B0SA0 + A0 + (T0 + Tc0)) / (W - B0Sw - B0)) * B1 + (T1 + Tc1)
        + κ * (T0 + Tc0)
      = (Str1 + Str0 + A1 + ((B0SA0 + A0 + T0) / (W - B0Sw - B0)) * B1 + T1 + κ * T0)
        + Tc1 + Tc0 * (κ + B1 / (W - B0Sw - B0)) := by ring
    _ < N := by linarith

/-- **I8 with a fixed-cut error inside the room**, at any `δ` whose scalar facts are certified. -/
theorem i8_room (d : TestData) (δ R S : ℚ) (hq : ArithOK δ R S) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (S : ℝ) * Tc0 ≤ (R : ℝ))
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat δ : ℝ))
    (h4 : d.Advone ≤ (aAdvone δ : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat δ : ℝ)) (hW : (cW : ℝ) ≤ d.W)
    (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ)) (hA1 : d.Adv₀one ≤ (aAdv0one δ : ℝ))
    (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 := by
  obtain ⟨hden, ha4, hS, hR⟩ := hq
  have hdenR : (0 : ℝ) < (cW : ℝ) - cB0Sw - aAdv0one δ := by exact_mod_cast hden
  have ha4R : (0 : ℝ) ≤ (aAdvone δ : ℝ) := by exact_mod_cast ha4
  have hSR : (cKappa : ℝ) + (aAdvone δ : ℝ) / ((cW : ℝ) - cB0Sw - aAdv0one δ) ≤ (S : ℝ) := by
    exact_mod_cast hS
  have hRR : (cStr1 : ℝ) + cStr0 + aAdvhat δ
      + (((cB0SA0 : ℝ) + aAdv0hat δ + cT0) / ((cW : ℝ) - cB0Sw - aAdv0one δ)) * aAdvone δ
      + cT1 + cKappa * cT0 + R < cNormD := by exact_mod_cast hR
  have hfin := room_hfin (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) (aAdv0hat δ) cB0SA0 cB0Sw
    (aAdv0one δ) cT1 cKappa cT0 cW cNormD Tc1 Tc0 R S hTc0 hSR hRR hroom
  exact i8_of_consts d (cStr1 : ℝ) cStr0 (aAdvhat δ) (aAdvone δ) ((cT1 : ℝ) + Tc1) cKappa
    ((cT0 : ℝ) + Tc0) cB0SA0 (aAdv0hat δ) cW cB0Sw (aAdv0one δ) cNormD h1 h2 h3 h4 ha4R h5 h6 h7
    hT0 hnum0 hBS hA0 hW hBw hA1 hdenR hD hfin
/-- I8 at HL tolerance `δ = 1/100` for every fixed-cut error with `Tc1 + 4723 / 10000000000·Tc0 ≤ 2377 / 100000000000`, `Tc0 ≥ 0`. -/
theorem i8_room_d100 (d : TestData) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (4723 / 10000000000 : ℝ) * Tc0 ≤ 2377 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 :=
  i8_room d (1/100) (2377 / 100000000000) (4723 / 10000000000) arith_d100 Tc1 Tc0 hTc0 (by push_cast; linarith)
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD

/-- I8 at HL tolerance `δ = 1/200` for every fixed-cut error with `Tc1 + 4278 / 10000000000·Tc0 ≤ 3310 / 100000000000`, `Tc0 ≥ 0`. -/
theorem i8_room_d200 (d : TestData) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (4278 / 10000000000 : ℝ) * Tc0 ≤ 3310 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) : d.I8 :=
  i8_room d (1/200) (3310 / 100000000000) (4278 / 10000000000) arith_d200 Tc1 Tc0 hTc0 (by push_cast; linarith)
    h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW hBw hA1 hD
-- ROOM-CORE-END


/-- **Theorem 1 at HL tolerance `δ = 1/100`** for every fixed-cut representation error
`‖tc₁‖ ≤ Tc1`, `‖tc₀‖ ≤ Tc0` (added to the certificate's tails) with `Tc1 + 4723 / 10000000000·Tc0 ≤ 2377 / 100000000000`. -/
theorem theorem1A_room_d100 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (4723 / 10000000000 : ℝ) * Tc0 ≤ 2377 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/100) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/100) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/100) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/100) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room_d100 d Tc1 Tc0 hTc0 hroom h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW
    hBw hA1 hD)

/-- **Theorem 1 at HL tolerance `δ = 1/200`** for every fixed-cut representation error
`‖tc₁‖ ≤ Tc1`, `‖tc₀‖ ≤ Tc0` (added to the certificate's tails) with `Tc1 + 4278 / 10000000000·Tc0 ≤ 3310 / 100000000000`. -/
theorem theorem1A_room_d200 (d : TestData) (h6I : d.I6RepA) (hs : d.StructBoundsV2) (hHL : d.HLBoundsV2) (Tc1 Tc0 : ℝ) (hTc0 : 0 ≤ Tc0)
    (hroom : Tc1 + (4278 / 10000000000 : ℝ) * Tc0 ≤ 3310 / 100000000000)
    (h1 : d.Str₁ ≤ (cStr1 : ℝ)) (h2 : d.Str₀ ≤ (cStr0 : ℝ)) (h3 : d.Advhat ≤ (aAdvhat (1/200) : ℝ))
    (h4 : d.Advone ≤ (aAdvone (1/200) : ℝ)) (h5 : d.T₁ ≤ (cT1 : ℝ) + Tc1) (h6 : |d.κ| ≤ (cKappa : ℝ))
    (h7 : d.T₀ ≤ (cT0 : ℝ) + Tc0) (hT0 : 0 ≤ d.T₀) (hnum0 : 0 ≤ d.B₀ * d.SA₀ + d.Adv₀hat + d.T₀)
    (hBS : d.B₀ * d.SA₀ ≤ (cB0SA0 : ℝ)) (hA0 : d.Adv₀hat ≤ (aAdv0hat (1/200) : ℝ))
    (hW : (cW : ℝ) ≤ d.W) (hBw : d.B₀ * d.Sw ≤ (cB0Sw : ℝ))
    (hA1 : d.Adv₀one ≤ (aAdv0one (1/200) : ℝ)) (hD : (cNormD : ℝ) ≤ ‖d.D d.ρhat‖) :
    ¬ RConst ∧ ¬ ∃ L : ℝ, Filter.Tendsto (fun x => V x / V' x) Filter.atTop (nhds L) :=
  d.theorem1A h6I hs hHL (i8_room_d200 d Tc1 Tc0 hTc0 hroom h1 h2 h3 h4 h5 h6 h7 hT0 hnum0 hBS hA0 hW
    hBw hA1 hD)

end Room
end ExactWorst_h16
end TestData
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.i8_room_d200
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.theorem1A_room_d100
#print axioms OAI.TotientAsymptotic.Erdos417F.TestData.ExactWorst_h16.Room.theorem1A_room_d200
