import Erdos417.BoundCertW_Caps

/-!
# `pbw` of `RowHypNoSig` from type-only weights `W ≥ 1` on a larger target predicate (EV-9D9)
-/

namespace OAI.TotientAsymptotic.Erdos417F
namespace CertTable

variable {C : CertTable} {R : RowData C}

attribute [local instance 2000] Classical.propDecidable

theorem pbw_of_W (W : R.pbI → C.TC → ℝ) (hw : ∀ q s jj c, R.pbw q (Sum.inr ((s, jj), c)) = W q s)
    (PT : R.pbI → C.TC → Prop)
    (hPT : ∀ q s, C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) s → PT q s)
    (hW1 : ∀ q s, PT q s → 1 ≤ W q s) :
    ∀ q, ∀ b ∈ C.srcF (fun i _ => C.pbTarget (R.pbd q).1 (R.pbr q) (R.pba q) i.1),
      1 ≤ R.pbw q b := by
  intro q b hb
  rcases b with i | ⟨⟨s, jj⟩, c⟩
  · exact absurd hb (inl_not_mem_srcF _ i)
  · rw [inr_mem_srcF] at hb
    rw [hw]
    exact hW1 q s (hPT q s hb)

end CertTable
end OAI.TotientAsymptotic.Erdos417F

#print axioms OAI.TotientAsymptotic.Erdos417F.CertTable.pbw_of_W
