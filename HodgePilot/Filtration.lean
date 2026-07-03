import HodgePilot.Tier6

/-! # The Hodge filtration

The decreasing filtration `F^p = ⊕_{p' ≥ p} H^{p',q'}` attached to a pure
Hodge structure, with its first properties. The full equivalence
`H^{p,q} = F^p ∩ σ(F^q)` (decomposition ↔ filtration, Theorem 1 of the paper
plan) builds on these; here we prove antitonicity and the easy inclusion. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The Hodge filtration: `F^p` is the span of the pieces `H^{p',q'}` with
`p' ≥ p`. -/
def QHodgeStructure.filtration (h : QHodgeStructure n V) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ (pq : ℤ × ℤ) (_ : p ≤ pq.1), h.H pq

theorem QHodgeStructure.filtration_antitone (h : QHodgeStructure n V) :
    Antitone h.filtration := by
  intro p q hpq
  exact iSup₂_le fun pq hq =>
    le_iSup₂ (f := fun pq' (_ : p ≤ pq'.1) => h.H pq') pq (hpq.trans hq)

theorem QHodgeStructure.H_le_filtration (h : QHodgeStructure n V)
    (pq : ℤ × ℤ) : h.H pq ≤ h.filtration pq.1 :=
  le_iSup₂ (f := fun pq' (_ : pq.1 ≤ pq'.1) => h.H pq') pq le_rfl

/-- The easy half of the classical `H^{p,q} = F^p ∩ σ(F^q)`: each piece sits
inside the intersection. The reverse inclusion requires internality and is
the substance of the decomposition ↔ filtration equivalence. -/
theorem QHodgeStructure.H_le_filtration_inf_conj (h : QHodgeStructure n V)
    (p q : ℤ) :
    h.H (p, q) ≤ h.filtration p ⊓ (h.filtration q).map (sigmaQ V) := by
  refine le_inf (h.H_le_filtration (p, q)) ?_
  rw [← h.conj_symm q p]
  exact Submodule.map_mono (h.H_le_filtration (q, p))

end HodgePilot
