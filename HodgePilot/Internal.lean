import Mathlib

/-! # Internal direct sums with small support

General-purpose helpers: a family of submodules that vanishes away from one
(resp. two) indices is an internal direct sum iff the surviving member is `⊤`
(resp. the surviving pair is complementary). Stated over an arbitrary `Ring R`
and index type; these complement Mathlib's
`DirectSum.isInternal_submodule_iff_isCompl` (which requires the index TYPE to
have exactly two elements) and `DirectSum.isInternal_ne_bot_iff`. -/

namespace HodgePilot

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
variable {ι : Type*} [DecidableEq ι]

/-- A family of submodules that is `⊥` away from `i₀` and `⊤` at `i₀` is an
internal direct sum. -/
theorem isInternal_of_eq_bot {A : ι → Submodule R M} {i₀ : ι}
    (hbot : ∀ i, i ≠ i₀ → A i = ⊥) (htop : A i₀ = ⊤) :
    DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    by_cases h0 : i = i₀
    · subst h0
      have hrest : (⨆ (j : ι) (_ : j ≠ i), A j) = ⊥ :=
        iSup_eq_bot.mpr fun j => iSup_eq_bot.mpr fun hj => hbot j hj
      rw [hrest]
      exact disjoint_bot_right
    · rw [hbot i h0]
      exact disjoint_bot_left
  · refine eq_top_iff.mpr ?_
    rw [← htop]
    exact le_iSup A i₀

/-- A family of submodules that is `⊥` away from two indices carrying
complementary submodules is an internal direct sum. -/
theorem isInternal_of_isCompl_of_eq_bot {A : ι → Submodule R M} {i₀ i₁ : ι}
    (hne : i₀ ≠ i₁) (hbot : ∀ i, i ≠ i₀ → i ≠ i₁ → A i = ⊥)
    (hcompl : IsCompl (A i₀) (A i₁)) :
    DirectSum.IsInternal A := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    by_cases h0 : i = i₀
    · subst h0
      have hrest : (⨆ (j : ι) (_ : j ≠ i), A j) ≤ A i₁ := by
        refine iSup₂_le fun j hj => ?_
        by_cases h1 : j = i₁
        · exact h1 ▸ le_rfl
        · rw [hbot j hj h1]
          exact bot_le
      exact hcompl.disjoint.mono_right hrest
    · by_cases h1 : i = i₁
      · subst h1
        have hrest : (⨆ (j : ι) (_ : j ≠ i), A j) ≤ A i₀ := by
          refine iSup₂_le fun j hj => ?_
          by_cases h0' : j = i₀
          · exact h0' ▸ le_rfl
          · rw [hbot j h0' hj]
            exact bot_le
        exact hcompl.symm.disjoint.mono_right hrest
      · rw [hbot i h0 h1]
        exact disjoint_bot_left
  · refine eq_top_iff.mpr ?_
    rw [← codisjoint_iff.mp hcompl.codisjoint]
    exact sup_le (le_iSup A i₀) (le_iSup A i₁)

end HodgePilot
