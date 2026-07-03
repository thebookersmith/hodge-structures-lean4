import HodgePilot.Tier7

/-! Tier 8 (alive-gate, second half): a WEIGHT-ONE rational Hodge structure on
`V = ℚ²` — the Hodge structure of an elliptic curve, with
`H^{1,0} = ℂ·(e₀ + i e₁)` and `H^{0,1} = ℂ·(e₀ - i e₁) = σ(H^{1,0})`.
This forces a genuine two-piece `DirectSum.IsInternal` discharge. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

abbrev V2 : Type := Fin 2 → ℚ

/-- The `ℂ`-basis of `ℂ ⊗[ℚ] ℚ²` base-changed from the standard basis. -/
def bc : Module.Basis (Fin 2) ℂ (ℂ ⊗[ℚ] V2) :=
  Algebra.TensorProduct.basis ℂ (Pi.basisFun ℚ (Fin 2))

/-- `w₁ = e₀ + i e₁`, the holomorphic period vector. -/
def w1 : ℂ ⊗[ℚ] V2 := bc 0 + Complex.I • bc 1

/-- `w₂ = e₀ - i e₁ = σ w₁`. -/
def w2 : ℂ ⊗[ℚ] V2 := bc 0 - Complex.I • bc 1

@[simp] theorem sigmaQR_bc (i : Fin 2) : sigmaQR V2 (bc i) = bc i := by
  simp [bc, Algebra.TensorProduct.basis_apply]

theorem sigmaQ_w1 : sigmaQ V2 w1 = w2 := by
  simp [w1, w2, map_add, map_smulₛₗ, Complex.conj_I, sub_eq_add_neg, neg_smul]

theorem sigmaQ_w2 : sigmaQ V2 w2 = w1 := by
  rw [← sigmaQ_w1]; exact sigmaQ_sigmaQ V2 w1

/-- Coefficient extraction against the base-changed basis. -/
private theorem coeffs_zero (a b : ℂ) (h : a • bc 0 + b • bc 1 = 0) :
    a = 0 ∧ b = 0 := by
  have hli := Fintype.linearIndependent_iff.mp bc.linearIndependent
  have hz := hli (fun j => if j = 0 then a else b)
    (by simpa [Fin.sum_univ_two] using h)
  exact ⟨by simpa using hz 0, by simpa using hz 1⟩

theorem w2_ne_zero : w2 ≠ 0 := by
  intro h
  have h' : (1 : ℂ) • bc 0 + (-Complex.I) • bc 1 = 0 := by
    simpa [w2, sub_eq_add_neg, neg_smul] using h
  exact one_ne_zero (coeffs_zero 1 (-Complex.I) h').1

theorem w2_not_mem_span_w1 : w2 ∉ (ℂ ∙ w1) := by
  rw [Submodule.mem_span_singleton]
  rintro ⟨a, ha⟩
  have ha' : a • (bc 0 + Complex.I • bc 1) = bc 0 - Complex.I • bc 1 := by
    simpa [w1, w2] using ha
  have key : (a - 1) • bc 0 + ((a + 1) * Complex.I) • bc 1 = 0 := by
    linear_combination (norm := module) ha'
  obtain ⟨h0, h1⟩ := coeffs_zero _ _ key
  have ha1 : a = 1 := sub_eq_zero.mp h0
  rw [ha1] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · norm_num at h
  · exact Complex.I_ne_zero h

theorem disjoint_w1_w2 : Disjoint (ℂ ∙ w1) (ℂ ∙ w2) :=
  Submodule.disjoint_span_singleton.mpr fun h => absurd h w2_not_mem_span_w1

theorem bc0_mem : bc 0 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) := by
  have hw1 : w1 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hw2 : w2 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h2 : (2 : ℂ) • bc 0 = w1 + w2 := by
    simp only [w1, w2]; module
  have h : bc 0 = (2 : ℂ)⁻¹ • (w1 + w2) := by
    rw [← h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ hw1 hw2)

theorem bc1_mem : bc 1 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) := by
  have hw1 : w1 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hw2 : w2 ∈ (ℂ ∙ w1) ⊔ (ℂ ∙ w2) :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h2I : ((2 : ℂ) * Complex.I) • bc 1 = w1 - w2 := by
    simp only [w1, w2]; module
  have hne : (2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero two_ne_zero Complex.I_ne_zero
  have h : bc 1 = ((2 : ℂ) * Complex.I)⁻¹ • (w1 - w2) := by
    rw [← h2I, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw1 hw2)

theorem span_w_top : (ℂ ∙ w1) ⊔ (ℂ ∙ w2) = ⊤ := by
  rw [eq_top_iff, ← bc.span_eq, Submodule.span_le, Set.range_subset_iff]
  rw [Fin.forall_fin_two]
  exact ⟨bc0_mem, bc1_mem⟩

set_option linter.unusedSimpArgs false in
/-- An internal direct sum concentrated at TWO indices. Reusable helper: the
two-piece pattern for weight-`n` structures. -/
theorem isInternal_pair {ι : Type*} [DecidableEq ι]
    {M : Type*} [AddCommGroup M] [Module ℂ M] {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    {A B : Submodule ℂ M} (hdisj : Disjoint A B) (hsup : A ⊔ B = ⊤) :
    DirectSum.IsInternal
      (fun i : ι => if i = i₀ then A else if i = i₁ then B else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    by_cases h0 : i = i₀
    · subst h0
      have hrest :
          (⨆ (j : ι) (_ : j ≠ i),
            (if j = i then A else if j = i₁ then B else ⊥)) ≤ B := by
        refine iSup₂_le fun j hj => ?_
        by_cases h1 : j = i₁
        · simp [h1, Ne.symm hne]
        · simp [hj, h1]
      simp only [if_pos rfl]
      exact hdisj.mono_right hrest
    · by_cases h1 : i = i₁
      · subst h1
        have hrest :
            (⨆ (j : ι) (_ : j ≠ i),
              (if j = i₀ then A else if j = i then B else ⊥)) ≤ A := by
          refine iSup₂_le fun j hj => ?_
          by_cases h0' : j = i₀
          · simp [h0']
          · simp [hj, h0']
        simp only [if_neg h0, if_pos rfl]
        exact hdisj.symm.mono_right hrest
      · simp [h0, h1]
  · refine eq_top_iff.mpr ?_
    rw [← hsup]
    refine sup_le ?_ ?_
    · have := le_iSup
        (fun i : ι => if i = i₀ then A else if i = i₁ then B else ⊥) i₀
      simpa using this
    · have := le_iSup
        (fun i : ι => if i = i₀ then A else if i = i₁ then B else ⊥) i₁
      simpa [hne.symm] using this

theorem map_span_w1 : (ℂ ∙ w1).map (sigmaQ V2) = ℂ ∙ w2 := by
  rw [Submodule.map_span, Set.image_singleton, sigmaQ_w1]

theorem map_span_w2 : (ℂ ∙ w2).map (sigmaQ V2) = ℂ ∙ w1 := by
  rw [Submodule.map_span, Set.image_singleton, sigmaQ_w2]

/-- The weight-one example: the rational Hodge structure of an elliptic curve
on `V = ℚ²`, with `H^{1,0} = ℂ·w₁` and `H^{0,1} = ℂ·w₂`. -/
def weightOne : QHodgeStructure 1 V2 where
  H := fun pq =>
    if pq = ((1 : ℤ), (0 : ℤ)) then ℂ ∙ w1
    else if pq = ((0 : ℤ), (1 : ℤ)) then ℂ ∙ w2
    else ⊥
  supported := by
    intro pq hpq
    have h10 : pq ≠ ((1 : ℤ), (0 : ℤ)) := by rintro rfl; exact hpq (by norm_num)
    have h01 : pq ≠ ((0 : ℤ), (1 : ℤ)) := by rintro rfl; exact hpq (by norm_num)
    simp [h10, h01]
  isInternal :=
    isInternal_pair (by simp) disjoint_w1_w2 span_w_top
  conj_symm := by
    intro p q
    by_cases h10 : (p, q) = ((1 : ℤ), (0 : ℤ))
    · rw [Prod.mk.injEq] at h10
      obtain ⟨rfl, rfl⟩ := h10
      simp +decide [map_span_w1]
    · by_cases h01 : (p, q) = ((0 : ℤ), (1 : ℤ))
      · rw [Prod.mk.injEq] at h01
        obtain ⟨rfl, rfl⟩ := h01
        simp +decide [map_span_w2]
      · have h10' : (q, p) ≠ ((1 : ℤ), (0 : ℤ)) := by
          intro hc
          rw [Prod.mk.injEq] at hc
          exact h01 (by rw [Prod.mk.injEq]; exact ⟨hc.2, hc.1⟩)
        have h01' : (q, p) ≠ ((0 : ℤ), (1 : ℤ)) := by
          intro hc
          rw [Prod.mk.injEq] at hc
          exact h10 (by rw [Prod.mk.injEq]; exact ⟨hc.2, hc.1⟩)
        simp [h10, h01, h10', h01']

#check @weightOne

end HodgePilot
