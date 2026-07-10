import HodgePilot.PolarizationTensor
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Stage-6 fullness groundwork: rational Hodge classes and the
matrix-coefficient relations of comodule intertwiners

Track B stage B9 groundwork toward reconstruction-campaign Stage 6 of
`reconstruction_design_memo.md` (§6 Stage 6, §4(c) — citations of the
memo's names). (The file name records the campaign target; **no
equivalence, no fullness, and no polarization-powered statement is
constructed in this module** — see the NOT-claimed list below.)

Main results:

* **`intertwiner_matrixCoeff`** — a linear map between word fibers that
  intertwines the tautological coactions satisfies the matrix-coefficient
  relations of a morphism of word objects (the generator form of the
  comodule-morphism property): the first step of the memo's Stage-6
  fullness route. It follows from **`pairLeft_wordCoaction`** — pairing
  the tautological coaction against a functional recovers the matrix
  coefficient — via the dual-basis resummation
  `sum_dual_apply_smul_apply'` and the pairing helpers `pairLeft`,
  `pairLeft_tmul`, `pairLeft_comp_rTensor`.

* **`hodgeClassSubmodule` / `hodgeClass_map`** — the rational Hodge
  classes of a weight-0 object (rational vectors whose complexification
  lies in the `(0,0)`-piece), with membership unfolding
  `mem_hodgeClassSubmodule_iff`; morphisms of weight-0 Hodge structures
  preserve them.

## What is NOT claimed (standing claim ceilings)

* **Fullness of the comparison functor is NOT proven here.** The staged
  `Prop` `ToComodFullAtPolarizableWords` of `GeneratedSub.lean` remains a
  named, unproven, never-used statement. The polarization-side devices of
  the memo's route — the span of rational Hodge classes as a
  sub-Hodge-structure, the polarization-orthogonal projection onto it and
  that projection's naturality, the kill lemma, the descended class
  functional on `mtCoalgebra V`, the encode/decode steps through the
  antipode — are NOT on disk. Only `toComod_faithful` (shipped in
  `GeneratedSub.lean`) holds unconditionally.
* The essential surjectivity of `toComod V` onto any subcategory of
  `FComodCat ℚ (mtCoalgebra V)` is not proven and not claimed, nor are the
  memo's two R3 lemmas (`exists_mono_biproduct_regular`,
  `iSup_range_matrixCoeffComodHom_eq_top`) on disk in any form.
  Consequently no equivalence out of `⟨V⟩` is asserted anywhere.
* Nothing here states or proves a Tannaka-type theorem: "Tannaka",
  "Tannakian" and "reconstruction" appear in this module only inside
  negations or citations of the design memo's names. What is proven is
  exactly the list above: coaction-pairing identities and a Hodge-class
  submodule, not any functor-level fullness or surjectivity statement.
* The **Mumford–Tate caveat** of `MumfordTate.lean` propagates verbatim: the
  licensed name refers to the memo-§7 coefficient-Hopf-algebra object; no
  agreement with the classical Mumford–Tate group is proven or asserted.
* No category-level semisimplicity is asserted, and no polarization-powered
  step exists in this module. Nothing here makes the Hodge conjecture
  statable.
-/

open CategoryTheory Limits Opposite Module MonoidalCategory

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Pairing helpers

The scalar-extraction map `f ⊗ 1 : M ⊗ A → A` against a functional `f`, and
the dual-basis resummation that converts basis expansions of matrix
coefficients into single matrix coefficients. -/

section Pairing

variable {M : Type} [AddCommGroup M] [Module ℚ M]
  {A : Type} [AddCommGroup A] [Module ℚ A]

/-- Pair the left tensor factor against a functional: `m ⊗ a ↦ f m • a`. -/
def pairLeft (f : Module.Dual ℚ M) : M ⊗[ℚ] A →ₗ[ℚ] A :=
  (TensorProduct.lid ℚ A).toLinearMap ∘ₗ LinearMap.rTensor A f

@[simp] theorem pairLeft_tmul (f : Module.Dual ℚ M) (m : M) (a : A) :
    pairLeft f (m ⊗ₜ[ℚ] a) = f m • a := by
  simp [pairLeft]

theorem pairLeft_comp_rTensor {N : Type} [AddCommGroup N] [Module ℚ N]
    (f : Module.Dual ℚ N) (g : M →ₗ[ℚ] N) :
    pairLeft f ∘ₗ LinearMap.rTensor A g = pairLeft (f ∘ₗ g) := by
  refine TensorProduct.ext' fun m a => ?_
  simp [pairLeft]

end Pairing

section Resum

variable {M : Type} [AddCommGroup M] [Module ℚ M]
  {A : Type} [AddCommGroup A] [Module ℚ A]
  {ι : Type} [Fintype ι]

/-- Dual-basis resummation through a linear map out of `M^∨ ⊗ M`:
`∑ i, f (bᵢ) • ξ (bⁱ ⊗ v) = ξ (f ⊗ v)`. -/
theorem sum_dual_apply_smul_apply' (b : Basis ι ℚ M)
    (ξ : Module.Dual ℚ M ⊗[ℚ] M →ₗ[ℚ] A) (f : Module.Dual ℚ M) (v : M) :
    ∑ i, f (b i) • ξ (b.coord i ⊗ₜ[ℚ] v) = ξ (f ⊗ₜ[ℚ] v) := by
  conv_rhs => rw [← b.sum_dual_apply_smul_coord f, TensorProduct.sum_tmul,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← TensorProduct.smul_tmul', map_smul]

end Resum

/-! ## Rational Hodge classes

For a weight-0 object `X`, the **rational Hodge classes** are the rational
vectors whose complexification lies in the `(0,0)`-piece. Morphisms of
weight-0 Hodge structures preserve them. (No statement about their span,
and no polarization-powered projection onto them, is made here.) -/

section HodgeClasses

/-- The submodule of rational Hodge classes of a weight-0 object: rational
vectors `v` with `1 ⊗ v ∈ H^{0,0}`. -/
def hodgeClassSubmodule (X : HodgeStructCat.{0} 0) : Submodule ℚ X.carrier :=
  ((X.str.H (0, 0)).restrictScalars ℚ).comap
    (TensorProduct.mk ℚ ℂ X.carrier 1)

theorem mem_hodgeClassSubmodule_iff {X : HodgeStructCat.{0} 0}
    {v : X.carrier} :
    v ∈ hodgeClassSubmodule X ↔ (1 : ℂ) ⊗ₜ[ℚ] v ∈ X.str.H (0, 0) :=
  Iff.rfl

/-- Morphisms of weight-0 Hodge structures preserve rational Hodge
classes. -/
theorem hodgeClass_map {X Y : HodgeStructCat.{0} 0} (g : X ⟶ Y)
    {v : X.carrier} (hv : v ∈ hodgeClassSubmodule X) :
    g.toLinearMap v ∈ hodgeClassSubmodule Y := by
  rw [mem_hodgeClassSubmodule_iff] at hv ⊢
  have h1 : (1 : ℂ) ⊗ₜ[ℚ] g.toLinearMap v
      = g.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) := by
    rw [LinearMap.baseChange_tmul]
  rw [h1]
  exact g.maps_pieces (0, 0) (Submodule.mem_map_of_mem hv)

end HodgeClasses

/-! ## Comodule intertwiners between word fibers satisfy the
matrix-coefficient relations -/

section Intertwiner

variable (V : HodgeStructCat.{0} 0)

/-- Pairing the tautological coaction against a functional recovers the
matrix coefficient. -/
theorem pairLeft_wordCoaction (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    pairLeft f (wordCoaction V p v)
      = matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v) := by
  have h1 : wordCoaction V p v = ∑ i, coeffBasis (wordFiber V) p i ⊗ₜ[ℚ]
      matrixCoeff (wordFiber V) p
        ((coeffBasis (wordFiber V) p).coord i ⊗ₜ[ℚ] v) :=
    coeffCoaction_apply (wordFiber V) p v
  rw [h1, map_sum]
  simp only [pairLeft_tmul]
  exact sum_dual_apply_smul_apply' (coeffBasis (wordFiber V) p)
    (matrixCoeff (wordFiber V) p) f v

/-- **The matrix-coefficient relation of a comodule intertwiner** (the
generator form of the comodule-morphism property): a linear map between
word fibers intertwining the tautological coactions relates matrix
coefficients exactly as a morphism of word objects would. -/
theorem intertwiner_matrixCoeff {p q : ℕ × ℕ}
    (ψ : (word V p).carrier →ₗ[ℚ] (word V q).carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ wordCoaction V p
      = wordCoaction V q ∘ₗ ψ)
    (f : Module.Dual ℚ ((word V q).carrier)) (v : (word V p).carrier) :
    matrixCoeff (wordFiber V) (q : WordCat V) (f ⊗ₜ[ℚ] ψ v)
      = matrixCoeff (wordFiber V) (p : WordCat V) ((f ∘ₗ ψ) ⊗ₜ[ℚ] v) := by
  have h0 := LinearMap.congr_fun hψ v
  simp only [LinearMap.comp_apply] at h0
  calc matrixCoeff (wordFiber V) (q : WordCat V) (f ⊗ₜ[ℚ] ψ v)
      = pairLeft f (wordCoaction V q (ψ v)) :=
        (pairLeft_wordCoaction V q f (ψ v)).symm
    _ = pairLeft f (LinearMap.rTensor (mtCoalgebra V) ψ
          (wordCoaction V p v)) := by rw [h0]
    _ = pairLeft (f ∘ₗ ψ) (wordCoaction V p v) := by
        have h2 := LinearMap.congr_fun (pairLeft_comp_rTensor f ψ)
          (wordCoaction V p v)
        simpa using h2
    _ = matrixCoeff (wordFiber V) (p : WordCat V) ((f ∘ₗ ψ) ⊗ₜ[ℚ] v) :=
        pairLeft_wordCoaction V p (f ∘ₗ ψ) v

end Intertwiner

end HodgePilot
