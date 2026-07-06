import Mathlib
import HodgePilot

/-! # Solution: the challenge statements, proved from the project

This file states the *identical* theorems as `Challenge.lean` (same names,
same statements, byte-identical supporting definitions) and proves each one
from the HodgePilot library. Building this file certifies that the project
proves the pure-Mathlib statements of the challenge; `leanprover/comparator`
with `comparator.json` provides an adversarial, kernel-level check of the
same fact.
-/

open scoped TensorProduct

noncomputable section

namespace Challenge

/-- Complex conjugation as a `ℚ`-linear map. -/
def conjQ : ℂ →ₗ[ℚ] ℂ :=
  Complex.conjAe.toLinearMap.restrictScalars ℚ

@[simp] theorem conjQ_apply (z : ℂ) : conjQ z = (starRingEnd ℂ) z := rfl

instance : RingHomSurjective (starRingEnd ℂ) :=
  ⟨fun c => ⟨(starRingEnd ℂ) c, Complex.conj_conj c⟩⟩

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Conjugation `conj ⊗ id` on `ℂ ⊗[ℚ] V`, as a `ℚ`-linear map. -/
def sigmaR : ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  TensorProduct.map conjQ LinearMap.id

@[simp] theorem sigmaR_tmul (c : ℂ) (v : V) :
    sigmaR V (c ⊗ₜ[ℚ] v) = (starRingEnd ℂ) c ⊗ₜ[ℚ] v := by
  simp [sigmaR, TensorProduct.map_tmul]

theorem sigmaR_smul (c : ℂ) (x : ℂ ⊗[ℚ] V) :
    sigmaR V (c • x) = (starRingEnd ℂ) c • sigmaR V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c' v =>
      rw [TensorProduct.smul_tmul', sigmaR_tmul, sigmaR_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Conjugation on `ℂ ⊗[ℚ] V` as a `starRingEnd ℂ`-semilinear map. -/
def σ : (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V) where
  toFun := sigmaR V
  map_add' := map_add (sigmaR V)
  map_smul' := sigmaR_smul V

variable {V}

/-- The Hodge filtration induced by a bigrading. -/
def filtrationOf (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ (ab : ℤ × ℤ) (_ : p ≤ ab.1), H ab

/-- The challenge σ agrees with the project's σ definitionally. -/
theorem σ_eq_sigmaQ (V : Type*) [AddCommGroup V] [Module ℚ V] :
    σ V = HodgePilot.sigmaQ V := rfl

/-- **Challenge 1**, proved from `HodgePilot.QHodgeStructure.H_eq_filtration_inf_conj`. -/
theorem piece_eq_filtration_inf_conj
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsupp : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hint : DirectSum.IsInternal H)
    (hconj : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    {p q : ℤ} (hpq : p + q = n) :
    H (p, q) = filtrationOf H p ⊓ (filtrationOf H q).map (σ V) := by
  let h : HodgePilot.QHodgeStructure n V := ⟨H, hsupp, hint, hconj⟩
  exact h.H_eq_filtration_inf_conj hpq

/-- **Challenge 2**, proved from `HodgePilot.QHodgeStructure.isCompl_filtration_conj`. -/
theorem filtration_opposed
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsupp : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hint : DirectSum.IsInternal H)
    (hconj : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    {p q : ℤ} (hpq : p + q = n + 1) :
    IsCompl (filtrationOf H p) ((filtrationOf H q).map (σ V)) := by
  let h : HodgePilot.QHodgeStructure n V := ⟨H, hsupp, hint, hconj⟩
  exact h.isCompl_filtration_conj hpq

/-- **Challenge 3**, proved from `HodgePilot.biSup_inf_biSup_le_of_iSupIndep`. -/
theorem biSup_inf_biSup_le
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} {A : ι → Submodule R M} (hA : iSupIndep A) (P Q : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) ≤
      ⨆ (i) (_ : P i ∧ Q i), A i := by
  classical
  exact HodgePilot.biSup_inf_biSup_le_of_iSupIndep hA P Q

/-- The base-change equivalence
`(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`. -/
def tensorE (V W : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℂ ℂ (ℂ ⊗[ℚ] V) W) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℂ ℂ V W)

/-- The bigraded pieces of a tensor product of bigradings. -/
def tensorPieces {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq),
    (LinearMap.range (TensorProduct.mapIncl (H x.1) (K x.2))).map
      (tensorE V W : _ →ₗ[ℂ] _)

/-- **Challenge 4**, proved from `HodgePilot.QHodgeStructure.tensor` and its
component theorems. -/
theorem tensor_bigrading
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] {n m : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hsuppH : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hintH : DirectSum.IsInternal H)
    (hconjH : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    (hsuppK : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ m → K pq = ⊥)
    (hintK : DirectSum.IsInternal K)
    (hconjK : ∀ p q : ℤ, (K (p, q)).map (σ W) = K (q, p)) :
    DirectSum.IsInternal (tensorPieces H K) ∧
      (∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n + m → tensorPieces H K pq = ⊥) ∧
      (∀ p q : ℤ, (tensorPieces H K (p, q)).map (σ (V ⊗[ℚ] W)) =
        tensorPieces H K (q, p)) := by
  let h : HodgePilot.QHodgeStructure n V := ⟨H, hsuppH, hintH, hconjH⟩
  let k : HodgePilot.QHodgeStructure m W := ⟨K, hsuppK, hintK, hconjK⟩
  exact ⟨HodgePilot.isInternal_tensorPiece h k,
    fun pq hpq => HodgePilot.tensorPiece_supported h k pq hpq,
    fun p q => HodgePilot.tensorPiece_conj_symm h k p q⟩

end Challenge
