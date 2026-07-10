import HodgePilot.DeRhamExterior
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.SuccPred

/-! # A graded wedge on the presented de Rham carrier

For a commutative `A`-algebra `B`, `HodgePilot/DeRham.lean` presents the
degree-`n` term of the algebraic de Rham complex as the `B`-module
`DR A B n`, and `HodgePilot/DeRhamExterior.lean` identifies it with the
exterior power `⋀[B]^n Ω[B⁄A]` in every degree
(`DeRham.exteriorPowerEquiv`). This file transports the graded
multiplication of the exterior algebra through that identification: a
`B`-bilinear graded wedge

* `HodgePilot.DeRham.drWedge A B p q :
    DR A B p →ₗ[B] DR A B q →ₗ[B] DR A B (p + q)`

with

* the generator compute rule `drWedge_gen`, at the generator spelling of
  `toExterior_mk_single`, with `Fin.append`-tuples:
  `(s • dt₀∧…∧dt_{p-1}) ∧ (s' • dt'₀∧…∧dt'_{q-1})
     = (s*s') • d(t ++ t')₀ ∧ … `;
* the graded Leibniz rule `d_drWedge`,
  `d (x ∧ y) = (dx ∧ y) + (-1)^p • (x ∧ dy)`, ℤ-signed, the `dx ∧ y` term
  carried across the degree equality `(p+1)+q = (p+q)+1` by the
  degree-transport equivalence `drCongr`;
* the bilinearity lemma pack
  (`drWedge_add_left/right`, `drWedge_smul_left/right`).

The graded antisymmetry `drWedge_swap` (`x ∧ y = (-1)^{pq} • y ∧ x`) is NOT
in this file (recorded cut; the pin has no block-swap permutation sign
lemma and the Leibniz rule was prioritized).

## Claim discipline

A ring-level graded wedge on the presented de Rham carrier, transported
from the exterior algebra through `DeRhamExterior.exteriorPowerEquiv`.
Ring-level only: no sheaf, no cohomology, and no product structure on any
(hyper)cohomology carrier is constructed, claimed, or implied; nothing here
makes the Hodge conjecture statable.

## Credits

The exterior-power side uses the `exteriorPower`/`ExteriorAlgebra` API of
Sophie Morel and Joël Riou (`ιMulti`, `ιMulti_apply`, `ιMulti_apply_coe`)
and the graded-piece product membership of the pinned Mathlib
(`SetLike.mul_mem_graded` on submodule powers). The sign shuffle in the
Leibniz rule uses `Fin.cycleRange`, `Fin.sign_cycleRange` and
`Fin.insertNth_comp_cycleRange_symm`.
-/

noncomputable section

open Finsupp Function KaehlerDifferential

namespace HodgePilot

namespace DeRham

universe u v

/-! ## Tuple plumbing (generic; no algebra) -/

/-- Collapsing a `Fin.cast` round trip under precomposition. -/
private theorem comp_cast_cast {α : Sort*} {m n : ℕ} (h : m = n) (h' : n = m)
    (u : Fin n → α) : (u ∘ Fin.cast h) ∘ Fin.cast h' = u := by
  funext i
  exact congrArg u (Fin.ext (by simp))

/-- `t ++ (z :: t')` is `t ++ t'` with `z` inserted at slot `p`. -/
private theorem append_cons_eq_insertNth {α : Type*} {p q : ℕ}
    (hp : p < p + q + 1) (z : α) (t : Fin p → α) (t' : Fin q → α) :
    Fin.append t (Fin.cons z t') =
      Fin.insertNth (α := fun _ => α) (⟨p, hp⟩ : Fin (p + q + 1)) z
        (Fin.append t t') := by
  funext k
  rcases eq_or_ne k (⟨p, hp⟩ : Fin (p + q + 1)) with hk | hk
  · rw [hk, Fin.insertNth_apply_same]
    have hnat : (⟨p, hp⟩ : Fin (p + q + 1)) = Fin.natAdd p (0 : Fin (q + 1)) := by
      apply Fin.ext
      simp
    rw [hnat, Fin.append_right, Fin.cons_zero]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [Fin.insertNth_apply_succAbove]
    induction j using Fin.addCases with
    | left j0 =>
        have hs : (⟨p, hp⟩ : Fin (p + q + 1)).succAbove (Fin.castAdd q j0) =
            Fin.castAdd (q + 1) j0 := by
          rw [Fin.succAbove_of_castSucc_lt]
          · apply Fin.ext
            simp
          · rw [Fin.lt_def]
            simp
        rw [hs, Fin.append_left, Fin.append_left]
    | right j0 =>
        have hs : (⟨p, hp⟩ : Fin (p + q + 1)).succAbove (Fin.natAdd p j0) =
            Fin.natAdd p j0.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          · apply Fin.ext
            simp only [Fin.val_succ, Fin.val_natAdd, Nat.add_assoc]
          · rw [Fin.le_def]
            simp only [Fin.val_castSucc, Fin.val_natAdd]
            omega
        rw [hs, Fin.append_right, Fin.append_right, Fin.cons_succ]

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-! ## The graded product on the exterior powers -/

/-- Membership of a product of graded pieces: the product in the exterior
algebra of an element of `⋀^p` and an element of `⋀^q` lies in `⋀^(p+q)`. -/
theorem coe_mul_mem {p q : ℕ} (x : ⋀[B]^p (Ω[B⁄A])) (y : ⋀[B]^q (Ω[B⁄A])) :
    (x : ExteriorAlgebra B (Ω[B⁄A])) * (y : ExteriorAlgebra B (Ω[B⁄A])) ∈
      ⋀[B]^(p + q) (Ω[B⁄A]) :=
  SetLike.mul_mem_graded x.2 y.2

/-- The graded multiplication `⋀^p × ⋀^q → ⋀^(p+q)` on exterior powers of
the Kähler differentials, as a `B`-bilinear map: the restriction of the
exterior-algebra product to the graded pieces. -/
def extMul (p q : ℕ) :
    ⋀[B]^p (Ω[B⁄A]) →ₗ[B] ⋀[B]^q (Ω[B⁄A]) →ₗ[B] ⋀[B]^(p + q) (Ω[B⁄A]) :=
  LinearMap.mk₂ B
    (fun x y =>
      ⟨(x : ExteriorAlgebra B (Ω[B⁄A])) * (y : ExteriorAlgebra B (Ω[B⁄A])),
        coe_mul_mem A B x y⟩)
    (fun x x' y => Subtype.ext (by simp [add_mul]))
    (fun b x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp [mul_add]))
    (fun b x y => Subtype.ext (by simp))

@[simp] theorem extMul_coe {p q : ℕ} (x : ⋀[B]^p (Ω[B⁄A])) (y : ⋀[B]^q (Ω[B⁄A])) :
    (extMul A B p q x y : ExteriorAlgebra B (Ω[B⁄A])) =
      (x : ExteriorAlgebra B (Ω[B⁄A])) * (y : ExteriorAlgebra B (Ω[B⁄A])) := rfl

/-- Products of `ιMulti` generators concatenate the tuples. -/
private theorem ιMulti_mul_ιMulti {p q : ℕ} (v : Fin p → Ω[B⁄A]) (w : Fin q → Ω[B⁄A]) :
    ExteriorAlgebra.ιMulti B p v * ExteriorAlgebra.ιMulti B q w =
      ExteriorAlgebra.ιMulti B (p + q) (Fin.append v w) := by
  have hfn : (fun i => ExteriorAlgebra.ι B (Fin.append v w i)) =
      Fin.append (fun i => ExteriorAlgebra.ι B (v i))
        (fun i => ExteriorAlgebra.ι B (w i)) := by
    refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply,
    ExteriorAlgebra.ιMulti_apply, hfn, List.ofFn_fin_append, List.prod_append]

/-- On the wedges of differentials of tuples, `extMul` concatenates the
tuples: `(D t₀ ∧ …) ⋅ (D t'₀ ∧ …) = D (t ++ t')₀ ∧ …`. -/
theorem extMul_genWedge {p q : ℕ} (t : Fin p → B) (t' : Fin q → B) :
    extMul A B p q (genWedge A B t) (genWedge A B t') =
      genWedge A B (Fin.append t t') := by
  apply Subtype.ext
  rw [extMul_coe, genWedge, genWedge, genWedge, exteriorPower.ιMulti_apply_coe,
    exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe, ιMulti_mul_ιMulti]
  congr 1
  refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

/-! ## The graded wedge on the presented carrier -/

/-- **The graded wedge on the presented de Rham carrier**: the `B`-bilinear
map `DR A B p →ₗ[B] DR A B q →ₗ[B] DR A B (p+q)` obtained by transporting
the graded exterior-algebra product through `exteriorPowerEquiv`. Ring-level
only: no sheaf, no cohomology, and no product structure on any
(hyper)cohomology carrier is constructed, claimed, or implied; nothing here
makes the Hodge conjecture statable. -/
def drWedge (p q : ℕ) : DR A B p →ₗ[B] DR A B q →ₗ[B] DR A B (p + q) :=
  LinearMap.mk₂ B
    (fun x y => (exteriorPowerEquiv A B (p + q)).symm
      (extMul A B p q (exteriorPowerEquiv A B p x) (exteriorPowerEquiv A B q y)))
    (fun x x' y => by simp only [map_add, LinearMap.add_apply])
    (fun b x y => by simp only [map_smul, LinearMap.smul_apply])
    (fun x y y' => by simp only [map_add])
    (fun b x y => by simp only [map_smul])

theorem drWedge_apply (p q : ℕ) (x : DR A B p) (y : DR A B q) :
    drWedge A B p q x y = (exteriorPowerEquiv A B (p + q)).symm
      (extMul A B p q (exteriorPowerEquiv A B p x) (exteriorPowerEquiv A B q y)) :=
  rfl

/-- **Generator compute rule** for the wedge, at the generator spelling of
`toExterior_mk_single`: `(s • dt₀∧…) ∧ (s' • dt'₀∧…) = (s*s') • d(t ++ t')`
with `Fin.append`-tuples. -/
@[simp] theorem drWedge_gen {p q : ℕ} (t : Fin p → B) (s : B) (t' : Fin q → B)
    (s' : B) :
    drWedge A B p q (Submodule.Quotient.mk (single t s))
        (Submodule.Quotient.mk (single t' s')) =
      Submodule.Quotient.mk (single (Fin.append t t') (s * s')) := by
  rw [drWedge_apply, exteriorPowerEquiv_mk_single, exteriorPowerEquiv_mk_single]
  simp only [map_smul, LinearMap.smul_apply]
  rw [extMul_genWedge, ← exteriorPowerEquiv_gen A B (Fin.append t t'),
    LinearEquiv.symm_apply_apply, smul_smul, ← mk_single_eq_smul_gen, mul_comm s' s]

/-- The wedge of two plain generators concatenates the tuples. -/
theorem drWedge_gen' {p q : ℕ} (t : Fin p → B) (t' : Fin q → B) :
    drWedge A B p q (gen A B t) (gen A B t') = gen A B (Fin.append t t') := by
  have h := drWedge_gen A B t 1 t' 1
  rw [one_mul] at h
  exact h

/-! ## Bilinearity lemma pack (compat corollaries for downstream `rw`) -/

theorem drWedge_add_left {p q : ℕ} (x x' : DR A B p) (y : DR A B q) :
    drWedge A B p q (x + x') y = drWedge A B p q x y + drWedge A B p q x' y := by
  rw [map_add, LinearMap.add_apply]

theorem drWedge_smul_left {p q : ℕ} (b : B) (x : DR A B p) (y : DR A B q) :
    drWedge A B p q (b • x) y = b • drWedge A B p q x y := by
  rw [map_smul, LinearMap.smul_apply]

theorem drWedge_add_right {p q : ℕ} (x : DR A B p) (y y' : DR A B q) :
    drWedge A B p q x (y + y') = drWedge A B p q x y + drWedge A B p q x y' :=
  map_add _ _ _

theorem drWedge_smul_right {p q : ℕ} (b : B) (x : DR A B p) (y : DR A B q) :
    drWedge A B p q x (b • y) = b • drWedge A B p q x y :=
  map_smul _ _ _

/-! ## Degree transport -/

/-- Transport of the presented de Rham terms along an equality of degrees;
on generators it reindexes the tuple along `Fin.cast`
(`drCongr_mk_single`). -/
def drCongr {m n : ℕ} (h : m = n) : DR A B m ≃ₗ[B] DR A B n :=
  match n, h with
  | _, rfl => LinearEquiv.refl B (DR A B m)

@[simp] theorem drCongr_mk_single {m n : ℕ} (h : m = n) (t : Fin m → B) (s : B) :
    drCongr A B h (Submodule.Quotient.mk (single t s)) =
      Submodule.Quotient.mk (single (t ∘ Fin.cast h.symm) s) := by
  subst h
  rfl

theorem drCongr_gen {m n : ℕ} (h : m = n) (t : Fin m → B) :
    drCongr A B h (gen A B t) = gen A B (t ∘ Fin.cast h.symm) := by
  subst h
  rfl

/-! ## The sign shuffle

Moving the slot-0 differential of the right factor across the `p` slots of
the left factor is the inverse of the cycle `Fin.cycleRange` at slot `p`,
whose sign is `(-1)^p` (`Fin.sign_cycleRange`); it enters through
`AlternatingMap.map_perm` on the exterior side. -/

private theorem genWedge_cons_append {p q : ℕ} (z : B) (t : Fin p → B)
    (t' : Fin q → B) :
    genWedge A B (Fin.cons z (Fin.append t t')) =
      ((-1 : ℤ) ^ p) • genWedge A B (Fin.append t (Fin.cons z t')) := by
  have hp : p < p + q + 1 := by omega
  have key : Fin.append t (Fin.cons z t') ∘
      ⇑((⟨p, hp⟩ : Fin (p + q + 1)).cycleRange.symm) =
      Fin.cons z (Fin.append t t') := by
    rw [append_cons_eq_insertNth hp z t t']
    exact Fin.insertNth_comp_cycleRange_symm _ _ _
  have hfun : (fun k => D A B (Fin.cons (α := fun _ => B) z (Fin.append t t') k)) =
      (fun k => D A B (Fin.append t (Fin.cons z t') k)) ∘
        ⇑((⟨p, hp⟩ : Fin (p + q + 1)).cycleRange.symm) := by
    rw [← key]
    rfl
  rw [genWedge, genWedge, hfun, AlternatingMap.map_perm, Equiv.Perm.sign_symm,
    Fin.sign_cycleRange, Units.smul_def]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rfl

private theorem gen_cons_append {p q : ℕ} (z : B) (t : Fin p → B) (t' : Fin q → B) :
    gen A B (Fin.cons z (Fin.append t t')) =
      ((-1 : ℤ) ^ p) • gen A B (Fin.append t (Fin.cons z t')) := by
  have h1 : gen A B (Fin.cons z (Fin.append t t')) =
      (exteriorPowerEquiv A B (p + q + 1)).symm
        (genWedge A B (Fin.cons z (Fin.append t t'))) := by
    rw [← exteriorPowerEquiv_gen A B (Fin.cons z (Fin.append t t')),
      LinearEquiv.symm_apply_apply]
  have h2 : gen A B (Fin.append t (Fin.cons z t')) =
      (exteriorPowerEquiv A B (p + (q + 1))).symm
        (genWedge A B (Fin.append t (Fin.cons z t'))) := by
    rw [← exteriorPowerEquiv_gen A B (Fin.append t (Fin.cons z t')),
      LinearEquiv.symm_apply_apply]
  rw [h1, h2, genWedge_cons_append A B z t t', map_zsmul]
  rfl

/-- `B`-scalars commute with ℤ-signs (additive maps commute with `zsmul`). -/
private theorem smul_zsmul_comm {n : ℕ} (b : B) (c : ℤ) (x : DR A B n) :
    b • c • x = c • b • x :=
  map_zsmul (LinearMap.lsmul B (DR A B n) b) c x

/-- `smul_zero` restated at the `ℤ`-scalar instance of the statements below
(the generic simp lemma does not fire across the `intModule` instance at
reducible transparency). -/
private theorem zsmul_zero' {n : ℕ} (c : ℤ) : c • (0 : DR A B n) = 0 :=
  smul_zero c

/-- `smul_add` restated at the `ℤ`-scalar instance of the statements below. -/
private theorem zsmul_add' {n : ℕ} (c : ℤ) (x y : DR A B n) :
    c • (x + y) = c • x + c • y :=
  smul_add c x y

/-! ## The graded Leibniz rule -/

/-- **The graded Leibniz rule** for the wedge on the presented de Rham
carrier: `d (x ∧ y) = (dx ∧ y) + (-1)^p • (x ∧ dy)`, with the ℤ-signed
normalization `((-1 : ℤ) ^ p) • ·` and the `dx ∧ y` term carried across the
degree equality `(p+1)+q = (p+q)+1` by `drCongr`. Ring-level only; see the
module docstring for the claim discipline. -/
theorem d_drWedge (p q : ℕ) (x : DR A B p) (y : DR A B q) :
    d A B (p + q) (drWedge A B p q x y) =
      drCongr A B (Nat.add_right_comm p 1 q)
          (drWedge A B (p + 1) q (d A B p x) y) +
        ((-1 : ℤ) ^ p) • drWedge A B p (q + 1) x (d A B q y) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  induction u using Finsupp.induction_linear with
  | zero =>
      simp only [Submodule.Quotient.mk_zero, map_zero, LinearMap.zero_apply,
        zsmul_zero', add_zero]
  | add f g hf hg =>
      simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply, zsmul_add']
      rw [hf, hg]
      exact add_add_add_comm _ _ _ _
  | single t s =>
      induction v using Finsupp.induction_linear with
      | zero =>
          simp only [Submodule.Quotient.mk_zero, map_zero, zsmul_zero', add_zero]
      | add f g hf hg =>
          simp only [Submodule.Quotient.mk_add, map_add, zsmul_add']
          rw [hf, hg]
          exact add_add_add_comm _ _ _ _
      | single t' s' =>
          rw [drWedge_gen A B t s t' s',
            d_mk_single A B (Fin.append t t') (s * s'),
            d_mk_single A B t s, d_mk_single A B t' s',
            show gen A B (Fin.cons s t) =
              Submodule.Quotient.mk (single (Fin.cons s t) (1 : B)) from rfl,
            show gen A B (Fin.cons s' t') =
              Submodule.Quotient.mk (single (Fin.cons s' t') (1 : B)) from rfl,
            drWedge_gen A B (Fin.cons s t) 1 t' s',
            drWedge_gen A B t s (Fin.cons s' t') 1,
            one_mul, mul_one, drCongr_mk_single, Fin.append_cons, comp_cast_cast,
            mk_single_eq_smul_gen, mk_single_eq_smul_gen, gen_cons_mul,
            gen_cons_append A B s' t t', smul_zsmul_comm]
          exact add_comm _ _

end DeRham

end HodgePilot
