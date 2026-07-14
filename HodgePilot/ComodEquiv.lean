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

* **`hodgeClassSub` / `baseChange_hodgeClassSubmodule_le`** — the rational
  Hodge classes form a sub-Hodge-structure (their base change lands in
  `H^{0,0}`), with the two kill lemmas `H_eq_bot_of_hodgeClass_top` and
  `hom_eq_zero_of_classes`.

* **`unitProj` / `unitProj_naturality`** — for a *polarized* weight-0
  object, the polarization-orthogonal projection onto the rational Hodge
  classes (`classCorestrict`, `hodgeClassObj`), its defining properties
  (`unitProj_apply_mem`, `sub_unitProj_mem`, `unitProj_apply_of_mem`,
  `hodgeClass_orthoComplement_eq_bot`, `H_hodgeClassObj_eq_bot`), and its
  naturality against arbitrary morphisms of polarized objects, proved via
  the form-transpose helpers (`formTranspose`,
  `formTranspose_mem_hodgeClass`). These are staged submodule/projector
  calisthenics toward the memo's Stage-6 fullness route; **no fullness or
  reconstruction-type statement is derived from them here**.

* **`wordProj` / `hodgeClassFunctional`** — the word-level projectors (via
  the data-level word polarizations `wordPolarization`), their naturality
  `wordProj_naturality`, and the descent of the legs `classLeg` along the
  coend to a linear functional on `mtCoalgebra V` (Mumford–Tate caveat as
  below), with generator computation `hodgeClassFunctional_matrixCoeff` and
  the empty-word calibration (`hodgeClass_word_empty_top`,
  `H_word_empty_zero_top`, `hodgeClassFunctional_one`). A linear functional
  only: nothing is claimed about compatibility with the Hopf structure.

## What is NOT claimed (standing claim ceilings)

* **Fullness of the comparison functor is NOT proven in this module.** It
  is proven in the sibling `HodgePilot.ComodFull` — in fact
  **unconditionally** (`toComod_full`, no polarizability hypothesis; the
  staged `Prop` `ToComodFullAtPolarizableWords` of `GeneratedSub.lean` and
  the polarizable-`V` form `toComod_full_of_polarizable` are corollaries of
  it, kept per the named-`Prop` retirement discipline). THIS module
  supplies ONLY the sub-Hodge-structure of rational Hodge classes, the kill
  lemmas, the polarization-orthogonal unit/word projectors with their
  naturality, and the descended class functional on `mtCoalgebra V` — the
  sibling's proof uses its own piece functionals and does not consume this
  module's ladder. `toComod_faithful` (shipped in `GeneratedSub.lean`)
  holds unconditionally; polarizability is consumed only by essential
  surjectivity.
* The essential surjectivity of `toComod V` and the staged equivalence are
  likewise NOT proven in this module: they are shipped in the sibling
  `HodgePilot.ComodSurj` at polarizable scope — the memo's first R3 lemma
  (`exists_mono_biproduct_regular`), the covering-route replacement of the
  second (`iSup_range_matrixCoeffComodHom_eq_top`),
  `essSurj_toComod_of_polarizable` (E3), and the E4 packaging
  (`toComod_isEquivalence`, with `Nonempty` corollary
  `toComod_isEquivalence_of_polarizable`): a plain `ℚ`-linear equivalence
  with the staged codomain, with no monoidal/tensor comparison and no
  Tannaka-type or duality-type claim. Nothing in THIS module contributes to
  or asserts any of those statements.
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

/-! ## The Hodge classes as a sub-Hodge-structure

The base change of the Hodge-class submodule lands in the `(0,0)`-piece, so
the submodule is stable under every Hodge projection and `hodgeClassSub`
packages it as a `SubHodge`. Two kill lemmas follow: an object whose rational
vectors are all Hodge classes is concentrated in bidegree `(0,0)`, and every
morphism from such an object to an object without nonzero rational Hodge
classes vanishes. (These are submodule-level statements only; no fullness or
category-level consequence is drawn here.) -/

section HodgeClassSub

/-- The base change of the Hodge-class submodule lands in the
`(0,0)`-piece. -/
theorem baseChange_hodgeClassSubmodule_le (X : HodgeStructCat.{0} 0) :
    (hodgeClassSubmodule X).baseChange ℂ ≤ X.str.H (0, 0) := by
  rintro z ⟨w, rfl⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul c v =>
      rw [LinearMap.baseChange_tmul]
      have hmem := (X.str.H (0, 0)).smul_mem c
        (mem_hodgeClassSubmodule_iff.mp v.2)
      rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hmem
  | add x y hx hy =>
      rw [map_add]
      exact (X.str.H (0, 0)).add_mem hx hy

/-- The rational Hodge classes of a weight-0 object form a
sub-Hodge-structure: the base change lands in `H^{0,0}`, so the projection
onto `H^{0,0}` fixes it and every other Hodge projection kills it. -/
def hodgeClassSub (X : HodgeStructCat.{0} 0) : SubHodge X.str where
  toSubmodule := hodgeClassSubmodule X
  proj_stable pq x hx := by
    have hx0 : x ∈ X.str.H (0, 0) := baseChange_hodgeClassSubmodule_le X hx
    by_cases hpq : (0, 0) = pq
    · rw [← hpq, X.str.isInternal.proj_of_mem hx0]
      exact hx
    · rw [X.str.isInternal.proj_of_mem_ne hpq hx0]
      exact Submodule.zero_mem _

@[simp] theorem hodgeClassSub_toSubmodule (X : HodgeStructCat.{0} 0) :
    (hodgeClassSub X).toSubmodule = hodgeClassSubmodule X := rfl

/-- **Kill lemma, object form**: if every rational vector of `X` is a Hodge
class, all Hodge pieces of `X` other than `H^{0,0}` vanish. -/
theorem H_eq_bot_of_hodgeClass_top (X : HodgeStructCat.{0} 0)
    (hX : hodgeClassSubmodule X = ⊤) {pq : ℤ × ℤ} (hpq : pq ≠ (0, 0)) :
    X.str.H pq = ⊥ := by
  have h1 : (⊤ : Submodule ℚ X.carrier).baseChange ℂ ≤ X.str.H (0, 0) := by
    rw [← hX]
    exact baseChange_hodgeClassSubmodule_le X
  rw [Submodule.baseChange_top] at h1
  have htop : X.str.H (0, 0) = ⊤ := top_le_iff.mp h1
  have hd : Disjoint (X.str.H pq) (X.str.H (0, 0)) :=
    X.str.isInternal.submodule_iSupIndep.pairwiseDisjoint hpq
  rw [htop] at hd
  exact disjoint_top.mp hd

/-- **Kill lemma, morphism form**: a morphism from an object whose rational
vectors are all Hodge classes to an object with no nonzero rational Hodge
classes is zero. -/
theorem hom_eq_zero_of_classes {X Y : HodgeStructCat.{0} 0} (g : X ⟶ Y)
    (hX : hodgeClassSubmodule X = ⊤) (hY : hodgeClassSubmodule Y = ⊥) :
    g = 0 := by
  refine HodgeStructCat.hom_ext (LinearMap.ext fun v => ?_)
  have hv : g.toLinearMap v ∈ hodgeClassSubmodule Y :=
    hodgeClass_map g (hX.ge Submodule.mem_top)
  rw [hY, Submodule.mem_bot] at hv
  rw [HodgeStructCat.zero_toLinearMap', LinearMap.zero_apply]
  exact hv

end HodgeClassSub

/-! ## The unit projector

For a polarized weight-0 object, the splitting theorem of `Semisimple.lean`
along the sub-Hodge-structure of rational Hodge classes yields an idempotent
endomorphism `unitProj` with image the Hodge classes and kernel their
polarization-orthogonal complement. Its naturality in the polarized object
is proved through the form-transpose of a morphism. (These are projector
calisthenics toward the memo's Stage-6 fullness route; **no fullness,
essential surjectivity, equivalence, or reconstruction statement is proved
or claimed here** — see the module docstring.) -/

section UnitProj

/-- The Hodge-class object of a weight-0 object: the induced Hodge structure
on the submodule of rational Hodge classes, as a bundled object. Stated as a
named `def` (not an `abbrev`): all downstream statements are typed against
`hodgeClassObj` (gotcha G-CE2). -/
def hodgeClassObj (X : HodgeStructCat.{0} 0) : HodgeStructCat.{0} 0 :=
  HodgeStructCat.of ↥(hodgeClassSub X).toSubmodule (X.str.sub (hodgeClassSub X))

/-- The polarization-orthogonal projection of `X` onto its Hodge-class
object: split along `hodgeClassSub X` and take the first component. -/
def classCorestrict {X : HodgeStructCat.{0} 0} (P : Polarization X.str) :
    X ⟶ hodgeClassObj X :=
  (P.splitIso' (hodgeClassSub X)).inv ≫ P.splitFst (hodgeClassSub X)

/-- **The unit projector** of a polarized weight-0 object: the
polarization-orthogonal projection onto the rational Hodge classes, as an
endomorphism of `X`. -/
def unitProj {X : HodgeStructCat.{0} 0} (P : Polarization X.str) : X ⟶ X :=
  classCorestrict P ≫ (hodgeClassSub X).inclHom

/-- The unit projector factors through the Hodge-class object, by
definition. -/
theorem unitProj_apply_eq {X : HodgeStructCat.{0} 0} (P : Polarization X.str)
    (v : X.carrier) :
    (unitProj P).toLinearMap v
      = (hodgeClassSub X).toSubmodule.subtype
          ((classCorestrict P).toLinearMap v) := rfl

/-- The unit projector takes values in the Hodge classes. -/
theorem unitProj_apply_mem {X : HodgeStructCat.{0} 0} (P : Polarization X.str)
    (v : X.carrier) :
    (unitProj P).toLinearMap v ∈ hodgeClassSubmodule X := by
  rw [unitProj_apply_eq]
  exact ((classCorestrict P).toLinearMap v).2

/-- The complementary component of the unit projector lies in the
polarization-orthogonal complement of the Hodge classes. -/
theorem sub_unitProj_mem {X : HodgeStructCat.{0} 0} (P : Polarization X.str)
    (v : X.carrier) :
    v - (unitProj P).toLinearMap v
      ∈ P.form.orthogonal (hodgeClassSubmodule X) := by
  have h1 := congrArg (fun f : X ⟶ X => f.toLinearMap v)
    (P.splitIso' (hodgeClassSub X)).inv_hom_id
  simp only [HodgeStructCat.comp_toLinearMap, HodgeStructCat.id_toLinearMap,
    LinearMap.comp_apply, LinearMap.id_apply] at h1
  have h2 : ((((P.splitIso' (hodgeClassSub X)).inv.toLinearMap v).1 : X.carrier))
      + ((((P.splitIso' (hodgeClassSub X)).inv.toLinearMap v).2 : X.carrier))
      = v := h1
  have h4 : (unitProj P).toLinearMap v
      = ((((P.splitIso' (hodgeClassSub X)).inv.toLinearMap v).1 : X.carrier)) :=
    rfl
  have h3 : v - (unitProj P).toLinearMap v
      = ((((P.splitIso' (hodgeClassSub X)).inv.toLinearMap v).2 : X.carrier)) := by
    rw [h4]
    linear_combination (norm := module) -h2
  rw [h3]
  exact (((P.splitIso' (hodgeClassSub X)).inv.toLinearMap v).2).2

/-- The unit projector fixes the Hodge classes (in particular it is
idempotent on its image). -/
theorem unitProj_apply_of_mem {X : HodgeStructCat.{0} 0}
    (P : Polarization X.str) {v : X.carrier}
    (hv : v ∈ hodgeClassSubmodule X) : (unitProj P).toLinearMap v = v := by
  have hsub : v - (unitProj P).toLinearMap v ∈ hodgeClassSubmodule X :=
    Submodule.sub_mem _ hv (unitProj_apply_mem P v)
  have h0 : v - (unitProj P).toLinearMap v = 0 :=
    Submodule.disjoint_def.mp
      (P.isCompl_orthogonal (hodgeClassSub X)).disjoint _ hsub
      (sub_unitProj_mem P v)
  exact (sub_eq_zero.mp h0).symm

/-- **Kill lemma, orthocomplement form**: the polarization-orthogonal
complement of the Hodge classes carries no nonzero rational Hodge class. -/
theorem hodgeClass_orthoComplement_eq_bot {X : HodgeStructCat.{0} 0}
    (P : Polarization X.str) :
    hodgeClassSubmodule (HodgeStructCat.of
        ↥(P.orthoComplement (hodgeClassSub X)).toSubmodule
        (X.str.sub (P.orthoComplement (hodgeClassSub X)))) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [mem_hodgeClassSubmodule_iff] at hw
  have h1 : (P.orthoComplement (hodgeClassSub X)).toSubmodule.subtype.baseChange
      ℂ ((1 : ℂ) ⊗ₜ[ℚ] w) ∈ X.str.H (0, 0) := hw
  rw [LinearMap.baseChange_tmul] at h1
  have h2 : (P.orthoComplement (hodgeClassSub X)).toSubmodule.subtype w
      ∈ hodgeClassSubmodule X := h1
  have hmem : (P.orthoComplement (hodgeClassSub X)).toSubmodule.subtype w
      ∈ P.form.orthogonal (hodgeClassSubmodule X) :=
    Submodule.coe_mem
      (w : ↥(P.orthoComplement (hodgeClassSub X)).toSubmodule)
  have h0 : (P.orthoComplement (hodgeClassSub X)).toSubmodule.subtype w = 0 :=
    Submodule.disjoint_def.mp
      (P.isCompl_orthogonal (hodgeClassSub X)).disjoint _ h2 hmem
  exact Subtype.ext h0

/-- The Hodge-class object is concentrated in bidegree `(0,0)`. -/
theorem H_hodgeClassObj_eq_bot (X : HodgeStructCat.{0} 0) {pq : ℤ × ℤ}
    (hpq : pq ≠ (0, 0)) : (hodgeClassObj X).str.H pq = ⊥ := by
  refine H_eq_bot_of_hodgeClass_top (hodgeClassObj X) ?_ hpq
  rw [Submodule.eq_top_iff']
  intro v
  rw [mem_hodgeClassSubmodule_iff]
  show (hodgeClassSub X).toSubmodule.subtype.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v)
      ∈ X.str.H (0, 0)
  rw [LinearMap.baseChange_tmul]
  exact v.2

/-! ### Naturality of the unit projector

The proof route: the form-transpose `gᵀ` of a morphism `g` (a plain linear
map; **no claim that `gᵀ` is a morphism of Hodge structures**) carries Hodge
classes to Hodge classes, by Hodge–Riemann orthogonality through the pieces.
Pairing against classes then shows the two composites agree, by
nondegeneracy of the restricted polarization form. -/

/-- The form-transpose of a morphism between polarized weight-0 objects:
`P (gᵀ y) x = Q y (g x)`. A plain linear map between the carriers — no claim
is made that it is a morphism of Hodge structures. -/
def formTranspose {X Y : HodgeStructCat.{0} 0} (P : Polarization X.str)
    (Q : Polarization Y.str) (g : X ⟶ Y) : Y.carrier →ₗ[ℚ] X.carrier :=
  P.fromDual ∘ₗ g.toLinearMap.dualMap
    ∘ₗ (Q.toDualEquiv : Y.carrier →ₗ[ℚ] Module.Dual ℚ Y.carrier)

theorem formTranspose_apply {X Y : HodgeStructCat.{0} 0}
    (P : Polarization X.str) (Q : Polarization Y.str) (g : X ⟶ Y)
    (y : Y.carrier) (x : X.carrier) :
    P.form (formTranspose P Q g y) x = Q.form y (g.toLinearMap x) := by
  have h1 : P.toDualEquiv (formTranspose P Q g y)
      = g.toLinearMap.dualMap (Q.toDualEquiv y) :=
    P.toDualEquiv.apply_symm_apply _
  calc P.form (formTranspose P Q g y) x
      = (P.toDualEquiv (formTranspose P Q g y)) x := rfl
    _ = (g.toLinearMap.dualMap (Q.toDualEquiv y)) x := by rw [h1]
    _ = Q.form y (g.toLinearMap x) := rfl

/-- Base-changed adjunction identity for the form-transpose, at rational
first arguments. -/
theorem baseChangeℂ_formTranspose {X Y : HodgeStructCat.{0} 0}
    (P : Polarization X.str) (Q : Polarization Y.str) (g : X ⟶ Y)
    (y : Y.carrier) (z : ℂ ⊗[ℚ] X.carrier) :
    baseChangeℂ P.form ((1 : ℂ) ⊗ₜ[ℚ] formTranspose P Q g y) z
      = baseChangeℂ Q.form ((1 : ℂ) ⊗ₜ[ℚ] y)
          (g.toLinearMap.baseChange ℂ z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s x =>
      rw [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, formTranspose_apply]
  | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- The form-transpose carries rational Hodge classes to rational Hodge
classes: its pairing with every other Hodge piece vanishes by Hodge–Riemann
orthogonality. -/
theorem formTranspose_mem_hodgeClass {X Y : HodgeStructCat.{0} 0}
    (P : Polarization X.str) (Q : Polarization Y.str) (g : X ⟶ Y)
    {c : Y.carrier} (hc : c ∈ hodgeClassSubmodule Y) :
    formTranspose P Q g c ∈ hodgeClassSubmodule X := by
  rw [mem_hodgeClassSubmodule_iff]
  refine P.mem_H_of_forall_otherPieces (a := 0) (b := 0) ?_
  intro z hz
  have hker : otherPieces X.str (0, 0)
      ≤ LinearMap.ker (baseChangeℂ P.form
          ((1 : ℂ) ⊗ₜ[ℚ] formTranspose P Q g c)) := by
    refine iSup_le fun ab => iSup_le fun hab => fun w hw => ?_
    rw [LinearMap.mem_ker, baseChangeℂ_formTranspose]
    exact Q.orthogonal 0 0 ab.1 ab.2 hab _
      (mem_hodgeClassSubmodule_iff.mp hc) _
      (g.maps_pieces ab (Submodule.mem_map_of_mem hw))
  exact hker hz

/-- **Naturality of the unit projector**: for a morphism `g` between
polarized weight-0 objects, projecting then mapping agrees with mapping then
projecting. (Naturality in the polarized object only; no functor is
constructed here.) -/
theorem unitProj_naturality {X Y : HodgeStructCat.{0} 0}
    (P : Polarization X.str) (Q : Polarization Y.str) (g : X ⟶ Y) :
    unitProj P ≫ g = g ≫ unitProj Q := by
  refine HodgeStructCat.hom_ext (LinearMap.ext fun v => ?_)
  simp only [HodgeStructCat.comp_toLinearMap, LinearMap.comp_apply]
  have hdmem : (unitProj Q).toLinearMap (g.toLinearMap v)
      - g.toLinearMap ((unitProj P).toLinearMap v) ∈ hodgeClassSubmodule Y :=
    Submodule.sub_mem _ (unitProj_apply_mem Q (g.toLinearMap v))
      (hodgeClass_map g (unitProj_apply_mem P v))
  have hall : ∀ c ∈ hodgeClassSubmodule Y,
      Q.form c ((unitProj Q).toLinearMap (g.toLinearMap v)
        - g.toLinearMap ((unitProj P).toLinearMap v)) = 0 := by
    intro c hc
    have h1 : Q.form c (g.toLinearMap v
        - (unitProj Q).toLinearMap (g.toLinearMap v)) = 0 :=
      LinearMap.BilinForm.mem_orthogonal_iff.mp
        (sub_unitProj_mem Q (g.toLinearMap v)) c hc
    have h2 : Q.form c (g.toLinearMap (v - (unitProj P).toLinearMap v)) = 0 := by
      have h3 : P.form (formTranspose P Q g c)
          (v - (unitProj P).toLinearMap v) = 0 :=
        LinearMap.BilinForm.mem_orthogonal_iff.mp (sub_unitProj_mem P v)
          (formTranspose P Q g c) (formTranspose_mem_hodgeClass P Q g hc)
      rw [← formTranspose_apply P Q g]
      exact h3
    simp only [map_sub] at h1 h2 ⊢
    linear_combination h2 - h1
  have hd0 : (unitProj Q).toLinearMap (g.toLinearMap v)
      - g.toLinearMap ((unitProj P).toLinearMap v) = 0 := by
    have hnd := (Q.restrict_nondegenerate (hodgeClassSub Y)).1
    have hz : (⟨_, hdmem⟩ : ↥(hodgeClassSub Y).toSubmodule) = 0 := by
      refine hnd _ fun c => ?_
      show Q.form ((unitProj Q).toLinearMap (g.toLinearMap v)
        - g.toLinearMap ((unitProj P).toLinearMap v)) (c : Y.carrier) = 0
      rw [Q.symm ((unitProj Q).toLinearMap (g.toLinearMap v)
          - g.toLinearMap ((unitProj P).toLinearMap v)) (c : Y.carrier),
        zpow_zero, one_mul]
      exact hall (c : Y.carrier) c.2
    exact congrArg Subtype.val hz
  exact (sub_eq_zero.mp hd0).symm

end UnitProj

/-! ## Word projectors and the Hodge-class functional

The unit projector, instantiated at every tensor word of a polarized `V`
(the data-level form of the tensor/dual stability of polarizations already
shipped in `PolarizationTensor.lean`), is natural against all word
morphisms; the legs `f ⊗ v ↦ f (wordProj v)` therefore form a cowedge and
descend along the coend to a linear functional on `mtCoalgebra V` (the
licensed name carries the Mumford–Tate caveat of `MumfordTate.lean`
verbatim: no agreement with the classical Mumford–Tate group is proven or
asserted). **This is a linear functional only**: nothing is claimed about
compatibility with the Hopf structure, and no fullness, essential
surjectivity, equivalence, or reconstruction statement is derived from it
here. -/

section WordProj

/-- A data-level polarization on the unit object (the Tate polarization of
`ℚ(0)`, weight-cast to weight `0`). -/
def unitPolarization : Polarization (𝟙_ (HodgeStructCat.{0} 0)).str :=
  (tatePolarization 0).weightCast (by norm_num)

/-- A data-level polarization on each iterated tensor power of a polarized
weight-0 object. -/
def tensorPowPolarization {X : HodgeStructCat.{0} 0} (P : Polarization X.str) :
    (a : ℕ) → Polarization (tensorPow X a).str
  | 0 => unitPolarization
  | a + 1 => ((tensorPowPolarization P a).tensor P).weightCast (zero_add 0)

/-- **A data-level polarization on every tensor word** of a polarized
weight-0 object — the data form of `HodgeStructCat.Polarizable.word`. -/
def wordPolarization {V : HodgeStructCat.{0} 0} (P : Polarization V.str)
    (p : ℕ × ℕ) : Polarization (word V p).str :=
  ((tensorPowPolarization P p.1).tensor
      (tensorPowPolarization (P.dual.weightCast neg_zero) p.2)).weightCast
    (zero_add 0)

/-- The **word projector**: the unit projector of the word `p`, at the word
polarization induced from `P`. -/
def wordProj {V : HodgeStructCat.{0} 0} (P : Polarization V.str) (p : ℕ × ℕ) :
    word V p ⟶ word V p :=
  unitProj (wordPolarization P p)

/-- Naturality of the word projectors against every morphism of word
objects. -/
theorem wordProj_naturality {V : HodgeStructCat.{0} 0} (P : Polarization V.str)
    {p q : ℕ × ℕ} (u : word V p ⟶ word V q) :
    wordProj P p ≫ u = u ≫ wordProj P q :=
  unitProj_naturality (wordPolarization P p) (wordPolarization P q) u

/-- The Hodge-class-functional legs before descent: `f ⊗ v ↦ f (wordProj v)`
at the word `p`. -/
def classLeg {V : HodgeStructCat.{0} 0} (P : Polarization V.str)
    (p : WordCat V) :
    ((coeffDiagram (wordFiber V)).obj (op p)).obj p ⟶ ModuleCat.of ℚ ℚ :=
  ModuleCat.ofHom (contractLeft ℚ ((wordFiber V).obj p) ∘ₗ
    LinearMap.lTensor (Module.Dual ℚ ((wordFiber V).obj p))
      (wordProj P p).toLinearMap)

/-- The legs form a cowedge: dinaturality, from `wordProj_naturality`. -/
theorem classLeg_dinatural {V : HodgeStructCat.{0} 0} (P : Polarization V.str)
    ⦃p q : WordCat V⦄ (u : p ⟶ q) :
    ((coeffDiagram (wordFiber V)).map u.op).app p ≫ classLeg P p =
      ((coeffDiagram (wordFiber V)).obj (op q)).map u ≫ classLeg P q := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun f v => ?_
  have h : u.hom.toLinearMap ((wordProj P p).toLinearMap v)
      = (wordProj P q).toLinearMap (u.hom.toLinearMap v) := by
    have h0 := LinearMap.congr_fun
      (congrArg HodgeHom.toLinearMap (wordProj_naturality P u.hom)) v
    simpa using h0
  show f (u.hom.toLinearMap ((wordProj P p).toLinearMap v))
      = f ((wordProj P q).toLinearMap (u.hom.toLinearMap v))
  rw [h]

/-- The **Hodge-class functional** on the coefficient coalgebra of the words
of a polarized `V`: the descent of `f ⊗ v ↦ f (wordProj v)` along the
coend. A linear functional only — see the section docstring for what is NOT
claimed. -/
def hodgeClassFunctional {V : HodgeStructCat.{0} 0} (P : Polarization V.str) :
    mtCoalgebra V →ₗ[ℚ] ℚ :=
  (coend.desc (fun p => classLeg P p) (classLeg_dinatural P)).hom

/-- The Hodge-class functional restricts on generators to evaluation after
the word projector, composition form. -/
theorem hodgeClassFunctional_comp_matrixCoeff {V : HodgeStructCat.{0} 0}
    (P : Polarization V.str) (p : WordCat V) :
    hodgeClassFunctional P ∘ₗ matrixCoeff (wordFiber V) p
      = contractLeft ℚ ((wordFiber V).obj p) ∘ₗ
          LinearMap.lTensor (Module.Dual ℚ ((wordFiber V).obj p))
            (wordProj P p).toLinearMap := by
  have h := congrArg ModuleCat.Hom.hom
    (coend.ι_desc (fun p => classLeg P p) (classLeg_dinatural P) p)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- The Hodge-class functional restricts on generators to evaluation after
the word projector, elementwise. -/
@[simp]
theorem hodgeClassFunctional_matrixCoeff {V : HodgeStructCat.{0} 0}
    (P : Polarization V.str) (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    hodgeClassFunctional P (matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v))
      = f ((wordProj P p).toLinearMap v) := by
  have h := LinearMap.congr_fun (hodgeClassFunctional_comp_matrixCoeff P p)
    (f ⊗ₜ[ℚ] v)
  simp only [LinearMap.comp_apply] at h
  exact h

end WordProj

/-! ## Calibration: the empty word

The empty word is the double unit `𝟙 ⊗ 𝟙`: all its rational vectors are
Hodge classes, its `(0,0)`-piece is everything, and the Hodge-class
functional sends the coalgebra unit `mtUnit V` to `1` — the empty-word
sanity check of the functional. -/

section EmptyWord

/-- Every rational vector of the weight-0 unit object is a Hodge class. -/
theorem hodgeClass_unit_top :
    hodgeClassSubmodule (𝟙_ (HodgeStructCat.{0} 0)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have htop : (𝟙_ (HodgeStructCat.{0} 0)).str.H (0, 0) = ⊤ := by
    have h := hodgeUnit_H ((0 : ℤ), (0 : ℤ))
    rw [if_pos rfl] at h
    exact h
  rw [mem_hodgeClassSubmodule_iff, htop]
  exact Submodule.mem_top

/-- Having all rational vectors be Hodge classes transports along
isomorphisms of weight-0 objects. -/
theorem hodgeClass_top_of_iso {X Y : HodgeStructCat.{0} 0} (e : X ≅ Y)
    (hX : hodgeClassSubmodule X = ⊤) : hodgeClassSubmodule Y = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have hw : e.inv.toLinearMap v ∈ hodgeClassSubmodule X :=
    hX.ge Submodule.mem_top
  have h2 := hodgeClass_map e.hom hw
  have h1 : e.hom.toLinearMap (e.inv.toLinearMap v) = v := by simp
  rwa [h1] at h2

/-- Every rational vector of the empty word is a Hodge class (transport of
`hodgeClass_unit_top` along the left unitor). -/
theorem hodgeClass_word_empty_top (V : HodgeStructCat.{0} 0) :
    hodgeClassSubmodule (word V (0, 0)) = ⊤ :=
  hodgeClass_top_of_iso (X := 𝟙_ (HodgeStructCat.{0} 0))
    (λ_ (𝟙_ (HodgeStructCat.{0} 0))).symm hodgeClass_unit_top

/-- The `(0,0)`-piece of the empty word is everything. -/
theorem H_word_empty_zero_top (V : HodgeStructCat.{0} 0) :
    (word V (0, 0)).str.H (0, 0) = ⊤ := by
  have h1 : (⊤ : Submodule ℚ (word V (0, 0)).carrier).baseChange ℂ
      ≤ (word V (0, 0)).str.H (0, 0) := by
    rw [← hodgeClass_word_empty_top V]
    exact baseChange_hodgeClassSubmodule_le (word V (0, 0))
  rw [Submodule.baseChange_top] at h1
  exact top_le_iff.mp h1

/-- **The Hodge-class functional sends the coalgebra unit to `1`**: on the
empty word the word projector is the identity (everything is a class), so
the functional collapses to the counit evaluation. -/
theorem hodgeClassFunctional_one {V : HodgeStructCat.{0} 0}
    (P : Polarization V.str) : hodgeClassFunctional P (mtUnit V) = 1 := by
  calc hodgeClassFunctional P (mtUnit V)
      = (TensorProduct.lid ℚ ℚ).toLinearMap
          ((wordProj P (0, 0)).toLinearMap
            (((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) : (word V (0, 0)).carrier)) :=
        hodgeClassFunctional_matrixCoeff P ((0, 0) : WordCat V) _ _
    _ = (TensorProduct.lid ℚ ℚ).toLinearMap ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) := by
        have h2 : (wordProj P (0, 0)).toLinearMap
            (((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) : (word V (0, 0)).carrier)
            = (((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : ℚ ⊗[ℚ] ℚ) : (word V (0, 0)).carrier) :=
          unitProj_apply_of_mem (wordPolarization P (0, 0))
            ((hodgeClass_word_empty_top V).ge Submodule.mem_top)
        rw [h2]
    _ = 1 := by simp

end EmptyWord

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
