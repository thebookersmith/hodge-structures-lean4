import HodgePilot.DeRhamSheaf
import HodgePilot.AnalyticGlue
import HodgePilot.PullbackCohomology
import HodgePilot.StalkDetect
import Mathlib

/-! # The junction: transport of de Rham hypercohomology to the analytic points

For a scheme `X` over `Spec ℂ`, the two shores of the (future, unproven)
Betti–de Rham comparison are now constructed objects: the algebraic de Rham
hypercohomology `ℍ^n_dR(X)` (`HodgePilot.DeRhamSheaf`) on the Zariski side,
and the sheaf cohomology of the constant sheaf on the analytic point-space
(`HodgePilot.Betti`, `HodgePilot.AnalyticGlue`) on the analytic side.  This
file constructs the **junction**: the transport of hypercohomology classes
from the Zariski shore toward the analytic shore, along the continuous
comparison map `π` from the analytic point-space to the underlying Zariski
space.

## Main definitions

* `wedge ω` — the wedge `ω₁ ∧ ⋯ ∧ ω_p` of `p` continuous 1-forms on `ℂⁿ` as
  a continuous alternating map `v ↦ det (ωᵢ (vⱼ))`, with its norm bound
  (`wedge_norm_le`), multilinearity in the 1-forms (`wedgeMultilinear`,
  `wedgeCMM`), and **analyticity** (`analyticOnNhd_wedge`): pointwise wedges
  of analytic families of 1-forms are analytic.  Wedge products are absent
  from this Mathlib's differential-forms layer; this is the hand-rolled
  ingredient of the (future) algebraic-to-analytic forms morphism.
* `counitComplexMap π K : π⁻¹π_*K ⟶ K` — the degreewise counit of the
  pullback/pushforward adjunction on complexes of abelian sheaves.
* `junctionHyperH π M K u n : ℍ^n(S, M) →+ ℍ^n(T, K)` — **the junction
  template**: for a continuous map `π : T ⟶ S`, a complex `M` on `S`, a
  complex `K` on `T` and a chain map `u : M ⟶ π_*K`, the transport
  `ℍ^n(S, M) → ℍ^n(S, π_*K) → ℍ^n(T, π⁻¹π_*K) → ℍ^n(T, K)`
  (`hyperHMap u`, then hypercohomology pullback, then the counit).
* `deRhamJunction φ π K u n : ℍ^n_dR-space(X) →+ ℍ^n(T, K)` — the template
  instantiated at the space-side algebraic de Rham complex as source.
* `analyticToZariskiHom A` — the continuous map `(Spec A)(ℂ)_an ⟶ Spec A`
  from the analytic point-space of an affine complex algebra to its Zariski
  space (`AnalyticGlue.toSpace` through `affineSPointsHomeomorph`).
* `deRhamJunctionPullbackAn A n` — **the unconditional first arrow**: the
  pullback of the algebraic de Rham hypercohomology of `Spec A` to its
  analytic point-space, `ℍ^n_dR-space(Spec A) →+ ℍ^n((Spec A)(ℂ)_an, π⁻¹Ω^•)`.
* `deRhamJunctionAn A K u n` / `junctionToBettiOfInputs A K u e n` — the
  junction for affine `A` with the **two named missing inputs as explicit
  hypotheses**: a complex `K` of abelian sheaves on the analytic point-space
  together with a chain map `u : Ω^•-space ⟶ π_*K` (the algebraic-to-analytic
  forms input, future chartwise-forms campaign), and — for the second — a
  quasi-isomorphism `e : ℂ_const[0] ⟶ K` (the analytic Poincaré resolution
  input, future SCV campaign).  Given those, the composite lands in the sheaf
  cohomology `H^n((Spec A)(ℂ)_an, ℂ)` of the constant sheaf.

## Claim discipline

Every map constructed here is a plain additive map between constructed
cohomology groups; **no claim is made anywhere that any of these maps is an
isomorphism**, and no comparison theorem of any kind is stated, implied, or
approached.  The source of the de Rham instantiations is the *space-side*
presentation `hyperHdRSpace` of the de Rham hypercohomology; its agreement
with the site-level `hyperHdR` is the named documentation `Prop`
`HodgePilot.DeRhamSheaf.HyperHdRSpaceAgreement` (stated there, proved in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`, never used — and not
used here either).  The hypotheses `u` and `e` of the
conditional definitions are *inputs*, not theorems: nothing here asserts
their existence for any `A`; they name precisely what the chartwise-forms
and analytic-resolution campaigns must construct.  The word *Betti* is, as
everywhere in this project, only a gloss for sheaf cohomology of a constant
sheaf; no relation to singular cohomology is asserted.  Nothing here makes
the Hodge conjecture statable.

## Credits

The pullback exactness pack and the hypercohomology pullback are
`HodgePilot.PullbackExact` / `HodgePilot.PullbackCohomology` on Joël Riou's
derived-category, `Ext` and sites infrastructure; the sheaf-level
quasi-isomorphism invariance is `HodgePilot.StalkDetect`; the analytic
point-space and its comparison map with the Zariski space are
`HodgePilot.Analytic` / `HodgePilot.AnalyticGlue`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

open scoped BigOperators

noncomputable section

namespace HodgePilot.Junction

open HodgePilot HodgePilot.Hyper HodgePilot.PullbackCohomology

/-! ## 1. The wedge of continuous 1-forms on `ℂⁿ`

The wedge `ω₁ ∧ ⋯ ∧ ω_p` of `p` continuous ℂ-linear 1-forms, as the
continuous alternating map `v ↦ det (ωᵢ (vⱼ))`; multilinear and bounded in
the 1-forms; pointwise wedges of analytic families of 1-forms are analytic.
This is the hand-rolled ingredient (absent from this Mathlib's 2025 forms
layer) of the future algebraic-to-analytic forms morphism. -/

section Wedge

variable {n p : ℕ}

/-- The `p × p` matrix of evaluations `(j, i) ↦ ω i (v j)` of a family of
1-forms on a family of vectors. -/
def evalMatrix (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) (v : Fin p → (Fin n → ℂ)) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun j i => ω i (v j)

@[simp] theorem evalMatrix_apply (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ))
    (v : Fin p → (Fin n → ℂ)) (j i : Fin p) :
    evalMatrix ω v j i = ω i (v j) := rfl

/-- The wedge `ω₁ ∧ ⋯ ∧ ω_p` as an alternating map, `v ↦ det (ω i (v j))`:
the determinant-in-rows alternating map composed with the linear map
`x ↦ (ω i x)ᵢ`. -/
def wedgeAlt (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    (Fin n → ℂ) [⋀^Fin p]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating : (Fin p → ℂ) [⋀^Fin p]→ₗ[ℂ] ℂ).compLinearMap
    (LinearMap.pi fun i => (ω i : (Fin n → ℂ) →ₗ[ℂ] ℂ))

theorem wedgeAlt_apply (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ))
    (v : Fin p → (Fin n → ℂ)) :
    wedgeAlt ω v = (evalMatrix ω v).det := rfl

/-- The fundamental bound: `‖det (ω i (v j))‖ ≤ p! ∏ ‖ω i‖ ∏ ‖v j‖`. -/
theorem wedgeAlt_norm_le (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ))
    (v : Fin p → (Fin n → ℂ)) :
    ‖wedgeAlt ω v‖ ≤ ((p.factorial : ℝ) * ∏ i, ‖ω i‖) * ∏ j, ‖v j‖ := by
  rw [wedgeAlt_apply, Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin p),
      ‖Equiv.Perm.sign σ • ∏ i, evalMatrix ω v (σ i) i‖ ≤
        (∏ i, ‖ω i‖) * ∏ j, ‖v j‖ := by
    intro σ
    have hsign : ‖Equiv.Perm.sign σ • ∏ i, evalMatrix ω v (σ i) i‖ =
        ‖∏ i, evalMatrix ω v (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
        simp [h, Units.smul_def, norm_neg]
    rw [hsign, norm_prod]
    calc ∏ i, ‖evalMatrix ω v (σ i) i‖
        ≤ ∏ i, (‖ω i‖ * ‖v (σ i)‖) := by
          refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => ?_)
          exact (ω i).le_opNorm (v (σ i))
      _ = (∏ i, ‖ω i‖) * ∏ i, ‖v (σ i)‖ := Finset.prod_mul_distrib
      _ = (∏ i, ‖ω i‖) * ∏ j, ‖v j‖ := by
          rw [Equiv.prod_comp σ fun j => ‖v j‖]
  refine (Finset.sum_le_sum fun σ _ => hterm σ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-- The wedge of `p` continuous 1-forms, as a continuous alternating map
(the carrier of this Mathlib's holomorphic-forms layer). -/
def wedge (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
  (wedgeAlt ω).mkContinuous ((p.factorial : ℝ) * ∏ i, ‖ω i‖) (wedgeAlt_norm_le ω)

@[simp] theorem wedge_apply (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ))
    (v : Fin p → (Fin n → ℂ)) :
    wedge ω v = (evalMatrix ω v).det := by
  simp [wedge, wedgeAlt_apply]

theorem wedge_norm_le (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    ‖wedge ω‖ ≤ (p.factorial : ℝ) * ∏ i, ‖ω i‖ := by
  refine ContinuousAlternatingMap.opNorm_le_bound _ ?_ (wedgeAlt_norm_le ω)
  exact mul_nonneg (Nat.cast_nonneg _)
    (Finset.prod_nonneg fun i _ => norm_nonneg _)

/-- Updating one 1-form updates one column of the evaluation matrix
(canonical `DecidableEq` instance throughout: stating the update lemmas at
an instance *binder* mixes instances with the canonical one leaked through
`Matrix.det` by `wedge_apply`, and the resulting instance-defeq check does
not terminate in practice). -/
theorem evalMatrix_update
    (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) (i : Fin p)
    (x : (Fin n → ℂ) →L[ℂ] ℂ) (v : Fin p → (Fin n → ℂ)) :
    evalMatrix (Function.update ω i x) v =
      (evalMatrix ω v).updateCol i (fun j => x (v j)) := by
  ext j i'
  rw [Matrix.updateCol_apply]
  by_cases h : i' = i <;> simp [h]

/-- Additivity of the wedge in one 1-form slot. -/
theorem wedge_update_add
    (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) (i : Fin p)
    (x y : (Fin n → ℂ) →L[ℂ] ℂ) :
    wedge (Function.update ω i (x + y)) =
      wedge (Function.update ω i x) + wedge (Function.update ω i y) := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.add_apply, evalMatrix_update]
  have hx : (fun j => (x + y) (v j)) = (fun j => x (v j)) + fun j => y (v j) := by
    funext j; simp
  rw [hx]
  exact Matrix.det_updateCol_add (evalMatrix ω v) i
    (fun j => x (v j)) (fun j => y (v j))

/-- Homogeneity of the wedge in one 1-form slot. -/
theorem wedge_update_smul
    (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) (i : Fin p)
    (c : ℂ) (x : (Fin n → ℂ) →L[ℂ] ℂ) :
    wedge (Function.update ω i (c • x)) = c • wedge (Function.update ω i x) := by
  ext v
  simp only [wedge_apply, ContinuousAlternatingMap.smul_apply, evalMatrix_update]
  have hx : (fun j => (c • x) (v j)) = c • fun j => x (v j) := by
    funext j; simp
  rw [hx, smul_eq_mul]
  exact Matrix.det_updateCol_smul (evalMatrix ω v) i c (fun j => x (v j))

/-- The wedge is multilinear in the family of 1-forms.  (In the two update
fields the intro'd instance binder is rewritten to the canonical instance;
the canonical instance must be *named* — a bare `inferInstance` resolves to
the shadowing local binder itself.) -/
def wedgeMultilinear :
    MultilinearMap ℂ (fun _ : Fin p => (Fin n → ℂ) →L[ℂ] ℂ)
      ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ) where
  toFun := wedge
  map_update_add' := by
    intro inst ω i x y
    rw [Subsingleton.elim inst (instDecidableEqFin p)]
    exact wedge_update_add ω i x y
  map_update_smul' := by
    intro inst ω i c x
    rw [Subsingleton.elim inst (instDecidableEqFin p)]
    exact wedge_update_smul ω i c x

theorem wedgeMultilinear_apply (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    wedgeMultilinear ω = wedge ω := rfl

theorem wedgeMultilinear_norm_le (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    ‖wedgeMultilinear (n := n) (p := p) ω‖ ≤ (p.factorial : ℝ) * ∏ i, ‖ω i‖ :=
  wedge_norm_le ω

/-- The wedge as a continuous multilinear map in the family of 1-forms.
(`mkContinuous` with named type arguments — the Mathlib idiom for
functional-space targets, cf. `compContinuousLinearMapContinuousMultilinear`;
with the arguments left implicit the elaboration does not terminate in
practice.) -/
def wedgeCMM :
    ContinuousMultilinearMap ℂ (fun _ : Fin p => (Fin n → ℂ) →L[ℂ] ℂ)
      ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ) :=
  MultilinearMap.mkContinuous (𝕜 := ℂ)
    (E := fun _ : Fin p => (Fin n → ℂ) →L[ℂ] ℂ)
    (G := (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ)
    wedgeMultilinear (p.factorial : ℝ) wedgeMultilinear_norm_le

@[simp] theorem wedgeCMM_apply (ω : Fin p → ((Fin n → ℂ) →L[ℂ] ℂ)) :
    wedgeCMM ω = wedge ω :=
  congrFun (MultilinearMap.coe_mkContinuous _ _ _) ω

/-- **Analyticity of the wedge**: the pointwise wedge of analytic families of
1-forms is an analytic family of `p`-forms. -/
theorem analyticOnNhd_wedge {s : Set (Fin n → ℂ)}
    {ω : Fin p → ((Fin n → ℂ) → ((Fin n → ℂ) →L[ℂ] ℂ))}
    (hω : ∀ i, AnalyticOnNhd ℂ (ω i) s) :
    AnalyticOnNhd ℂ (fun z => wedge (fun i => ω i z)) s := by
  have h1 : AnalyticOnNhd ℂ (fun z => (fun i => ω i z)) s := AnalyticOnNhd.pi hω
  have h2 : AnalyticOnNhd ℂ (⇑(wedgeCMM (n := n) (p := p))) Set.univ :=
    (wedgeCMM (n := n) (p := p)).analyticOnNhd
  have key : AnalyticOnNhd ℂ (fun z => wedgeCMM (fun i => ω i z)) s :=
    h2.comp h1 (Set.mapsTo_univ _ _)
  have hfun : (fun z => wedge (fun i => ω i z)) =
      fun z => wedgeCMM (fun i => ω i z) := by
    funext z
    exact (wedgeCMM_apply fun i => ω i z).symm
  rw [hfun]
  exact key

end Wedge

/-! ## 2. The pushforward and the counit chain map -/

section Counit

universe u

variable {T S : TopCat.{u}} (π : T ⟶ S)

/-- The pushforward functor on abelian sheaves along `π : T ⟶ S`
(componentwise composition with `(Opens.map π).op`). -/
def pushforwardAb :
    Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u} :=
  (Opens.map π).sheafPushforwardContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)

/-- The pushforward functor is additive. -/
instance instAdditivePushforwardAb : (pushforwardAb π).Additive where
  map_add := rfl

/-- The pullback/pushforward adjunction, typed at
`PullbackCohomology.pullbackAb` and `pushforwardAb`. -/
def pullbackPushforwardAdj : pullbackAb π ⊣ pushforwardAb π :=
  (Opens.map π).sheafAdjunctionContinuous AddCommGrpCat.{u}
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)

/-- The counit chain map `π⁻¹π_*K ⟶ K`: the degreewise counit of the
pullback/pushforward adjunction, on complexes of abelian sheaves. -/
def counitComplexMap
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) ℤ) :
    ((pullbackAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ K where
  f i := (pullbackPushforwardAdj π).counit.app (K.X i)
  comm' i j _ := by
    have h := (pullbackPushforwardAdj π).counit.naturality (K.d i j)
    dsimp at h ⊢
    exact h.symm

@[simp] theorem counitComplexMap_f
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) ℤ)
    (i : ℤ) :
    (counitComplexMap π K).f i = (pullbackPushforwardAdj π).counit.app (K.X i) :=
  rfl

end Counit

/-! ## 3. The junction template -/

section Template

universe u

variable {T S : TopCat.{u}} (π : T ⟶ S)

/-- **The junction template**: for a continuous map `π : T ⟶ S`, a complex
`M` of abelian sheaves on `S`, a complex `K` of abelian sheaves on `T`, and
a chain map `u : M ⟶ π_*K`, the transport of hypercohomology
`ℍ^n(S, M) →+ ℍ^n(T, K)`, as the composite
`ℍ^n(S, M) → ℍ^n(S, π_*K) → ℍ^n(T, π⁻¹π_*K) → ℍ^n(T, K)`
(`hyperHMap` along `u`, then the hypercohomology pullback of
`PullbackCohomology.spaceHyperHPullback` with its constant-sheaf coefficient
identification, then `hyperHMap` along the counit).  A constructed additive
map; **no claim is made that it is an isomorphism**. -/
def junctionHyperH
    (M : CochainComplex (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}) ℤ)
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) ℤ)
    (u : M ⟶ ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (n : ℤ) :
    spaceHyperH S (zConstSheaf _) M n →+ spaceHyperH T (zConstSheaf _) K n :=
  ((sheafHyperHMap (Opens.grothendieckTopology T) (zConstSheaf _)
      (counitComplexMap π K) n).comp
    (spaceHyperHPullback π
      (((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n)).comp
  (sheafHyperHMap (Opens.grothendieckTopology S) (zConstSheaf _) u n)

theorem junctionHyperH_apply
    (M : CochainComplex (Sheaf (Opens.grothendieckTopology S) AddCommGrpCat.{u}) ℤ)
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) ℤ)
    (u : M ⟶ ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (n : ℤ) (x : spaceHyperH S (zConstSheaf _) M n) :
    junctionHyperH π M K u n x =
      sheafHyperHMap (Opens.grothendieckTopology T) (zConstSheaf _)
        (counitComplexMap π K) n
        (spaceHyperHPullback π
          (((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n
          (sheafHyperHMap (Opens.grothendieckTopology S) (zConstSheaf _) u n x)) :=
  rfl

end Template

/-! ## 4. Instantiation at the algebraic de Rham source -/

section DeRhamSource

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))
variable {T : TopCat.{u}} (π : T ⟶ (X : TopCat))

/-- **The de Rham junction with the forms input as a hypothesis**: for a
continuous map `π` from a space `T` to the underlying Zariski space of `X`,
a complex `K` of abelian sheaves on `T`, and a chain map
`u : Ω^•-space ⟶ π_*K` from the space-side algebraic de Rham complex, the
transported junction `ℍ^n_dR-space(X) →+ ℍ^n(T, K)`.  The chain map `u` is
the *algebraic-to-analytic forms input*: nothing here asserts its existence;
constructing it (for `K` an analytic de Rham complex) is the chartwise-forms
campaign.  A constructed additive map; **no claim is made that it is an
isomorphism**. -/
def deRhamJunction
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{u}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN φ) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace φ n →+ spaceHyperH T (zConstSheaf _) K n :=
  junctionHyperH π (Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN φ)) K u n

/-- **The unconditional first arrow**: the pullback of the space-side
algebraic de Rham hypercohomology of `X` along any continuous map `π` into
its Zariski space, `ℍ^n_dR-space(X) →+ ℍ^n(T, π⁻¹Ω^•-space)`.  This is the
junction's first constructed leg, requiring no analytic input at all.  A
constructed additive map; **no claim is made that it is an isomorphism**. -/
def deRhamJunctionPullback (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace φ n →+
      spaceHyperH T (zConstSheaf _)
        (((pullbackAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN φ))) n :=
  spaceHyperHPullback π (Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN φ)) n

end DeRhamSource

/-! ## 5. The affine analytic instantiation -/

section Affine

open HodgePilot.Analytic HodgePilot.Betti HodgePilot.DeRhamPresheaf

variable (A : Type) [CommRing A] [Algebra ℂ A]

/-- The continuous comparison map from the analytic point-space of an affine
complex algebra to the underlying Zariski space of `Spec A`
(`AnalyticGlue.toSpace` through the affine identification
`affineSPointsHomeomorph`). -/
def analyticToZariskiHom :
    anTop A ⟶ ((Spec (CommRingCat.of A) : Scheme.{0}) : TopCat) :=
  TopCat.ofHom
    ⟨fun ψ => toSpace (structMor A) (affineSPointsHomeomorph A ψ),
      (continuous_toSpace (structMor A)).comp
        (affineSPointsHomeomorph A).continuous⟩

/-- **The unconditional first arrow, analytically instantiated**: the
pullback of the algebraic de Rham hypercohomology of `Spec A` to the
analytic point-space `(Spec A)(ℂ)_an`, along `analyticToZariskiHom` — the
hypercohomology of the pulled-back algebraic de Rham complex on the analytic
side of the water.  A constructed additive map; **no claim is made that it
is an isomorphism**. -/
def deRhamJunctionPullbackAn (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace (cRingHom (structMor A)) n →+
      spaceHyperH (anTop A) (zConstSheaf _)
        (((pullbackAb (analyticToZariskiHom A)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
            (Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
              (cRingHom (structMor A))))) n :=
  deRhamJunctionPullback (cRingHom (structMor A)) (analyticToZariskiHom A) n

/-- **The affine de Rham junction with the forms input as a hypothesis**:
given a complex `K` of abelian sheaves on the analytic point-space of `A`
and a chain map `u : Ω^•-space ⟶ π_*K` (the algebraic-to-analytic forms
input, *not* constructed here), the junction
`ℍ^n_dR-space(Spec A) →+ ℍ^n((Spec A)(ℂ)_an, K)`.  A constructed additive
map; **no claim is made that it is an isomorphism**. -/
def deRhamJunctionAn
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (n : ℤ) :
    DeRhamSheaf.hyperHdRSpace (cRingHom (structMor A)) n →+
      spaceHyperH (anTop A) (zConstSheaf _) K n :=
  deRhamJunction (cRingHom (structMor A)) (analyticToZariskiHom A) K u n

/-- **The junction toward the constant sheaf, given the two named inputs**:
for affine `A`, given (i) a complex `K` on the analytic point-space with a
chain map `u : Ω^•-space ⟶ π_*K` (the algebraic-to-analytic forms input) and
(ii) a quasi-isomorphism `e : ℂ_const[0] ⟶ K` (the analytic Poincaré
resolution input), the composite additive map from the space-side algebraic
de Rham hypercohomology of `Spec A` to the sheaf cohomology of the constant
sheaf `ℂ` on the analytic point-space ("Betti" in this project's gloss —
sheaf cohomology of a constant sheaf, *not* singular cohomology).

Both hypotheses are *inputs*: nothing here asserts that such `K`, `u`, `e`
exist for any `A`; they name precisely the two remaining constructions (the
chartwise analytic de Rham complex with its forms morphism, and its analytic
Poincaré resolution) that future campaigns must supply.  A constructed
additive map; **no claim is made that it is an isomorphism**, and no
comparison theorem is stated or implied. -/
def junctionToBettiOfInputs
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    [QuasiIso e] (n : ℕ) :
    DeRhamSheaf.hyperHdRSpace (cRingHom (structMor A)) (n : ℤ) →+
      bettiC (anTop A) n :=
  (((sheafHyperHSingleEquiv (Opens.grothendieckTopology (anTop A))
        (bettiSheafC (anTop A)) n).symm.toAddMonoidHom).comp
      ((StalkDetect.sheafHyperHEquivOfQuasiIso (Opens.grothendieckTopology (anTop A))
        (zConstSheaf _) e (n : ℤ)).symm.toAddMonoidHom)).comp
    (deRhamJunctionAn A K u (n : ℤ))

end Affine

end HodgePilot.Junction

end
