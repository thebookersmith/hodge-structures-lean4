import HodgePilot.StalkDetect

/-! # The one-variable resolution: the constant sheaf `ℂ` is resolved by the
# holomorphic de Rham complex on the complex plane

Resolution-assembly stages RA3 + RA4 (design memo `resolution_design_memo.md`),
consuming `HodgePilot.StalkDetect` (RA1 + RA2).  This file provides, at the
pinned Mathlib, on the complex plane presented as its model space
`Fin 1 → ℂ`:

**RA3 — the resolution (one complex variable).**

* `singleZeroToReindexZ` — the generic degree-0 device: a map `M ⟶ K.X 0`
  killed by `d` as a chain map from the single complex in degree `0` into the
  ℤ-reindexed complex (the degree-0 analogue of `HodgePilot.DLog`'s
  degree-1 `singleToReindexZ`);
* `exists_primitive_form_pi` — the holomorphic Poincaré lemma in one
  variable on the model space `Fin 1 → ℂ` (transport of
  `HodgePilot.exists_primitive_form` along `ℂ ≅ (Fin 1 → ℂ)`), including
  the analyticity of the primitive;
* `const_of_extDeriv_eq_zero` — a `0`-form with vanishing exterior
  derivative on a ball is constant;
* `isZero_formSheafAb_two` — `Ω^p_an = 0` on `ℂ¹` for `p ≥ 2`
  (`Λ^p(ℂ*) = 0`);
* `stalk_augment_injective`, `stalk_exact_deg0`, `stalk_exact_deg1` — the
  stalkwise exactness of the augmented holomorphic de Rham complex at every
  point, at germ level (via the germ calculus of `HodgePilot.StalkDetect`);
* `resolutionMap` — **the augmentation as a chain map**
  `ℂ_const[0] ⟶ Ω^•_an` over `ℤ`;
* `quasiIso_resolutionMap` — **`resolutionMap` is a quasi-isomorphism**
  (the resolution statement, `n = 1`): stalkwise it is a quasi-isomorphism by
  the holomorphic Poincaré lemma in one variable, and quasi-isomorphisms of
  complexes of abelian sheaves are detected on stalks
  (`HodgePilot.StalkDetect.quasiIso_of_stalkwise_quasiIso`).

**RA4 — the assembly.**

* `analyticDeRhamEquiv` — **sheaf cohomology of the constant sheaf `ℂ` on
  the complex plane is computed by the hypercohomology of the holomorphic
  de Rham complex**: `H^m(ℂ, ℂ) ≃+ ℍ^m(ℂ, Ω^•_an)`, as the composite of
  `HodgePilot.Hyper.sheafHyperHSingleEquiv` (sheaf cohomology is
  hypercohomology of the single complex) with
  `HodgePilot.StalkDetect.sheafHyperHEquivOfQuasiIso` along
  `resolutionMap`.

## Claim discipline

This file entitles exactly: *the constant sheaf `ℂ` on the complex plane
(the model space `Fin 1 → ℂ`, i.e. one complex variable) is resolved by the
holomorphic de Rham complex, via the one-variable holomorphic Poincaré
lemma; therefore sheaf cohomology `H^m` of the constant sheaf `ℂ` is
computed by the hypercohomology of the holomorphic de Rham complex — the
resolution step of a future Betti–de Rham comparison, in one complex
variable, on the full plane.*  In particular: **no comparison of any kind
with any algebraic or singular theory is stated, proved, claimed, or
implied here** — both sides of `analyticDeRhamEquiv` are *analytic-side*
sheaf-theoretic objects (sheaf cohomology of the constant sheaf, and
hypercohomology of the analytic complex, on the same space); "Betti" names
the constant abelian sheaf of `HodgePilot.Betti` and nothing else; no
several-complex-variables statement is made (everything is `n = 1`); and
the instantiation on an arbitrary open subset of `ℂ` as a space in its own
right (restriction of the complex along the open inclusion) is a *future*
stage, not provided here — the stalkwise lemmas are stated at every point
of the plane, so that upgrade is pure plumbing on the recorded interfaces.

## Credits

The points-of-sites machinery and the `Ext`/derived-category framework
consumed through `HodgePilot.StalkDetect` and `HodgePilot.Hyper` are by
Joël Riou; the Morera-based disc primitive (`DifferentiableOn.isExactOn_ball`)
is Mathlib's `Analysis/Complex/HasPrimitives.lean`; the one-variable
Poincaré input is `HodgePilot.HolomorphicSheaf.exists_primitive_form`
(transported here to the model space); the degree-0 single-complex device
mirrors `HodgePilot.DLog.singleToReindexZ` (degree 1).
-/

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex

noncomputable section

namespace HodgePilot.DiscResolution

open HodgePilot.Hyper HodgePilot.StalkDetect

/-! ## The degree-0 single-complex device

The degree-0 analogue of `HodgePilot.DLog.singleToReindexZ`: a map
`f : M ⟶ K.X 0` with `f ≫ K.d 0 1 = 0` induces a chain map from the single
complex of `M` in degree `0` into the ℤ-reindexed complex `reindexZ K`. -/

section SingleZero

universe v u

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]
variable {M : C} {K : CochainComplex C ℕ}

/-- The differential of `reindexZ K` out of degree `0` kills `f` (degree-0
analogue of `HodgePilot.DLog.comp_reindexZ_d_of_comp_d_eq_zero`). -/
theorem comp_reindexZ_d_of_comp_d_eq_zero₀ (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0) :
    (f ≫ (reindexZXIso K 0).inv) ≫ (reindexZ K).d 0 1 = 0 := by
  have hd : (reindexZ K).d (0 : ℤ) (1 : ℤ) =
      (reindexZXIso K 0).hom ≫ K.d 0 1 ≫ (reindexZXIso K 1).inv :=
    reindexZ_d_eq K 0 1
  rw [Category.assoc, hd, Iso.inv_hom_id_assoc, ← Category.assoc, hf,
    Limits.zero_comp]

/-- A map `f : M ⟶ K.X 0` with `f ≫ d = 0` as a chain map from the single
complex in degree `0` to the reindexed complex `reindexZ K`. -/
def singleZeroToReindexZ (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0) :
    (single C (ComplexShape.up ℤ) 0).obj M ⟶ reindexZ K :=
  mkHomFromSingle (f ≫ (reindexZXIso K 0).inv) (fun k hk => by
    obtain rfl : k = 1 := by
      have h1 : (0 : ℤ) + 1 = k := hk
      lia
    exact comp_reindexZ_d_of_comp_d_eq_zero₀ f hf)

@[simp] theorem singleZeroToReindexZ_f_zero (f : M ⟶ K.X 0) (hf : f ≫ K.d 0 1 = 0) :
    (singleZeroToReindexZ f hf).f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ f ≫ (reindexZXIso K 0).inv :=
  mkHomFromSingle_f _ _

end SingleZero

/-! ## One-variable analysis on the model space `Fin 1 → ℂ`

The landed Poincaré input `HodgePilot.exists_primitive_form` lives on `ℂ`
literally; the de Rham complex of `HodgePilot.StalkDetect` lives on the
model space `Fin 1 → ℂ`.  This section transports the one-variable analysis
to the model space: the evaluation identity for `Fin 1`-alternating maps, the
disc primitive (with analyticity), and the constancy of `0`-forms killed by
`d`. -/

section OneVarModel

open Metric ContinuousAlternatingMap

/-- The distinguished "unit" vector of the model space `Fin 1 → ℂ`. -/
def oneVec : Fin 1 → ℂ := fun _ => 1

/-- Evaluation identity: a `Fin 1`-alternating map on the model space
`Fin 1 → ℂ` is determined by its value at the family constant at `oneVec`
(model-space analogue of `HodgePilot.alt_fin1_eq`). -/
theorem pi_alt_fin1_eq (φ : (Fin 1 → ℂ) [⋀^Fin 1]→L[ℂ] ℂ)
    (w : Fin 1 → (Fin 1 → ℂ)) :
    φ w = w 0 0 * φ (fun _ => oneVec) := by
  have hw : w = fun i => (w i 0) • oneVec := by
    funext i j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    simp [oneVec]
  calc φ w = φ (fun i => (w i 0) • oneVec) := congrArg (fun v => φ v) hw
    _ = (∏ i : Fin 1, w i 0) • φ (fun _ => oneVec) :=
        φ.map_smul_univ (fun i => w i 0) (fun _ => oneVec)
    _ = w 0 0 * φ (fun _ => oneVec) := by
        rw [Fin.prod_univ_one, smul_eq_mul]

/-- Any `p+2`-alternating map on the (one-dimensional) model space
`Fin 1 → ℂ` vanishes: any two of its arguments are parallel. -/
theorem formSpace_apply_eq_zero {p : ℕ} (φ : FormSpace 1 (p + 2))
    (w : Fin (p + 2) → (Fin 1 → ℂ)) : φ w = 0 := by
  have hw : w = fun i => (w i 0) • oneVec := by
    funext i j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    simp [oneVec]
  have hzero : φ (fun _ => oneVec) = 0 :=
    φ.map_eq_zero_of_eq (fun _ => oneVec) (i := 0) (j := 1) rfl
      (by exact Fin.zero_ne_one)
  calc φ w = φ (fun i => (w i 0) • oneVec) := congrArg (fun v => φ v) hw
    _ = (∏ i, w i 0) • φ (fun _ => oneVec) :=
        φ.map_smul_univ (fun i => w i 0) (fun _ => oneVec)
    _ = 0 := by rw [hzero, smul_zero]

/-- In one variable there are no `p`-forms for `p ≥ 2`:
`Λ^{p+2}((ℂ¹)*) = 0`. -/
instance formSpace_subsingleton (p : ℕ) : Subsingleton (FormSpace 1 (p + 2)) :=
  ⟨fun φ ψ => ContinuousAlternatingMap.ext fun w => by
    rw [formSpace_apply_eq_zero φ w, formSpace_apply_eq_zero ψ w]⟩

/-- **The holomorphic Poincaré lemma on a ball in the model space, one
variable, degree one, with analyticity of the primitive**: every analytic
`1`-form on a ball in `Fin 1 → ℂ` is the exterior derivative of an analytic
`0`-form (the model-space transport of
`HodgePilot.exists_primitive_form`). -/
theorem exists_primitive_form_pi {x : Fin 1 → ℂ} {r : ℝ}
    {F : (Fin 1 → ℂ) → ((Fin 1 → ℂ) [⋀^Fin 1]→L[ℂ] ℂ)}
    (hF : AnalyticOnNhd ℂ F (ball x r)) :
    ∃ G : (Fin 1 → ℂ) → ℂ, AnalyticOnNhd ℂ G (ball x r) ∧
      ∀ y ∈ ball x r,
        extDeriv (fun v => constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (G v)) y = F y := by
  -- the continuous linear "diagonal" `ℂ → (Fin 1 → ℂ)` and the projection back
  set ℓ : ℂ →L[ℂ] (Fin 1 → ℂ) :=
    ContinuousLinearMap.pi (fun _ : Fin 1 => ContinuousLinearMap.id ℂ ℂ) with hℓ
  set π : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0 with hπ
  have hℓ_apply : ∀ (z : ℂ) (j : Fin 1), ℓ z j = z := fun z j => rfl
  have hℓ_eq : ∀ v : Fin 1 → ℂ, ℓ (v 0) = v := by
    intro v
    funext j
    have hj : j = 0 := Fin.fin_one_eq_zero j
    subst hj
    rfl
  -- `ℓ` maps the ℂ-ball into the model-space ball
  have hmaps : Set.MapsTo ℓ (ball (x 0) r) (ball x r) := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hsub : ℓ z - x = fun _ : Fin 1 => z - x 0 := by
      funext j
      have hj : j = 0 := Fin.fin_one_eq_zero j
      subst hj
      rfl
    rw [hsub, pi_norm_const]
    exact hz
  -- the scalar coefficient of the pulled-back form
  set h : ℂ → ℂ := fun z => F (ℓ z) (fun _ => oneVec) with hh
  have hFdiff : DifferentiableOn ℂ (fun z => F (ℓ z)) (ball (x 0) r) :=
    (hF.differentiableOn.comp ℓ.differentiable.differentiableOn hmaps)
  have hhdiff : DifferentiableOn ℂ h (ball (x 0) r) :=
    hFdiff.continuousAlternatingMap_apply (fun _ => differentiableOn_const oneVec)
  -- the Morera-based primitive on the ℂ-ball
  obtain ⟨g₀, hg₀⟩ := hhdiff.isExactOn_ball
  have hg₀diff : DifferentiableOn ℂ g₀ (ball (x 0) r) := fun z hz =>
    (hg₀ z hz).differentiableAt.differentiableWithinAt
  have hg₀an : AnalyticOnNhd ℂ g₀ (ball (x 0) r) :=
    hg₀diff.analyticOnNhd isOpen_ball
  have hball : ∀ y : Fin 1 → ℂ, y ∈ ball x r → π y ∈ ball (x 0) r := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖π y - x 0‖ = ‖(y - x) 0‖ := rfl
      _ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) 0
      _ < r := hy
  refine ⟨fun v => g₀ (π v), ?_, ?_⟩
  · -- analyticity of the primitive on the model-space ball
    intro y hy
    exact (hg₀an (π y) (hball y hy)).comp (π.analyticAt y)
  · intro y hy
    -- the total derivative of the primitive
    have hDf : HasFDerivAt (fun v : Fin 1 → ℂ => g₀ (π v))
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (h (π y))).comp π) y :=
      (hg₀ (π y) (hball y hy)).hasFDerivAt.comp y π.hasFDerivAt
    rw [extDeriv_constOfIsEmpty, hDf.fderiv]
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hval : h (π y) = F y (fun _ => oneVec) := by
      show F (ℓ (π y)) (fun _ => oneVec) = F y (fun _ => oneVec)
      rw [show ℓ (π y) = y from hℓ_eq y]
    have hLHS : (ofSubsingleton ℂ (Fin 1 → ℂ) ℂ (0 : Fin 1)
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (h (π y))).comp π)) w =
        w 0 0 * h (π y) := by
      rw [ofSubsingleton_apply_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
      show w 0 0 • h (π y) = w 0 0 * h (π y)
      rw [smul_eq_mul]
    have hRHS : F y w = w 0 0 * h (π y) := by
      rw [pi_alt_fin1_eq (F y) w, hval]
    rw [hLHS, hRHS]

/-- **`0`-forms killed by `d` are constant on balls**: an analytic `0`-form
on a ball in the model space with vanishing exterior derivative takes the
same value at any two points of the ball. -/
theorem const_of_extDeriv_eq_zero {x : Fin 1 → ℂ} {r : ℝ}
    {g : (Fin 1 → ℂ) → ((Fin 1 → ℂ) [⋀^Fin 0]→L[ℂ] ℂ)}
    (hg : AnalyticOnNhd ℂ g (ball x r))
    (hd : ∀ y ∈ ball x r, extDeriv g y = 0) :
    ∀ y ∈ ball x r, ∀ z ∈ ball x r, g y = g z := by
  set σ : ((Fin 1 → ℂ) [⋀^Fin 0]→L[ℂ] ℂ) →L[ℂ] ℂ :=
    ((constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0)).symm.toContinuousLinearEquiv :
      ((Fin 1 → ℂ) [⋀^Fin 0]→L[ℂ] ℂ) ≃L[ℂ] ℂ).toContinuousLinearMap with hσ
  set k : (Fin 1 → ℂ) → ℂ := fun v => σ (g v) with hk
  -- `g` is `constOfIsEmpty ∘ k`
  have hgk : g = fun v => constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (k v) := by
    funext v
    have h1 : constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (k v) =
        (constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0))
          ((constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0)).symm (g v)) := rfl
    rw [h1, LinearIsometryEquiv.apply_symm_apply]
  have hkdiff : DifferentiableOn ℂ k (ball x r) :=
    σ.differentiable.comp_differentiableOn hg.differentiableOn
  -- the total derivative of `k` vanishes on the ball
  have hk0 : Set.EqOn (fderiv ℂ k) 0 (ball x r) := by
    intro y hy
    have hder : extDeriv g y =
        ofSubsingleton ℂ (Fin 1 → ℂ) ℂ (0 : Fin 1) (fderiv ℂ k y) := by
      conv_lhs => rw [hgk]
      exact extDeriv_constOfIsEmpty k y
    have h0 : ofSubsingleton ℂ (Fin 1 → ℂ) ℂ (0 : Fin 1) (fderiv ℂ k y) = 0 :=
      hder.symm.trans (hd y hy)
    ext v
    have h1 : (ofSubsingleton ℂ (Fin 1 → ℂ) ℂ (0 : Fin 1) (fderiv ℂ k y))
        (fun _ => v) = 0 := by rw [h0]; rfl
    rw [ofSubsingleton_apply_apply] at h1
    exact h1
  intro y hy z hz
  have hconst : k y = k z :=
    isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
      hkdiff hk0 hy hz
  rw [hgk]
  exact congrArg (constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0)) hconst

end OneVarModel

/-! ## The vanishing of `Ω^p_an` on `ℂ¹` for `p ≥ 2` -/

section ZeroObjects

/-- `Ω^{p+2}_an = 0` on `ℂ¹`: the sheaf of `p+2`-forms on the model space
`Fin 1 → ℂ` is a zero object (its target space is a subsingleton). -/
theorem isZero_formSheafAb_two (p : ℕ) : IsZero (formSheafAb 1 (p + 2)) := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext U s
  exact Subtype.ext (funext fun y => Subsingleton.elim _ _)

/-- The ℤ-reindexed holomorphic de Rham complex on `ℂ¹` vanishes in degrees
`≥ 2`. -/
theorem isZero_deRhamZ_X_two (n : ℤ) (hn : 2 ≤ n) :
    IsZero ((holomorphicDeRhamComplexZ 1).X n) := by
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, ((p : ℕ) : ℤ) = n :=
    ⟨n.toNat, Int.toNat_of_nonneg (by lia)⟩
  have hp : 2 ≤ p := by exact_mod_cast hn
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, q + 2 = p := ⟨p - 2, by lia⟩
  exact (isZero_formSheafAb_two q).of_iso
    (reindexZXIso (holomorphicDeRhamComplexN 1) (q + 2))

/-- The ℤ-reindexed holomorphic de Rham complex on `ℂ¹` vanishes in negative
degrees. -/
theorem isZero_deRhamZ_X_neg (n : ℤ) (hn : n < 0) :
    IsZero ((holomorphicDeRhamComplexZ 1).X n) :=
  isZero_reindexZ_X (holomorphicDeRhamComplexN 1) n hn

end ZeroObjects

/-! ## Stalkwise exactness of the augmented complex

At every point `x` of the plane, at germ level: the map from the constant
stalk is injective (constants are detected by their germs); its image is
exactly the kernel of `d` (`0`-forms killed by `d` are locally constant);
and every `1`-form germ has a primitive (the one-variable holomorphic
Poincaré lemma).  These three lemmas are the mathematical content of the
resolution; everything after them is homological bookkeeping. -/

section StalkLemmas

open Metric

/-- Computation of the stalk of the augmentation on the constant stalk: the
image of a coefficient `c` under `stalkConstIso⁻¹` followed by the stalk of
`augment 1` is the germ of the constant `0`-form section with value `c`
(over any open neighbourhood of `x`). -/
theorem stalk_augment_stalkConstIso_inv (x : ↑(TopCat.of (Fin 1 → ℂ)))
    {U : Opens ↑(TopCat.of (Fin 1 → ℂ))} (hx : x ∈ U) (c : ULift.{0} ℂ) :
    (stalkAt x).map (augment 1)
        ((stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv c) =
      germ x (formSheafAb 1 0) hx (constFormSection 1 (op U) c.down) := by
  -- the iso-inverse is the germ of a `toSheafify` section
  have h0 : germ x (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))) hx
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
        ((Functor.const (Opens ↑(TopCat.of (Fin 1 → ℂ)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c) =
      (stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv c := by
    have h := ConcreteCategory.congr_hom
      (toSheafify_comp_germ x (AddCommGrpCat.of (ULift.{0} ℂ)) hx) c
    rw [CategoryTheory.comp_apply] at h
    exact h
  -- naturality of germs along the augmentation
  have h1 := ConcreteCategory.congr_hom (germ_naturality x (augment 1) hx)
    ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
      ((Functor.const (Opens ↑(TopCat.of (Fin 1 → ℂ)))ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h1
  -- the augmentation of a constant is the constant `0`-form section
  have h2 : (augment 1).hom.app (op U)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
        ((Functor.const (Opens ↑(TopCat.of (Fin 1 → ℂ)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c) =
      constFormSection 1 (op U) c.down := by
    have hnat := NatTrans.congr_app (toSheafify_comp_augment 1) (op U)
    rw [NatTrans.comp_app] at hnat
    have h := ConcreteCategory.congr_hom hnat c
    rw [CategoryTheory.comp_apply] at h
    exact h
  exact (congrArg (fun t => (stalkAt x).map (augment 1) t) h0.symm).trans
    (h1.trans (congrArg (fun t => germ x (formSheafAb 1 0) hx t) h2))

/-- **Injectivity of the augmentation on stalks**: a coefficient with zero
germ is zero (the germ of a nonzero constant is nonzero). -/
theorem stalk_augment_injective (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    Function.Injective ((stalkAt x).map (augment 1)) := by
  intro a b hab
  have htop : x ∈ (⊤ : Opens ↑(TopCat.of (Fin 1 → ℂ))) := trivial
  set e := stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ)) with he
  -- the germs of the two constant sections agree
  have hcd : germ x (formSheafAb 1 0) htop (constFormSection 1 (op ⊤) (e.hom a).down) =
      germ x (formSheafAb 1 0) htop (constFormSection 1 (op ⊤) (e.hom b).down) := by
    calc germ x (formSheafAb 1 0) htop (constFormSection 1 (op ⊤) (e.hom a).down)
        = (stalkAt x).map (augment 1) (e.inv (e.hom a)) :=
          (stalk_augment_stalkConstIso_inv x htop (e.hom a)).symm
      _ = (stalkAt x).map (augment 1) a :=
          congrArg (fun t => (stalkAt x).map (augment 1) t) (Iso.hom_inv_id_apply e a)
      _ = (stalkAt x).map (augment 1) b := hab
      _ = (stalkAt x).map (augment 1) (e.inv (e.hom b)) :=
          (congrArg (fun t => (stalkAt x).map (augment 1) t) (Iso.hom_inv_id_apply e b)).symm
      _ = germ x (formSheafAb 1 0) htop (constFormSection 1 (op ⊤) (e.hom b).down) :=
          stalk_augment_stalkConstIso_inv x htop (e.hom b)
  -- hence the constants agree on a smaller open, hence at `x`
  obtain ⟨V, hxV, hVU, hres⟩ := (germ_eq_iff x (formSheafAb 1 0) htop _ _).mp hcd
  have heval : ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (e.hom a).down =
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (e.hom b).down :=
    congrFun (congrArg Subtype.val hres) ⟨x, hxV⟩
  have hdown : (e.hom a).down = (e.hom b).down := by
    have h1 : (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (e.hom a).down) =
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (e.hom b).down) :=
      congrArg (fun φ => (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ
        (Fin 0)).symm φ) heval
    exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom a).down).symm.trans
      (h1.trans ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom b).down))
  have hab' : e.hom a = e.hom b := ULift.ext _ _ hdown
  exact ((Iso.hom_inv_id_apply e a).symm.trans
    (congrArg (fun t => e.inv t) hab')).trans (Iso.hom_inv_id_apply e b)

/-- **Stalkwise exactness in degree `0`**: a `0`-form germ killed by `d` is
the germ of a constant, i.e. lies in the image of the augmentation
(`0`-forms with vanishing derivative are locally constant). -/
theorem stalk_exact_deg0 (x : ↑(TopCat.of (Fin 1 → ℂ)))
    (t : ToType ((stalkAt x).obj (formSheafAb 1 0)))
    (ht : (stalkAt x).map (dSheafForms 1 0) t = 0) :
    ∃ z : ToType ((stalkAt x).obj (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))),
      (stalkAt x).map (augment 1) z = t := by
  obtain ⟨U, hxU, g, hg⟩ := germ_jointly_surjective x (formSheafAb 1 0) t
  -- the germ of `dSection g` vanishes
  have h1 : germ x (formSheafAb 1 1) hxU (dSection g) = 0 := by
    have h2 := ConcreteCategory.congr_hom (germ_naturality x (dSheafForms 1 0) hxU) g
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h2
    calc germ x (formSheafAb 1 1) hxU (dSection g)
        = (stalkAt x).map (dSheafForms 1 0) (germ x (formSheafAb 1 0) hxU g) := h2.symm
      _ = (stalkAt x).map (dSheafForms 1 0) t :=
          congrArg (fun u => (stalkAt x).map (dSheafForms 1 0) u) hg
      _ = 0 := ht
  have hzero : germ x (formSheafAb 1 1) hxU 0 = 0 :=
    map_zero (germ x (formSheafAb 1 1) hxU).hom
  obtain ⟨V, hxV, hVU, hres⟩ :=
    (germ_eq_iff x (formSheafAb 1 1) hxU (dSection g) 0).mp (h1.trans hzero.symm)
  have hres0 : (formSheafAb 1 1).obj.map (homOfLE hVU).op (dSection g) = 0 := by
    rw [hres]
    exact map_zero ((formSheafAb 1 1).obj.map (homOfLE hVU).op).hom
  -- a ball inside `V` on which the derivative vanishes pointwise
  obtain ⟨r, hr0, hBV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  have hd0 : ∀ y ∈ ball x r, extDeriv (sectionExtendV g) y = 0 := by
    intro y hy
    exact congrFun (congrArg Subtype.val hres0) ⟨y, hBV hy⟩
  have hgan : AnalyticOnNhd ℂ (sectionExtendV g) (ball x r) :=
    (analyticOnNhd_sectionExtendV g).mono (fun y hy => hVU (hBV hy))
  have hconst := const_of_extDeriv_eq_zero hgan hd0
  have hxball : x ∈ ball x r := mem_ball_self hr0
  set c : ℂ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ (Fin 0)).symm
      (sectionExtendV g x) with hc
  set B : Opens ↑(TopCat.of (Fin 1 → ℂ)) := ⟨ball x r, isOpen_ball⟩ with hB
  have hxB : x ∈ B := hxball
  have hBU : B ≤ U := fun y hy => hVU (hBV hy)
  -- the restriction of `g` to the ball is the constant section at `c`
  have hrestr : (formSheafAb 1 0).obj.map (homOfLE hBU).op g =
      constFormSection 1 (op B) c := by
    refine Subtype.ext (funext fun y => ?_)
    show g.1 ⟨y.1, hBU y.2⟩ = ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) c
    calc g.1 ⟨y.1, hBU y.2⟩ = sectionExtendV g y.1 :=
          (sectionExtendV_apply_of_mem g (hBU y.2)).symm
      _ = sectionExtendV g x := hconst y.1 y.2 x hxball
      _ = ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) c := by
          rw [hc]
          exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ
            (Fin 0)).apply_symm_apply _).symm
  refine ⟨(stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv ⟨c⟩, ?_⟩
  have hstep3 : germ x (formSheafAb 1 0) hxB ((formSheafAb 1 0).obj.map (homOfLE hBU).op g) =
      germ x (formSheafAb 1 0) (hBU hxB) g := by
    have h := ConcreteCategory.congr_hom (germ_res x (formSheafAb 1 0) hBU hxB) g
    rw [CategoryTheory.comp_apply] at h
    exact h
  exact (stalk_augment_stalkConstIso_inv x hxB ⟨c⟩).trans
    ((congrArg (fun s => germ x (formSheafAb 1 0) hxB s) hrestr.symm).trans
      (hstep3.trans hg))

/-- **Stalkwise exactness in degree `1`** (the one-variable holomorphic
Poincaré lemma at germ level): every `1`-form germ is the derivative of a
`0`-form germ. -/
theorem stalk_exact_deg1 (x : ↑(TopCat.of (Fin 1 → ℂ)))
    (s : ToType ((stalkAt x).obj (formSheafAb 1 1))) :
    ∃ t : ToType ((stalkAt x).obj (formSheafAb 1 0)),
      (stalkAt x).map (dSheafForms 1 0) t = s := by
  obtain ⟨U, hxU, f, hf⟩ := germ_jointly_surjective x (formSheafAb 1 1) s
  obtain ⟨r, hr0, hBU⟩ := Metric.isOpen_iff.mp U.isOpen x hxU
  have hFan : AnalyticOnNhd ℂ (sectionExtendV f) (ball x r) :=
    (analyticOnNhd_sectionExtendV f).mono hBU
  obtain ⟨G, hGan, hGd⟩ := exists_primitive_form_pi hFan
  set B : Opens ↑(TopCat.of (Fin 1 → ℂ)) := ⟨ball x r, isOpen_ball⟩ with hB
  have hxB : x ∈ B := mem_ball_self hr0
  have hBU' : B ≤ U := hBU
  -- the primitive as a section of `Ω⁰` over the ball
  have hg0 : AnalyticOnNhd ℂ
      (fun v => ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (G v))
      (ball x r) := by
    intro y hy
    exact (((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin 1 → ℂ) ℂ
        (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap).analyticAt _).comp
      (hGan y hy)
  set g := sectionOfAnalyticOnNhdV (U := B) hg0 with hgdef
  refine ⟨germ x (formSheafAb 1 0) hxB g, ?_⟩
  -- `dSection g` is the restriction of `f` to the ball
  have hd : dSection g = (formSheafAb 1 1).obj.map (homOfLE hBU').op f := by
    refine Subtype.ext (funext fun y => ?_)
    show extDeriv (sectionExtendV g) y.1 = f.1 ⟨y.1, hBU' y.2⟩
    have heq : sectionExtendV g =ᶠ[nhds (y.1 : Fin 1 → ℂ)]
        (fun v => ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (G v)) :=
      Filter.eventuallyEq_of_mem (B.isOpen.mem_nhds y.2)
        (fun z hz => sectionExtendV_apply_of_mem g hz)
    calc extDeriv (sectionExtendV g) y.1
        = extDeriv (fun v =>
            ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin 1 → ℂ) (Fin 0) (G v)) y.1 :=
          heq.extDeriv_eq
      _ = sectionExtendV f y.1 := hGd y.1 y.2
      _ = f.1 ⟨y.1, hBU' y.2⟩ := sectionExtendV_apply_of_mem f (hBU' y.2)
  calc (stalkAt x).map (dSheafForms 1 0) (germ x (formSheafAb 1 0) hxB g)
      = germ x (formSheafAb 1 1) hxB ((dSheafForms 1 0).hom.app (op B) g) := by
        have h := ConcreteCategory.congr_hom (germ_naturality x (dSheafForms 1 0) hxB) g
        rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
        exact h
    _ = germ x (formSheafAb 1 1) hxB ((formSheafAb 1 1).obj.map (homOfLE hBU').op f) :=
        congrArg (fun s => germ x (formSheafAb 1 1) hxB s) hd
    _ = germ x (formSheafAb 1 1) (hBU' hxB) f := by
        have h := ConcreteCategory.congr_hom (germ_res x (formSheafAb 1 1) hBU' hxB) f
        rw [CategoryTheory.comp_apply] at h
        exact h
    _ = s := hf

end StalkLemmas

/-! ## The resolution map and its quasi-isomorphism property -/

section Resolution

/-- **The resolution chain map**: the augmentation of the holomorphic
de Rham complex on the plane, as a chain map over `ℤ` from the single
complex of the constant sheaf `ℂ` in degree `0`.  Its docstring-level
content is only the *map*; that it is a quasi-isomorphism is
`quasiIso_resolutionMap` below. -/
def resolutionMap :
    (single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))) AddCommGrpCat)
        (ComplexShape.up ℤ) 0).obj (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))) ⟶
      holomorphicDeRhamComplexZ 1 :=
  singleZeroToReindexZ (augment 1) (augment_comp_d 1)

theorem resolutionMap_f_zero :
    resolutionMap.f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0
          (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))).hom ≫
        augment 1 ≫ (reindexZXIso (holomorphicDeRhamComplexN 1) 0).inv :=
  singleZeroToReindexZ_f_zero _ _

/-- The stalk of the degree-0 reindexing isomorphism, with its target typed
at `Ω⁰` (an ascribed constant, keeping downstream goals type-correct at
instances transparency — the G-RA9 discipline). -/
def stalkReindex0 (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    (stalkAt x).obj ((holomorphicDeRhamComplexZ 1).X 0) ≅
      (stalkAt x).obj (formSheafAb 1 0) :=
  (stalkAt x).mapIso (reindexZXIso (holomorphicDeRhamComplexN 1) 0)

/-- The stalk of the degree-1 reindexing isomorphism, typed at `Ω¹`. -/
def stalkReindex1 (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    (stalkAt x).obj ((holomorphicDeRhamComplexZ 1).X 1) ≅
      (stalkAt x).obj (formSheafAb 1 1) :=
  (stalkAt x).mapIso (reindexZXIso (holomorphicDeRhamComplexN 1) 1)

/-- The stalk of the degree-0 identification of the single complex, typed at
the constant sheaf. -/
def stalkSingle0 (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    (stalkAt x).obj (((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
          AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
        (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))).X 0) ≅
      (stalkAt x).obj (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))) :=
  (stalkAt x).mapIso (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))))

/-- The stalked differential of the reindexed de Rham complex in degrees
`(0, 1)`, through the ascribed reindexing isomorphisms. -/
theorem stalk_d_zero_one (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (holomorphicDeRhamComplexZ 1)).d 0 1 =
      (stalkReindex0 x).hom ≫ (stalkAt x).map (dSheafForms 1 0) ≫
        (stalkReindex1 x).inv := by
  have hde : (holomorphicDeRhamComplexZ 1).d 0 1 =
      (reindexZXIso (holomorphicDeRhamComplexN 1) 0).hom ≫ dSheafForms 1 0 ≫
        (reindexZXIso (holomorphicDeRhamComplexN 1) 1).inv := by
    have h := reindexZ_d_eq (holomorphicDeRhamComplexN 1) 0 1
    rw [holomorphicDeRhamComplexN_d_zero_one] at h
    exact h
  refine (congrArg (fun f => (stalkAt x).map f) hde).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map
    (reindexZXIso (holomorphicDeRhamComplexN 1) 0).hom ≫ t) ((stalkAt x).map_comp _ _)

/-- The stalked degree-0 component of `resolutionMap`, through the ascribed
isomorphisms. -/
theorem stalk_resolutionMap_f_zero (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map resolutionMap).f 0 =
      (stalkSingle0 x).hom ≫ (stalkAt x).map (augment 1) ≫ (stalkReindex0 x).inv := by
  refine (congrArg (fun f => (stalkAt x).map f) resolutionMap_f_zero).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))).hom ≫ t) ((stalkAt x).map_comp _ _)

/-- **`resolutionMap` is a quasi-isomorphism on every stalk.**  Degree `0`:
injectivity of the augmentation plus local constancy of closed `0`-forms;
degree `1`: the one-variable holomorphic Poincaré lemma; all other degrees:
both complexes vanish. -/
theorem quasiIso_stalk_resolutionMap (x : ↑(TopCat.of (Fin 1 → ℂ))) :
    QuasiIso (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map resolutionMap) := by
  -- zero objects in the stalked complexes
  have hSx : ∀ n : ℤ, n ≠ 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((single (Sheaf (Opens.grothendieckTopology
        (TopCat.of (Fin 1 → ℂ))) AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
          (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))))).X n) := fun n hn =>
    (stalkAt x).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n hn)
  have hTneg : ∀ n : ℤ, n < 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ 1)).X n) := fun n hn =>
    (stalkAt x).map_isZero (isZero_deRhamZ_X_neg n hn)
  have hTbig : ∀ n : ℤ, 2 ≤ n → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ 1)).X n) := fun n hn =>
    (stalkAt x).map_isZero (isZero_deRhamZ_X_two n hn)
  -- exactness at degrees with vanishing middle object
  have hexact : ∀ (W : CochainComplex AddCommGrpCat ℤ) (n : ℤ),
      IsZero (W.X n) → W.ExactAt n := by
    intro W n h
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ h
  -- the stalked differential, applied to elements
  have hd_app : ∀ u, (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (holomorphicDeRhamComplexZ 1)).d 0 1 u =
      (stalkReindex1 x).inv ((stalkAt x).map (dSheafForms 1 0) ((stalkReindex0 x).hom u)) := by
    intro u
    have h := ConcreteCategory.congr_hom (stalk_d_zero_one x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans (CategoryTheory.comp_apply _ _ _))
  -- the stalked degree-0 component, applied to elements
  have hf_app : ∀ u, ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      resolutionMap).f 0) u =
      (stalkReindex0 x).inv ((stalkAt x).map (augment 1) ((stalkSingle0 x).hom u)) := by
    intro u
    have h := ConcreteCategory.congr_hom (stalk_resolutionMap_f_zero x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans (CategoryTheory.comp_apply _ _ _))
  rw [quasiIso_iff]
  intro n
  rcases eq_or_ne n 0 with rfl | h0
  · -- degree 0: `quasiIso_iff_of_zeros`
    rw [quasiIsoAt_iff' (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      resolutionMap) (-1) 0 1
      (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)]
    have hf₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))))).f = 0 :=
      (hSx (-1) (by decide)).eq_of_src _ _
    have hg₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ)))))).g = 0 :=
      (hSx 1 (by decide)).eq_of_tgt _ _
    have hf₂ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (holomorphicDeRhamComplexZ 1))).f = 0 :=
      (hTneg (-1) (by decide)).eq_of_src _ _
    rw [ShortComplex.quasiIso_iff_of_zeros
      ((shortComplexFunctor' _ _ (-1) 0 1).map
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map resolutionMap))
      hf₁ hg₁ hf₂]
    constructor
    · -- exactness: `0`-form germs killed by `d` come from constants
      rw [ShortComplex.ab_exact_iff]
      intro t ht
      -- transport the closedness through the reindexing iso
      have hdt : (stalkAt x).map (dSheafForms 1 0) ((stalkReindex0 x).hom t) = 0 := by
        have h2 : (stalkReindex1 x).inv
            ((stalkAt x).map (dSheafForms 1 0) ((stalkReindex0 x).hom t)) = 0 :=
          (hd_app t).symm.trans ht
        have h3 := congrArg (fun u => (stalkReindex1 x).hom u) h2
        have h4 : (stalkReindex1 x).hom ((stalkReindex1 x).inv
            ((stalkAt x).map (dSheafForms 1 0) ((stalkReindex0 x).hom t))) =
            (stalkAt x).map (dSheafForms 1 0) ((stalkReindex0 x).hom t) :=
          Iso.inv_hom_id_apply (stalkReindex1 x) _
        have h5 : (stalkReindex1 x).hom (0 : ToType ((stalkAt x).obj
            ((holomorphicDeRhamComplexZ 1).X 1))) = 0 :=
          map_zero (stalkReindex1 x).hom.hom
        exact h4.symm.trans (h3.trans h5)
      obtain ⟨z', hz'⟩ := stalk_exact_deg0 x ((stalkReindex0 x).hom t) hdt
      refine ⟨(stalkSingle0 x).inv z', ?_⟩
      exact (hf_app ((stalkSingle0 x).inv z')).trans
        ((congrArg (fun u => (stalkReindex0 x).inv ((stalkAt x).map (augment 1) u))
          (Iso.inv_hom_id_apply (stalkSingle0 x) z')).trans
        ((congrArg (fun u => (stalkReindex0 x).inv u) hz').trans
          (Iso.hom_inv_id_apply (stalkReindex0 x) t)))
    · -- injectivity of the stalked degree-0 component
      show Mono ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        resolutionMap).f 0)
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have h1 : (stalkReindex0 x).inv
          ((stalkAt x).map (augment 1) ((stalkSingle0 x).hom a)) =
          (stalkReindex0 x).inv
          ((stalkAt x).map (augment 1) ((stalkSingle0 x).hom b)) :=
        (hf_app a).symm.trans (hab.trans (hf_app b))
      have h2 : (stalkAt x).map (augment 1) ((stalkSingle0 x).hom a) =
          (stalkAt x).map (augment 1) ((stalkSingle0 x).hom b) :=
        (Iso.inv_hom_id_apply (stalkReindex0 x) _).symm.trans
          ((congrArg (fun u => (stalkReindex0 x).hom u) h1).trans
            (Iso.inv_hom_id_apply (stalkReindex0 x) _))
      have h3 : (stalkSingle0 x).hom a = (stalkSingle0 x).hom b :=
        stalk_augment_injective x h2
      exact (Iso.hom_inv_id_apply (stalkSingle0 x) a).symm.trans
        ((congrArg (fun u => (stalkSingle0 x).inv u) h3).trans
          (Iso.hom_inv_id_apply (stalkSingle0 x) b))
  rcases eq_or_ne n 1 with rfl | h1
  · -- degree 1: the Poincaré lemma
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map resolutionMap) 1 (hexact _ _ (hSx 1 (by decide)))]
    rw [HomologicalComplex.exactAt_iff' (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ 1)) 0 1 2
      (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)]
    rw [ShortComplex.ab_exact_iff]
    intro s _
    obtain ⟨t', ht'⟩ := stalk_exact_deg1 x ((stalkReindex1 x).hom s)
    refine ⟨(stalkReindex0 x).inv t', ?_⟩
    exact (hd_app ((stalkReindex0 x).inv t')).trans
      ((congrArg (fun u => (stalkReindex1 x).inv ((stalkAt x).map (dSheafForms 1 0) u))
        (Iso.inv_hom_id_apply (stalkReindex0 x) t')).trans
      ((congrArg (fun u => (stalkReindex1 x).inv u) ht').trans
        (Iso.hom_inv_id_apply (stalkReindex1 x) s)))
  · -- all other degrees: both stalked complexes are exact (zero middle)
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map resolutionMap) n (hexact _ _ (hSx n h0))]
    rcases (show n < 0 ∨ 2 ≤ n by lia) with hneg | h2
    · exact hexact _ _ (hTneg n hneg)
    · exact hexact _ _ (hTbig n h2)

/-- **The resolution statement, one complex variable**: the augmentation
`ℂ_const[0] ⟶ Ω^•_an` on the complex plane is a quasi-isomorphism — the
constant sheaf `ℂ` is resolved by the holomorphic de Rham complex.  Proof:
quasi-isomorphisms of complexes of abelian sheaves are detected on stalks
(`HodgePilot.StalkDetect.quasiIso_of_stalkwise_quasiIso`, from Riou's
conservative family of points), and on each stalk this is
`quasiIso_stalk_resolutionMap` (the one-variable holomorphic Poincaré
lemma). -/
instance quasiIso_resolutionMap : QuasiIso resolutionMap :=
  quasiIso_of_stalkwise_quasiIso resolutionMap
    (fun x => quasiIso_stalk_resolutionMap x)

end Resolution

/-! ## RA4: sheaf cohomology of `ℂ` is computed by the holomorphic de Rham
complex -/

section Assembly

/-- **Sheaf cohomology of the constant sheaf `ℂ` on the complex plane is
computed by the hypercohomology of the holomorphic de Rham complex**:
`H^m(ℂ, ℂ) ≃+ ℍ^m(ℂ, Ω^•_an)` — the `n = 1` resolution flag.  The
composite of `HodgePilot.Hyper.sheafHyperHSingleEquiv` (sheaf cohomology
*is* hypercohomology of the single complex, via Riou's `Ext`) with
quasi-isomorphism invariance of hypercohomology along `resolutionMap`.
Both sides are analytic-side sheaf-theoretic objects on the same space; no
comparison with any algebraic or singular theory is stated or implied. -/
def analyticDeRhamEquiv (m : ℕ) :
    Betti.bettiC (TopCat.of (Fin 1 → ℂ)) m ≃+
      spaceHyperH (TopCat.of (Fin 1 → ℂ))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))))
        (holomorphicDeRhamComplexZ 1) (m : ℤ) :=
  (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
      (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))) m).trans
    (sheafHyperHEquivOfQuasiIso (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
      (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))))
      resolutionMap (m : ℤ))

/-- The forward map of `analyticDeRhamEquiv` is the hypercohomology
functoriality along `resolutionMap`, composed with the single-complex
bridge (definitional). -/
theorem analyticDeRhamEquiv_apply (m : ℕ)
    (z : Betti.bettiC (TopCat.of (Fin 1 → ℂ)) m) :
    analyticDeRhamEquiv m z =
      sheafHyperHMap (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ))))
        resolutionMap (m : ℤ)
        (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (Fin 1 → ℂ)))
          (Betti.bettiSheafC (TopCat.of (Fin 1 → ℂ))) m z) :=
  rfl

end Assembly

end HodgePilot.DiscResolution
