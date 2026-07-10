import HodgePilot.DiscResolution
import HodgePilot.PolydiscPoincare
import HodgePilot.JunctionForms

/-! # The resolution on the model space: the constant sheaf `ℂ` on `ℂⁿ` is
# resolved by the holomorphic de Rham complex, in every dimension

SCV campaign stage 4, consuming stage 3 (`HodgePilot.PolydiscPoincare`) and
generalizing the one-variable resolution of `HodgePilot.DiscResolution` to
every dimension `n`, at the pinned Mathlib, on the model space `Fin n → ℂ`:

* `stalk_augment_injective`, `stalk_exact_deg0`, `stalk_exact_pos` — the
  **stalkwise exactness of the augmented holomorphic de Rham complex on
  `ℂⁿ`, at every point, in every degree, for every `n`**: the augmentation
  from the constant stalk is injective; a `0`-form germ killed by `d` is the
  germ of a constant (`PolydiscPoincare.const_of_extDeriv_eq_zero_ball`,
  all dimensions); and every closed `(p+1)`-form germ is `d` of a `p`-form
  germ — the polydisc holomorphic Poincaré lemma of stage 3
  (`PolydiscPoincare.exists_primitive_form_ball`) at germ level.  The
  positive-degree lemma is **degree-uniform** (the radial contraction of
  stage 3 covers every positive degree at once), so the `Λ^p = 0`
  termination input anticipated by the stage-3 interface note is not needed.
* `resolutionMap n` — the augmentation `ℂ_const[0] ⟶ Ω^•_an` on `ℂⁿ` as a
  chain map over `ℤ` (the degree-0 single-complex device of
  `HodgePilot.DiscResolution`, fed with `StalkDetect.augment n`).
* `quasiIso_resolutionMap n` — **the resolution statement on the model
  space, every dimension**: `resolutionMap n` is a quasi-isomorphism — the
  constant sheaf `ℂ` on `ℂⁿ` is resolved by the holomorphic de Rham
  complex.  Proof: quasi-isomorphisms of complexes of abelian sheaves are
  detected on stalks (`StalkDetect.quasiIso_of_stalkwise_quasiIso`, Riou's
  conservative family of points), and on each stalk this is the stalkwise
  exactness above.
* `analyticDeRhamEquiv n m` — **sheaf cohomology of the constant sheaf `ℂ`
  on `ℂⁿ` is computed by the hypercohomology of the holomorphic de Rham
  complex**: `H^m(ℂⁿ, ℂ) ≃+ ℍ^m(ℂⁿ, Ω^•_an)`, as in the one-variable
  assembly of `DiscResolution` (single-complex bridge, then
  quasi-isomorphism invariance along `resolutionMap n`).
* `analyticResolutionInput n` / `junctionFormsToBetti N m` — **the
  packaged e-input and its consumption**: `analyticResolutionInput n` is
  `resolutionMap n` retyped on the nose at the hypothesis shape of
  `JunctionForms.junctionFormsToBettiOfInput` (with its `QuasiIso`
  instance), and `junctionFormsToBetti` is that junction leg instantiated
  at it — the composite additive map
  `ℍ^m(|Spec ℂ[x₁,…,x_N]|_Zar, Ω^•_{A/ℂ}-const) →+ H^m(ℂᴺ, ℂ)`
  now unconditional: the named analytic input that
  `HodgePilot.JunctionForms` hypothesized is here **constructed** at
  model-space scope.

## Claim discipline

This file entitles exactly: *the constant sheaf `ℂ` on the model space
`Fin n → ℂ` (i.e. on `ℂⁿ`, for every `n`) is resolved by the holomorphic
de Rham complex, via the stage-3 holomorphic Poincaré lemma on balls in
`ℂⁿ`; therefore sheaf cohomology of the constant sheaf `ℂ` on `ℂⁿ` is
computed by the hypercohomology of the holomorphic de Rham complex, and the
junction leg of `HodgePilot.JunctionForms` reaches `H^m(ℂᴺ, ℂ)`
unconditionally.*  The resolution is proven **on the model space `ℂⁿ` and
nowhere broader**: no statement is made or implied on the analytification
of any variety, on any proper or affine scheme, or on any space other than
`ℂⁿ` itself.  **No comparison of any kind with any algebraic or singular
theory is stated, proved, claimed, or implied**: both sides of
`analyticDeRhamEquiv` are analytic-side sheaf-theoretic objects on the same
space; `junctionFormsToBetti` is a *constructed additive map* between
constructed (hyper)cohomology groups — **no claim is made anywhere that it
is an isomorphism**; "Betti" names sheaf cohomology of the constant abelian
sheaf of `HodgePilot.Betti` and nothing else — no singular cohomology
appears.  The holomorphic Poincaré lemma consumed here is stage 3's, on
balls in `ℂⁿ` (joint analyticity hypotheses), exactly as stated there.

## Credits

The points-of-sites machinery and the `Ext`/derived-category framework
consumed through `HodgePilot.StalkDetect` and `HodgePilot.Hyper` are by
Joël Riou; the differential-forms layer (`extDeriv`, `curryLeft`) is
Mathlib's 2025 normed-space forms layer (Kudryashov–Lindauer–Wieser); the
several-variables Poincaré inputs are `HodgePilot.PolydiscPoincare`
(stage 3, radial contraction) on the stage-2 polydisc Cauchy theory; the
proof pattern and the degree-0 single-complex device are
`HodgePilot.DiscResolution` (one variable); the junction consumer is
`HodgePilot.JunctionForms` on `HodgePilot.Junction`.
-/

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot.PolydiscResolution

open HodgePilot.Hyper HodgePilot.StalkDetect

/-! ## Stalkwise exactness of the augmented complex on `ℂⁿ`

At every point `x` of `ℂⁿ`, at germ level: the map from the constant stalk
is injective; its image is exactly the kernel of `d` on `0`-form germs; and
every closed `(p+1)`-form germ has a primitive `p`-form germ.  These are the
dimension-generic ports of the one-variable stalk lemmas of
`HodgePilot.DiscResolution`, with the analysis inputs replaced by the
stage-3 several-variables statements of `HodgePilot.PolydiscPoincare`. -/

section StalkLemmas

open Metric

/-- Computation of the stalk of the augmentation on the constant stalk: the
image of a coefficient `c` under `stalkConstIso⁻¹` followed by the stalk of
`augment n` is the germ of the constant `0`-form section with value `c`
(over any open neighbourhood of `x`; dimension-generic port of the
one-variable computation in `HodgePilot.DiscResolution`). -/
theorem stalk_augment_stalkConstIso_inv (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ)))
    {U : Opens ↑(TopCat.of (Fin n → ℂ))} (hx : x ∈ U) (c : ULift.{0} ℂ) :
    (stalkAt x).map (augment n)
        ((stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv c) =
      germ x (formSheafAb n 0) hx (constFormSection n (op U) c.down) := by
  -- the iso-inverse is the germ of a `toSheafify` section
  have h0 : germ x (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) hx
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
        ((Functor.const (Opens ↑(TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c) =
      (stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv c := by
    have h := ConcreteCategory.congr_hom
      (toSheafify_comp_germ x (AddCommGrpCat.of (ULift.{0} ℂ)) hx) c
    rw [CategoryTheory.comp_apply] at h
    exact h
  -- naturality of germs along the augmentation
  have h1 := ConcreteCategory.congr_hom (germ_naturality x (augment n) hx)
    ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      ((Functor.const (Opens ↑(TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h1
  -- the augmentation of a constant is the constant `0`-form section
  have h2 : (augment n).hom.app (op U)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
        ((Functor.const (Opens ↑(TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) c) =
      constFormSection n (op U) c.down := by
    have hnat := NatTrans.congr_app (toSheafify_comp_augment n) (op U)
    rw [NatTrans.comp_app] at hnat
    have h := ConcreteCategory.congr_hom hnat c
    rw [CategoryTheory.comp_apply] at h
    exact h
  exact (congrArg (fun t => (stalkAt x).map (augment n) t) h0.symm).trans
    (h1.trans (congrArg (fun t => germ x (formSheafAb n 0) hx t) h2))

/-- **Injectivity of the augmentation on stalks, every dimension**: a
coefficient with zero germ is zero (the germ of a nonzero constant is
nonzero). -/
theorem stalk_augment_injective (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    Function.Injective ((stalkAt x).map (augment n)) := by
  intro a b hab
  have htop : x ∈ (⊤ : Opens ↑(TopCat.of (Fin n → ℂ))) := trivial
  set e := stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ)) with he
  -- the germs of the two constant sections agree
  have hcd : germ x (formSheafAb n 0) htop (constFormSection n (op ⊤) (e.hom a).down) =
      germ x (formSheafAb n 0) htop (constFormSection n (op ⊤) (e.hom b).down) := by
    calc germ x (formSheafAb n 0) htop (constFormSection n (op ⊤) (e.hom a).down)
        = (stalkAt x).map (augment n) (e.inv (e.hom a)) :=
          (stalk_augment_stalkConstIso_inv n x htop (e.hom a)).symm
      _ = (stalkAt x).map (augment n) a :=
          congrArg (fun t => (stalkAt x).map (augment n) t) (Iso.hom_inv_id_apply e a)
      _ = (stalkAt x).map (augment n) b := hab
      _ = (stalkAt x).map (augment n) (e.inv (e.hom b)) :=
          (congrArg (fun t => (stalkAt x).map (augment n) t) (Iso.hom_inv_id_apply e b)).symm
      _ = germ x (formSheafAb n 0) htop (constFormSection n (op ⊤) (e.hom b).down) :=
          stalk_augment_stalkConstIso_inv n x htop (e.hom b)
  -- hence the constants agree on a smaller open, hence at `x`
  obtain ⟨V, hxV, hVU, hres⟩ := (germ_eq_iff x (formSheafAb n 0) htop _ _).mp hcd
  have heval : ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) (e.hom a).down =
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) (e.hom b).down :=
    congrFun (congrArg Subtype.val hres) ⟨x, hxV⟩
  have hdown : (e.hom a).down = (e.hom b).down := by
    have h1 : (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) (e.hom a).down) =
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) (e.hom b).down) :=
      congrArg (fun φ => (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ
        (Fin 0)).symm φ) heval
    exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom a).down).symm.trans
      (h1.trans ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom b).down))
  have hab' : e.hom a = e.hom b := ULift.ext _ _ hdown
  exact ((Iso.hom_inv_id_apply e a).symm.trans
    (congrArg (fun t => e.inv t) hab')).trans (Iso.hom_inv_id_apply e b)

/-- **Stalkwise exactness in degree `0`, every dimension**: a `0`-form germ
killed by `d` is the germ of a constant, i.e. lies in the image of the
augmentation — `0`-forms on `ℂⁿ` with vanishing exterior derivative are
locally constant (`PolydiscPoincare.const_of_extDeriv_eq_zero_ball`). -/
theorem stalk_exact_deg0 (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ)))
    (t : ToType ((stalkAt x).obj (formSheafAb n 0)))
    (ht : (stalkAt x).map (dSheafForms n 0) t = 0) :
    ∃ z : ToType ((stalkAt x).obj (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))),
      (stalkAt x).map (augment n) z = t := by
  obtain ⟨U, hxU, g, hg⟩ := germ_jointly_surjective x (formSheafAb n 0) t
  -- the germ of `dSection g` vanishes
  have h1 : germ x (formSheafAb n 1) hxU (dSection g) = 0 := by
    have h2 := ConcreteCategory.congr_hom (germ_naturality x (dSheafForms n 0) hxU) g
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h2
    calc germ x (formSheafAb n 1) hxU (dSection g)
        = (stalkAt x).map (dSheafForms n 0) (germ x (formSheafAb n 0) hxU g) := h2.symm
      _ = (stalkAt x).map (dSheafForms n 0) t :=
          congrArg (fun u => (stalkAt x).map (dSheafForms n 0) u) hg
      _ = 0 := ht
  have hzero : germ x (formSheafAb n 1) hxU 0 = 0 :=
    map_zero (germ x (formSheafAb n 1) hxU).hom
  obtain ⟨V, hxV, hVU, hres⟩ :=
    (germ_eq_iff x (formSheafAb n 1) hxU (dSection g) 0).mp (h1.trans hzero.symm)
  have hres0 : (formSheafAb n 1).obj.map (homOfLE hVU).op (dSection g) = 0 := by
    rw [hres]
    exact map_zero ((formSheafAb n 1).obj.map (homOfLE hVU).op).hom
  -- a ball inside `V` on which the derivative vanishes pointwise
  obtain ⟨r, hr0, hBV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  have hd0 : ∀ y ∈ ball x r, extDeriv (sectionExtendV g) y = 0 := by
    intro y hy
    exact congrFun (congrArg Subtype.val hres0) ⟨y, hBV hy⟩
  have hgan : AnalyticOnNhd ℂ (sectionExtendV g) (ball x r) :=
    (analyticOnNhd_sectionExtendV g).mono (fun y hy => hVU (hBV hy))
  have hconst := PolydiscPoincare.const_of_extDeriv_eq_zero_ball hgan hd0
  have hxball : x ∈ ball x r := mem_ball_self hr0
  set c : ℂ :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ (Fin 0)).symm
      (sectionExtendV g x) with hc
  set B : Opens ↑(TopCat.of (Fin n → ℂ)) := ⟨ball x r, isOpen_ball⟩
  have hxB : x ∈ B := hxball
  have hBU : B ≤ U := fun y hy => hVU (hBV hy)
  -- the restriction of `g` to the ball is the constant section at `c`
  have hrestr : (formSheafAb n 0).obj.map (homOfLE hBU).op g =
      constFormSection n (op B) c := by
    refine Subtype.ext (funext fun y => ?_)
    show g.1 ⟨y.1, hBU y.2⟩ =
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) c
    calc g.1 ⟨y.1, hBU y.2⟩ = sectionExtendV g y.1 :=
          (sectionExtendV_apply_of_mem g (hBU y.2)).symm
      _ = sectionExtendV g x := hconst y.1 y.2 x hxball
      _ = ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) c := by
          rw [hc]
          exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin n → ℂ) ℂ
            (Fin 0)).apply_symm_apply _).symm
  refine ⟨(stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv ⟨c⟩, ?_⟩
  have hstep3 : germ x (formSheafAb n 0) hxB
      ((formSheafAb n 0).obj.map (homOfLE hBU).op g) =
      germ x (formSheafAb n 0) (hBU hxB) g := by
    have h := ConcreteCategory.congr_hom (germ_res x (formSheafAb n 0) hBU hxB) g
    rw [CategoryTheory.comp_apply] at h
    exact h
  exact (stalk_augment_stalkConstIso_inv n x hxB ⟨c⟩).trans
    ((congrArg (fun s => germ x (formSheafAb n 0) hxB s) hrestr.symm).trans
      (hstep3.trans hg))

/-- **Stalkwise exactness in every positive degree, every dimension** (the
polydisc holomorphic Poincaré lemma of `HodgePilot.PolydiscPoincare` at germ
level, on `ℂⁿ`): every `(p+1)`-form germ killed by `d` is the derivative of
a `p`-form germ.  Degree-uniform: no case split on `p` against `n` is
needed, because the stage-3 radial contraction produces primitives in every
positive degree at once. -/
theorem stalk_exact_pos (n p : ℕ) (x : ↑(TopCat.of (Fin n → ℂ)))
    (s : ToType ((stalkAt x).obj (formSheafAb n (p + 1))))
    (hs : (stalkAt x).map (dSheafForms n (p + 1)) s = 0) :
    ∃ t : ToType ((stalkAt x).obj (formSheafAb n p)),
      (stalkAt x).map (dSheafForms n p) t = s := by
  obtain ⟨U, hxU, f, hf⟩ := germ_jointly_surjective x (formSheafAb n (p + 1)) s
  -- the germ of `dSection f` vanishes
  have h1 : germ x (formSheafAb n (p + 2)) hxU (dSection f) = 0 := by
    have h2 := ConcreteCategory.congr_hom (germ_naturality x (dSheafForms n (p + 1)) hxU) f
    rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h2
    calc germ x (formSheafAb n (p + 2)) hxU (dSection f)
        = (stalkAt x).map (dSheafForms n (p + 1))
            (germ x (formSheafAb n (p + 1)) hxU f) := h2.symm
      _ = (stalkAt x).map (dSheafForms n (p + 1)) s :=
          congrArg (fun u => (stalkAt x).map (dSheafForms n (p + 1)) u) hf
      _ = 0 := hs
  have hzero : germ x (formSheafAb n (p + 2)) hxU 0 = 0 :=
    map_zero (germ x (formSheafAb n (p + 2)) hxU).hom
  obtain ⟨V, hxV, hVU, hres⟩ :=
    (germ_eq_iff x (formSheafAb n (p + 2)) hxU (dSection f) 0).mp (h1.trans hzero.symm)
  have hres0 : (formSheafAb n (p + 2)).obj.map (homOfLE hVU).op (dSection f) = 0 := by
    rw [hres]
    exact map_zero ((formSheafAb n (p + 2)).obj.map (homOfLE hVU).op).hom
  -- a ball inside `V` on which `sectionExtendV f` is closed
  obtain ⟨r, hr0, hBV⟩ := Metric.isOpen_iff.mp V.isOpen x hxV
  have hd0 : ∀ y ∈ ball x r, extDeriv (sectionExtendV f) y = 0 := by
    intro y hy
    exact congrFun (congrArg Subtype.val hres0) ⟨y, hBV hy⟩
  have hfan : AnalyticOnNhd ℂ (sectionExtendV f) (ball x r) :=
    (analyticOnNhd_sectionExtendV f).mono (fun y hy => hVU (hBV hy))
  -- the stage-3 primitive on the ball
  obtain ⟨η, hηan, hηd⟩ := PolydiscPoincare.exists_primitive_form_ball hfan hd0
  set B : Opens ↑(TopCat.of (Fin n → ℂ)) := ⟨ball x r, isOpen_ball⟩
  have hxB : x ∈ B := mem_ball_self hr0
  have hBU : B ≤ U := fun y hy => hVU (hBV hy)
  -- the primitive as a section of `Ω^p` over the ball
  set g := sectionOfAnalyticOnNhdV (U := B) hηan with hgdef
  refine ⟨germ x (formSheafAb n p) hxB g, ?_⟩
  -- `dSection g` is the restriction of `f` to the ball
  have hd : dSection g = (formSheafAb n (p + 1)).obj.map (homOfLE hBU).op f := by
    refine Subtype.ext (funext fun y => ?_)
    show extDeriv (sectionExtendV g) y.1 = f.1 ⟨y.1, hBU y.2⟩
    have heq : sectionExtendV g =ᶠ[nhds (y.1 : Fin n → ℂ)] η :=
      Filter.eventuallyEq_of_mem (B.isOpen.mem_nhds y.2)
        (fun z hz => sectionExtendV_apply_of_mem g hz)
    calc extDeriv (sectionExtendV g) y.1 = extDeriv η y.1 := heq.extDeriv_eq
      _ = sectionExtendV f y.1 := hηd y.1 y.2
      _ = f.1 ⟨y.1, hBU y.2⟩ := sectionExtendV_apply_of_mem f (hBU y.2)
  calc (stalkAt x).map (dSheafForms n p) (germ x (formSheafAb n p) hxB g)
      = germ x (formSheafAb n (p + 1)) hxB ((dSheafForms n p).hom.app (op B) g) := by
        have h := ConcreteCategory.congr_hom (germ_naturality x (dSheafForms n p) hxB) g
        rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h
        exact h
    _ = germ x (formSheafAb n (p + 1)) hxB
          ((formSheafAb n (p + 1)).obj.map (homOfLE hBU).op f) :=
        congrArg (fun u => germ x (formSheafAb n (p + 1)) hxB u) hd
    _ = germ x (formSheafAb n (p + 1)) (hBU hxB) f := by
        have h := ConcreteCategory.congr_hom (germ_res x (formSheafAb n (p + 1)) hBU hxB) f
        rw [CategoryTheory.comp_apply] at h
        exact h
    _ = s := hf

end StalkLemmas

/-! ## The resolution map and its quasi-isomorphism property, every dimension -/

section Resolution

/-- **The resolution chain map on `ℂⁿ`**: the augmentation of the holomorphic
de Rham complex on the model space `Fin n → ℂ`, as a chain map over `ℤ` from
the single complex of the constant sheaf `ℂ` in degree `0` (via the degree-0
single-complex device of `HodgePilot.DiscResolution`).  Its content here is
only the *map*; that it is a quasi-isomorphism is `quasiIso_resolutionMap`
below. -/
def resolutionMap (n : ℕ) :
    (single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))) AddCommGrpCat)
        (ComplexShape.up ℤ) 0).obj (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) ⟶
      holomorphicDeRhamComplexZ n :=
  DiscResolution.singleZeroToReindexZ (augment n) (augment_comp_d n)

theorem resolutionMap_f_zero (n : ℕ) :
    (resolutionMap n).f 0 =
      (singleObjXSelf (ComplexShape.up ℤ) 0
          (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))).hom ≫
        augment n ≫ (reindexZXIso (holomorphicDeRhamComplexN n) 0).inv :=
  DiscResolution.singleZeroToReindexZ_f_zero _ _

/-- The stalk of the degree-`p` reindexing isomorphism, with its target typed
at `Ω^p` (an ascribed constant, keeping downstream goals type-correct at
instances transparency — the G-RA9 discipline of
`HodgePilot.DiscResolution`, now at a generic degree). -/
def stalkReindex (n p : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    (stalkAt x).obj ((holomorphicDeRhamComplexZ n).X (p : ℤ)) ≅
      (stalkAt x).obj (formSheafAb n p) :=
  (stalkAt x).mapIso (reindexZXIso (holomorphicDeRhamComplexN n) p)

/-- The stalk of the degree-0 identification of the single complex, typed at
the constant sheaf. -/
def stalkSingle0 (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    (stalkAt x).obj (((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
          AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
        (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))).X 0) ≅
      (stalkAt x).obj (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) :=
  (stalkAt x).mapIso (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))))

/-- The stalked differential of the reindexed de Rham complex in degrees
`(p, p+1)`, through the ascribed reindexing isomorphisms. -/
theorem stalk_d (n p : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (holomorphicDeRhamComplexZ n)).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (stalkReindex n p x).hom ≫ (stalkAt x).map (dSheafForms n p) ≫
        (stalkReindex n (p + 1) x).inv := by
  have hde : (holomorphicDeRhamComplexZ n).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (reindexZXIso (holomorphicDeRhamComplexN n) p).hom ≫ dSheafForms n p ≫
        (reindexZXIso (holomorphicDeRhamComplexN n) (p + 1)).inv := by
    have h := reindexZ_d_eq (holomorphicDeRhamComplexN n) p (p + 1)
    rw [holomorphicDeRhamComplexN_d] at h
    exact h
  refine (congrArg (fun f => (stalkAt x).map f) hde).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map
    (reindexZXIso (holomorphicDeRhamComplexN n) p).hom ≫ t) ((stalkAt x).map_comp _ _)

/-- The stalked degree-0 component of `resolutionMap n`, through the ascribed
isomorphisms. -/
theorem stalk_resolutionMap_f_zero (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionMap n)).f 0 =
      (stalkSingle0 n x).hom ≫ (stalkAt x).map (augment n) ≫ (stalkReindex n 0 x).inv := by
  refine (congrArg (fun f => (stalkAt x).map f) (resolutionMap_f_zero n)).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))).hom ≫ t) ((stalkAt x).map_comp _ _)

/-- **`resolutionMap n` is a quasi-isomorphism on every stalk.**  Degree `0`:
injectivity of the augmentation plus local constancy of closed `0`-forms;
positive degrees: the polydisc holomorphic Poincaré lemma of stage 3 at germ
level (`stalk_exact_pos`, degree-uniform); negative degrees: both complexes
vanish. -/
theorem quasiIso_stalk_resolutionMap (n : ℕ) (x : ↑(TopCat.of (Fin n → ℂ))) :
    QuasiIso (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (resolutionMap n)) := by
  -- zero objects in the stalked complexes
  have hSx : ∀ m : ℤ, m ≠ 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((single (Sheaf (Opens.grothendieckTopology
        (TopCat.of (Fin n → ℂ))) AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
          (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))))).X m) := fun m hm =>
    (stalkAt x).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ m hm)
  have hTneg : ∀ m : ℤ, m < 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ n)).X m) := fun m hm =>
    (stalkAt x).map_isZero (isZero_reindexZ_X (holomorphicDeRhamComplexN n) m hm)
  -- exactness at degrees with vanishing middle object
  have hexact : ∀ (W : CochainComplex AddCommGrpCat ℤ) (m : ℤ),
      IsZero (W.X m) → W.ExactAt m := by
    intro W m h
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ h
  -- the stalked differential, applied to elements
  have hd_app : ∀ (p : ℕ) (u : ToType ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ n)).X (p : ℤ))),
      (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (holomorphicDeRhamComplexZ n)).d (p : ℤ) ((p + 1 : ℕ) : ℤ) u =
      (stalkReindex n (p + 1) x).inv
        ((stalkAt x).map (dSheafForms n p) ((stalkReindex n p x).hom u)) := by
    intro p u
    have h := ConcreteCategory.congr_hom (stalk_d n p x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans (CategoryTheory.comp_apply _ _ _))
  -- the stalked degree-0 component, applied to elements
  have hf_app : ∀ u, ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (resolutionMap n)).f 0) u =
      (stalkReindex n 0 x).inv ((stalkAt x).map (augment n) ((stalkSingle0 n x).hom u)) := by
    intro u
    have h := ConcreteCategory.congr_hom (stalk_resolutionMap_f_zero n x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans (CategoryTheory.comp_apply _ _ _))
  rw [quasiIso_iff]
  intro m
  rcases eq_or_ne m 0 with rfl | h0
  · -- degree 0: `quasiIso_iff_of_zeros`
    rw [quasiIsoAt_iff' (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (resolutionMap n)) (-1) 0 1
      (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)]
    have hf₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))))).f = 0 :=
      (hSx (-1) (by decide)).eq_of_src _ _
    have hg₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (Fin n → ℂ)))))).g = 0 :=
      (hSx 1 (by decide)).eq_of_tgt _ _
    have hf₂ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (holomorphicDeRhamComplexZ n))).f = 0 :=
      (hTneg (-1) (by decide)).eq_of_src _ _
    rw [ShortComplex.quasiIso_iff_of_zeros
      ((shortComplexFunctor' _ _ (-1) 0 1).map
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map (resolutionMap n)))
      hf₁ hg₁ hf₂]
    constructor
    · -- exactness: `0`-form germs killed by `d` come from constants
      rw [ShortComplex.ab_exact_iff]
      intro t ht
      -- transport the closedness through the reindexing iso
      have hdt : (stalkAt x).map (dSheafForms n 0) ((stalkReindex n 0 x).hom t) = 0 := by
        have h2 : (stalkReindex n 1 x).inv
            ((stalkAt x).map (dSheafForms n 0) ((stalkReindex n 0 x).hom t)) = 0 :=
          (hd_app 0 t).symm.trans ht
        have h3 := congrArg (fun u => (stalkReindex n 1 x).hom u) h2
        have h4 : (stalkReindex n 1 x).hom ((stalkReindex n 1 x).inv
            ((stalkAt x).map (dSheafForms n 0) ((stalkReindex n 0 x).hom t))) =
            (stalkAt x).map (dSheafForms n 0) ((stalkReindex n 0 x).hom t) :=
          Iso.inv_hom_id_apply (stalkReindex n 1 x) _
        have h5 : (stalkReindex n 1 x).hom (0 : ToType ((stalkAt x).obj
            ((holomorphicDeRhamComplexZ n).X ((1 : ℕ) : ℤ)))) = 0 :=
          map_zero (stalkReindex n 1 x).hom.hom
        exact h4.symm.trans (h3.trans h5)
      obtain ⟨z', hz'⟩ := stalk_exact_deg0 n x ((stalkReindex n 0 x).hom t) hdt
      refine ⟨(stalkSingle0 n x).inv z', ?_⟩
      exact (hf_app ((stalkSingle0 n x).inv z')).trans
        ((congrArg (fun u => (stalkReindex n 0 x).inv ((stalkAt x).map (augment n) u))
          (Iso.inv_hom_id_apply (stalkSingle0 n x) z')).trans
        ((congrArg (fun u => (stalkReindex n 0 x).inv u) hz').trans
          (Iso.hom_inv_id_apply (stalkReindex n 0 x) t)))
    · -- injectivity of the stalked degree-0 component
      show Mono ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (resolutionMap n)).f 0)
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have h1 : (stalkReindex n 0 x).inv
          ((stalkAt x).map (augment n) ((stalkSingle0 n x).hom a)) =
          (stalkReindex n 0 x).inv
          ((stalkAt x).map (augment n) ((stalkSingle0 n x).hom b)) :=
        (hf_app a).symm.trans (hab.trans (hf_app b))
      have h2 : (stalkAt x).map (augment n) ((stalkSingle0 n x).hom a) =
          (stalkAt x).map (augment n) ((stalkSingle0 n x).hom b) :=
        (Iso.inv_hom_id_apply (stalkReindex n 0 x) _).symm.trans
          ((congrArg (fun u => (stalkReindex n 0 x).hom u) h1).trans
            (Iso.inv_hom_id_apply (stalkReindex n 0 x) _))
      have h3 : (stalkSingle0 n x).hom a = (stalkSingle0 n x).hom b :=
        stalk_augment_injective n x h2
      exact (Iso.hom_inv_id_apply (stalkSingle0 n x) a).symm.trans
        ((congrArg (fun u => (stalkSingle0 n x).inv u) h3).trans
          (Iso.hom_inv_id_apply (stalkSingle0 n x) b))
  rcases (show m < 0 ∨ 0 ≤ m by lia) with hneg | hpos
  · -- negative degrees: both stalked complexes are exact (zero middle)
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (resolutionMap n)) m (hexact _ _ (hSx m h0))]
    exact hexact _ _ (hTneg m hneg)
  · -- positive degrees: the polydisc Poincaré lemma at germ level
    obtain ⟨p', rfl⟩ : ∃ p' : ℕ, m = (p' : ℤ) :=
      ⟨m.toNat, (Int.toNat_of_nonneg hpos).symm⟩
    have hp'0 : p' ≠ 0 := by exact_mod_cast h0
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, p' = p + 1 := ⟨p' - 1, by lia⟩
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (resolutionMap n)) ((p + 1 : ℕ) : ℤ)
      (hexact _ _ (hSx ((p + 1 : ℕ) : ℤ) h0))]
    rw [HomologicalComplex.exactAt_iff' (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ n)) ((p : ℕ) : ℤ)
      ((p + 1 : ℕ) : ℤ) ((p + 2 : ℕ) : ℤ)
      (by rw [CochainComplex.prev]; push_cast; ring)
      (by rw [CochainComplex.next]; push_cast; ring)]
    rw [ShortComplex.ab_exact_iff]
    intro s hs
    -- transport the closedness through the reindexing iso
    have hds : (stalkAt x).map (dSheafForms n (p + 1))
        ((stalkReindex n (p + 1) x).hom s) = 0 := by
      have h2 : (stalkReindex n (p + 2) x).inv
          ((stalkAt x).map (dSheafForms n (p + 1)) ((stalkReindex n (p + 1) x).hom s)) = 0 :=
        (hd_app (p + 1) s).symm.trans hs
      have h3 := congrArg (fun u => (stalkReindex n (p + 2) x).hom u) h2
      have h4 : (stalkReindex n (p + 2) x).hom ((stalkReindex n (p + 2) x).inv
          ((stalkAt x).map (dSheafForms n (p + 1)) ((stalkReindex n (p + 1) x).hom s))) =
          (stalkAt x).map (dSheafForms n (p + 1)) ((stalkReindex n (p + 1) x).hom s) :=
        Iso.inv_hom_id_apply (stalkReindex n (p + 2) x) _
      have h5 : (stalkReindex n (p + 2) x).hom (0 : ToType ((stalkAt x).obj
          ((holomorphicDeRhamComplexZ n).X ((p + 2 : ℕ) : ℤ)))) = 0 :=
        map_zero (stalkReindex n (p + 2) x).hom.hom
      exact h4.symm.trans (h3.trans h5)
    obtain ⟨t', ht'⟩ := stalk_exact_pos n p x ((stalkReindex n (p + 1) x).hom s) hds
    refine ⟨(stalkReindex n p x).inv t', ?_⟩
    exact (hd_app p ((stalkReindex n p x).inv t')).trans
      ((congrArg (fun u => (stalkReindex n (p + 1) x).inv
          ((stalkAt x).map (dSheafForms n p) u))
        (Iso.inv_hom_id_apply (stalkReindex n p x) t')).trans
      ((congrArg (fun u => (stalkReindex n (p + 1) x).inv u) ht').trans
        (Iso.hom_inv_id_apply (stalkReindex n (p + 1) x) s)))

/-- **The resolution statement on the model space, every dimension**: the
augmentation `ℂ_const[0] ⟶ Ω^•_an` on `ℂⁿ` is a quasi-isomorphism — the
constant sheaf `ℂ` on the model space `Fin n → ℂ` is resolved by the
holomorphic de Rham complex, for every `n`.  Proof: quasi-isomorphisms of
complexes of abelian sheaves are detected on stalks
(`HodgePilot.StalkDetect.quasiIso_of_stalkwise_quasiIso`, from Riou's
conservative family of points), and on each stalk this is
`quasiIso_stalk_resolutionMap` (the stage-3 polydisc holomorphic Poincaré
lemma).  The scope is the model space `ℂⁿ` and nothing broader. -/
instance quasiIso_resolutionMap (n : ℕ) : QuasiIso (resolutionMap n) :=
  quasiIso_of_stalkwise_quasiIso (resolutionMap n)
    (fun x => quasiIso_stalk_resolutionMap n x)

end Resolution

/-! ## Assembly: sheaf cohomology of `ℂ` on `ℂⁿ` is computed by the
holomorphic de Rham complex -/

section Assembly

/-- **Sheaf cohomology of the constant sheaf `ℂ` on `ℂⁿ` is computed by the
hypercohomology of the holomorphic de Rham complex, every dimension**:
`H^m(ℂⁿ, ℂ) ≃+ ℍ^m(ℂⁿ, Ω^•_an)` — the composite of
`HodgePilot.Hyper.sheafHyperHSingleEquiv` (sheaf cohomology is
hypercohomology of the single complex, via Riou's `Ext`) with
quasi-isomorphism invariance of hypercohomology along `resolutionMap n`.
Both sides are analytic-side sheaf-theoretic objects on the same space; no
comparison with any algebraic or singular theory is stated or implied. -/
def analyticDeRhamEquiv (n m : ℕ) :
    Betti.bettiC (TopCat.of (Fin n → ℂ)) m ≃+
      spaceHyperH (TopCat.of (Fin n → ℂ))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))))
        (holomorphicDeRhamComplexZ n) (m : ℤ) :=
  (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) m).trans
    (sheafHyperHEquivOfQuasiIso (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))))
      (resolutionMap n) (m : ℤ))

/-- The forward map of `analyticDeRhamEquiv` is the hypercohomology
functoriality along `resolutionMap n`, composed with the single-complex
bridge (definitional). -/
theorem analyticDeRhamEquiv_apply (n m : ℕ)
    (z : Betti.bettiC (TopCat.of (Fin n → ℂ)) m) :
    analyticDeRhamEquiv n m z =
      sheafHyperHMap (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))))
        (resolutionMap n) (m : ℤ)
        (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
          (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) m z) :=
  rfl

end Assembly

/-! ## The packaged e-input and the unconditional junction leg

`HodgePilot.JunctionForms.junctionFormsToBettiOfInput` hypothesizes a
quasi-isomorphism `e : ℂ_const[0] ⟶ Ω^•_an` on `ℂᴺ` — "the `N`-variable
analytic Poincaré resolution, future SCV campaign".  That input is
constructed above; this section packages it in exactly the hypothesized
shape and instantiates the junction leg at it. -/

section EInput

/-- **The e-input, packaged**: `resolutionMap n`, typed on the nose at the
hypothesis shape of `JunctionForms.junctionFormsToBettiOfInput` (the
`CochainComplex.singleFunctor` spelling of the single complex).  Together
with its `QuasiIso` instance below, this is the named analytic input of the
junction campaign, constructed at model-space scope. -/
def analyticResolutionInput (n : ℕ) :
    (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
          AddCommGrpCat.{0}) 0).obj
        (Betti.bettiSheafC (TopCat.of (Fin n → ℂ))) ⟶
      holomorphicDeRhamComplexZ n :=
  resolutionMap n

instance quasiIso_analyticResolutionInput (n : ℕ) :
    QuasiIso (analyticResolutionInput n) :=
  inferInstanceAs (QuasiIso (resolutionMap n))

/-- **The junction leg on global forms, continued to the constant sheaf,
now unconditional**: `JunctionForms.junctionFormsToBettiOfInput`
instantiated at the resolution constructed in this file — the composite
additive map from the hypercohomology, on the Zariski space of
`Spec ℂ[x₁, …, x_N]`, of the constant-sheaf complex at the global algebraic
de Rham complex, to the sheaf cohomology of the constant sheaf `ℂ` on `ℂᴺ`
("Betti" in this project's gloss — sheaf cohomology of a constant sheaf,
*not* singular cohomology).  The named analytic input of
`HodgePilot.JunctionForms` is hereby discharged at model-space scope.  A
constructed additive map; **no claim is made that it is an isomorphism**,
and no comparison theorem is stated or implied. -/
def junctionFormsToBetti (N m : ℕ) :
    spaceHyperH (JunctionForms.zarTop N)
        (zConstSheaf (Opens.grothendieckTopology (JunctionForms.zarTop N)))
        (JunctionForms.zarConstComplex N) (m : ℤ) →+
      Betti.bettiC (TopCat.of (Fin N → ℂ)) m :=
  JunctionForms.junctionFormsToBettiOfInput N (analyticResolutionInput N) m

end EInput

end HodgePilot.PolydiscResolution

end
