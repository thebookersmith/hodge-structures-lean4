import HodgePilot.AnalyticFormsCharts
import HodgePilot.PolydiscResolution

/-! # The chartwise resolution: stalkwise exactness of the chartwise analytic
# de Rham complex and the quasi-isomorphism certification of its augmentation

Statement-assembly stage SA.S5 (gaga stage GG.S2b): the resolution statement
for the chartwise analytic de Rham complex of `HodgePilot.AnalyticFormsCharts`
on the analytic point-space `SPoints sX` of a ℂ-scheme whose structure
morphism is smooth of relative dimension `d`.  The model-space resolution of
`HodgePilot.PolydiscResolution` is transported through the glued charts of
`HodgePilot.ChartsGlue`: at every point of `SPoints sX` lying in a glued
chart, the stalk of the chartwise sheaf identifies with the stalk of the
model sheaf at the chart image of the point, degreewise and compatibly with
the exterior derivatives, and stalkwise exactness transports along the
identification.

**What is proved.**

* R1 — **the stalk identification**: for a glued chart `c` and a point
  `x ∈ c.source`, `chartStalkHom c hx p` is an additive map from the stalk at
  `x` of the chartwise `p`-forms sheaf `formSheafChartsAb sX d p` to the
  stalk at `c x` of the model sheaf `StalkDetect.formSheafAb d p`, built by
  descending the `c`-component germ maps (`componentGermHom`) along the
  colimit presentation of the stalk (Riou's points-of-sites fiber).  It is
  bijective (`chartStalkHom_injective` / `chartStalkHom_surjective`, packaged
  as the additive equivalence `chartStalkEquiv`) and intertwines the stalked
  exterior derivatives (`chartStalkHom_map_d`, `chartStalkEquiv_d`).
* R2 — **stalkwise exactness at smooth-scheme scope**: through the
  identification, the stalkwise exactness of the model complex
  (`PolydiscResolution.stalk_exact_pos` / `stalk_exact_deg0` /
  `stalk_augment_injective`, i.e. the stage-3 polydisc holomorphic Poincaré
  lemma at germ level) transports to the chartwise complex:
  `stalk_exact_pos_charts`, `stalk_exact_deg0_charts`,
  `stalk_augmentCharts_injective` — at every point of `SPoints sX`, for a
  structure morphism smooth of relative dimension `d` (smoothness supplies
  the chart through every point, `exists_gluedChart_mem_source`).
* R3 — **the certification**: `quasiIso_augmentSingleCharts` — the
  augmentation chain map `augmentSingleCharts sX d :
  ℂ_const[0] ⟶ Ω^•_an(X_an)` of `HodgePilot.AnalyticFormsCharts` is a
  quasi-isomorphism, for `sX` smooth of relative dimension `d`
  (quasi-isomorphisms of complexes of abelian sheaves are detected on stalks,
  `StalkDetect.quasiIso_of_stalkwise_quasiIso`).  Equivalently packaged at
  the `CochainComplex.singleFunctor` spelling as `chartsResolutionInput`, the
  e-input shape at `SPoints`-scope.
* R4 — **the sheaf-cohomology consequence**: `analyticDeRhamChartsEquiv` —
  sheaf cohomology of the constant sheaf `ℂ` on `SPoints sX` is computed by
  the hypercohomology of the chartwise analytic de Rham complex,
  `H^m(SPoints sX, ℂ) ≃+ ℍ^m(SPoints sX, Ω^•_an)`, as an additive
  equivalence, at the same smooth-scheme scope.

## Claim discipline

This file entitles exactly: *for a ℂ-scheme whose structure morphism is
smooth of relative dimension `d`, the constant sheaf `ℂ` on the analytic
point-space `SPoints sX` is resolved by the chartwise analytic de Rham
complex of `HodgePilot.AnalyticFormsCharts` — the augmentation is a
quasi-isomorphism — and therefore sheaf cohomology of `ℂ` on `SPoints sX` is
computed by the hypercohomology of that complex.*  The word "resolution"
is used at that scope and none broader; the stalkwise inputs are the
model-space statements of `HodgePilot.PolydiscResolution` (on `ℂⁿ` and
nothing broader), cited as such.  **No comparison of any kind with any
algebraic or singular theory is stated, proved, claimed, or implied**: both
sides of `analyticDeRhamChartsEquiv` are analytic-side sheaf-theoretic
objects on the same space, and the only equivalences asserted anywhere in
this file are the proven additive equivalences `chartStalkEquiv` and
`analyticDeRhamChartsEquiv`, both between such objects.  No junction map is
constructed here, and nothing is claimed to be an isomorphism beyond the two
equivalences just named — in particular no map into or out of any algebraic
de Rham theory appears, and no iso-ness of any junction composite of other
modules is claimed or improved.  "Betti" names sheaf cohomology of the
constant abelian sheaf of `HodgePilot.Betti` and nothing else — no singular
cohomology appears.  "Analytic point-space" means exactly
`HodgePilot.Analytic.SPoints` with its final topology; no analytification
functor and no analytic-space structure is claimed.  Throughout, `d` is the
relative dimension of the smooth structure morphism; no Krull-dimension
statement is made.  Nothing here makes the Hodge conjecture statable.

## Credits

The points-of-sites machinery (fibers, their colimit presentation
`presheafFiberDesc`, and the conservative family) is Joël Riou's
(`Mathlib/CategoryTheory/Sites/Point`, `Mathlib/Topology/Sheaves/Points`);
the chartwise carrier and its chart-restriction comparison
(`chartSectionEquiv`) are `HodgePilot.AnalyticFormsCharts`; the glued charts
are `HodgePilot.ChartsGlue`; the model-space stalkwise exactness is
`HodgePilot.PolydiscResolution` on the stage-3 polydisc holomorphic Poincaré
lemma of `HodgePilot.PolydiscPoincare`; the proof pattern for the
quasi-isomorphism certification is `HodgePilot.PolydiscResolution` (itself
after `HodgePilot.DiscResolution`).
-/

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex
open HodgePilot.Analytic HodgePilot.ChartsGlue HodgePilot.StalkDetect
open HodgePilot.AnalyticFormsCharts HodgePilot.Hyper
open AlgebraicGeometry

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot.ChartsResolution

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {d : ℕ}

/-! ## 1. Chart opens: sources and preimages as opens of the point-space -/

section ChartOpens

/-- The source of a glued chart, as an open of the analytic point-space. -/
def sourceOpen (c : GluedChart sX d) : Opens (TopCat.of (SPoints sX)) :=
  ⟨c.1.source, c.1.open_source⟩

lemma mem_sourceOpen {c : GluedChart sX d} {z : SPoints sX} :
    z ∈ sourceOpen c ↔ z ∈ c.1.source := Iff.rfl

/-- The chart preimage of a model open: the open subset of the source of `c`
mapping into `W`. -/
def chartPreimage (c : GluedChart sX d) (W : Opens (TopCat.of (Fin d → ℂ))) :
    Opens (TopCat.of (SPoints sX)) :=
  ⟨c.1.source ∩ ⇑c.1 ⁻¹' (W : Set (Fin d → ℂ)), c.1.isOpen_inter_preimage W.isOpen⟩

lemma mem_chartPreimage {c : GluedChart sX d} {W : Opens (TopCat.of (Fin d → ℂ))}
    {z : SPoints sX} :
    z ∈ chartPreimage c W ↔ z ∈ c.1.source ∧ c.1 z ∈ W := Iff.rfl

/-- The chart image of any open below the chart preimage of `W` lies in `W`. -/
lemma imageOpen_le_of_le_chartPreimage (c : GluedChart sX d)
    {U : Opens (TopCat.of (SPoints sX))} {W : Opens (TopCat.of (Fin d → ℂ))}
    (h : U ≤ chartPreimage c W) : imageOpen c U ≤ W := by
  intro y hy
  rw [mem_imageOpen_iff] at hy
  have h2 := (mem_chartPreimage.mp (h hy.2)).2
  rwa [c.1.right_inv hy.1] at h2

/-- The chart image of the point of a source-contained open, as a membership
in the image of the intersection with the source (the membership used by all
stalk computations below). -/
lemma mem_imageOpen_inf_source (c : GluedChart sX d) {x : SPoints sX}
    (hx : x ∈ c.1.source) {U : Opens (TopCat.of (SPoints sX))} (hxU : x ∈ U) :
    c.1 x ∈ imageOpen c (U ⊓ sourceOpen c) :=
  mem_imageOpen_of_source c hx ⟨hxU, hx⟩

end ChartOpens

/-! ## 2. The `c`-component germ map on sections

For an open `U ∋ x` (any open — the map restricts to `U ⊓ source c`
internally), take the `c`-component of the restricted compatible family
(the forward direction of `AnalyticFormsCharts.chartSectionEquiv`) and its
germ at `c x` in the model sheaf.  Naturality in `U` is the input for the
colimit descent of §3. -/

section ComponentGerm

variable (c : GluedChart sX d) {x : ↑(TopCat.of (SPoints sX))} (hx : x ∈ c.1.source)

/-- The `c`-component germ map: sections of the chartwise sheaf over `U ∋ x`
to the stalk of the model sheaf at `c x`. -/
def componentGermHom (p : ℕ) (U : Opens (TopCat.of (SPoints sX))) (hxU : x ∈ U) :
    (formSheafChartsAb sX d p).obj.obj (op U) ⟶
      (stalkAt (c.1 x)).obj (formSheafAb d p) :=
  (formSheafChartsAb sX d p).obj.map
      (homOfLE (inf_le_left : U ⊓ sourceOpen c ≤ U)).op ≫
    AddCommGrpCat.ofHom
      (chartSectionEquiv c (U ⊓ sourceOpen c) (fun _ hz => hz.2) p).toAddMonoidHom ≫
      germ (c.1 x) (formSheafAb d p) (mem_imageOpen_inf_source c hx hxU)

/-- Value formula for `componentGermHom` (definitional). -/
theorem componentGermHom_apply (p : ℕ) (U : Opens (TopCat.of (SPoints sX)))
    (hxU : x ∈ U) (s : ToType ((formSheafChartsAb sX d p).obj.obj (op U))) :
    componentGermHom c hx p U hxU s =
      germ (c.1 x) (formSheafAb d p) (mem_imageOpen_inf_source c hx hxU)
        ((chartSectionEquiv c (U ⊓ sourceOpen c) (fun _ hz => hz.2) p)
          ((formSheafChartsAb sX d p).obj.map
            (homOfLE (inf_le_left : U ⊓ sourceOpen c ≤ U)).op s)) := by
  simp only [componentGermHom, CategoryTheory.comp_apply]
  rfl

/-- **Naturality of the `c`-component germ maps in the open** (the descent
datum for the stalk identification): restriction first does not change the
germ — by `germ_res` in the model sheaf, since the `c`-component projection
commutes with restriction definitionally. -/
theorem componentGermHom_natural (p : ℕ) ⦃U V : Opens (TopCat.of (SPoints sX))⦄
    (f : U ⟶ V) (u : (Opens.pointGrothendieckTopology x).fiber.obj U) :
    (formSheafChartsAb sX d p).obj.map f.op ≫
        componentGermHom c hx p U u.down.down =
      componentGermHom c hx p V
        ((Opens.pointGrothendieckTopology x).fiber.map f u).down.down := by
  ext s
  have h := ConcreteCategory.congr_hom
    (germ_res (c.1 x) (formSheafAb d p)
      (imageOpen_mono c (inf_le_inf_right (sourceOpen c) (leOfHom f)))
      (mem_imageOpen_inf_source c hx u.down.down))
    ((chartSectionEquiv c (V ⊓ sourceOpen c) (fun _ hz => hz.2) p)
      ((formSheafChartsAb sX d p).obj.map
        (homOfLE (inf_le_left : V ⊓ sourceOpen c ≤ V)).op s))
  rw [CategoryTheory.comp_apply] at h
  exact h

end ComponentGerm

/-! ## 3. The stalk identification (R1)

The stalk of the chartwise sheaf at `x ∈ c.source` is identified with the
stalk of the model sheaf at `c x`: the map is descended from the
`c`-component germ maps along the colimit presentation of the stalk
(`presheafFiberDesc`); it is bijective, and it intertwines the stalked
exterior derivatives. -/

section StalkIdentification

variable (c : GluedChart sX d) {x : ↑(TopCat.of (SPoints sX))} (hx : x ∈ c.1.source)

/-- **The stalk identification map** (R1): from the stalk at `x` of the
chartwise `p`-forms sheaf to the stalk at `c x` of the model sheaf, by
descending the `c`-component germ maps. -/
def chartStalkHom (p : ℕ) :
    (stalkAt x).obj (formSheafChartsAb sX d p) ⟶
      (stalkAt (c.1 x)).obj (formSheafAb d p) :=
  (Opens.pointGrothendieckTopology x).presheafFiberDesc
    (fun U u => componentGermHom c hx p U u.down.down)
    (componentGermHom_natural c hx p)

/-- The identification after a germ map is the `c`-component germ map. -/
theorem germ_comp_chartStalkHom (p : ℕ) {U : Opens (TopCat.of (SPoints sX))}
    (hxU : x ∈ U) :
    germ x (formSheafChartsAb sX d p) hxU ≫ chartStalkHom c hx p =
      componentGermHom c hx p U hxU :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber_presheafFiberDesc
    (fun U u => componentGermHom c hx p U u.down.down)
    (componentGermHom_natural c hx p) U (fiberPt x hxU)

/-- **Germ formula for the stalk identification**: the identification sends
the germ of a compatible family to the germ at `c x` of its `c`-component
(restricted into the chart source). -/
theorem chartStalkHom_germ (p : ℕ) {U : Opens (TopCat.of (SPoints sX))}
    (hxU : x ∈ U) (s : ToType ((formSheafChartsAb sX d p).obj.obj (op U))) :
    chartStalkHom c hx p (germ x (formSheafChartsAb sX d p) hxU s) =
      germ (c.1 x) (formSheafAb d p) (mem_imageOpen_inf_source c hx hxU)
        ((chartSectionEquiv c (U ⊓ sourceOpen c) (fun _ hz => hz.2) p)
          ((formSheafChartsAb sX d p).obj.map
            (homOfLE (inf_le_left : U ⊓ sourceOpen c ≤ U)).op s)) := by
  have h := ConcreteCategory.congr_hom (germ_comp_chartStalkHom c hx p hxU) s
  rw [CategoryTheory.comp_apply] at h
  exact h.trans (componentGermHom_apply c hx p U hxU s)

/-- **Injectivity of the stalk identification**: chartwise germs with equal
`c`-component germs are equal — compatibility determines a family over a
source-contained open from its `c`-component
(`AnalyticFormsCharts.chartSectionEquiv` is injective on sections). -/
theorem chartStalkHom_injective (p : ℕ) :
    Function.Injective (chartStalkHom c hx p) := by
  intro t₁ t₂ h
  obtain ⟨U, u, z₁, z₂, hz₁, hz₂⟩ :=
    (Opens.pointGrothendieckTopology x).toPresheafFiber_jointly_surjective₂
      (P := (formSheafChartsAb sX d p).obj) t₁ t₂
  have hxU : x ∈ U := u.down.down
  have hg₁ : germ x (formSheafChartsAb sX d p) hxU z₁ = t₁ := hz₁
  have hg₂ : germ x (formSheafChartsAb sX d p) hxU z₂ = t₂ := hz₂
  rw [← hg₁, ← hg₂] at h
  rw [chartStalkHom_germ c hx p hxU z₁, chartStalkHom_germ c hx p hxU z₂] at h
  obtain ⟨W, hy₀W, hWle, hres⟩ :=
    (germ_eq_iff (c.1 x) (formSheafAb d p)
      (mem_imageOpen_inf_source c hx hxU) _ _).mp h
  -- the smaller open of the point-space on which the two families agree
  set U' : Opens (TopCat.of (SPoints sX)) :=
    (U ⊓ sourceOpen c) ⊓ chartPreimage c W with hU'def
  have hxU' : x ∈ U' := ⟨⟨hxU, hx⟩, hx, hy₀W⟩
  have hU'src : ∀ z, z ∈ U' → z ∈ c.1.source := fun _ hz => hz.1.2
  have hU'U : U' ≤ U := le_trans inf_le_left inf_le_left
  have him : imageOpen c U' ≤ W :=
    imageOpen_le_of_le_chartPreimage c (inf_le_right : U' ≤ chartPreimage c W)
  have hres' : (formSheafChartsAb sX d p).obj.map (homOfLE hU'U).op z₁ =
      (formSheafChartsAb sX d p).obj.map (homOfLE hU'U).op z₂ := by
    refine (chartSectionEquiv c U' hU'src p).injective ?_
    refine Subtype.ext (funext fun y => ?_)
    exact congrFun (congrArg Subtype.val hres) ⟨(y : Fin d → ℂ), him y.2⟩
  rw [← hg₁, ← hg₂]
  exact (germ_eq_iff x (formSheafChartsAb sX d p) hxU z₁ z₂).mpr
    ⟨U', hxU', hU'U, hres'⟩

/-- **Surjectivity of the stalk identification**: every model germ at `c x`
is hit — realize a model section as the compatible family of its pullbacks
(`AnalyticFormsCharts.pullbackFamily`, through the inverse of
`chartSectionEquiv`) over the chart preimage of its domain. -/
theorem chartStalkHom_surjective (p : ℕ) :
    Function.Surjective (chartStalkHom c hx p) := by
  intro t
  obtain ⟨W, hy₀W, g, hg⟩ := germ_jointly_surjective (c.1 x) (formSheafAb d p) t
  set U : Opens (TopCat.of (SPoints sX)) := chartPreimage c W with hUdef
  have hxU : x ∈ U := ⟨hx, hy₀W⟩
  have hUsrc : ∀ z, z ∈ U → z ∈ c.1.source := fun _ hz => hz.1
  have him : imageOpen c U ≤ W :=
    imageOpen_le_of_le_chartPreimage c le_rfl
  refine ⟨germ x (formSheafChartsAb sX d p) hxU
    ((chartSectionEquiv c U hUsrc p).symm
      ((formSheafAb d p).obj.map (homOfLE him).op g)), ?_⟩
  rw [chartStalkHom_germ c hx p hxU]
  rw [chartSectionEquiv_map c (inf_le_left : U ⊓ sourceOpen c ≤ U) hUsrc
    (fun _ hz => hz.2) p]
  rw [AddEquiv.apply_symm_apply]
  have hr1 := ConcreteCategory.congr_hom
    (germ_res (c.1 x) (formSheafAb d p) (imageOpen_mono c inf_le_left)
      (mem_imageOpen_inf_source c hx hxU))
    ((formSheafAb d p).obj.map (homOfLE him).op g)
  rw [CategoryTheory.comp_apply] at hr1
  have hr2 := ConcreteCategory.congr_hom
    (germ_res (c.1 x) (formSheafAb d p) him
      (mem_imageOpen_of_source c hx hxU)) g
  rw [CategoryTheory.comp_apply] at hr2
  exact hr1.trans (hr2.trans hg)

/-- **The stalk identification** (R1, packaged): the stalk at `x ∈ c.source`
of the chartwise `p`-forms sheaf is additively equivalent to the stalk at
`c x` of the model `p`-forms sheaf, through the chart `c`. -/
def chartStalkEquiv (p : ℕ) :
    ToType ((stalkAt x).obj (formSheafChartsAb sX d p)) ≃+
      ToType ((stalkAt (c.1 x)).obj (formSheafAb d p)) :=
  AddEquiv.ofBijective (chartStalkHom c hx p).hom
    ⟨chartStalkHom_injective c hx p, chartStalkHom_surjective c hx p⟩

theorem chartStalkEquiv_apply (p : ℕ)
    (t : ToType ((stalkAt x).obj (formSheafChartsAb sX d p))) :
    chartStalkEquiv c hx p t = chartStalkHom c hx p t := rfl

/-- **The stalk identification intertwines the exterior derivatives**
(R1, d-compatibility): the stalked chartwise `d` corresponds to the stalked
model `d` — on germs this is the definitional statement that the chartwise
`d` is componentwise (`AnalyticFormsCharts.chartSectionEquiv_dSection`). -/
theorem chartStalkHom_map_d (p : ℕ)
    (t : ToType ((stalkAt x).obj (formSheafChartsAb sX d p))) :
    chartStalkHom c hx (p + 1) ((stalkAt x).map (dSheafFormsCharts sX d p) t) =
      (stalkAt (c.1 x)).map (dSheafForms d p) (chartStalkHom c hx p t) := by
  obtain ⟨U, hxU, s, hs⟩ := germ_jointly_surjective x (formSheafChartsAb sX d p) t
  rw [← hs]
  have h1 := ConcreteCategory.congr_hom
    (germ_naturality x (dSheafFormsCharts sX d p) hxU) s
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h1
  rw [h1, chartStalkHom_germ c hx (p + 1) hxU, chartStalkHom_germ c hx p hxU]
  -- commute the chartwise `d` with the restriction into the chart source
  have hnat := ConcreteCategory.congr_hom
    ((dSheafFormsCharts sX d p).hom.naturality
      (homOfLE (inf_le_left : U ⊓ sourceOpen c ≤ U)).op) s
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hnat
  rw [← hnat]
  -- the comparison intertwines the differentials (definitionally)
  rw [chartSectionEquiv_dSection c (U ⊓ sourceOpen c) (fun _ hz => hz.2) p]
  -- germs are natural in the model `d`
  have hg := ConcreteCategory.congr_hom
    (germ_naturality (c.1 x) (dSheafForms d p) (mem_imageOpen_inf_source c hx hxU))
    ((chartSectionEquiv c (U ⊓ sourceOpen c) (fun _ hz => hz.2) p)
      ((formSheafChartsAb sX d p).obj.map
        (homOfLE (inf_le_left : U ⊓ sourceOpen c ≤ U)).op s))
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hg
  exact hg.symm

/-- The equivalence form of the d-compatibility. -/
theorem chartStalkEquiv_d (p : ℕ)
    (t : ToType ((stalkAt x).obj (formSheafChartsAb sX d p))) :
    chartStalkEquiv c hx (p + 1) ((stalkAt x).map (dSheafFormsCharts sX d p) t) =
      (stalkAt (c.1 x)).map (dSheafForms d p) (chartStalkEquiv c hx p t) :=
  chartStalkHom_map_d c hx p t

end StalkIdentification

/-! ## 4. Constants through the identification, and the augmentation on stalks

The degree-0 layer: restriction of constant families is definitional, the
`c`-component of a constant family is the constant model section, and the
stalk of the chartwise augmentation applied to a coefficient is the germ of
the constant family (the port of
`PolydiscResolution.stalk_augment_stalkConstIso_inv`). -/

section Constants

/-- Restriction of the constant model `0`-form section is the constant
section. -/
lemma constFormSection_map (n : ℕ) {U V : Opens (TopCat.of (Fin n → ℂ))}
    (hVU : V ≤ U) (z : ℂ) :
    (formSheafAb n 0).obj.map (homOfLE hVU).op (constFormSection n (op U) z) =
      constFormSection n (op V) z :=
  rfl

/-- Restriction of the constant compatible family is the constant family. -/
lemma constFamily_map (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    {U V : Opens (TopCat.of (SPoints sX))} (hVU : V ≤ U) (z : ℂ) :
    (formSheafChartsAb sX d 0).obj.map (homOfLE hVU).op (constFamily sX d U z) =
      constFamily sX d V z :=
  rfl

/-- The `c`-component of the constant family is the constant model section. -/
lemma constFamily_component (c : GluedChart sX d)
    (U : Opens (TopCat.of (SPoints sX))) (z : ℂ) :
    (constFamily sX d U z).1 c = constFormSection d (op (imageOpen c U)) z :=
  rfl

variable (c : GluedChart sX d) {x : ↑(TopCat.of (SPoints sX))} (hx : x ∈ c.1.source)

/-- **The identification sends germs of constant families to germs of
constant model sections.** -/
theorem chartStalkHom_germ_constFamily {U : Opens (TopCat.of (SPoints sX))}
    (hxU : x ∈ U) (z : ℂ) :
    chartStalkHom c hx 0
        (germ x (formSheafChartsAb sX d 0) hxU (constFamily sX d U z)) =
      germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx hxU)
        (constFormSection d (op (imageOpen c (U ⊓ sourceOpen c))) z) := by
  rw [chartStalkHom_germ c hx 0 hxU]
  rw [constFamily_map sX d (inf_le_left : U ⊓ sourceOpen c ≤ U) z]
  rfl

/-- Computation of the stalk of the chartwise augmentation on the constant
stalk: the image of a coefficient `z` under `stalkConstIso⁻¹` followed by
the stalk of `augmentCharts` is the germ of the constant family with value
`z` (port of `PolydiscResolution.stalk_augment_stalkConstIso_inv`). -/
theorem stalk_augmentCharts_stalkConstIso_inv (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) (x : ↑(TopCat.of (SPoints sX)))
    {U : Opens (TopCat.of (SPoints sX))} (hx : x ∈ U) (z : ULift.{0} ℂ) :
    (stalkAt x).map (augmentCharts sX d)
        ((stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv z) =
      germ x (formSheafChartsAb sX d 0) hx (constFamily sX d U z.down) := by
  -- the iso-inverse is the germ of a `toSheafify` section
  have h0 : germ x (Betti.bettiSheafC (TopCat.of (SPoints sX))) hx
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        ((Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) z) =
      (stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv z := by
    have h := ConcreteCategory.congr_hom
      (toSheafify_comp_germ x (AddCommGrpCat.of (ULift.{0} ℂ)) hx) z
    rw [CategoryTheory.comp_apply] at h
    exact h
  -- naturality of germs along the augmentation
  have h1 := ConcreteCategory.congr_hom (germ_naturality x (augmentCharts sX d) hx)
    ((toSheafify (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      ((Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) z)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h1
  -- the augmentation of a constant is the constant family
  have h2 : (augmentCharts sX d).hom.app (op U)
      ((toSheafify (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        ((Functor.const (Opens (TopCat.of (SPoints sX)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ)))).app (op U) z) =
      constFamily sX d U z.down := by
    have hnat := NatTrans.congr_app (toSheafify_comp_augmentCharts sX d) (op U)
    rw [NatTrans.comp_app] at hnat
    have h := ConcreteCategory.congr_hom hnat z
    rw [CategoryTheory.comp_apply] at h
    exact h
  exact (congrArg (fun t => (stalkAt x).map (augmentCharts sX d) t) h0.symm).trans
    (h1.trans (congrArg (fun t => germ x (formSheafChartsAb sX d 0) hx t) h2))

end Constants

/-! ## 5. Stalkwise exactness of the chartwise complex (R2)

At a point in the source of a glued chart, the three stalkwise statements of
the model resolution transport through the stalk identification.  The
chart-parameterized cores are stated first; the smooth-scheme-scope versions
(chart supplied by `exists_gluedChart_mem_source`) follow. -/

section StalkExactness

/-- **Stalkwise exactness in positive degrees, through a chart**: a chartwise
`(p+1)`-form germ killed by `d` is `d` of a chartwise `p`-form germ — the
model-space statement (`PolydiscResolution.stalk_exact_pos`, the stage-3
polydisc holomorphic Poincaré lemma at germ level) transported through the
stalk identification. -/
theorem stalk_exact_pos_chart (c : GluedChart sX d) {x : ↑(TopCat.of (SPoints sX))}
    (hx : x ∈ c.1.source) (p : ℕ)
    (s : ToType ((stalkAt x).obj (formSheafChartsAb sX d (p + 1))))
    (hs : (stalkAt x).map (dSheafFormsCharts sX d (p + 1)) s = 0) :
    ∃ t : ToType ((stalkAt x).obj (formSheafChartsAb sX d p)),
      (stalkAt x).map (dSheafFormsCharts sX d p) t = s := by
  -- transport closedness to the model stalk
  have hds : (stalkAt (c.1 x)).map (dSheafForms d (p + 1))
      (chartStalkHom c hx (p + 1) s) = 0 := by
    rw [← chartStalkHom_map_d c hx (p + 1) s, hs]
    exact map_zero (chartStalkHom c hx (p + 2)).hom
  -- the model primitive germ
  obtain ⟨t', ht'⟩ := PolydiscResolution.stalk_exact_pos d p (c.1 x)
    (chartStalkHom c hx (p + 1) s) hds
  -- pull the primitive back through the identification
  obtain ⟨t, ht⟩ := chartStalkHom_surjective c hx p t'
  refine ⟨t, chartStalkHom_injective c hx (p + 1) ?_⟩
  rw [chartStalkHom_map_d c hx p t, ht]
  exact ht'

/-- **Stalkwise exactness in degree `0`, through a chart**: a chartwise
`0`-form germ killed by `d` is in the image of the stalk of the chartwise
augmentation (`PolydiscResolution.stalk_exact_deg0` transported). -/
theorem stalk_exact_deg0_chart (c : GluedChart sX d) {x : ↑(TopCat.of (SPoints sX))}
    (hx : x ∈ c.1.source)
    (t : ToType ((stalkAt x).obj (formSheafChartsAb sX d 0)))
    (ht : (stalkAt x).map (dSheafFormsCharts sX d 0) t = 0) :
    ∃ z : ToType ((stalkAt x).obj (Betti.bettiSheafC (TopCat.of (SPoints sX)))),
      (stalkAt x).map (augmentCharts sX d) z = t := by
  -- transport closedness to the model stalk
  have hdt : (stalkAt (c.1 x)).map (dSheafForms d 0) (chartStalkHom c hx 0 t) = 0 := by
    rw [← chartStalkHom_map_d c hx 0 t, ht]
    exact map_zero (chartStalkHom c hx 1).hom
  -- the model constant germ
  obtain ⟨z', hz'⟩ := PolydiscResolution.stalk_exact_deg0 d (c.1 x)
    (chartStalkHom c hx 0 t) hdt
  set ζ : ULift.{0} ℂ :=
    (stalkConstIso (X := TopCat.of (Fin d → ℂ)) (c.1 x) (AddCommGrpCat.of (ULift.{0} ℂ))).hom z' with hζ
  refine ⟨(stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv ζ,
    chartStalkHom_injective c hx 0 ?_⟩
  have htop : x ∈ (⊤ : Opens (TopCat.of (SPoints sX))) := trivial
  calc chartStalkHom c hx 0 ((stalkAt x).map (augmentCharts sX d)
        ((stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ))).inv ζ))
      = chartStalkHom c hx 0
          (germ x (formSheafChartsAb sX d 0) htop (constFamily sX d ⊤ ζ.down)) := by
        rw [stalk_augmentCharts_stalkConstIso_inv sX d x htop ζ]
    _ = germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx htop)
          (constFormSection d (op (imageOpen c (⊤ ⊓ sourceOpen c))) ζ.down) :=
        chartStalkHom_germ_constFamily c hx htop ζ.down
    _ = (stalkAt (c.1 x)).map (augment d)
          ((stalkConstIso (X := TopCat.of (Fin d → ℂ)) (c.1 x) (AddCommGrpCat.of (ULift.{0} ℂ))).inv ζ) :=
        (PolydiscResolution.stalk_augment_stalkConstIso_inv d (c.1 x)
          (mem_imageOpen_inf_source c hx htop) ζ).symm
    _ = (stalkAt (c.1 x)).map (augment d) z' := by
        rw [hζ, Iso.hom_inv_id_apply]
    _ = chartStalkHom c hx 0 t := hz'

/-- **Injectivity of the stalk of the chartwise augmentation, through a
chart**: a coefficient whose constant family has zero germ is zero — the
constant families are detected at the `c`-component
(`PolydiscResolution.stalk_augment_injective` transported). -/
theorem stalk_augmentCharts_injective_chart (c : GluedChart sX d)
    {x : ↑(TopCat.of (SPoints sX))} (hx : x ∈ c.1.source) :
    Function.Injective ((stalkAt x).map (augmentCharts sX d)) := by
  intro a b hab
  have htop : x ∈ (⊤ : Opens (TopCat.of (SPoints sX))) := trivial
  set e := stalkConstIso x (AddCommGrpCat.of (ULift.{0} ℂ)) with he
  -- the germs of the two constant families agree
  have hcd : germ x (formSheafChartsAb sX d 0) htop
      (constFamily sX d ⊤ (e.hom a).down) =
      germ x (formSheafChartsAb sX d 0) htop
        (constFamily sX d ⊤ (e.hom b).down) := by
    calc germ x (formSheafChartsAb sX d 0) htop (constFamily sX d ⊤ (e.hom a).down)
        = (stalkAt x).map (augmentCharts sX d) (e.inv (e.hom a)) :=
          (stalk_augmentCharts_stalkConstIso_inv sX d x htop (e.hom a)).symm
      _ = (stalkAt x).map (augmentCharts sX d) a :=
          congrArg (fun t => (stalkAt x).map (augmentCharts sX d) t)
            (Iso.hom_inv_id_apply e a)
      _ = (stalkAt x).map (augmentCharts sX d) b := hab
      _ = (stalkAt x).map (augmentCharts sX d) (e.inv (e.hom b)) :=
          (congrArg (fun t => (stalkAt x).map (augmentCharts sX d) t)
            (Iso.hom_inv_id_apply e b)).symm
      _ = germ x (formSheafChartsAb sX d 0) htop
            (constFamily sX d ⊤ (e.hom b).down) :=
          stalk_augmentCharts_stalkConstIso_inv sX d x htop (e.hom b)
  -- push through the identification: the constant model germs agree
  have hmodel : germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx htop)
      (constFormSection d (op (imageOpen c (⊤ ⊓ sourceOpen c))) (e.hom a).down) =
      germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx htop)
        (constFormSection d (op (imageOpen c (⊤ ⊓ sourceOpen c))) (e.hom b).down) := by
    calc germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx htop)
          (constFormSection d (op (imageOpen c (⊤ ⊓ sourceOpen c))) (e.hom a).down)
        = chartStalkHom c hx 0 (germ x (formSheafChartsAb sX d 0) htop
            (constFamily sX d ⊤ (e.hom a).down)) :=
          (chartStalkHom_germ_constFamily c hx htop (e.hom a).down).symm
      _ = chartStalkHom c hx 0 (germ x (formSheafChartsAb sX d 0) htop
            (constFamily sX d ⊤ (e.hom b).down)) :=
          congrArg (fun t => chartStalkHom c hx 0 t) hcd
      _ = germ (c.1 x) (formSheafAb d 0) (mem_imageOpen_inf_source c hx htop)
            (constFormSection d (op (imageOpen c (⊤ ⊓ sourceOpen c))) (e.hom b).down) :=
          chartStalkHom_germ_constFamily c hx htop (e.hom b).down
  -- hence the constants agree on a smaller open, hence at `c x`
  obtain ⟨V, hxV, hVU, hres⟩ :=
    (germ_eq_iff (c.1 x) (formSheafAb d 0)
      (mem_imageOpen_inf_source c hx htop) _ _).mp hmodel
  have heval : ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0)
      (e.hom a).down =
      ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0) (e.hom b).down :=
    congrFun (congrArg Subtype.val hres) ⟨c.1 x, hxV⟩
  have hdown : (e.hom a).down = (e.hom b).down := by
    have h1 : (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin d → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0) (e.hom a).down) =
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin d → ℂ) ℂ (Fin 0)).symm
        (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin d → ℂ) (Fin 0) (e.hom b).down) :=
      congrArg (fun φ => (ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin d → ℂ) ℂ
        (Fin 0)).symm φ) heval
    exact ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin d → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom a).down).symm.trans
      (h1.trans ((ContinuousAlternatingMap.constOfIsEmptyLIE ℂ (Fin d → ℂ) ℂ
        (Fin 0)).symm_apply_apply (e.hom b).down))
  have hab' : e.hom a = e.hom b := ULift.ext _ _ hdown
  exact ((Iso.hom_inv_id_apply e a).symm.trans
    (congrArg (fun t => e.inv t) hab')).trans (Iso.hom_inv_id_apply e b)

end StalkExactness

/-! ### Smooth-scheme scope (chart supplied by smoothness) -/

section SmoothScope

/-- **Stalkwise exactness of the chartwise analytic de Rham complex in
positive degrees** (R2), at smooth-scheme scope: for a structure morphism
smooth of relative dimension `d`, at every point of the analytic
point-space, every closed chartwise `(p+1)`-form germ has a chartwise
`p`-form primitive germ. -/
theorem stalk_exact_pos_charts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] (p : ℕ) (x : ↑(TopCat.of (SPoints sX)))
    (s : ToType ((stalkAt x).obj (formSheafChartsAb sX d (p + 1))))
    (hs : (stalkAt x).map (dSheafFormsCharts sX d (p + 1)) s = 0) :
    ∃ t : ToType ((stalkAt x).obj (formSheafChartsAb sX d p)),
      (stalkAt x).map (dSheafFormsCharts sX d p) t = s := by
  obtain ⟨c, hc⟩ := exists_gluedChart_mem_source sX d x
  exact stalk_exact_pos_chart c hc p s hs

/-- **Stalkwise exactness of the chartwise analytic de Rham complex in
degree `0`** (R2), at smooth-scheme scope. -/
theorem stalk_exact_deg0_charts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] (x : ↑(TopCat.of (SPoints sX)))
    (t : ToType ((stalkAt x).obj (formSheafChartsAb sX d 0)))
    (ht : (stalkAt x).map (dSheafFormsCharts sX d 0) t = 0) :
    ∃ z : ToType ((stalkAt x).obj (Betti.bettiSheafC (TopCat.of (SPoints sX)))),
      (stalkAt x).map (augmentCharts sX d) z = t := by
  obtain ⟨c, hc⟩ := exists_gluedChart_mem_source sX d x
  exact stalk_exact_deg0_chart c hc t ht

/-- **Injectivity of the stalk of the chartwise augmentation** (R2), at
smooth-scheme scope. -/
theorem stalk_augmentCharts_injective (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] (x : ↑(TopCat.of (SPoints sX))) :
    Function.Injective ((stalkAt x).map (augmentCharts sX d)) := by
  obtain ⟨c, hc⟩ := exists_gluedChart_mem_source sX d x
  exact stalk_augmentCharts_injective_chart c hc

end SmoothScope

/-! ## 6. The certification: the augmentation is a quasi-isomorphism (R3)

The stalked-complex devices (ports of `PolydiscResolution.stalkReindex` /
`stalkSingle0` / `stalk_d` / `stalk_resolutionMap_f_zero` at the chartwise
complex), the stalkwise quasi-isomorphism, and the stalk-detection
conclusion. -/

section Certification

/-- The stalk of the degree-`p` reindexing isomorphism of the chartwise
complex, with its target typed at the chartwise forms sheaf (an ascribed
constant, the G-RA9 discipline). -/
def stalkReindexCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    (x : ↑(TopCat.of (SPoints sX))) :
    (stalkAt x).obj ((analyticDeRhamComplexChartsZ sX d).X (p : ℤ)) ≅
      (stalkAt x).obj (formSheafChartsAb sX d p) :=
  (stalkAt x).mapIso (reindexZXIso (analyticDeRhamComplexChartsN sX d) p)

/-- The stalk of the degree-0 identification of the single complex, typed at
the constant sheaf. -/
def stalkSingle0Charts (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (x : ↑(TopCat.of (SPoints sX))) :
    (stalkAt x).obj (((single (Sheaf (Opens.grothendieckTopology
          (TopCat.of (SPoints sX))) AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
        (Betti.bettiSheafC (TopCat.of (SPoints sX)))).X 0) ≅
      (stalkAt x).obj (Betti.bettiSheafC (TopCat.of (SPoints sX))) :=
  (stalkAt x).mapIso (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (SPoints sX))))

/-- The stalked differential of the reindexed chartwise complex in degrees
`(p, p+1)`, through the ascribed reindexing isomorphisms. -/
theorem stalk_d_charts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d p : ℕ)
    (x : ↑(TopCat.of (SPoints sX))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (analyticDeRhamComplexChartsZ sX d)).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (stalkReindexCharts sX d p x).hom ≫
        (stalkAt x).map (dSheafFormsCharts sX d p) ≫
          (stalkReindexCharts sX d (p + 1) x).inv := by
  have hde : (analyticDeRhamComplexChartsZ sX d).d (p : ℤ) ((p + 1 : ℕ) : ℤ) =
      (reindexZXIso (analyticDeRhamComplexChartsN sX d) p).hom ≫
        dSheafFormsCharts sX d p ≫
          (reindexZXIso (analyticDeRhamComplexChartsN sX d) (p + 1)).inv := by
    have h := reindexZ_d_eq (analyticDeRhamComplexChartsN sX d) p (p + 1)
    rw [analyticDeRhamComplexChartsN_d] at h
    exact h
  refine (congrArg (fun f => (stalkAt x).map f) hde).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map
    (reindexZXIso (analyticDeRhamComplexChartsN sX d) p).hom ≫ t)
    ((stalkAt x).map_comp _ _)

/-- The stalked degree-0 component of `augmentSingleCharts`, through the
ascribed isomorphisms. -/
theorem stalk_augmentSingleCharts_f_zero (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) (x : ↑(TopCat.of (SPoints sX))) :
    (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (augmentSingleCharts sX d)).f 0 =
      (stalkSingle0Charts sX x).hom ≫ (stalkAt x).map (augmentCharts sX d) ≫
        (stalkReindexCharts sX d 0 x).inv := by
  refine (congrArg (fun f => (stalkAt x).map f)
    (augmentSingleCharts_f_zero sX d)).trans ?_
  refine ((stalkAt x).map_comp _ _).trans ?_
  exact congrArg (fun t => (stalkAt x).map (singleObjXSelf (ComplexShape.up ℤ) 0
    (Betti.bettiSheafC (TopCat.of (SPoints sX)))).hom ≫ t)
    ((stalkAt x).map_comp _ _)

/-- **`augmentSingleCharts` is a quasi-isomorphism on every stalk** (for a
structure morphism smooth of relative dimension `d`).  Degree `0`:
injectivity of the augmentation plus stalkwise degree-0 exactness; positive
degrees: stalkwise exactness through the charts; negative degrees: both
complexes vanish.  Port of `PolydiscResolution.quasiIso_stalk_resolutionMap`
at the chartwise complex. -/
theorem quasiIso_stalk_augmentSingleCharts (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d sX] (x : ↑(TopCat.of (SPoints sX))) :
    QuasiIso (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentSingleCharts sX d)) := by
  -- zero objects in the stalked complexes
  have hSx : ∀ m : ℤ, m ≠ 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((single (Sheaf (Opens.grothendieckTopology
        (TopCat.of (SPoints sX))) AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
          (Betti.bettiSheafC (TopCat.of (SPoints sX))))).X m) := fun m hm =>
    (stalkAt x).map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 _ m hm)
  have hTneg : ∀ m : ℤ, m < 0 → IsZero ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ sX d)).X m) := fun m hm =>
    (stalkAt x).map_isZero (isZero_reindexZ_X (analyticDeRhamComplexChartsN sX d) m hm)
  -- exactness at degrees with vanishing middle object
  have hexact : ∀ (W : CochainComplex AddCommGrpCat ℤ) (m : ℤ),
      IsZero (W.X m) → W.ExactAt m := by
    intro W m h
    rw [HomologicalComplex.exactAt_iff]
    exact ShortComplex.exact_of_isZero_X₂ _ h
  -- the stalked differential, applied to elements
  have hd_app : ∀ (p : ℕ) (u : ToType ((((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ sX d)).X (p : ℤ))),
      (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (analyticDeRhamComplexChartsZ sX d)).d (p : ℤ) ((p + 1 : ℕ) : ℤ) u =
      (stalkReindexCharts sX d (p + 1) x).inv
        ((stalkAt x).map (dSheafFormsCharts sX d p)
          ((stalkReindexCharts sX d p x).hom u)) := by
    intro p u
    have h := ConcreteCategory.congr_hom (stalk_d_charts sX d p x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans
      (CategoryTheory.comp_apply _ _ _))
  -- the stalked degree-0 component, applied to elements
  have hf_app : ∀ u, ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentSingleCharts sX d)).f 0) u =
      (stalkReindexCharts sX d 0 x).inv ((stalkAt x).map (augmentCharts sX d)
        ((stalkSingle0Charts sX x).hom u)) := by
    intro u
    have h := ConcreteCategory.congr_hom (stalk_augmentSingleCharts_f_zero sX d x) u
    exact h.trans ((CategoryTheory.comp_apply _ _ u).trans
      (CategoryTheory.comp_apply _ _ _))
  rw [quasiIso_iff]
  intro m
  rcases eq_or_ne m 0 with rfl | h0
  · -- degree 0: `quasiIso_iff_of_zeros`
    rw [quasiIsoAt_iff' (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (augmentSingleCharts sX d)) (-1) 0 1
      (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)]
    have hf₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (SPoints sX)))))).f = 0 :=
      (hSx (-1) (by decide)).eq_of_src _ _
    have hg₁ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((single (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
            AddCommGrpCat) (ComplexShape.up ℤ) 0).obj
              (Betti.bettiSheafC (TopCat.of (SPoints sX)))))).g = 0 :=
      (hSx 1 (by decide)).eq_of_tgt _ _
    have hf₂ : ((shortComplexFunctor' _ _ (-1) 0 1).obj
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (analyticDeRhamComplexChartsZ sX d))).f = 0 :=
      (hTneg (-1) (by decide)).eq_of_src _ _
    rw [ShortComplex.quasiIso_iff_of_zeros
      ((shortComplexFunctor' _ _ (-1) 0 1).map
        (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (augmentSingleCharts sX d)))
      hf₁ hg₁ hf₂]
    constructor
    · -- exactness: `0`-form germs killed by `d` come from constants
      rw [ShortComplex.ab_exact_iff]
      intro t ht
      -- transport the closedness through the reindexing iso
      have hdt : (stalkAt x).map (dSheafFormsCharts sX d 0)
          ((stalkReindexCharts sX d 0 x).hom t) = 0 := by
        have h2 : (stalkReindexCharts sX d 1 x).inv
            ((stalkAt x).map (dSheafFormsCharts sX d 0)
              ((stalkReindexCharts sX d 0 x).hom t)) = 0 :=
          (hd_app 0 t).symm.trans ht
        have h3 := congrArg (fun u => (stalkReindexCharts sX d 1 x).hom u) h2
        have h4 : (stalkReindexCharts sX d 1 x).hom ((stalkReindexCharts sX d 1 x).inv
            ((stalkAt x).map (dSheafFormsCharts sX d 0)
              ((stalkReindexCharts sX d 0 x).hom t))) =
            (stalkAt x).map (dSheafFormsCharts sX d 0)
              ((stalkReindexCharts sX d 0 x).hom t) :=
          Iso.inv_hom_id_apply (stalkReindexCharts sX d 1 x) _
        have h5 : (stalkReindexCharts sX d 1 x).hom (0 : ToType ((stalkAt x).obj
            ((analyticDeRhamComplexChartsZ sX d).X ((1 : ℕ) : ℤ)))) = 0 :=
          map_zero (stalkReindexCharts sX d 1 x).hom.hom
        exact h4.symm.trans (h3.trans h5)
      obtain ⟨z', hz'⟩ := stalk_exact_deg0_charts sX d x
        ((stalkReindexCharts sX d 0 x).hom t) hdt
      refine ⟨(stalkSingle0Charts sX x).inv z', ?_⟩
      exact (hf_app ((stalkSingle0Charts sX x).inv z')).trans
        ((congrArg (fun u => (stalkReindexCharts sX d 0 x).inv
            ((stalkAt x).map (augmentCharts sX d) u))
          (Iso.inv_hom_id_apply (stalkSingle0Charts sX x) z')).trans
        ((congrArg (fun u => (stalkReindexCharts sX d 0 x).inv u) hz').trans
          (Iso.hom_inv_id_apply (stalkReindexCharts sX d 0 x) t)))
    · -- injectivity of the stalked degree-0 component
      show Mono ((((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (augmentSingleCharts sX d)).f 0)
      rw [AddCommGrpCat.mono_iff_injective]
      intro a b hab
      have h1 : (stalkReindexCharts sX d 0 x).inv
          ((stalkAt x).map (augmentCharts sX d) ((stalkSingle0Charts sX x).hom a)) =
          (stalkReindexCharts sX d 0 x).inv
          ((stalkAt x).map (augmentCharts sX d) ((stalkSingle0Charts sX x).hom b)) :=
        (hf_app a).symm.trans (hab.trans (hf_app b))
      have h2 : (stalkAt x).map (augmentCharts sX d) ((stalkSingle0Charts sX x).hom a) =
          (stalkAt x).map (augmentCharts sX d) ((stalkSingle0Charts sX x).hom b) :=
        (Iso.inv_hom_id_apply (stalkReindexCharts sX d 0 x) _).symm.trans
          ((congrArg (fun u => (stalkReindexCharts sX d 0 x).hom u) h1).trans
            (Iso.inv_hom_id_apply (stalkReindexCharts sX d 0 x) _))
      have h3 : (stalkSingle0Charts sX x).hom a = (stalkSingle0Charts sX x).hom b :=
        stalk_augmentCharts_injective sX d x h2
      exact (Iso.hom_inv_id_apply (stalkSingle0Charts sX x) a).symm.trans
        ((congrArg (fun u => (stalkSingle0Charts sX x).inv u) h3).trans
          (Iso.hom_inv_id_apply (stalkSingle0Charts sX x) b))
  rcases (show m < 0 ∨ 0 ≤ m by lia) with hneg | hpos
  · -- negative degrees: both stalked complexes are exact (zero middle)
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (augmentSingleCharts sX d)) m (hexact _ _ (hSx m h0))]
    exact hexact _ _ (hTneg m hneg)
  · -- positive degrees: stalkwise exactness through the charts
    obtain ⟨p', rfl⟩ : ∃ p' : ℕ, m = (p' : ℤ) :=
      ⟨m.toNat, (Int.toNat_of_nonneg hpos).symm⟩
    have hp'0 : p' ≠ 0 := by exact_mod_cast h0
    obtain ⟨p, rfl⟩ : ∃ p : ℕ, p' = p + 1 := ⟨p' - 1, by lia⟩
    rw [quasiIsoAt_iff_exactAt (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (augmentSingleCharts sX d)) ((p + 1 : ℕ) : ℤ)
      (hexact _ _ (hSx ((p + 1 : ℕ) : ℤ) h0))]
    rw [HomologicalComplex.exactAt_iff' (((stalkAt x).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (analyticDeRhamComplexChartsZ sX d)) ((p : ℕ) : ℤ)
      ((p + 1 : ℕ) : ℤ) ((p + 2 : ℕ) : ℤ)
      (by rw [CochainComplex.prev]; push_cast; ring)
      (by rw [CochainComplex.next]; push_cast; ring)]
    rw [ShortComplex.ab_exact_iff]
    intro s hs
    -- transport the closedness through the reindexing iso
    have hds : (stalkAt x).map (dSheafFormsCharts sX d (p + 1))
        ((stalkReindexCharts sX d (p + 1) x).hom s) = 0 := by
      have h2 : (stalkReindexCharts sX d (p + 2) x).inv
          ((stalkAt x).map (dSheafFormsCharts sX d (p + 1))
            ((stalkReindexCharts sX d (p + 1) x).hom s)) = 0 :=
        (hd_app (p + 1) s).symm.trans hs
      have h3 := congrArg (fun u => (stalkReindexCharts sX d (p + 2) x).hom u) h2
      have h4 : (stalkReindexCharts sX d (p + 2) x).hom
          ((stalkReindexCharts sX d (p + 2) x).inv
          ((stalkAt x).map (dSheafFormsCharts sX d (p + 1))
            ((stalkReindexCharts sX d (p + 1) x).hom s))) =
          (stalkAt x).map (dSheafFormsCharts sX d (p + 1))
            ((stalkReindexCharts sX d (p + 1) x).hom s) :=
        Iso.inv_hom_id_apply (stalkReindexCharts sX d (p + 2) x) _
      have h5 : (stalkReindexCharts sX d (p + 2) x).hom (0 : ToType ((stalkAt x).obj
          ((analyticDeRhamComplexChartsZ sX d).X ((p + 2 : ℕ) : ℤ)))) = 0 :=
        map_zero (stalkReindexCharts sX d (p + 2) x).hom.hom
      exact h4.symm.trans (h3.trans h5)
    obtain ⟨t', ht'⟩ := stalk_exact_pos_charts sX d p x
      ((stalkReindexCharts sX d (p + 1) x).hom s) hds
    refine ⟨(stalkReindexCharts sX d p x).inv t', ?_⟩
    exact (hd_app p ((stalkReindexCharts sX d p x).inv t')).trans
      ((congrArg (fun u => (stalkReindexCharts sX d (p + 1) x).inv
          ((stalkAt x).map (dSheafFormsCharts sX d p) u))
        (Iso.inv_hom_id_apply (stalkReindexCharts sX d p x) t')).trans
      ((congrArg (fun u => (stalkReindexCharts sX d (p + 1) x).inv u) ht').trans
        (Iso.hom_inv_id_apply (stalkReindexCharts sX d (p + 1) x) s)))

/-- **THE CERTIFICATION (R3)**: for a ℂ-scheme whose structure morphism is
smooth of relative dimension `d`, the augmentation
`augmentSingleCharts sX d : ℂ_const[0] ⟶ Ω^•_an(X_an)` of the chartwise
analytic de Rham complex is a quasi-isomorphism — the constant sheaf `ℂ` on
the analytic point-space `SPoints sX` is resolved by the chartwise analytic
de Rham complex.  Proof: quasi-isomorphisms of complexes of abelian sheaves
are detected on stalks (`StalkDetect.quasiIso_of_stalkwise_quasiIso`), and on
each stalk this is `quasiIso_stalk_augmentSingleCharts` (the model-space
resolution of `HodgePilot.PolydiscResolution` transported through the glued
charts).  The scope is `SPoints sX` for smooth `sX` and nothing broader. -/
instance quasiIso_augmentSingleCharts (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] : QuasiIso (augmentSingleCharts sX d) :=
  quasiIso_of_stalkwise_quasiIso (augmentSingleCharts sX d)
    (fun x => quasiIso_stalk_augmentSingleCharts sX d x)

end Certification

/-! ## 7. The consequence (R4) and the packaged e-input -/

section Assembly

/-- **Sheaf cohomology of the constant sheaf `ℂ` on the analytic point-space
of a smooth ℂ-scheme is computed by the hypercohomology of the chartwise
analytic de Rham complex** (R4):
`H^m(SPoints sX, ℂ) ≃+ ℍ^m(SPoints sX, Ω^•_an)` — the composite of
`HodgePilot.Hyper.sheafHyperHSingleEquiv` (sheaf cohomology is
hypercohomology of the single complex) with quasi-isomorphism invariance of
hypercohomology along `augmentSingleCharts` (the certification above).
Both sides are analytic-side sheaf-theoretic objects on the same space; no
comparison with any algebraic or singular theory is stated or implied. -/
def analyticDeRhamChartsEquiv (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d sX] (m : ℕ) :
    Betti.bettiC (TopCat.of (SPoints sX)) m ≃+
      spaceHyperH (TopCat.of (SPoints sX))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX))))
        (analyticDeRhamComplexChartsZ sX d) (m : ℤ) :=
  (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      (Betti.bettiSheafC (TopCat.of (SPoints sX))) m).trans
    (sheafHyperHEquivOfQuasiIso (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
      (zConstSheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX))))
      (augmentSingleCharts sX d) (m : ℤ))

/-- The forward map of `analyticDeRhamChartsEquiv` is the hypercohomology
functoriality along `augmentSingleCharts`, composed with the single-complex
bridge (definitional). -/
theorem analyticDeRhamChartsEquiv_apply (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d sX] (m : ℕ)
    (z : Betti.bettiC (TopCat.of (SPoints sX)) m) :
    analyticDeRhamChartsEquiv sX d m z =
      sheafHyperHMap (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
        (zConstSheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX))))
        (augmentSingleCharts sX d) (m : ℤ)
        (sheafHyperHSingleEquiv (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
          (Betti.bettiSheafC (TopCat.of (SPoints sX))) m z) :=
  rfl

/-- **The e-input at `SPoints`-scope, packaged**: `augmentSingleCharts`,
typed at the `CochainComplex.singleFunctor` spelling of the single complex
(the hypothesis shape of the junction machinery, as in
`PolydiscResolution.analyticResolutionInput` on the model space).  A
constructed chain map; it is a quasi-isomorphism at smooth-scheme scope by
the instance below. -/
def chartsResolutionInput (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ) :
    (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (TopCat.of (SPoints sX)))
          AddCommGrpCat.{0}) 0).obj
        (Betti.bettiSheafC (TopCat.of (SPoints sX))) ⟶
      analyticDeRhamComplexChartsZ sX d :=
  augmentSingleCharts sX d

instance quasiIso_chartsResolutionInput (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d sX] :
    QuasiIso (chartsResolutionInput sX d) :=
  inferInstanceAs (QuasiIso (augmentSingleCharts sX d))

end Assembly

end HodgePilot.ChartsResolution

end
