import HodgePilot.Hyper
import HodgePilot.HolomorphicSheaf
import HodgePilot.Betti
import Mathlib

/-! # Stalk detection of quasi-isomorphisms and the holomorphic de Rham
# complex of abelian sheaves on `ℂⁿ`

Resolution-assembly stages RA1 + RA2 (design memo `resolution_design_memo.md`).
This file provides, at the pinned Mathlib:

**RA1 — stalk detection (space-generic).**

* `hyperHEquivOfQuasiIso` — quasi-isomorphism invariance of the
  hypercohomology `HodgePilot.Hyper.hyperH`: a quasi-isomorphism `f : K ⟶ L`
  of cochain complexes over an abelian category induces an additive
  equivalence `ℍ^n(Z, K) ≃+ ℍ^n(Z, L)` whose forward map is literally
  `hyperHMap` (because `DerivedCategory.Q` inverts quasi-isomorphisms, as an
  instance at this pin); `sheafHyperHEquivOfQuasiIso` is the instantiation on
  abelian sheaves matching `Hyper.sheafHyperH`.
* `stalkAt x` — the stalk functor at a point `x` of a topological space, as
  the sheaf fiber of J. Riou's point of the site (`Opens.pointGrothendieckTopology`,
  `Mathlib/Topology/Sheaves/Points.lean`); it is exact, additive and
  preserves homology (instances).
* `quasiIso_of_stalkwise_quasiIso` — **a morphism of ℤ-indexed cochain
  complexes of abelian sheaves on a topological space which is a
  quasi-isomorphism on every stalk is a quasi-isomorphism**, via the
  conservative family of points of the site; `stalkwise_quasiIso_of_quasiIso`
  is the (formal) converse.
* Germ calculus for `AddCommGrpCat`-valued sheaves: `germ` (the canonical map
  from sections at `U ∋ x` to the stalk), `germ_res` (compatibility with
  restriction), `germ_jointly_surjective` (every stalk element is a germ),
  `germ_eq_iff` (two germs agree iff the sections agree on a smaller open),
  `germ_naturality` (germs are natural in the sheaf).
* `stalkConstIso` — the stalk of the constant sheaf is the coefficient group,
  with the characterization `toSheafify_germ_stalkConstIso` (the germ of a
  constant section maps to its value).

**RA2 — the holomorphic de Rham complex of abelian sheaves on `ℂⁿ`.**

* `omegaSheaf n W` — the sheaf of `C^ω` (ℂ-analytic) functions on `ℂⁿ` with
  values in a normed ℂ-vector space `W` (the vector-valued ω-instantiation of
  the structure-sheaf machinery, extending `HodgePilot.holomorphicSheaf`),
  with the `AnalyticOnNhd` dictionary in both directions and the
  `AddCommGrpCat`-valued packaging `omegaSheafAb`;
* `formSheafAb n p` — the sheaf `Ω^p_an` of holomorphic `p`-forms on `ℂⁿ`
  (sections over `U` are `C^ω` maps `U → (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ`, the
  pin's unbundled 2025 differential-forms layer);
* `dSection` / `dPresheafAb` / `dSheafForms` — the exterior derivative as a
  morphism of sheaves of abelian groups, via the local-extension idiom
  (`Filter.EventuallyEq.extDeriv_eq`), with `d ≫ d = 0`;
* `holomorphicDeRhamComplexN n` — **the holomorphic de Rham complex of
  abelian sheaves on `ℂⁿ`** (ℕ-indexed; `holomorphicDeRhamComplexZ` is the
  ℤ-reindexing, ready for the hypercohomology of `HodgePilot.Hyper`);
* `augment n` — the augmentation from the constant sheaf `ℂ`
  (`HodgePilot.Betti.bettiSheafC`, so downstream junctions are definitional)
  to the degree-0 forms sheaf, with `augment_comp_d : augment ≫ d = 0`.

## Claim discipline

RA1 entitles exactly: *quasi-isomorphisms of complexes of abelian sheaves on
a topological space are detected on stalks* — packaged from Mathlib's
2025–2026 points-of-sites machinery (J. Riou); ours is the packaging and the
complex-level statement.  RA2 constructs the holomorphic de Rham complex of
abelian sheaves on `ℂⁿ` together with its augmentation from the constant
sheaf — **no exactness, no resolution statement, no Poincaré lemma beyond
what `HodgePilot.HolomorphicSheaf` provides, and no comparison of any kind
with any other cohomology theory is stated, proved, claimed, or implied
here**.  In particular: the augmentation is a morphism of complexes-to-be,
not a quasi-isomorphism (that is a *future* stage, gated on stalkwise
exactness); "Betti" names the constant abelian sheaf of
`HodgePilot.Betti` and nothing else — no singular cohomology appears; and no
several-complex-variables statement is made (the differential-calculus
layer is dimension-generic, the analysis inputs are those already landed in
`HodgePilot.HolomorphicSheaf`).

## Credits

The points-of-sites machinery (`Mathlib/CategoryTheory/Sites/Point/*`,
`Mathlib/Topology/Sheaves/Points.lean`) and the `Ext`/derived-category
framework are by Joël Riou; the `LeftHomologyMapData … := default`
conjugation is the pattern of Mathlib's own
`quasiIso_map_iff_of_preservesLeftHomology`; the differential-forms layer
(`extDeriv`) is the pin's 2025 normed-space forms layer; the sheaf-complex
assembly mirrors `HodgePilot.DeRhamSheaf` (algebraic side) and the analytic
inputs are `HodgePilot.HolomorphicSheaf`.
-/

open CategoryTheory Category Limits Opposite TopologicalSpace HomologicalComplex

noncomputable section

namespace HodgePilot.StalkDetect

open HodgePilot.Hyper

/-! ## RA1a: quasi-isomorphism invariance of hypercohomology -/

section HyperInvariance

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

-- receipt: `Q` inverts quasi-isomorphisms, as an instance at this pin
example {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    IsIso (DerivedCategory.Q.map f) :=
  inferInstance

/-- **Quasi-isomorphism invariance of hypercohomology**: a quasi-isomorphism
`f : K ⟶ L` induces an additive equivalence `ℍ^n(Z, K) ≃+ ℍ^n(Z, L)` whose
forward map is `hyperHMap` — so the filtration/functoriality API of
`HodgePilot.Hyper` transports along quasi-isomorphisms with no further work. -/
def hyperHEquivOfQuasiIso (Z : C) {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [QuasiIso f] (n : ℤ) :
    hyperH Z K n ≃+ hyperH Z L n where
  toFun := hyperHMap Z f n
  invFun x := x ≫ (shiftFunctor _ n).map (inv (DerivedCategory.Q.map f))
  left_inv x := by
    dsimp only
    rw [hyperHMap_apply, Category.assoc, ← Functor.map_comp, IsIso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  right_inv x := by
    dsimp only
    rw [hyperHMap_apply, Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  map_add' := map_add _

@[simp]
lemma hyperHEquivOfQuasiIso_apply (Z : C) {K L : CochainComplex C ℤ}
    (f : K ⟶ L) [QuasiIso f] (n : ℤ) (x : hyperH Z K n) :
    hyperHEquivOfQuasiIso Z f n x = hyperHMap Z f n x :=
  rfl

end HyperInvariance

section SheafHyperInvariance

universe w v u

variable {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
  [HasSheafify J AddCommGrpCat.{w}]

/-- Quasi-isomorphism invariance of sheaf-level hypercohomology, matching
`HodgePilot.Hyper.sheafHyperH` (same `HasDerivedCategory.standard`
instantiation point). -/
def sheafHyperHEquivOfQuasiIso (Z : Sheaf J AddCommGrpCat.{w})
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ} (f : K ⟶ L) [QuasiIso f]
    (n : ℤ) :
    sheafHyperH J Z K n ≃+ sheafHyperH J Z L n :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hyperHEquivOfQuasiIso Z f n

lemma sheafHyperHEquivOfQuasiIso_apply (Z : Sheaf J AddCommGrpCat.{w})
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ} (f : K ⟶ L) [QuasiIso f]
    (n : ℤ) (x : sheafHyperH J Z K n) :
    sheafHyperHEquivOfQuasiIso J Z f n x = sheafHyperHMap J Z f n x :=
  rfl

end SheafHyperInvariance

/-! ## RA1b: stalk detection of quasi-isomorphisms

The stalk functors are the sheaf fibers of the points of the site of a
topological space (Riou's 2025–2026 points-of-sites machinery); they form a
conservative family, they are exact left adjoints, and quasi-isomorphisms of
complexes of abelian sheaves are detected on them. -/

section StalkDetection

universe u

variable {X : TopCat.{u}}

/-- The stalk functor at `x`, as the sheaf fiber of the point of the site
`(Opens X, Opens.grothendieckTopology X)` corresponding to `x`. -/
abbrev stalkAt (x : ↑X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  (Opens.pointGrothendieckTopology x).sheafFiber

-- instance receipts: the stalk functor is exact and preserves homology
example (x : ↑X) : PreservesFiniteLimits (stalkAt x) := inferInstance
example (x : ↑X) : PreservesFiniteColimits (stalkAt x) := inferInstance
example (x : ↑X) : (stalkAt x).PreservesHomology := inferInstance

/-- The stalk functor is additive (zero morphisms: it is a left adjoint of
the skyscraper functor; binary products: finite-limit preservation). -/
instance stalkAtAdditive (x : ↑X) : (stalkAt x).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- **Stalk detection of quasi-isomorphisms**: a morphism of ℤ-indexed
cochain complexes of abelian sheaves on a topological space which is a
quasi-isomorphism on every stalk is a quasi-isomorphism. -/
theorem quasiIso_of_stalkwise_quasiIso
    {K L : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℤ}
    (f : K ⟶ L)
    (h : ∀ x : ↑X, QuasiIso
      (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    QuasiIso f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff]
  have γ : ShortComplex.LeftHomologyMapData ((shortComplexFunctor _ _ n).map f)
      ((shortComplexFunctor _ _ n).obj K).leftHomologyData
      ((shortComplexFunctor _ _ n).obj L).leftHomologyData := default
  rw [γ.quasiIso_iff]
  rw [((Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology
    X).jointlyReflectIsomorphisms AddCommGrpCat.{u}).isIso_iff]
  rintro ⟨Φ, hΦ⟩
  obtain ⟨x⟩ := hΦ
  -- from the stalkwise hypothesis at `x`, in degree `n`:
  have hx : ShortComplex.QuasiIso
      ((stalkAt x).mapShortComplex.map ((shortComplexFunctor _ _ n).map f)) := by
    have := (h x).quasiIsoAt n
    rw [quasiIsoAt_iff] at this
    exact this
  rw [(γ.map (stalkAt x)).quasiIso_iff, ShortComplex.LeftHomologyMapData.map_φH] at hx
  exact hx

/-- The (formal) converse: a quasi-isomorphism of complexes of abelian
sheaves is a quasi-isomorphism on every stalk (the stalk functor is additive
and preserves homology). -/
theorem stalkwise_quasiIso_of_quasiIso
    {K L : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℤ}
    (f : K ⟶ L) [QuasiIso f] (x : ↑X) :
    QuasiIso (((stalkAt x).mapHomologicalComplex (ComplexShape.up ℤ)).map f) :=
  inferInstance

end StalkDetection

/-! ## RA1c: germ calculus for abelian sheaves on a space

Elements of the stalk `(stalkAt x).obj F` are germs of sections, with the
standard filtered-colimit calculus, re-exported from the points-of-sites
germ API in the vocabulary of sheaves on a topological space. -/

section GermCalculus

universe u

variable {X : TopCat.{u}} (x : ↑X)

/-- The element of the fiber of the point of the site at `x` determined by
`x ∈ U`, with its type ascribed to the fiber (keeping goals type-correct at
instance transparency — gotcha G-RA9). -/
def fiberPt {U : Opens ↑X} (hx : x ∈ U) :
    (Opens.pointGrothendieckTopology x).fiber.obj U :=
  ⟨⟨hx⟩⟩

/-- The germ map at `x ∈ U`: from sections of an abelian sheaf over `U` to
the stalk at `x`. -/
def germ (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U : Opens ↑X} (hx : x ∈ U) :
    F.obj.obj (op U) ⟶ (stalkAt x).obj F :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber U (fiberPt x hx) F.obj

/-- Germs are compatible with restriction: the germ of the restriction to a
smaller open is the germ of the section. -/
theorem germ_res (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U V : Opens ↑X} (hVU : V ≤ U) (hx : x ∈ V) :
    F.obj.map (homOfLE hVU).op ≫ germ x F hx = germ x F (hVU hx) := by
  refine ((Opens.pointGrothendieckTopology x).toPresheafFiber_w
    (homOfLE hVU : V ⟶ U) (fiberPt x hx) F.obj).trans ?_
  exact congrArg (fun y => (Opens.pointGrothendieckTopology x).toPresheafFiber U y F.obj)
    (Subsingleton.elim _ _)

/-- Every element of the stalk at `x` is the germ of a section over some open
neighbourhood of `x`. -/
theorem germ_jointly_surjective
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (s : ToType ((stalkAt x).obj F)) :
    ∃ (U : Opens ↑X) (hx : x ∈ U) (z : ToType (F.obj.obj (op U))),
      germ x F hx z = s := by
  obtain ⟨U, pt, z, hz⟩ :=
    (Opens.pointGrothendieckTopology x).toPresheafFiber_jointly_surjective (P := F.obj) s
  exact ⟨U, pt.down.down, z, hz⟩

/-- Two germs at `x` of sections over `U` agree iff the sections agree after
restriction to some smaller open neighbourhood of `x`. -/
theorem germ_eq_iff (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    {U : Opens ↑X} (hx : x ∈ U) (z₁ z₂ : ToType (F.obj.obj (op U))) :
    germ x F hx z₁ = germ x F hx z₂ ↔
      ∃ (V : Opens ↑X) (_ : x ∈ V) (hVU : V ≤ U),
        F.obj.map (homOfLE hVU).op z₁ = F.obj.map (homOfLE hVU).op z₂ := by
  constructor
  · intro h
    obtain ⟨V, f, y, -, hf⟩ :=
      ((Opens.pointGrothendieckTopology x).toPresheafFiber_eq_iff' (P := F.obj)
        U (fiberPt x hx) z₁ z₂).mp h
    exact ⟨V, y.down.down, leOfHom f, hf⟩
  · rintro ⟨V, hxV, hVU, hres⟩
    exact ((Opens.pointGrothendieckTopology x).toPresheafFiber_eq_iff' (P := F.obj)
      U (fiberPt x hx) z₁ z₂).mpr
      ⟨V, homOfLE hVU, fiberPt x hxV, Subsingleton.elim _ _, hres⟩

/-- Germs are natural in the sheaf: taking germs commutes with applying a
morphism of sheaves. -/
theorem germ_naturality
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : F ⟶ G)
    {U : Opens ↑X} (hx : x ∈ U) :
    germ x F hx ≫ (stalkAt x).map φ = φ.hom.app (op U) ≫ germ x G hx :=
  (Opens.pointGrothendieckTopology x).toPresheafFiber_naturality φ.hom U (fiberPt x hx)

end GermCalculus

/-! ## RA1d: the stalk of the constant sheaf -/

section ConstantStalk

universe u

variable {X : TopCat.{u}} (x : ↑X)

/-- The fiber of the *constant presheaf* at `M` is `M`: the colimit of the
constant diagram over the (filtered, hence connected) category of elements of
the fiber functor. -/
def constFiberIso (M : AddCommGrpCat.{u}) :
    (Opens.pointGrothendieckTopology x).presheafFiber.obj
      ((Functor.const (Opens ↑X)ᵒᵖ).obj M) ≅ M :=
  colimit.isoColimitCocone
    ⟨(Limits.constCocone ((Opens.pointGrothendieckTopology x).fiber.Elementsᵒᵖ) M :
        Cocone _),
      (Limits.isColimitConstCocone _ M : IsColimit _)⟩

theorem toPresheafFiber_constFiberIso (M : AddCommGrpCat.{u}) {U : Opens ↑X}
    (hx : x ∈ U) :
    (Opens.pointGrothendieckTopology x).toPresheafFiber U (fiberPt x hx)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M) ≫ (constFiberIso x M).hom = 𝟙 M :=
  colimit.isoColimitCocone_ι_hom _ _

/-- **The stalk of the constant sheaf is the coefficient group**: for any
point `x` and any abelian group `M`, the stalk at `x` of the constant sheaf
at `M` is `M` (sheafification preserves stalks, and the fiber of a constant
presheaf over the connected category of elements is the constant value). -/
def stalkConstIso (M : AddCommGrpCat.{u}) :
    (stalkAt x).obj ((constantSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).obj M) ≅ M :=
  (asIso ((Opens.pointGrothendieckTopology x).presheafFiber.map
    (toSheafify (Opens.grothendieckTopology X)
      ((Functor.const (Opens ↑X)ᵒᵖ).obj M)))).symm ≪≫ constFiberIso x M

theorem toPresheafFiber_const_eq_constFiberIso_inv (M : AddCommGrpCat.{u})
    {U : Opens ↑X} (hx : x ∈ U) :
    (Opens.pointGrothendieckTopology x).toPresheafFiber U (fiberPt x hx)
      ((Functor.const (Opens ↑X)ᵒᵖ).obj M) = (constFiberIso x M).inv :=
  (Iso.comp_hom_eq_id (constFiberIso x M)).mp (toPresheafFiber_constFiberIso x M hx)

/-- Characterization of `stalkConstIso`: `toSheafify` followed by the germ
map at `x ∈ U` is the inverse of `stalkConstIso` — i.e. the germ at `x` of
the constant section with value `c` corresponds to `c` under
`stalkConstIso`. -/
theorem toSheafify_comp_germ (M : AddCommGrpCat.{u}) {U : Opens ↑X}
    (hx : x ∈ U) :
    (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M)).app (op U) ≫
      germ x ((constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{u}).obj M) hx = (stalkConstIso x M).inv := by
  have h1 : (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M)).app (op U) ≫
      germ x ((constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{u}).obj M) hx =
      (Opens.pointGrothendieckTopology x).toPresheafFiber U (fiberPt x hx)
          ((Functor.const (Opens ↑X)ᵒᵖ).obj M) ≫
        (Opens.pointGrothendieckTopology x).presheafFiber.map
          (toSheafify (Opens.grothendieckTopology X)
            ((Functor.const (Opens ↑X)ᵒᵖ).obj M)) :=
    ((Opens.pointGrothendieckTopology x).toPresheafFiber_naturality
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M)) U (fiberPt x hx)).symm
  exact h1.trans (congrArg
    (· ≫ (Opens.pointGrothendieckTopology x).presheafFiber.map
      (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M)))
    (toPresheafFiber_const_eq_constFiberIso_inv x M hx))

/-- The germ at `x` of the constant section with value `c` maps to `c` under
`stalkConstIso`. -/
theorem toSheafify_germ_stalkConstIso (M : AddCommGrpCat.{u}) {U : Opens ↑X}
    (hx : x ∈ U) :
    (toSheafify (Opens.grothendieckTopology X)
        ((Functor.const (Opens ↑X)ᵒᵖ).obj M)).app (op U) ≫
      germ x ((constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat.{u}).obj M) hx ≫ (stalkConstIso x M).hom = 𝟙 M := by
  rw [← Category.assoc, toSheafify_comp_germ]
  exact (stalkConstIso x M).inv_hom_id

end ConstantStalk

/-! ## RA2a: vector-valued `C^ω` sheaves on `ℂⁿ`

The ω-instantiation of the structure-sheaf machinery at a normed ℂ-vector
target `W` (`HodgePilot.holomorphicSheaf` is the case `W = ℂ`, up to the
model); holomorphic `p`-forms are the case
`W = (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ`. -/

section OmegaSheaf

open Manifold
open scoped ContDiff

variable (n : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The sheaf of `C^ω` (ℂ-analytic) functions on `ℂⁿ` with values in a
normed ℂ-vector space `W`, as a sheaf of types. -/
def omegaSheaf : TopCat.Sheaf (Type) (TopCat.of (Fin n → ℂ)) :=
  (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ, Fin n → ℂ)) (I' := 𝓘(ℂ, W)) ω).sheaf
    (Fin n → ℂ) W

/-- Sections of `omegaSheaf n W` over `U` are *definitionally* the bundled
`C^ω` maps `U → W`. -/
lemma omegaSheaf_obj_eq (U : (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ) :
    (omegaSheaf n W).presheaf.obj U =
      ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, W) (unop U : Opens (Fin n → ℂ)) W ω := rfl

/-- Sections carry a (pointwise) abelian group structure: `W` is an additive
Lie group over the model `𝓘(ℂ, W)` at every smoothness exponent. -/
instance omegaSheaf.instAddCommGroupSections (U : (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ) :
    AddCommGroup ((omegaSheaf n W).presheaf.obj U) :=
  inferInstanceAs <| AddCommGroup
    (ContMDiffMap 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, W) (unop U : Opens (Fin n → ℂ)) W ω)

variable {n W}

open Classical in
/-- A section of `omegaSheaf n W` over `U`, extended by junk (`0`) to a
globally defined function `ℂⁿ → W`. -/
def sectionExtendV {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n W).presheaf.obj (op U)) : (Fin n → ℂ) → W :=
  fun y => if h : y ∈ U then f.1 ⟨y, h⟩ else 0

@[simp] lemma sectionExtendV_apply_of_mem {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n W).presheaf.obj (op U)) {y : Fin n → ℂ} (hy : y ∈ U) :
    sectionExtendV f y = f.1 ⟨y, hy⟩ :=
  dif_pos hy

/-- **Sections are analytic**: a section of `omegaSheaf n W` over `U`,
extended by junk, is analytic at every point of `U`. -/
theorem analyticOnNhd_sectionExtendV [CompleteSpace W]
    {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n W).presheaf.obj (op U)) :
    AnalyticOnNhd ℂ (sectionExtendV f) (U : Set (Fin n → ℂ)) := by
  intro y hy
  have hf : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, W) ω f.1 := f.2
  have h1 : (fun z : ↥U => sectionExtendV f ↑z) = f.1 :=
    funext fun z => dif_pos z.2
  have h2 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, W) ω
      (fun z : ↥U => sectionExtendV f ↑z) ⟨y, hy⟩ := by
    rw [h1]; exact hf ⟨y, hy⟩
  have h3 : ContDiffAt ℂ ω (sectionExtendV f) y :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h2)
  exact analyticWithinAt_univ.mp (contDiffWithinAt_omega_iff_analyticWithinAt.mp h3)

/-- **Analytic functions restrict to sections**: the restriction to `U` of a
`W`-valued function analytic at every point of `U` is a section of
`omegaSheaf n W`. -/
def sectionOfAnalyticOnNhdV [CompleteSpace W] {U : Opens (TopCat.of (Fin n → ℂ))}
    {g : (Fin n → ℂ) → W} (hg : AnalyticOnNhd ℂ g (U : Set (Fin n → ℂ))) :
    (omegaSheaf n W).presheaf.obj (op U) :=
  ⟨fun y => g ↑y, fun y =>
    contMDiffAt_subtype_iff.mpr ((hg ↑y y.2).contDiffAt.contMDiffAt)⟩

@[simp] lemma sectionOfAnalyticOnNhdV_apply [CompleteSpace W]
    {U : Opens (TopCat.of (Fin n → ℂ))}
    {g : (Fin n → ℂ) → W} (hg : AnalyticOnNhd ℂ g (U : Set (Fin n → ℂ)))
    (y : ↥U) :
    (sectionOfAnalyticOnNhdV hg).1 y = g ↑y := rfl

/-- Extension-by-junk is unchanged (on the smaller open) by restricting the
section first. -/
lemma sectionExtendV_map_eq {U V : Opens (TopCat.of (Fin n → ℂ))} (hVU : V ≤ U)
    (f : (omegaSheaf n W).presheaf.obj (op U)) {y : Fin n → ℂ} (hy : y ∈ V) :
    sectionExtendV ((omegaSheaf n W).presheaf.map (homOfLE hVU).op f) y =
      sectionExtendV f y := by
  rw [sectionExtendV_apply_of_mem _ hy, sectionExtendV_apply_of_mem f (hVU hy)]
  rfl

variable (n W)

/-- The presheaf of abelian groups underlying `omegaSheaf n W`. -/
def omegaPresheafAb : TopCat.Presheaf AddCommGrpCat (TopCat.of (Fin n → ℂ)) where
  obj U := AddCommGrpCat.of ((omegaSheaf n W).presheaf.obj U)
  map h := AddCommGrpCat.ofHom
    (ContMDiffMap.restrictAddMonoidHom 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, W) W (leOfHom h.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `omegaSheaf n W` as a sheaf of abelian groups, typed over the site of
opens of `ℂⁿ` so that the stalk and hypercohomology machinery consume it
without transport. -/
def omegaSheafAb :
    Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))) AddCommGrpCat :=
  ⟨omegaPresheafAb n W, by
    rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat)]
    exact (omegaSheaf n W).property⟩

lemma omegaSheafAb_obj (U : (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ) :
    (omegaSheafAb n W).obj.obj U =
      AddCommGrpCat.of ((omegaSheaf n W).presheaf.obj U) := rfl

end OmegaSheaf

/-! ## RA2b: the sheaves of holomorphic forms and their differential -/

section Forms

open Manifold
open scoped ContDiff

/-- The target space of holomorphic `p`-forms on `ℂⁿ` (the pin's unbundled
2025 differential-forms layer). -/
abbrev FormSpace (n p : ℕ) : Type := (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ

/-- **`Ω^p_an` on `ℂⁿ`**: the sheaf of holomorphic `p`-forms, as a sheaf of
abelian groups on the site of opens of `ℂⁿ`. -/
abbrev formSheafAb (n p : ℕ) :
    Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))) AddCommGrpCat :=
  omegaSheafAb n (FormSpace n p)

variable {n p : ℕ}

/-- The exterior derivative on sections of `Ω^p_an` over `U`: extend by junk,
apply `extDeriv`, restrict.  The junk is invisible to `extDeriv` (it only
sees germs), and the result is analytic on `U`. -/
def dSection {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n (FormSpace n p)).presheaf.obj (op U)) :
    (omegaSheaf n (FormSpace n (p + 1))).presheaf.obj (op U) :=
  sectionOfAnalyticOnNhdV
    (AnalyticOnNhd.extDeriv_analytic U.isOpen (analyticOnNhd_sectionExtendV f))

@[simp] lemma dSection_apply {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n (FormSpace n p)).presheaf.obj (op U)) (y : ↥U) :
    (dSection f).1 y = extDeriv (sectionExtendV f) ↑y := rfl

/-- `dSection` is additive. -/
theorem dSection_add {U : Opens (TopCat.of (Fin n → ℂ))}
    (f g : (omegaSheaf n (FormSpace n p)).presheaf.obj (op U)) :
    dSection (f + g) = dSection f + dSection g := by
  refine Subtype.ext (funext fun y => ?_)
  have hfg : sectionExtendV (f + g) =
      fun z => sectionExtendV f z + sectionExtendV g z := by
    funext z
    by_cases hz : z ∈ U
    · rw [sectionExtendV_apply_of_mem _ hz, sectionExtendV_apply_of_mem f hz,
        sectionExtendV_apply_of_mem g hz]
      rfl
    · simp only [sectionExtendV, dif_neg hz, add_zero]
  show extDeriv (sectionExtendV (f + g)) ↑y =
    extDeriv (sectionExtendV f) ↑y + extDeriv (sectionExtendV g) ↑y
  rw [hfg]
  exact extDeriv_fun_add
    (analyticOnNhd_sectionExtendV f ↑y y.2).differentiableAt
    (analyticOnNhd_sectionExtendV g ↑y y.2).differentiableAt

/-- `dSection` commutes with restriction (`extDeriv` only sees germs). -/
theorem dSection_map {U V : Opens (TopCat.of (Fin n → ℂ))} (hVU : V ≤ U)
    (f : (omegaSheaf n (FormSpace n p)).presheaf.obj (op U)) :
    dSection ((omegaSheaf n (FormSpace n p)).presheaf.map (homOfLE hVU).op f) =
      (omegaSheaf n (FormSpace n (p + 1))).presheaf.map (homOfLE hVU).op
        (dSection f) := by
  refine Subtype.ext (funext fun y => ?_)
  show extDeriv (sectionExtendV
      ((omegaSheaf n (FormSpace n p)).presheaf.map (homOfLE hVU).op f)) ↑y =
    extDeriv (sectionExtendV f) ↑y
  exact Filter.EventuallyEq.extDeriv_eq
    (Filter.eventuallyEq_of_mem (V.isOpen.mem_nhds y.2)
      (fun z hz => sectionExtendV_map_eq hVU f hz))

/-- The exterior derivative of a constant form vanishes. -/
theorem extDeriv_const_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {q : ℕ}
    (φ : E [⋀^Fin q]→L[ℂ] F) (x : E) :
    extDeriv (fun _ : E => φ) x = 0 := by
  show ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℂ (fun _ : E => φ) x) = 0
  rw [fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ E F)

/-- `d ∘ d = 0` on sections. -/
theorem dSection_dSection {U : Opens (TopCat.of (Fin n → ℂ))}
    (f : (omegaSheaf n (FormSpace n p)).presheaf.obj (op U)) :
    dSection (dSection f) = 0 := by
  refine Subtype.ext (funext fun y => ?_)
  show extDeriv (sectionExtendV (dSection f)) ↑y = 0
  have heq : sectionExtendV (dSection f) =ᶠ[nhds (↑y : Fin n → ℂ)]
      extDeriv (sectionExtendV f) :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds y.2)
      (fun z hz => sectionExtendV_apply_of_mem (dSection f) hz)
  rw [heq.extDeriv_eq]
  exact extDeriv_extDeriv_of_analytic (analyticOnNhd_sectionExtendV f ↑y y.2)

variable (n p)

/-- The exterior derivative as a morphism of `AddCommGrpCat`-valued
presheaves on `ℂⁿ`. -/
def dPresheafAb :
    omegaPresheafAb n (FormSpace n p) ⟶ omegaPresheafAb n (FormSpace n (p + 1)) where
  app U := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun f => dSection f) (fun f g => dSection_add f g))
  naturality U V i := by
    ext f
    exact dSection_map (leOfHom i.unop) f

/-- **The exterior derivative as a morphism of sheaves** `Ω^p_an ⟶ Ω^{p+1}_an`. -/
def dSheafForms : formSheafAb n p ⟶ formSheafAb n (p + 1) :=
  ⟨dPresheafAb n p⟩

theorem dSheafForms_comp_dSheafForms :
    dSheafForms n p ≫ dSheafForms n (p + 1) = 0 := by
  apply Sheaf.hom_ext
  show dPresheafAb n p ≫ dPresheafAb n (p + 1) = 0
  ext U f
  exact dSection_dSection f

end Forms

/-! ## RA2c: the holomorphic de Rham complex and its augmentation -/

section Complex

open ContinuousAlternatingMap

/-- **The holomorphic de Rham complex of abelian sheaves on `ℂⁿ`**
(ℕ-indexed). -/
def holomorphicDeRhamComplexN (n : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      AddCommGrpCat) ℕ :=
  CochainComplex.of (fun p => formSheafAb n p) (fun p => dSheafForms n p)
    (fun p => dSheafForms_comp_dSheafForms n p)

@[simp] theorem holomorphicDeRhamComplexN_X (n p : ℕ) :
    (holomorphicDeRhamComplexN n).X p = formSheafAb n p := rfl

theorem holomorphicDeRhamComplexN_d (n p : ℕ) :
    (holomorphicDeRhamComplexN n).d p (p + 1) = dSheafForms n p :=
  CochainComplex.of_d (fun q => formSheafAb n q) (fun q => dSheafForms n q) p

theorem holomorphicDeRhamComplexN_d_zero_one (n : ℕ) :
    (holomorphicDeRhamComplexN n).d 0 1 = dSheafForms n 0 :=
  CochainComplex.of_d (fun q => formSheafAb n q) (fun q => dSheafForms n q) 0

/-- The holomorphic de Rham complex of abelian sheaves on `ℂⁿ`, reindexed
over `ℤ` (zero in negative degrees), ready for the hypercohomology machinery
of `HodgePilot.Hyper`. -/
def holomorphicDeRhamComplexZ (n : ℕ) :
    CochainComplex (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      AddCommGrpCat) ℤ :=
  Hyper.reindexZ (holomorphicDeRhamComplexN n)

/-- The constant `0`-form section with value `c`. -/
def constFormSection (n : ℕ) (U : (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ) (c : ℂ) :
    (omegaSheaf n (FormSpace n 0)).presheaf.obj U :=
  ⟨fun _ => constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) c, contMDiff_const⟩

theorem constFormSection_add (n : ℕ) (U : (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ)
    (c c' : ℂ) :
    constFormSection n U (c + c') =
      constFormSection n U c + constFormSection n U c' :=
  rfl

/-- The augmentation at presheaf level: `ℂ`-constants (coefficients as in
`HodgePilot.Betti.bettiSheafC`, i.e. `ULift ℂ`) to constant `0`-forms. -/
def augmentPresheaf (n : ℕ) :
    (Functor.const (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
        (AddCommGrpCat.of (ULift.{0} ℂ)) ⟶ omegaPresheafAb n (FormSpace n 0) where
  app U := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun c => constFormSection n U c.down)
      (fun c c' => constFormSection_add n U c.down c'.down))
  naturality _ _ _ := rfl

/-- **The augmentation of the holomorphic de Rham complex**: from the
constant sheaf `ℂ` (`HodgePilot.Betti.bettiSheafC`, so that downstream
junctions are definitional) to the degree-0 forms sheaf. -/
def augment (n : ℕ) :
    Betti.bettiSheafC (TopCat.of (Fin n → ℂ)) ⟶ formSheafAb n 0 :=
  ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
    AddCommGrpCat).homEquiv _ _).symm (augmentPresheaf n)

theorem augment_homEquiv (n : ℕ) :
    ((sheafificationAdjunction (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
      AddCommGrpCat).homEquiv _ _) (augment n) = augmentPresheaf n :=
  Equiv.apply_symm_apply _ _

instance sheafToPresheafAdditive {C₀ : Type*} [Category C₀]
    (J : GrothendieckTopology C₀) (A : Type*) [Category A] [Preadditive A] :
    (sheafToPresheaf J A).Additive :=
  ⟨rfl⟩

/-- The factorization of the augmentation through `toSheafify`, at presheaf
level: over each open, the augmentation of a constant is the constant
`0`-form section (the interface consumed by stalkwise computations). -/
theorem toSheafify_comp_augment (n : ℕ) :
    toSheafify (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
        ((Functor.const (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{0} ℂ))) ≫
      (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
        AddCommGrpCat).map (augment n) = augmentPresheaf n := by
  have h := augment_homEquiv n
  rwa [Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app] at h

theorem augmentPresheaf_comp_d (n : ℕ) :
    augmentPresheaf n ≫ dPresheafAb n 0 = 0 := by
  ext U c
  show dSection (constFormSection n U c.down) = 0
  refine Subtype.ext (funext fun y => ?_)
  show extDeriv (sectionExtendV (constFormSection n U c.down)) ↑y = 0
  have heq : sectionExtendV (constFormSection n U c.down)
      =ᶠ[nhds (↑y : Fin n → ℂ)]
      (fun _ => constOfIsEmpty ℂ (Fin n → ℂ) (Fin 0) c.down) :=
    Filter.eventuallyEq_of_mem ((unop U).isOpen.mem_nhds y.2)
      (fun z hz => sectionExtendV_apply_of_mem _ hz)
  rw [heq.extDeriv_eq]
  exact extDeriv_const_eq_zero _ _

theorem augment_comp_dSheafForms (n : ℕ) :
    augment n ≫ dSheafForms n 0 = 0 := by
  have key : ∀ (γ : (presheafToSheaf
        (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ))) AddCommGrpCat).obj
          ((Functor.const (Opens (TopCat.of (Fin n → ℂ)))ᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{0} ℂ))) ⟶ formSheafAb n 0),
      ((sheafificationAdjunction _ _).homEquiv _ _) γ = augmentPresheaf n →
        γ ≫ dSheafForms n 0 = 0 := by
    intro γ hγ
    refine ((sheafificationAdjunction _ _).homEquiv _ _).injective ?_
    calc ((sheafificationAdjunction _ _).homEquiv _ _) (γ ≫ dSheafForms n 0)
        = ((sheafificationAdjunction _ _).homEquiv _ _) γ ≫
            (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
              AddCommGrpCat).map (dSheafForms n 0) :=
          (sheafificationAdjunction _ _).homEquiv_naturality_right γ (dSheafForms n 0)
      _ = augmentPresheaf n ≫
            (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of (Fin n → ℂ)))
              AddCommGrpCat).map (dSheafForms n 0) :=
          congrArg (· ≫ _) hγ
      _ = 0 := augmentPresheaf_comp_d n
      _ = ((sheafificationAdjunction _ _).homEquiv _ _) 0 := by
          rw [Adjunction.homEquiv_unit, Functor.map_zero]
          exact comp_zero.symm
  exact key (augment n) (augment_homEquiv n)

/-- **The augmentation is killed by the differential**: `augment ≫ d = 0`
(the derivative of a constant vanishes).  Together with
`holomorphicDeRhamComplexN` this is exactly the input shape for the
`mkHomFromSingle` chain map of the (future, separate) resolution stage. -/
theorem augment_comp_d (n : ℕ) :
    augment n ≫ (holomorphicDeRhamComplexN n).d 0 1 = 0 := by
  rw [holomorphicDeRhamComplexN_d_zero_one]
  exact augment_comp_dSheafForms n

end Complex

end HodgePilot.StalkDetect
