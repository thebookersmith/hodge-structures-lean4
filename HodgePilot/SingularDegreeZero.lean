import HodgePilot.Betti
import HodgePilot.SingularCohomology
import HodgePilot.LocallyContractible

/-!
# The degree-0 comparison: sheaf cohomology of the constant sheaf vs. singular cohomology

This file proves the **degree-0 rung** (stage D0 of the P4-`Prop`
(`SingularSheafComparison`) campaign memo) of the
future comparison between the program's two cohomology carriers, and only that
rung.  The two carriers are, verbatim per the comparison discipline:

* the **sheaf cohomology of the constant sheaf** — `HodgePilot.Betti.bettiQ X n`,
  Riou's `Sheaf.H` (an `Ext` group) of the constant abelian sheaf with values
  `ULift ℚ` on `X` ("Betti" is only ever a gloss for exactly this object); and
* the **genuine singular cohomology** —
  `HodgePilot.SingularCohomology.singularCohomologyFunctor n`, the cohomology of
  the `ℚ`-linear dual of Mathlib's singular chain complex.

The two are distinct constructions; they coincide only classically, and the
statement identifying them in **all** degrees (the planned Prop
`SingularSheafComparison`, P4 in the commentary of `HodgePilot.HodgePredicate`)
remains a *future, currently unproven and undeclared* statement — nothing in
this file states, declares, or implies it.  What this file proves is exactly
the **degree-0 case**, in the form of a constructed additive equivalence, on
the class of **locally path-connected** spaces (and, by the SLC flag of
`HodgePilot.LocallyContractible`, on the analytic point-spaces of smooth
ℂ-schemes).  Every statement below that mentions both carriers names the
degree 0 in the same breath; no degree ≥ 1 statement of any comparison kind
appears here, and the word "singular" below always refers to the genuine
singular-cochain carrier, never to a sheaf-theoretic object.

## Contents

**Z1 (locally constant functions vs. path components).**
`locallyConstantEquivZerothHomotopy`: on a locally path-connected space,
locally constant functions are exactly functions on `ZerothHomotopy` (the set
of path components).

**Z2 (degree-0 sheaf side).**  The constant abelian sheaf is identified with
the concrete sheaf of locally constant functions (`locConstSheaf`) by a map
constructed from the sheafification unit and shown bijective on stalks
(`constantSheafToLocConst`); evaluating at the top open and composing with
`HodgePilot.Betti.globalSectionsEquiv` computes, on **any** space,
`bettiQ X 0 ≃+ LocallyConstant X (ULift ℚ)`
(`bettiZeroEquivLocallyConstant`), hence on locally path-connected spaces
`bettiQ X 0 ≃+ (ZerothHomotopy X → ℚ)` (`bettiZeroEquivZerothHomotopy`).
These are statements about the sheaf-theoretic carrier alone.

**Degree-0 singular side.**  For a chain complex `K` of `ℚ`-modules, the
degree-0 cohomology of its dual cochain complex is the dual of `H₀ K`
(`dualHomologyZeroEquiv` — left-exactness of `Hom(-, ℚ)` in the only degree
where no exactness input is needed); combined with Mathlib's
`TopCat.singularHomology₀Iso` (H₀ = free module on path components) this
computes, on **any** space, the degree-0 singular cohomology as
`(singularCohomologyFunctor 0).obj (op X) ≃+ (ZerothHomotopy X → ℚ)`
(`singularCohomologyZeroEquiv`).  This is a statement about the genuine
singular carrier alone.

**Z3 (the degree-0 comparison).**  Splicing the two sides along
`ZerothHomotopy X → ℚ`:

* `comparisonDegreeZero` — for `X : TopCat.{0}` locally path-connected, a
  constructed additive equivalence, **in degree 0 only**, between the genuine
  degree-0 singular cohomology `(singularCohomologyFunctor 0).obj (op X)` and
  the degree-0 sheaf cohomology of the constant sheaf `bettiQ X 0`;
* `comparisonDegreeZeroSPoints` / `comparisonDegreeZeroCPoints` — its
  instantiations on the analytic point-spaces of smooth ℂ-schemes (via the
  SLC flag `HodgePilot.LocallyContractible`), scheme-level and affine;
* `nonempty_comparisonDegreeZero…` — the same content in the
  normalization-free existence form used by the statement-assembly files.

## Claim discipline

The entitled sentence, and the ceiling of this file, is exactly: *in degree 0,
the sheaf cohomology of the constant ℚ-sheaf and the singular cohomology of a
locally path-connected space (in particular of the analytic point-space of a
smooth ℂ-scheme) are identified by a constructed additive equivalence.*  The
comparison in degrees ≥ 1 is neither stated nor approached; no naturality of
the constructed equivalence is claimed; no ring structure, no de Rham object,
and no Hodge-theoretic object appears; and the two-carriers rule stays in
force everywhere else in the program: outside degree 0 the two objects are
identified nowhere.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
  AlgebraicTopology HodgePilot.Analytic HodgePilot.Betti HodgePilot.SingularCohomology

universe u

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace HodgePilot.SingularDegreeZero

/-! ## Z1: locally constant functions and path components

Purely topological: on a locally path-connected space, a locally constant
function is exactly a function on the set of path components.  No sheaf and no
cohomology of any kind appears in this section. -/

section PathComponents

variable {Y : Type u} [TopologicalSpace Y] {M : Type*}

/-- A locally constant function is constant on path components: it is constant
along every path, because `unitInterval` is connected. -/
theorem locallyConstant_apply_eq_of_joined (f : LocallyConstant Y M) {x y : Y}
    (h : Joined x y) : f x = f y := by
  obtain ⟨p⟩ := h
  have hc : IsLocallyConstant (⇑f ∘ ⇑p) :=
    f.isLocallyConstant.comp_continuous p.continuous
  simpa using hc.apply_eq_of_preconnectedSpace 0 1

variable (Y M) in
/-- **Locally constant functions are functions on path components** on a
locally path-connected space: the additive equivalence
`LocallyConstant Y M ≃+ (ZerothHomotopy Y → M)`.  Forward: a locally constant
function is constant along paths, so it descends to `ZerothHomotopy`.
Backward: path components are open (`IsClopen.pathComponent`), so a function
on path components is locally constant. -/
def locallyConstantEquivZerothHomotopy [LocPathConnectedSpace Y] [AddCommGroup M] :
    LocallyConstant Y M ≃+ (ZerothHomotopy Y → M) where
  toFun f := ZerothHomotopy.lift ⇑f fun _ _ p => locallyConstant_apply_eq_of_joined f ⟨p⟩
  invFun g :=
    ⟨g ∘ ZerothHomotopy.mk, (IsLocallyConstant.iff_exists_open _).mpr fun x =>
      ⟨pathComponent x, (IsClopen.pathComponent x).isOpen, mem_pathComponent_self x,
        fun _ hy => congrArg g (ZerothHomotopy.sound (Joined.somePath hy)).symm⟩⟩
  left_inv f := LocallyConstant.ext fun _ => rfl
  right_inv g := funext fun q => by
    induction q using ZerothHomotopy.rec with | mk x => rfl
  map_add' f g := funext fun q => by
    induction q using ZerothHomotopy.rec with | mk x => rfl

end PathComponents

/-! ## The sheaf of locally constant functions

`locConstSheaf X M`: the concrete sheaf `U ↦ LocallyConstant U M` of locally
constant `M`-valued functions on a space `X`, with comap-along-inclusion
restrictions.  This is a sheaf: locally constant functions glue (locality of
the locally-constant condition). -/

section LocConstSheaf

variable (X : TopCat.{u}) (M : Type u) [AddCommGroup M]

/-- The continuous inclusion of a smaller open subset into a larger one. -/
def opensIncl {U V : Opens X} (h : U ≤ V) : C(↥U, ↥V) :=
  ⟨fun x => ⟨x.1, h x.2⟩, continuous_subtype_val.subtype_mk _⟩

/-- The presheaf `U ↦ LocallyConstant U M` of locally constant functions with
values in an abelian group `M`, restrictions by composition with inclusions. -/
def locConstPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X where
  obj U := AddCommGrpCat.of (LocallyConstant (unop U : Opens X) M)
  map i :=
    AddCommGrpCat.ofHom (LocallyConstant.comapAddMonoidHom (opensIncl X i.unop.le))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf of locally constant functions is a sheaf: compatible local
locally-constant functions glue to a locally constant function, uniquely. -/
theorem isSheaf_locConstPresheaf : (locConstPresheaf X M).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  change ∀ i, LocallyConstant (U i : Opens X) M at sf
  -- the underlying glued function, defined by choice of a covering index
  have hmem : ∀ x : ↥(iSup U), ∃ i, x.1 ∈ U i := fun x => Opens.mem_iSup.mp x.2
  let g : ↥(iSup U) → M := fun x => sf (hmem x).choose ⟨x.1, (hmem x).choose_spec⟩
  -- the glued value is independent of the chosen index (compatibility)
  have key : ∀ (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i), sf i ⟨x.1, hx⟩ = g x := fun i x hx =>
    LocallyConstant.congr_fun (hsf i (hmem x).choose) ⟨x.1, hx, (hmem x).choose_spec⟩
  -- the glued function is locally constant
  have hglc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨W, hW, hxW, hfW⟩ := (sf i).isLocallyConstant.exists_open ⟨x.1, hi⟩
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    refine ⟨Subtype.val ⁻¹' (W' ∩ (U i : Set X)), ?_, ⟨hxW, hi⟩, ?_⟩
    · exact (hW'.inter (U i).2).preimage continuous_subtype_val
    · intro y hy
      rw [← key i y hy.2, ← key i x hi]
      exact (hfW ⟨y.1, hy.2⟩ hy.1).trans (hfW ⟨x.1, hi⟩ hxW).symm
  refine ⟨⟨g, hglc⟩, fun i => LocallyConstant.ext fun y => ?_, fun s' hs' => ?_⟩
  · -- gluing property
    exact (key i ⟨y.1, (Opens.leSupr U i).le y.2⟩ y.2).symm
  · -- uniqueness: pointwise, both sides restrict to the same `sf i`
    exact LocallyConstant.ext fun x =>
      LocallyConstant.congr_fun (hs' (hmem x).choose) ⟨x.1, (hmem x).choose_spec⟩

/-- The sheaf of locally constant `M`-valued functions on `X` (in the
site-level spelling, which is definitionally `TopCat.Sheaf AddCommGrpCat X`). -/
def locConstSheaf : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨locConstPresheaf X M, isSheaf_locConstPresheaf X M⟩

end LocConstSheaf

/-! ## Z2: the constant sheaf is the sheaf of locally constant functions

The comparison map out of the constant presheaf sends `m : M` to the constant
function with value `m`; the induced map out of the sheafification is an
isomorphism because it is one on stalks (both stalks are `M`: germs of locally
constant functions are germs of constants).  Evaluating at the top open
computes the global sections of the constant sheaf as locally constant
functions — on any topological space. -/

section ConstantSheafSections

variable (X : TopCat.{u}) (M : Type u) [AddCommGroup M]

/-- The constant presheaf with values `M` (the presheaf being sheafified in
`CategoryTheory.constantSheaf`). -/
def constPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X :=
  (Functor.const (Opens X)ᵒᵖ).obj (AddCommGrpCat.of M)

/-- The presheaf morphism sending `m : M` to the constant function `m`. -/
def constToLocConst : constPresheaf X M ⟶ locConstPresheaf X M where
  app _ := AddCommGrpCat.ofHom LocallyConstant.constAddMonoidHom
  naturality _ _ _ := rfl

/-- The stalk of `constToLocConst` at any point is bijective: every germ of a
locally constant function is the germ of a constant (surjectivity), and two
constants with the same germ agree (injectivity). -/
theorem bijective_stalkMap_constToLocConst (x : X) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constToLocConst X M)) := by
  constructor
  · -- injectivity
    intro s t hst
    obtain ⟨U, hxU, a, rfl⟩ := (constPresheaf X M).exists_germ_eq (x := x) s
    obtain ⟨V, hxV, b, rfl⟩ := (constPresheaf X M).exists_germ_eq (x := x) t
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hst
    obtain ⟨W, hxW, iU, iV, hab⟩ := (locConstPresheaf X M).germ_eq x hxU hxV _ _ hst
    -- the two constants agree: evaluate the restricted equality at `x`
    have hval : a = b := LocallyConstant.congr_fun hab ⟨x, hxW⟩
    calc (constPresheaf X M).germ U x hxU a
        = (constPresheaf X M).germ W x hxW ((constPresheaf X M).map iU.op a) :=
          ((constPresheaf X M).germ_res_apply iU x hxW a).symm
      _ = (constPresheaf X M).germ W x hxW ((constPresheaf X M).map iV.op b) :=
          congrArg (fun m => (constPresheaf X M).germ W x hxW m)
            (show (constPresheaf X M).map iU.op a = (constPresheaf X M).map iV.op b from hval)
      _ = (constPresheaf X M).germ V x hxV b :=
          (constPresheaf X M).germ_res_apply iV x hxW b
  · -- surjectivity
    intro t
    obtain ⟨U, hxU, f, rfl⟩ := (locConstPresheaf X M).exists_germ_eq (x := x) t
    change LocallyConstant (U : Opens X) M at f
    obtain ⟨W, hW, hxW, hfW⟩ := f.isLocallyConstant.exists_open ⟨x, hxU⟩
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.mp hW
    have hxV : x ∈ U ⊓ ⟨W', hW'⟩ := ⟨hxU, hxW⟩
    refine ⟨(constPresheaf X M).germ (U ⊓ ⟨W', hW'⟩) x hxV (f ⟨x, hxU⟩), ?_⟩
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have hres : (locConstPresheaf X M).map
          (homOfLE (inf_le_left : U ⊓ ⟨W', hW'⟩ ≤ U)).op f
        = (constToLocConst X M).app (op (U ⊓ ⟨W', hW'⟩)) (f ⟨x, hxU⟩) :=
      LocallyConstant.ext fun y => hfW ⟨y.1, y.2.1⟩ y.2.2
    rw [← hres,
      (locConstPresheaf X M).germ_res_apply (homOfLE inf_le_left) x hxV f]

/-- The comparison morphism from the constant sheaf to the sheaf of locally
constant functions, induced by `constToLocConst` through the sheafification
adjunction. -/
def constantSheafToLocConst :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of M) ⟶ locConstSheaf X M :=
  ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{u}).homEquiv
    (constPresheaf X M) (locConstSheaf X M)).symm (constToLocConst X M)

/-- The underlying presheaf of the constant sheaf, retyped once at the
`TopCat.Presheaf` spelling consumed by the stalk tools. -/
def constantSheafPresheaf : TopCat.Presheaf AddCommGrpCat.{u} X :=
  ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of M)).obj

/-- The sheafification unit of the constant presheaf, retyped once at the
`TopCat.Presheaf` spelling. -/
def constantSheafUnit : constPresheaf X M ⟶ constantSheafPresheaf X M :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology X) (constPresheaf X M)

/-- The underlying presheaf morphism of the comparison, retyped once at the
`TopCat.Presheaf` spelling. -/
def constantSheafToLocConstHom : constantSheafPresheaf X M ⟶ locConstPresheaf X M :=
  (constantSheafToLocConst X M).hom

lemma unit_comp_constantSheafToLocConstHom :
    constantSheafUnit X M ≫ constantSheafToLocConstHom X M = constToLocConst X M := by
  have h := ((sheafificationAdjunction (Opens.grothendieckTopology X)
    AddCommGrpCat.{u}).homEquiv (constPresheaf X M)
      (locConstSheaf X M)).apply_symm_apply (constToLocConst X M)
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- The stalks of the comparison morphism are bijective: the sheafification
unit is a stalkwise isomorphism, and the presheaf-level comparison is
stalkwise bijective. -/
theorem bijective_stalkMap_constantSheafToLocConstHom (x : X) :
    Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (constantSheafToLocConstHom X M)) := by
  have hcomp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constantSheafUnit X M) ≫
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constantSheafToLocConstHom X M) =
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constToLocConst X M) :=
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map_comp
      (constantSheafUnit X M) (constantSheafToLocConstHom X M)).symm.trans
      (congrArg ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map)
        (unit_comp_constantSheafToLocConstHom X M))
  have hψ := bijective_stalkMap_constToLocConst X M x
  haveI : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      (constantSheafUnit X M)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat.{u}
      (constPresheaf X M)
  have hu : Function.Bijective
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constantSheafUnit X M)) :=
    ConcreteCategory.bijective_of_isIso _
  have hfun : ∀ a, ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (constantSheafToLocConstHom X M))
      (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constantSheafUnit X M)) a)
      = ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (constToLocConst X M)) a := by
    intro a
    rw [← ConcreteCategory.comp_apply, hcomp]
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := hu.2 a
    obtain ⟨b', rfl⟩ := hu.2 b
    rw [hfun, hfun] at hab
    rw [hψ.1 hab]
  · intro c
    obtain ⟨a', ha'⟩ := hψ.2 c
    exact ⟨_, (hfun a').trans ha'⟩

theorem bijective_constantSheafToLocConst_app_top :
    Function.Bijective
      ((constantSheafToLocConst X M).hom.app (op (⊤ : Opens X))) :=
  TopCat.Presheaf.app_bijective_of_stalkFunctor_map_bijective
    (constantSheafToLocConst X M) ⊤
    (fun x _ => bijective_stalkMap_constantSheafToLocConstHom X M x)

/-- Global sections of the constant sheaf, as locally constant functions on
the subtype of the top open. -/
def constantSheafSectionsEquivTop :
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of M)).obj.obj (op (⊤ : Opens X)) ≃+
      LocallyConstant ((⊤ : Opens X) : Opens X) M :=
  AddEquiv.ofBijective
    (AddCommGrpCat.homAddEquiv ((constantSheafToLocConst X M).hom.app (op ⊤)))
    (bijective_constantSheafToLocConst_app_top X M)

/-- Locally constant functions on the top open are locally constant functions
on the whole space. -/
def topSubtypeEquiv :
    LocallyConstant ((⊤ : Opens X) : Opens X) M ≃+ LocallyConstant X M where
  toFun f := LocallyConstant.comap ⟨fun x => ⟨x, trivial⟩, continuous_id.subtype_mk _⟩ f
  invFun g := LocallyConstant.comap ⟨Subtype.val, continuous_subtype_val⟩ g
  left_inv _ := LocallyConstant.ext fun _ => rfl
  right_inv _ := LocallyConstant.ext fun _ => rfl
  map_add' _ _ := LocallyConstant.ext fun _ => rfl

/-- **Global sections of the constant sheaf are the locally constant
functions**, on any topological space: the composite identification
`Γ(⊤, M-constant sheaf) ≃+ LocallyConstant X M`. -/
def constantSheafSectionsEquiv :
    ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of M)).obj.obj (op (⊤ : Opens X)) ≃+ LocallyConstant X M :=
  (constantSheafSectionsEquivTop X M).trans (topSubtypeEquiv X M)

end ConstantSheafSections

/-! ## Z2 (conclusion): the degree-0 sheaf side at the house carrier

`bettiQ X 0` — the degree-0 sheaf cohomology of the constant `ℚ`-sheaf, and
nothing else — computed as locally constant functions (any space), hence as
functions on path components (locally path-connected spaces).  These are
statements about the sheaf-theoretic carrier alone; no singular object of any
kind appears in this section. -/

section BettiZero

/-- **Degree-0 sheaf side, any space**: the degree-0 sheaf cohomology of the
constant sheaf is the group of locally constant `ULift ℚ`-valued functions,
via `HodgePilot.Betti.globalSectionsEquiv` and the constant-sheaf
identification above. -/
def bettiZeroEquivLocallyConstant (X : TopCat.{u}) :
    bettiQ X 0 ≃+ LocallyConstant X (ULift.{u} ℚ) :=
  (globalSectionsEquiv X).trans (constantSheafSectionsEquiv X (ULift.{u} ℚ))

/-- **Degree-0 sheaf side, locally path-connected space**: the degree-0 sheaf
cohomology of the constant sheaf is the group of `ℚ`-valued functions on the
set of path components. -/
def bettiZeroEquivZerothHomotopy (X : TopCat.{u}) [LocPathConnectedSpace X] :
    bettiQ X 0 ≃+ (ZerothHomotopy X → ℚ) :=
  (bettiZeroEquivLocallyConstant X).trans <|
    (locallyConstantEquivZerothHomotopy X (ULift.{u} ℚ)).trans <|
      AddEquiv.piCongrRight fun _ => AddEquiv.ulift

end BettiZero

/-! ## The degree-0 singular side

For any chain complex `K` of `ℚ`-modules, `H⁰` of the dual cochain complex is
the dual of `H₀ K`: in degree 0 this is pure left-exactness of `Hom(-, ℚ)`
(no injectivity or exactness input).  Instantiated at the singular chain
complex and combined with `TopCat.singularHomology₀Iso`, this computes the
degree-0 cohomology of the genuine singular carrier as functions on path
components.  No sheaf-theoretic object appears in this section. -/

section DualDegreeZero

open HomologicalComplex

/-- The `ℚ`-coefficient object. -/
abbrev Qcoef : QMod := ModuleCat.of ℚ ℚ

variable (K : ChainComplex QMod ℕ)

/-- The dual cochain complex of a chain complex of `ℚ`-modules, in exactly the
house spelling of `HodgePilot.SingularCohomology.singularCochainFunctor`. -/
abbrev dualComplex : CochainComplex QMod ℕ :=
  (dualFunctor.mapHomologicalComplex ((ComplexShape.down ℕ).symm)).obj
    ((HomologicalComplex.opFunctor _ _).obj (op K))

/-- The explicit degree-0 short complex `dual(K₀) ⟶ dual(K₁)` of the dual
cochain complex (with zero incoming differential). -/
abbrev dualSc : ShortComplex QMod := (dualComplex K).sc' 0 0 1

/-- The degree-0 homology of the dual complex is the homology of the explicit
degree-0 short complex. -/
def dualHomologyIsoSc : ((dualComplex K).homology 0 : QMod) ≅ (dualSc K).homology :=
  ShortComplex.homologyMapIso
    ((dualComplex K).isoSc' 0 0 1 (by simp) (by simp [CochainComplex.next]))

lemma dualSc_f_eq_zero : (dualSc K).f = 0 :=
  (dualComplex K).shape 0 0 (by simp)

lemma range_moduleCatToCycles_eq_bot :
    LinearMap.range (dualSc K).moduleCatToCycles = ⊥ := by
  rw [LinearMap.range_eq_bot]
  ext ψ
  exact congrArg (fun (h : (dualSc K).X₁ ⟶ (dualSc K).X₂) => h.hom ψ) (dualSc_f_eq_zero K)

/-- The class map `K.X 0 ⟶ K.homology 0` in degree zero (every 0-chain is a
cycle). -/
def homologyClassMap : K.X 0 ⟶ K.homology 0 :=
  (ChainComplex.cycles₀Iso K).inv ≫ K.homologyπ 0

instance epi_homologyClassMap : Epi (homologyClassMap K) := by
  dsimp only [homologyClassMap]
  infer_instance

lemma d_comp_homologyClassMap : K.d 1 0 ≫ homologyClassMap K = 0 := by
  dsimp only [homologyClassMap]
  have h : K.d 1 0 ≫ (ChainComplex.cycles₀Iso K).inv = K.toCycles 1 0 := by
    rw [← K.toCycles_i 1 0, Category.assoc, iCyclesIso_hom_inv_id, Category.comp_id]
  rw [← Category.assoc, h, toCycles_comp_homologyπ]

lemma homologyClassMap_comp_homologyι :
    homologyClassMap K ≫ K.homologyι 0 = K.pOpcycles 0 := by
  dsimp only [homologyClassMap]
  rw [Category.assoc, homology_π_ι, ← Category.assoc, iCyclesIso_inv_hom_id,
    Category.id_comp]

/-- Precomposition with the degree-0 class map, as a linear map into the
kernel of the dual differential (left-exactness of `Hom(-, ℚ)` at degree 0). -/
def dualDescend : (K.homology 0 ⟶ Qcoef) →ₗ[ℚ] LinearMap.ker ((dualSc K).g.hom) :=
  LinearMap.codRestrict _ (Linear.leftComp ℚ Qcoef (homologyClassMap K)) fun φ =>
    LinearMap.mem_ker.mpr
      (show K.d 1 0 ≫ (homologyClassMap K ≫ φ) = 0 by
        rw [← Category.assoc, d_comp_homologyClassMap, Limits.zero_comp])

theorem bijective_dualDescend : Function.Bijective (dualDescend K) := by
  constructor
  · intro φ φ' h
    have h' : homologyClassMap K ≫ φ = homologyClassMap K ≫ φ' :=
      congrArg Subtype.val h
    exact (cancel_epi (homologyClassMap K)).mp h'
  · rintro ⟨ψ, hψ⟩
    have hψ' : K.d 1 0 ≫ ψ = 0 := LinearMap.mem_ker.mp hψ
    refine ⟨(ChainComplex.isoHomologyι₀ K).hom ≫
      K.descOpcycles ψ 1 (by simp [ChainComplex.prev]) hψ', Subtype.ext ?_⟩
    show homologyClassMap K ≫ (ChainComplex.isoHomologyι₀ K).hom ≫
      K.descOpcycles ψ 1 (by simp [ChainComplex.prev]) hψ' = ψ
    rw [isoHomologyι_hom, ← Category.assoc, homologyClassMap_comp_homologyι,
      p_descOpcycles]

/-- **Degree-0 left-exactness of the dual**: the degree-0 cohomology of the
dual cochain complex of a chain complex `K` of `ℚ`-modules is the `ℚ`-dual of
`H₀ K`. -/
def dualHomologyZeroEquiv :
    ((dualComplex K).homology 0 : QMod) ≃+ (K.homology 0 ⟶ Qcoef) :=
  ((dualHomologyIsoSc K ≪≫ (dualSc K).moduleCatHomologyIso).toLinearEquiv.trans
    (Submodule.quotEquivOfEqBot _ (range_moduleCatToCycles_eq_bot K))).toAddEquiv.trans
      (AddEquiv.ofBijective (dualDescend K) (bijective_dualDescend K)).symm

end DualDegreeZero

/-! ## Generic hom-group equivalences -/

section HomGroups

/-- Hom-group equivalence induced by an isomorphism (precomposition with the
inverse), additively. -/
def homCongrQ {A B : QMod} (e : A ≅ B) : (A ⟶ Qcoef) ≃+ (B ⟶ Qcoef) where
  toFun φ := e.inv ≫ φ
  invFun φ := e.hom ≫ φ
  left_inv φ := by simp
  right_inv φ := by simp
  map_add' φ ψ := Preadditive.comp_add _ _ _ _ _ _

/-- Maps out of a coproduct are families of maps, additively. -/
def coproductHomAddEquiv {ι : Type} (f : ι → QMod) :
    ((∐ f) ⟶ Qcoef) ≃+ ∀ i, (f i ⟶ Qcoef) where
  toFun φ i := Sigma.ι f i ≫ φ
  invFun v := Sigma.desc v
  left_inv φ := Sigma.hom_ext _ _ fun i => by rw [Sigma.ι_desc]
  right_inv v := funext fun i => Sigma.ι_desc v i
  map_add' φ ψ := funext fun i => Preadditive.comp_add _ _ _ _ _ _

/-- Endomorphisms of the coefficient module are scalars: `(ℚ ⟶ ℚ) ≃+ ℚ`. -/
def endQcoefEquiv : (Qcoef ⟶ Qcoef) ≃+ ℚ :=
  ModuleCat.homAddEquiv.trans (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).toAddEquiv

end HomGroups

/-! ## The degree-0 singular side at the house carrier -/

section SingularZero

/-- The singular chain complex of a space with `ℚ`-coefficients (the complex
the house cochain functor dualizes). -/
abbrev singularChains (X : TopCat.{0}) : ChainComplex QMod ℕ :=
  ((singularChainComplexFunctor QMod).obj Qcoef).obj X

/-- **Degree-0 singular side, any space**: the degree-0 cohomology of the
genuine singular carrier is the group of `ℚ`-valued functions on the set of
path components — via degree-0 left-exactness of the dual and Mathlib's
`TopCat.singularHomology₀Iso`.  This is a statement about the genuine
singular-cochain object only; no sheaf appears. -/
def singularCohomologyZeroEquiv (X : TopCat.{0}) :
    (singularCohomologyFunctor 0).obj (op X) ≃+ (ZerothHomotopy X → ℚ) :=
  (dualHomologyZeroEquiv (singularChains X)).trans <|
    (homCongrQ (TopCat.singularHomology₀Iso X Qcoef)).trans <|
      (coproductHomAddEquiv fun _ : ZerothHomotopy X => Qcoef).trans <|
        AddEquiv.piCongrRight fun _ => endQcoefEquiv

end SingularZero

/-! ## Z3: THE DEGREE-0 COMPARISON

The two computations above agree on `ZerothHomotopy X → ℚ`; splicing them
yields the degree-0 case — and only the degree-0 case — of the future
comparison between the two carriers. -/

section Comparison

/-- **The degree-0 comparison** on a locally path-connected space: a
constructed additive equivalence, *in degree 0 only*, between the genuine
degree-0 singular cohomology `(singularCohomologyFunctor 0).obj (op X)` and
the degree-0 sheaf cohomology of the constant `ℚ`-sheaf `bettiQ X 0` (the
`Ext`-group carrier of `HodgePilot.Betti`; "Betti" is only a gloss for exactly
that object).  Both sides are computed as functions on path components and the
computations are spliced.  The comparison in degrees ≥ 1 (the planned Prop
`SingularSheafComparison`, P4) remains future, unproven and undeclared;
nothing about it is stated or implied here, and no naturality of this
equivalence is claimed. -/
def comparisonDegreeZero (X : TopCat.{0}) [LocPathConnectedSpace X] :
    (singularCohomologyFunctor 0).obj (op X) ≃+ bettiQ X 0 :=
  (singularCohomologyZeroEquiv X).trans (bettiZeroEquivZerothHomotopy X).symm

/-- The degree-0 comparison in normalization-free existence form (the Shape-A
spelling of the statement-assembly discipline), degree 0 only. -/
theorem nonempty_comparisonDegreeZero (X : TopCat.{0}) [LocPathConnectedSpace X] :
    Nonempty ((singularCohomologyFunctor 0).obj (op X) ≃+ bettiQ X 0) :=
  ⟨comparisonDegreeZero X⟩

/-- **The degree-0 comparison on the analytic point-space of a smooth
ℂ-scheme**: for `sX : X ⟶ Spec ℂ` smooth of relative dimension `d`, the
point-space `SPoints sX` is locally path-connected (the SLC flag of
`HodgePilot.LocallyContractible`), and in degree 0 — and only in degree 0 —
the genuine singular cohomology and the sheaf cohomology of the constant
`ℚ`-sheaf of that space are identified by a constructed additive equivalence.
Degrees ≥ 1 remain untouched: the all-degrees comparison is a future,
unproven, undeclared statement. -/
def comparisonDegreeZeroSPoints {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ))
    (d : ℕ) [SmoothOfRelativeDimension d sX] :
    (singularCohomologyFunctor 0).obj (op (TopCat.of (SPoints sX))) ≃+
      bettiQ (TopCat.of (SPoints sX)) 0 :=
  haveI := HodgePilot.LocallyContractible.locPathConnectedSpace_sPointsSmooth sX d
  comparisonDegreeZero (TopCat.of (SPoints sX))

/-- **The affine degree-0 comparison** at the shipped carriers: for a smooth
affine ℂ-algebra `S` (structure morphism smooth of relative dimension `d`),
the degree-0 singular cohomology `analyticCohomology S 0` of `CPoints S` and
its degree-0 sheaf cohomology of the constant sheaf `analyticBettiQ S 0` are
identified by a constructed additive equivalence — degree 0 only, as
everywhere in this file. -/
def comparisonDegreeZeroCPoints (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)
    [SmoothOfRelativeDimension d (structMor S)] :
    analyticCohomology S 0 ≃+ analyticBettiQ S 0 :=
  haveI := HodgePilot.LocallyContractible.locPathConnectedSpace_cPoints S d
  comparisonDegreeZero (analyticSpace S)

/-- The affine degree-0 comparison in existence form (Shape B of the recon
memo), degree 0 only. -/
theorem nonempty_comparisonDegreeZeroCPoints (S : Type) [CommRing S] [Algebra ℂ S]
    (d : ℕ) [SmoothOfRelativeDimension d (structMor S)] :
    Nonempty (analyticCohomology S 0 ≃+ analyticBettiQ S 0) :=
  ⟨comparisonDegreeZeroCPoints S d⟩

end Comparison

end HodgePilot.SingularDegreeZero
