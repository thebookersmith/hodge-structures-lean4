import HodgePilot.ProjectiveLineGraded
import HodgePilot.AcyclicClassC

/-! # Affine vanishing on the projective line's charts: `H¹` of the structure sheaf
vanishes at every affine chart object

Golden-path interference wave, stage 1.  For the structure-sheaf carrier of the
golden path — the degree-0 space-level de Rham sheaf
`𝒪 := DeRhamSheaf.deRhamSheafSpace φC 0` of `p1 = Proj ℂ[X₀, X₁]`, the exact
sheaf whose `H¹(𝒪) → H¹(Ω¹)` image `InterferenceExclusion` quantifies over —
this module proves that the degree-1 per-object sheaf cohomology of Mathlib's
`Sheaf.H'` **vanishes at every affine open of `p1`**, in particular at the two
standard chart objects `U0` and `U1`:

* `subsingleton_hPrimeOne_affine` — for every affine open `V` of `p1`,
  `Ext (freeYonedaSheaf JP1 V) 𝒪 1` is a subsingleton;
* `subsingleton_hPrimeOne_U0` / `subsingleton_hPrimeOne_U1` — the chart
  instances (the Mayer–Vietoris outer terms of the interference wave);
* `isSectionsSurjectiveKernel_affine` — the stronger engine fact behind it:
  `𝒪` satisfies the sections-surjectivity predicate of
  `HodgePilot.AcyclicClassC` **over every affine open**: every short exact
  sequence `0 ⟶ 𝒪 ⟶ B ⟶ R ⟶ 0` of abelian sheaves on the space of `p1` has
  `Γ(V, B) → Γ(V, R)` surjective for affine `V`.

## Architecture and route

The skeleton is the degree-one case of Brian Nugent's affine-vanishing
architecture (mathlib4 PRs #36345 "Vanishing for Affine Schemes" and its chain
#35790/#35785/#36218; the flasque layer #35785 and the sections-exactness
lemma `TopCat.Sheaf.sections_exact_of_left_exact` are already merged at this
Mathlib and are consumed, not rebuilt), which in turn follows G. Kempf,
*Some elementary proofs of basic theorems in the cohomology of quasi-coherent
sheaves* (Rocky Mountain J. Math. 10, 1980).  Deviations from the PR chain,
forced by the pin and by our carrier:

* the per-object anchor: instead of restriction functors and `Sheaf.H` of a
  restricted sheaf, everything is anchored at Mathlib's per-object
  `Sheaf.H' = Ext (freeYonedaSheaf J U) · n` through the sections layer of
  `HodgePilot.ProjectiveLineGraded` Part 1, so anchor-restriction is
  `Ext`-precomposition and no pushforward/restriction calculus is needed;
* the Γ-surjectivity input: instead of the PR chain's quasi-coherent module
  theory (`IsQuasicoherent` + tilde), the correction step is the classical
  finite basic-open Čech-cocycle correction (Serre's argument, as in the
  quasi-coherent vanishing proofs of FAC/EGA III/Stacks 01X9), run directly
  on the section rings of `p1` through the pin's
  `IsAffineOpen.isLocalization_basicOpen` localization API and the degree-0
  de Rham identification `DeRham.drZeroEquiv`.

The assembly for a class `c : H'¹(V, 𝒪)`: the injective-presentation short
exact sequence `0 ⟶ 𝒪 ⟶ I ⟶ Q ⟶ 0` has `Ext`-degree-1 vanishing at the
middle (`Ext.subsingleton_of_injective`, any anchor), so by the degree-one
brick of `HodgePilot.AcyclicClassC` the vanishing of `H'¹(V, 𝒪)` reduces to
`Γ(V, I) → Γ(V, Q)` surjectivity — which is proved for **every** short exact
sequence out of `𝒪` by: local lifts on a finite basic-open cover of `V`
(epi ⟹ locally surjective; affine `V` is quasi-compact), kernel-valued
difference cocycle (`sections_exact_of_left_exact`, componentwise injectivity
of the mono), the Čech correction, and sheaf gluing.

## Claim discipline

Everything proved here is about the named carrier
`DeRhamSheaf.deRhamSheafSpace φC 0` on the underlying space of `p1`, at
affine opens of `p1`, in the sense of Mathlib's `Sheaf.H'` (`Ext` at the
free-Yoneda anchor) — nothing is claimed for any other scheme, any other
sheaf, any other cohomology theory, or any non-affine open.  No
Serre-vanishing statement in any generality is stated or implied; no
comparison with Čech, derived-functor-on-modules, or analytic cohomology
appears.  The generic lemmas of the first section are exactly the stated
lifting/brick bookkeeping over an arbitrary small site.  Nothing here makes
the Hodge conjecture statable.

## Credits

The architecture is Brian Nugent's (mathlib4 PR #36345 with #35790/#35785/
#36218; `Mathlib.Topology.Sheaves.Flasque` and
`Mathlib.Topology.Sheaves.AddCommGrpCat` at this pin are his), after Kempf
(1980); the Čech correction is Serre's classical argument.  `Sheaf.H'`/`Ext`
and the sites machinery are Joël Riou's; the localization-on-basic-opens API
is Mathlib's `AlgebraicGeometry.AffineScheme`; the sections layer, the chart
objects and the degree-0 de Rham carrier are `HodgePilot.ProjectiveLineGraded`,
`HodgePilot.ProjectiveLine` and `HodgePilot.DeRham/DeRhamSheaf`; the
degree-one brick and the sections-surjectivity predicate are
`HodgePilot.AcyclicClassC`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

namespace HodgePilot

namespace AffineVanishing

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry TopologicalSpace
open HodgePilot.ProjectiveLineGraded HodgePilot.ProjectiveLine HodgePilot.DeRhamPresheaf

/-! ## Part 1. Generic site plumbing: lifting against a section-surjective epi,
and the degree-one vanishing brick at an arbitrary free-Yoneda anchor -/

section GenericSite

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [HasSheafify J AddCommGrpCat.{u}]

/-- Post-composition of the free-Yoneda morphism of a section with a presheaf
morphism is the free-Yoneda morphism of the image section. -/
theorem freeYonedaHomOfSection_comp {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (γ : P ⟶ Q) {U : C} (s : P.obj (op U)) :
    freeYonedaHomOfSection s ≫ γ = freeYonedaHomOfSection (γ.app (op U) s) := by
  ext V : 2
  apply AddCommGrpCat.hom_ext
  refine FreeAbelianGroup.lift_ext _ _ (fun g : V.unop ⟶ U => ?_)
  show γ.app V ((freeYonedaHomOfSection s).app V (FreeAbelianGroup.of g)) =
    (freeYonedaHomOfSection (γ.app (op U) s)).app V (FreeAbelianGroup.of g)
  rw [freeYonedaHomOfSection_app_of, freeYonedaHomOfSection_app_of,
    ← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply]
  exact congrArg (fun (h : P.obj (op U) ⟶ Q.obj V) => h s) (γ.naturality g.op)

set_option backward.isDefEq.respectTransparency false in
/-- **The lifting bridge at an arbitrary object**: if `g : B ⟶ R` is surjective
on sections over `U`, every morphism from the free-Yoneda sheaf at `U` into `R`
lifts through `g`.  (The per-object generalization of
`HodgePilot.AcyclicDescent.homEquivSections`-style lifting, through the
sections layer of `HodgePilot.ProjectiveLineGraded` Part 1.) -/
theorem exists_lift_of_app_surjective {B R : Sheaf J AddCommGrpCat.{u}} (g : B ⟶ R)
    (U : C) (hsurj : Function.Surjective (g.hom.app (op U)))
    (φ : freeYonedaSheaf J U ⟶ R) : ∃ ψ : freeYonedaSheaf J U ⟶ B, ψ ≫ g = φ := by
  set adjB := (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv (freeYonedaPresheaf U) B
    with hadjB
  set adjR := (sheafificationAdjunction J AddCommGrpCat.{u}).homEquiv (freeYonedaPresheaf U) R
    with hadjR
  set s : R.obj.obj (op U) := (adjR φ).app (op U) (FreeAbelianGroup.of (𝟙 U)) with hs
  obtain ⟨t, ht⟩ := hsurj s
  refine ⟨sheafHomOfSection B U t, ?_⟩
  have h1 : sheafHomOfSection B U t ≫ g = sheafHomOfSection R U (g.hom.app (op U) t) := by
    apply adjR.injective
    have hnat : adjR (sheafHomOfSection B U t ≫ g) =
        adjB (sheafHomOfSection B U t) ≫ (sheafToPresheaf J AddCommGrpCat.{u}).map g :=
      Adjunction.homEquiv_naturality_right _ _ _
    have hB : adjB (sheafHomOfSection B U t) = freeYonedaHomOfSection t :=
      Equiv.apply_symm_apply _ _
    have hR : adjR (sheafHomOfSection R U (g.hom.app (op U) t)) =
        freeYonedaHomOfSection (g.hom.app (op U) t) :=
      Equiv.apply_symm_apply _ _
    have hcomp := freeYonedaHomOfSection_comp
      ((sheafToPresheaf J AddCommGrpCat.{u}).map g) (U := U) t
    rw [hnat, hB, hR]
    exact hcomp
  rw [h1, ht]
  have h2 : φ = adjR.symm (adjR φ) := (Equiv.symm_apply_apply _ _).symm
  have h3 : (adjR φ) = freeYonedaHomOfSection s := freeYonedaHom_eq_ofSection (adjR φ)
  rw [h2, h3]
  rfl

variable [HasExt.{u} (Sheaf J AddCommGrpCat.{u})]

/-- **The degree-one vanishing brick at an arbitrary free-Yoneda anchor**: for
a short exact sequence of abelian sheaves whose quotient map is surjective on
sections over `U` and whose middle has vanishing degree-1 `Ext` at the anchor
of `U`, the kernel has vanishing degree-1 `Ext` at the anchor of `U` — i.e.
`H'¹(U, S.X₁) = 0` in the sense of Mathlib's `Sheaf.H'`. -/
theorem subsingleton_ext_one_of_app_surjective {S : ShortComplex (Sheaf J AddCommGrpCat.{u})}
    (hS : S.ShortExact) (U : C)
    (hsurj : Function.Surjective (S.g.hom.app (op U)))
    (hmid : Subsingleton (Ext (freeYonedaSheaf J U) S.X₂ 1)) :
    Subsingleton (Ext (freeYonedaSheaf J U) S.X₁ 1) :=
  HodgePilot.AcyclicClassC.subsingleton_ext_one_of_liftable _ hS
    (fun φ => exists_lift_of_app_surjective S.g U hsurj φ) hmid

end GenericSite

/-! ## Part 2. The structure-sheaf carrier and its degree-0 sections
comparison

`𝒪 := DeRhamSheaf.deRhamSheafSpace φC 0` is the space-level degree-0 de Rham
sheaf of the projective line — the exact carrier `InterferenceExclusion`
quantifies over.  Its sections over affine opens are identified with the
scheme's section rings through the dense-subsite comparison (the degree-0
sibling of `ProjectiveLineGraded.secComparison`) followed by the degree-0
de Rham identification `DeRham.drZeroEquiv`. -/

section Carrier

/-- The structure-sheaf carrier of the interference wave: the degree-0
space-level de Rham sheaf of the projective line. -/
abbrev structO : Sheaf JP1 AddCommGrpCat.{0} := HodgePilot.DeRhamSheaf.deRhamSheafSpace φC 0

/-- Statement-drift guard (definitional receipt): `structO` is the literal
domain carrier of `ProjectiveLineGraded.dSpaceZeroOne`, the sheaf
`InterferenceExclusion` quantifies over. -/
theorem structO_receipt : structO = HodgePilot.DeRhamSheaf.deRhamSheafSpace φC 0 := rfl

/-- The dense-subsite equivalence unit at the degree-0 de Rham sheaf (the
degree-0 sibling of `ProjectiveLineGraded.unitRestrictionIso`). -/
def unitRestrictionIsoZero :
    (Scheme.AffineZariskiSite.toOpensFunctor p1).op ⋙ HodgePilot.DLog.drAbOpens φC 0 ≅
      (Scheme.AffineZariskiSite.toOpensFunctor p1).op ⋙ structO.obj :=
  (sheafToPresheaf _ _).mapIso
    ((Scheme.AffineZariskiSite.sheafEquiv (X := p1)
      (A := AddCommGrpCat.{0})).unitIso.app (HodgePilot.DeRhamSheaf.deRhamSheafAb φC 0))

/-- **The degree-0 sections comparison**: the presheaf morphism from the
presheaf of degree-0 de Rham groups on all opens to the structure-sheaf
carrier, extending the dense-subsite equivalence unit along Mathlib's
cover-dense `sheafHom` (the degree-0 sibling of
`ProjectiveLineGraded.secComparison`); an isomorphism on the components at
affine opens. -/
def secComparisonZero : HodgePilot.DLog.drAbOpens φC 0 ⟶ structO.obj :=
  Functor.IsCoverDense.sheafHom (ℱ' := structO) unitRestrictionIsoZero.hom

theorem secComparisonZero_app_site (W : p1.AffineZariskiSite) :
    secComparisonZero.app (op W.toOpens) = unitRestrictionIsoZero.hom.app (op W) :=
  congrArg
    (fun (t : (Scheme.AffineZariskiSite.toOpensFunctor p1).op ⋙ HodgePilot.DLog.drAbOpens φC 0 ⟶
        (Scheme.AffineZariskiSite.toOpensFunctor p1).op ⋙ structO.obj) =>
      t.app (op W))
    (Functor.IsCoverDense.sheafHom_restrict_eq unitRestrictionIsoZero.hom)

theorem isIso_secComparisonZero_app (W : p1.AffineZariskiSite) :
    IsIso (secComparisonZero.app (op W.toOpens)) := by
  rw [secComparisonZero_app_site]
  exact inferInstanceAs (IsIso ((unitRestrictionIsoZero.app (op W)).hom))

/-- The inverse of the degree-0 sections comparison at an affine open. -/
def secInvZero (W : p1.AffineZariskiSite) :
    structO.obj.obj (op W.toOpens) ⟶ (HodgePilot.DLog.drAbOpens φC 0).obj (op W.toOpens) :=
  letI : IsIso (secComparisonZero.app (op W.toOpens)) := isIso_secComparisonZero_app W
  inv (secComparisonZero.app (op W.toOpens))

theorem secInvZero_secComparisonZero (W : p1.AffineZariskiSite)
    (t : (HodgePilot.DLog.drAbOpens φC 0).obj (op W.toOpens)) :
    secInvZero W (secComparisonZero.app (op W.toOpens) t) = t := by
  letI : IsIso (secComparisonZero.app (op W.toOpens)) := isIso_secComparisonZero_app W
  exact IsIso.hom_inv_id_apply _ t

theorem secComparisonZero_secInvZero (W : p1.AffineZariskiSite)
    (s : structO.obj.obj (op W.toOpens)) :
    secComparisonZero.app (op W.toOpens) (secInvZero W s) = s := by
  letI : IsIso (secComparisonZero.app (op W.toOpens)) := isIso_secComparisonZero_app W
  exact IsIso.inv_hom_id_apply _ s

/-- **Sections of the carrier over an affine open, as ring elements**: invert
the comparison, then apply the degree-0 de Rham identification. -/
def oToRing (W : p1.AffineZariskiSite) (s : structO.obj.obj (op W.toOpens)) :
    Γ(p1, W.toOpens) :=
  HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens) (secInvZero W s)

/-- The inverse direction: a ring element as a section of the carrier. -/
def ringToO (W : p1.AffineZariskiSite) (a : Γ(p1, W.toOpens)) :
    structO.obj.obj (op W.toOpens) :=
  secComparisonZero.app (op W.toOpens)
    ((HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens)).symm a)

theorem oToRing_ringToO (W : p1.AffineZariskiSite) (a : Γ(p1, W.toOpens)) :
    oToRing W (ringToO W a) = a := by
  rw [oToRing, ringToO, secInvZero_secComparisonZero]
  exact (HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens)).apply_symm_apply a

theorem ringToO_oToRing (W : p1.AffineZariskiSite) (s : structO.obj.obj (op W.toOpens)) :
    ringToO W (oToRing W s) = s := by
  rw [oToRing, ringToO, LinearEquiv.symm_apply_apply]
  exact secComparisonZero_secInvZero W s

set_option backward.isDefEq.respectTransparency false in
theorem oToRing_sub (W : p1.AffineZariskiSite) (s t : structO.obj.obj (op W.toOpens)) :
    oToRing W (s - t) = oToRing W s - oToRing W t := by
  have h1 : secInvZero W (s - t) = secInvZero W s - secInvZero W t :=
    map_sub (ConcreteCategory.hom (secInvZero W)) s t
  show HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens) (secInvZero W (s - t)) = _
  rw [h1]
  exact map_sub (HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens)) _ _

set_option backward.isDefEq.respectTransparency false in
theorem oToRing_add (W : p1.AffineZariskiSite) (s t : structO.obj.obj (op W.toOpens)) :
    oToRing W (s + t) = oToRing W s + oToRing W t := by
  have h1 : secInvZero W (s + t) = secInvZero W s + secInvZero W t :=
    map_add (ConcreteCategory.hom (secInvZero W)) s t
  show HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens) (secInvZero W (s + t)) = _
  rw [h1]
  exact map_add (HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W.toOpens)) _ _

set_option backward.isDefEq.respectTransparency false in
/-- `ringToO` respects differences (transport of `oToRing_sub` along the
inverse pair). -/
theorem ringToO_sub (W : p1.AffineZariskiSite) (a b : Γ(p1, W.toOpens)) :
    ringToO W (a - b) = ringToO W a - ringToO W b := by
  have h := oToRing_sub W (ringToO W a) (ringToO W b)
  rw [oToRing_ringToO, oToRing_ringToO] at h
  have h2 := congrArg (ringToO W) h
  rw [ringToO_oToRing] at h2
  exact h2.symm

/-- Naturality of the degree-0 de Rham identification against the de Rham
functoriality of restrictions. -/
theorem drZeroEquiv_map_res {V W : Scheme.Opens p1} (h : V ≤ W)
    (x : HodgePilot.DeRham.DR ℂ (Sec φC W) 0) :
    HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC V)
        (HodgePilot.DeRham.map (res φC h) 0 x) =
      res φC h (HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W) x) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, map_zero, map_zero, map_zero, map_zero]
  | add u v hu hv =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add, map_add, hu, hv]
  | single t s =>
      rw [HodgePilot.DeRham.map_mk_single, HodgePilot.DeRham.drZeroEquiv_mk_single,
        HodgePilot.DeRham.drZeroEquiv_mk_single]

/-- **Naturality of the ring identification** over a restriction between
affine opens. -/
theorem oToRing_natural {W' W : p1.AffineZariskiSite} (h : W'.toOpens ≤ W.toOpens)
    (s : structO.obj.obj (op W.toOpens)) :
    oToRing W' (structO.obj.map (homOfLE h).op s) =
      p1.presheaf.map (homOfLE h).op (oToRing W s) := by
  have hnat : structO.obj.map (homOfLE h).op
      (secComparisonZero.app (op W.toOpens) (secInvZero W s)) =
      secComparisonZero.app (op W'.toOpens)
        ((HodgePilot.DLog.drAbOpens φC 0).map (homOfLE h).op (secInvZero W s)) :=
    (congrArg
      (fun (t : (HodgePilot.DLog.drAbOpens φC 0).obj (op W.toOpens) ⟶
          structO.obj.obj (op W'.toOpens)) => t (secInvZero W s))
      (secComparisonZero.naturality (homOfLE h).op)).symm
  have h1 : structO.obj.map (homOfLE h).op s =
      secComparisonZero.app (op W'.toOpens)
        ((HodgePilot.DLog.drAbOpens φC 0).map (homOfLE h).op (secInvZero W s)) := by
    rw [← hnat, secComparisonZero_secInvZero]
  rw [oToRing, h1, secInvZero_secComparisonZero]
  show HodgePilot.DeRham.drZeroEquiv ℂ (Sec φC W'.toOpens)
    (HodgePilot.DeRham.map (res φC h) 0 (secInvZero W s)) = _
  rw [drZeroEquiv_map_res]
  rfl

end Carrier

/-! ## Part 3. Componentwise injectivity of a sheaf monomorphism -/

section MonoInj

theorem app_injective_of_mono {F G : Sheaf JP1 AddCommGrpCat.{0}} (ι : F ⟶ G)
    [Mono ι] (V : Scheme.Opens p1) :
    Function.Injective (ι.hom.app (op V)) := by
  haveI : Mono ((sheafToPresheaf JP1 AddCommGrpCat.{0}).map ι) :=
    (sheafToPresheaf JP1 AddCommGrpCat.{0}).map_mono ι
  haveI : Mono (((sheafToPresheaf JP1 AddCommGrpCat.{0}).map ι).app (op V)) :=
    inferInstance
  exact (AddCommGrpCat.mono_iff_injective (ι.hom.app (op V))).mp
    (inferInstanceAs (Mono (((sheafToPresheaf JP1 AddCommGrpCat.{0}).map ι).app (op V))))

end MonoInj

/-! ## Part 4. Restriction plumbing on the section rings -/

section Rmap

/-- The restriction ring homomorphism between section rings. -/
def rmap {V W : Scheme.Opens p1} (h : V ≤ W) : Γ(p1, W) →+* Γ(p1, V) :=
  (p1.presheaf.map (homOfLE h).op).hom

theorem rmap_rmap {V W T : Scheme.Opens p1} (h1 : W ≤ T) (h2 : V ≤ W) (h3 : V ≤ T)
    (a : Γ(p1, T)) : rmap h2 (rmap h1 a) = rmap h3 a := by
  show (p1.presheaf.map (homOfLE h1).op ≫ p1.presheaf.map (homOfLE h2).op) a = _
  rw [← p1.presheaf.map_comp, ← op_comp]
  exact congrArg (fun (t : V ⟶ T) => p1.presheaf.map t.op a) (Subsingleton.elim _ _)

end Rmap

/-! ## Part 5. The Čech correction on a finite basic-open cover of an affine
open (Serre's argument, on the pin's localization API) -/

section Cech

variable {V : Scheme.Opens p1}

/-- Denominator clearing on a basic open: every section over `p1.basicOpen g`
is, after multiplication by a power of (the restriction of) `g`, the
restriction of a section over `V`. -/
theorem exists_rep (hV : IsAffineOpen V) {g : Γ(p1, V)} {W : Scheme.Opens p1}
    (hW : W = p1.basicOpen g) (hWV : W ≤ V) (z : Γ(p1, W)) :
    ∃ (a : Γ(p1, V)) (m : ℕ), z * rmap hWV (g ^ m) = rmap hWV a := by
  letI : Algebra Γ(p1, V) Γ(p1, W) := ((p1.presheaf.map (homOfLE hWV).op).hom).toAlgebra
  haveI : IsLocalization.Away g Γ(p1, W) := hV.isLocalization_of_eq_basicOpen g _ hW
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (M := Submonoid.powers g) z
  obtain ⟨m, hm⟩ := s.2
  refine ⟨a, m, ?_⟩
  have halg : (algebraMap Γ(p1, V) Γ(p1, W)) (g ^ m) = rmap hWV (g ^ m) := rfl
  have halg2 : (algebraMap Γ(p1, V) Γ(p1, W)) a = rmap hWV a := rfl
  rw [← halg, ← halg2, show g ^ m = (s : Γ(p1, V)) from hm]
  exact hs

/-- Kernel clearing on a basic open: a section of `V` restricting to zero on
`p1.basicOpen g` is killed by a power of `g`. -/
theorem exists_clear (hV : IsAffineOpen V) {g : Γ(p1, V)} {W : Scheme.Opens p1}
    (hW : W = p1.basicOpen g) (hWV : W ≤ V) (a : Γ(p1, V)) (h : rmap hWV a = 0) :
    ∃ m : ℕ, g ^ m * a = 0 := by
  letI : Algebra Γ(p1, V) Γ(p1, W) := ((p1.presheaf.map (homOfLE hWV).op).hom).toAlgebra
  haveI : IsLocalization.Away g Γ(p1, W) := hV.isLocalization_of_eq_basicOpen g _ hW
  have h2 := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) (S := Γ(p1, W)) a).mp h
  obtain ⟨⟨s, m, rfl⟩, hm⟩ := h2
  exact ⟨m, hm⟩

/-- The restriction of `g` to `p1.basicOpen g` (or any open equal to it) is a
unit. -/
theorem isUnit_rmap_self (hV : IsAffineOpen V) {g : Γ(p1, V)} {W : Scheme.Opens p1}
    (hW : W = p1.basicOpen g) (hWV : W ≤ V) : IsUnit (rmap hWV g) := by
  letI : Algebra Γ(p1, V) Γ(p1, W) := ((p1.presheaf.map (homOfLE hWV).op).hom).toAlgebra
  haveI : IsLocalization.Away g Γ(p1, W) := hV.isLocalization_of_eq_basicOpen g _ hW
  exact IsLocalization.Away.algebraMap_isUnit g

/-- The unit-combination extraction from a basic-open cover of an affine
open: if the basic opens of `f j` cover `V`, then for every `M` the `M`-th
powers of the `f j` admit a partition-of-unity combination. -/
theorem exists_unit_combination (hV : IsAffineOpen V) {ι : Type} [Fintype ι]
    (f : ι → Γ(p1, V)) (hcov : ⨆ j, p1.basicOpen (f j) = V) (M : ℕ) :
    ∃ g : ι → Γ(p1, V), (∑ j, g j * (f j) ^ M) = 1 := by
  have hspan : Ideal.span (Set.range f) = ⊤ := by
    rw [← hV.iSup_basicOpen_eq_self_iff, iSup_range' (fun g => p1.basicOpen g) f]
    exact hcov
  have h2 : Ideal.span ((· ^ M) '' Set.range f) = ⊤ := Ideal.span_pow_eq_top _ hspan M
  rw [← Set.range_comp] at h2
  have h3 : (1 : Γ(p1, V)) ∈ Ideal.span (Set.range ((· ^ M) ∘ f)) := h2 ▸ Submodule.mem_top
  rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at h3
  obtain ⟨g, hg⟩ := h3
  exact ⟨g, by simpa [smul_eq_mul] using hg⟩

/-- **The Čech correction** (Serre's argument): a `1`-cocycle of section-ring
elements on the pairwise intersections of a finite basic-open cover of an
affine open of `p1` is a difference cochain. -/
theorem cech_correction (hV : IsAffineOpen V) {ι : Type} [Fintype ι]
    (f : ι → Γ(p1, V))
    (hcov : ⨆ j, p1.basicOpen (f j) = V)
    (γ : ∀ j k : ι, Γ(p1, p1.basicOpen (f j) ⊓ p1.basicOpen (f k)))
    (hcoc : ∀ j k l : ι,
      rmap (inf_le_left :
          p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ⊓ p1.basicOpen (f l) ≤ _) (γ j k) +
        rmap (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (γ k l) =
        rmap (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (γ j l)) :
    ∃ c : ∀ j : ι, Γ(p1, p1.basicOpen (f j)),
      ∀ j k : ι, rmap inf_le_left (c j) - rmap inf_le_right (c k) = γ j k := by
  classical
  have hDV : ∀ j, p1.basicOpen (f j) ≤ V := fun j => p1.basicOpen_le (f j)
  have hDDV : ∀ j k, p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ V :=
    fun j k => inf_le_left.trans (hDV j)
  have hDDbasic : ∀ j k, p1.basicOpen (f j) ⊓ p1.basicOpen (f k) =
      p1.basicOpen (f j * f k) := fun j k => (p1.basicOpen_mul (f j) (f k)).symm
  -- Step α: uniform-denominator representation of the cocycle
  have hrep : ∀ j k, ∃ (a : Γ(p1, V)) (m : ℕ),
      γ j k * rmap (hDDV j k) ((f j * f k) ^ m) = rmap (hDDV j k) a :=
    fun j k => exists_rep hV (hDDbasic j k) (hDDV j k) (γ j k)
  choose a0 m0 ha0 using hrep
  set m1 : ℕ := Finset.univ.sup (fun p : ι × ι => m0 p.1 p.2) with hm1
  have hm1le : ∀ j k, m0 j k ≤ m1 := fun j k =>
    Finset.le_sup (f := fun p : ι × ι => m0 p.1 p.2) (Finset.mem_univ (j, k))
  set a : ι → ι → Γ(p1, V) :=
    fun j k => a0 j k * (f j * f k) ^ (m1 - m0 j k) with ha
  have haRep : ∀ j k, γ j k * rmap (hDDV j k) ((f j * f k) ^ m1) =
      rmap (hDDV j k) (a j k) := by
    intro j k
    show γ j k * rmap (hDDV j k) ((f j * f k) ^ m1) =
      rmap (hDDV j k) (a0 j k * (f j * f k) ^ (m1 - m0 j k))
    calc γ j k * rmap (hDDV j k) ((f j * f k) ^ m1)
        = γ j k * (rmap (hDDV j k) ((f j * f k) ^ (m0 j k)) *
            rmap (hDDV j k) ((f j * f k) ^ (m1 - m0 j k))) := by
          rw [← map_mul, ← pow_add, Nat.add_sub_cancel' (hm1le j k)]
      _ = γ j k * rmap (hDDV j k) ((f j * f k) ^ (m0 j k)) *
            rmap (hDDV j k) ((f j * f k) ^ (m1 - m0 j k)) := by rw [mul_assoc]
      _ = rmap (hDDV j k) (a0 j k) *
            rmap (hDDV j k) ((f j * f k) ^ (m1 - m0 j k)) := by rw [ha0 j k]
      _ = rmap (hDDV j k) (a0 j k * (f j * f k) ^ (m1 - m0 j k)) := (map_mul _ _ _).symm
  -- Step β: clear the cocycle relation into the base ring
  have hclear : ∀ j k l : ι, ∃ s : ℕ, (f j * f k * f l) ^ s *
      (a j k * (f l) ^ m1 + a k l * (f j) ^ m1 - a j l * (f k) ^ m1) = 0 := by
    intro j k l
    have hTV : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ⊓ p1.basicOpen (f l) ≤ V :=
      inf_le_left.trans (hDDV j k)
    have hTbasic : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ⊓ p1.basicOpen (f l) =
        p1.basicOpen (f j * f k * f l) := by
      rw [hDDbasic j k, ← p1.basicOpen_mul (f j * f k) (f l)]
    refine exists_clear hV hTbasic hTV _ ?_
    have push : ∀ (jj kk : ι)
        (h : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ⊓ p1.basicOpen (f l) ≤
          p1.basicOpen (f jj) ⊓ p1.basicOpen (f kk)),
        rmap hTV (a jj kk) = rmap h (γ jj kk) * rmap hTV ((f jj * f kk) ^ m1) := by
      intro jj kk h
      have h2 := congrArg (rmap h) (haRep jj kk)
      rw [map_mul] at h2
      rw [← rmap_rmap (hDDV jj kk) h hTV (a jj kk), ← h2,
        rmap_rmap (hDDV jj kk) h hTV]
    rw [map_sub, map_add]
    simp only [map_mul]
    rw [push j k inf_le_left,
      push k l (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
      push j l (le_inf (inf_le_left.trans inf_le_left) inf_le_right)]
    -- rearrange to (cocycle) * common factor = 0
    have e1 : rmap hTV ((f j * f k) ^ m1) * rmap hTV ((f l) ^ m1) =
        rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [← map_mul, ← mul_pow]
    have e2 : rmap hTV ((f k * f l) ^ m1) * rmap hTV ((f j) ^ m1) =
        rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [← map_mul, ← mul_pow]
      exact congrArg (fun t => rmap hTV (t ^ m1)) (by ring)
    have e3 : rmap hTV ((f j * f l) ^ m1) * rmap hTV ((f k) ^ m1) =
        rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [← map_mul, ← mul_pow]
      exact congrArg (fun t => rmap hTV (t ^ m1)) (by ring)
    have t1 : rmap inf_le_left (γ j k) * rmap hTV ((f j * f k) ^ m1) *
        rmap hTV ((f l) ^ m1) =
        rmap inf_le_left (γ j k) * rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [mul_assoc, e1]
    have t2 : rmap (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (γ k l) *
        rmap hTV ((f k * f l) ^ m1) * rmap hTV ((f j) ^ m1) =
        rmap (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (γ k l) *
          rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [mul_assoc, e2]
    have t3 : rmap (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (γ j l) *
        rmap hTV ((f j * f l) ^ m1) * rmap hTV ((f k) ^ m1) =
        rmap (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (γ j l) *
          rmap hTV ((f j * f k * f l) ^ m1) := by
      rw [mul_assoc, e3]
    rw [t1, t2, t3, ← add_mul, ← sub_mul, hcoc j k l, sub_self, zero_mul]
  choose s0 hs0 using hclear
  set s1 : ℕ := Finset.univ.sup (fun p : ι × ι × ι => s0 p.1 p.2.1 p.2.2) with hs1
  have hs1le : ∀ j k l, s0 j k l ≤ s1 := fun j k l =>
    Finset.le_sup (f := fun p : ι × ι × ι => s0 p.1 p.2.1 p.2.2)
      (Finset.mem_univ (j, k, l))
  have hclear1 : ∀ j k l : ι, (f j * f k * f l) ^ s1 *
      (a j k * (f l) ^ m1 + a k l * (f j) ^ m1 - a j l * (f k) ^ m1) = 0 := by
    intro j k l
    have hsplit : (f j * f k * f l) ^ s1 =
        (f j * f k * f l) ^ (s1 - s0 j k l) * (f j * f k * f l) ^ (s0 j k l) := by
      rw [← pow_add, Nat.sub_add_cancel (hs1le j k l)]
    rw [hsplit, mul_assoc, hs0 j k l, mul_zero]
  -- Step γ: the exact numerators at exponent M := m1 + s1
  set b : ι → ι → Γ(p1, V) :=
    fun j k => a j k * (f j) ^ s1 * (f k) ^ s1 with hb
  have hbId : ∀ j k l : ι,
      b j l * (f k) ^ (m1 + s1) - b k l * (f j) ^ (m1 + s1) =
        b j k * (f l) ^ (m1 + s1) := by
    intro j k l
    show a j l * (f j) ^ s1 * (f l) ^ s1 * (f k) ^ (m1 + s1) -
        a k l * (f k) ^ s1 * (f l) ^ s1 * (f j) ^ (m1 + s1) =
        a j k * (f j) ^ s1 * (f k) ^ s1 * (f l) ^ (m1 + s1)
    linear_combination -hclear1 j k l
  have hbRep : ∀ j k, γ j k * rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) =
      rmap (hDDV j k) (b j k) := by
    intro j k
    show γ j k * rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) =
      rmap (hDDV j k) (a j k * (f j) ^ s1 * (f k) ^ s1)
    calc γ j k * rmap (hDDV j k) ((f j * f k) ^ (m1 + s1))
        = γ j k * (rmap (hDDV j k) ((f j * f k) ^ m1) *
            rmap (hDDV j k) ((f j) ^ s1 * (f k) ^ s1)) := by
          rw [← map_mul]
          exact congrArg (fun z => γ j k * rmap (hDDV j k) z) (by ring)
      _ = γ j k * rmap (hDDV j k) ((f j * f k) ^ m1) *
            rmap (hDDV j k) ((f j) ^ s1 * (f k) ^ s1) := by rw [mul_assoc]
      _ = rmap (hDDV j k) (a j k) * rmap (hDDV j k) ((f j) ^ s1 * (f k) ^ s1) := by
          rw [haRep j k]
      _ = rmap (hDDV j k) (a j k * ((f j) ^ s1 * (f k) ^ s1)) := (map_mul _ _ _).symm
      _ = rmap (hDDV j k) (a j k * (f j) ^ s1 * (f k) ^ s1) :=
          congrArg (rmap (hDDV j k)) (by ring)
  -- Step δ: partition of unity at exponent M
  obtain ⟨g, hg⟩ := exists_unit_combination hV f hcov (m1 + s1)
  -- Step ε: the correcting cochain
  have hUnit : ∀ j : ι, IsUnit (rmap (hDV j) (f j)) := fun j =>
    isUnit_rmap_self hV rfl (hDV j)
  refine ⟨fun j => ∑ l, rmap (hDV j) (g l) *
    (rmap (hDV j) (b j l) * (((hUnit j).unit⁻¹ : (Γ(p1, p1.basicOpen (f j)))ˣ) :
      Γ(p1, p1.basicOpen (f j))) ^ (m1 + s1)), ?_⟩
  intro j k
  -- cancel the unit `rmap ((f j * f k) ^ (m1 + s1))` in `Γ(D j ⊓ D k)`
  have hUnitJK : IsUnit (rmap (hDDV j k) ((f j * f k) ^ (m1 + s1))) := by
    have h1 : IsUnit (rmap (hDDV j k) (f j * f k)) :=
      isUnit_rmap_self hV (hDDbasic j k) (hDDV j k)
    rw [map_pow]
    exact h1.pow (m1 + s1)
  apply hUnitJK.mul_left_cancel
  rw [mul_comm (rmap (hDDV j k) ((f j * f k) ^ (m1 + s1))) _,
    mul_comm (rmap (hDDV j k) ((f j * f k) ^ (m1 + s1))) _, hbRep j k]
  beta_reduce
  -- expand the restricted cochains
  have hres : ∀ (jj : ι) (h : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ p1.basicOpen (f jj)),
      rmap h (∑ l, rmap (hDV jj) (g l) *
        (rmap (hDV jj) (b jj l) * (((hUnit jj).unit⁻¹ : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
          Γ(p1, p1.basicOpen (f jj))) ^ (m1 + s1))) =
      ∑ l, rmap (hDDV j k) (g l) * (rmap (hDDV j k) (b jj l) *
        (rmap h (((hUnit jj).unit⁻¹ : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
          Γ(p1, p1.basicOpen (f jj)))) ^ (m1 + s1)) := by
    intro jj h
    rw [map_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [map_mul, map_mul, map_pow,
      rmap_rmap (hDV jj) h (hDDV j k) (g l), rmap_rmap (hDV jj) h (hDDV j k) (b jj l)]
  have hInv : ∀ (jj : ι) (h : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ p1.basicOpen (f jj)),
      rmap h (((hUnit jj).unit⁻¹ : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
        Γ(p1, p1.basicOpen (f jj))) * rmap (hDDV j k) (f jj) = 1 := by
    intro jj h
    have h1 : (((hUnit jj).unit⁻¹ : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
        Γ(p1, p1.basicOpen (f jj))) * (((hUnit jj).unit : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
        Γ(p1, p1.basicOpen (f jj))) = 1 := Units.inv_mul ((hUnit jj).unit)
    have h2 : (((hUnit jj).unit : (Γ(p1, p1.basicOpen (f jj)))ˣ) :
        Γ(p1, p1.basicOpen (f jj))) = rmap (hDV jj) (f jj) := (hUnit jj).unit_spec
    have h3 := congrArg (rmap h) h1
    rw [map_mul, map_one, h2, rmap_rmap (hDV jj) h (hDDV j k)] at h3
    exact h3
  rw [sub_mul, hres j inf_le_left, hres k inf_le_right,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  have hterm : ∀ l : ι,
      rmap (hDDV j k) (g l) * (rmap (hDDV j k) (b j l) *
          (rmap (inf_le_left : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ p1.basicOpen (f j))
            (((hUnit j).unit⁻¹ : (Γ(p1, p1.basicOpen (f j)))ˣ) :
              Γ(p1, p1.basicOpen (f j)))) ^ (m1 + s1)) *
        rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) -
      rmap (hDDV j k) (g l) * (rmap (hDDV j k) (b k l) *
          (rmap (inf_le_right : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ p1.basicOpen (f k))
            (((hUnit k).unit⁻¹ : (Γ(p1, p1.basicOpen (f k)))ˣ) :
              Γ(p1, p1.basicOpen (f k)))) ^ (m1 + s1)) *
        rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) =
      rmap (hDDV j k) (g l * (f l) ^ (m1 + s1) * b j k) := by
    intro l
    have hfj : rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) =
        rmap (hDDV j k) ((f j) ^ (m1 + s1)) * rmap (hDDV j k) ((f k) ^ (m1 + s1)) := by
      rw [← map_mul, ← mul_pow]
    have hcancelJ : (rmap (inf_le_left : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
        p1.basicOpen (f j)) (((hUnit j).unit⁻¹ : (Γ(p1, p1.basicOpen (f j)))ˣ) :
          Γ(p1, p1.basicOpen (f j)))) ^ (m1 + s1) *
        rmap (hDDV j k) ((f j) ^ (m1 + s1)) = 1 := by
      rw [map_pow, ← mul_pow, hInv j inf_le_left, one_pow]
    have hcancelK : (rmap (inf_le_right : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
        p1.basicOpen (f k)) (((hUnit k).unit⁻¹ : (Γ(p1, p1.basicOpen (f k)))ˣ) :
          Γ(p1, p1.basicOpen (f k)))) ^ (m1 + s1) *
        rmap (hDDV j k) ((f k) ^ (m1 + s1)) = 1 := by
      rw [map_pow, ← mul_pow, hInv k inf_le_right, one_pow]
    set XJ := rmap (inf_le_left : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
      p1.basicOpen (f j)) (((hUnit j).unit⁻¹ : (Γ(p1, p1.basicOpen (f j)))ˣ) :
        Γ(p1, p1.basicOpen (f j))) with hXJ
    set XK := rmap (inf_le_right : p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
      p1.basicOpen (f k)) (((hUnit k).unit⁻¹ : (Γ(p1, p1.basicOpen (f k)))ˣ) :
        Γ(p1, p1.basicOpen (f k))) with hXK
    calc rmap (hDDV j k) (g l) * (rmap (hDDV j k) (b j l) * XJ ^ (m1 + s1)) *
          rmap (hDDV j k) ((f j * f k) ^ (m1 + s1)) -
        rmap (hDDV j k) (g l) * (rmap (hDDV j k) (b k l) * XK ^ (m1 + s1)) *
          rmap (hDDV j k) ((f j * f k) ^ (m1 + s1))
        = rmap (hDDV j k) (g l) * rmap (hDDV j k) (b j l) *
            (XJ ^ (m1 + s1) * rmap (hDDV j k) ((f j) ^ (m1 + s1))) *
            rmap (hDDV j k) ((f k) ^ (m1 + s1)) -
          rmap (hDDV j k) (g l) * rmap (hDDV j k) (b k l) *
            (XK ^ (m1 + s1) * rmap (hDDV j k) ((f k) ^ (m1 + s1))) *
            rmap (hDDV j k) ((f j) ^ (m1 + s1)) := by
          rw [hfj]; ring
      _ = rmap (hDDV j k) (g l) * rmap (hDDV j k) (b j l) *
            rmap (hDDV j k) ((f k) ^ (m1 + s1)) -
          rmap (hDDV j k) (g l) * rmap (hDDV j k) (b k l) *
            rmap (hDDV j k) ((f j) ^ (m1 + s1)) := by
          rw [hcancelJ, hcancelK, mul_one, mul_one]
      _ = rmap (hDDV j k) (g l * (b j l * (f k) ^ (m1 + s1) - b k l * (f j) ^ (m1 + s1))) := by
          simp only [map_mul, map_sub, map_pow]
          ring
      _ = rmap (hDDV j k) (g l * (f l) ^ (m1 + s1) * b j k) := by
          rw [hbId j k l]
          exact congrArg (rmap (hDDV j k)) (by ring)
  rw [Finset.sum_congr rfl (fun l _ => hterm l), ← map_sum]
  have hfinal : (∑ l, g l * (f l) ^ (m1 + s1) * b j k) = b j k := by
    rw [← Finset.sum_mul, hg, one_mul]
  rw [hfinal]

end Cech

/-! ## Part 6. Γ-surjectivity over affine opens: the Kempf/Nugent assembly -/

section GammaSurj

/-- Restriction composition for an arbitrary abelian sheaf on the space of
`p1` (the sheaf-level sibling of `rmap_rmap`). -/
theorem smap_smap (F : Sheaf JP1 AddCommGrpCat.{0}) {V W T : Scheme.Opens p1}
    (h1 : W ≤ T) (h2 : V ≤ W) (h3 : V ≤ T) (s : F.obj.obj (op T)) :
    F.obj.map (homOfLE h2).op (F.obj.map (homOfLE h1).op s) =
      F.obj.map (homOfLE h3).op s := by
  rw [← CategoryTheory.comp_apply, ← F.obj.map_comp, ← op_comp]
  exact congrArg (fun (t : V ⟶ T) => F.obj.map t.op s) (Subsingleton.elim _ _)

/-- Local basic-open lifts: an epimorphism of abelian sheaves admits, around
every point of an affine open `V`, a lift of a given section of the target on
a basic open of `V`. -/
theorem exists_basicOpen_lift {B R : Sheaf JP1 AddCommGrpCat.{0}} (g : B ⟶ R)
    (hepi : Epi g) {V : Scheme.Opens p1} (hV : IsAffineOpen V)
    (r : R.obj.obj (op V)) (x : (p1 : TopCat)) (hx : x ∈ V) :
    ∃ (fx : Γ(p1, V)) (t : B.obj.obj (op (p1.basicOpen fx))),
      x ∈ p1.basicOpen fx ∧
      g.hom.app (op (p1.basicOpen fx)) t =
        R.obj.map (homOfLE (p1.basicOpen_le fx)).op r := by
  have hls : TopCat.Presheaf.IsLocallySurjective g.hom :=
    (TopCat.Sheaf.isLocallySurjective_iff_epi (F := B) (G := R) g).mpr hepi
  obtain ⟨W, hWle, ⟨t0, ht0⟩, hxW⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff g.hom).mp hls V r x hx
  obtain ⟨fx, hfle, hxf⟩ := hV.exists_basicOpen_le (⟨x, hxW⟩ : W) hx
  refine ⟨fx, B.obj.map (homOfLE hfle).op t0, hxf, ?_⟩
  have hnat : g.hom.app (op (p1.basicOpen fx)) (B.obj.map (homOfLE hfle).op t0) =
      R.obj.map (homOfLE hfle).op (g.hom.app (op W) t0) := by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, g.hom.naturality]
  rw [hnat, ht0]
  exact smap_smap R hWle hfle (p1.basicOpen_le fx) r

set_option backward.isDefEq.respectTransparency false in
/-- **Γ-surjectivity of every short exact sequence out of the structure-sheaf
carrier, over every affine open**: `structO` satisfies the
sections-surjectivity predicate of `HodgePilot.AcyclicClassC` over every
affine open of `p1`.  (Kempf/Nugent architecture; Čech correction on a finite
basic-open cover.) -/
theorem isSectionsSurjectiveKernel_affine {V : Scheme.Opens p1} (hV : IsAffineOpen V) :
    HodgePilot.AcyclicClassC.IsSectionsSurjectiveKernel (J := JP1) V structO := by
  intro B R fι g hfg hSE r
  classical
  -- 1. pointwise basic-open lifts
  have hlift : ∀ x : {x : (p1 : TopCat) // x ∈ V},
      ∃ (fx : Γ(p1, V)) (t : B.obj.obj (op (p1.basicOpen fx))),
        (x : (p1 : TopCat)) ∈ p1.basicOpen fx ∧
        g.hom.app (op (p1.basicOpen fx)) t =
          R.obj.map (homOfLE (p1.basicOpen_le fx)).op r :=
    fun x => exists_basicOpen_lift g hSE.epi_g hV r x.1 x.2
  choose fp tp hfp htp using hlift
  -- 2. finite subcover by quasi-compactness of the affine open
  have hcompact : IsCompact (V : Set (p1 : TopCat)) := hV.isCompact
  have hsub : (V : Set (p1 : TopCat)) ⊆
      ⋃ x : {x : (p1 : TopCat) // x ∈ V}, (p1.basicOpen (fp x) : Set (p1 : TopCat)) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hfp ⟨y, hy⟩⟩
  obtain ⟨S, hS⟩ := hcompact.elim_finite_subcover
    (fun x : {x : (p1 : TopCat) // x ∈ V} => (p1.basicOpen (fp x) : Set (p1 : TopCat)))
    (fun x => (p1.basicOpen (fp x)).2) hsub
  haveI : Fintype {x : {x : (p1 : TopCat) // x ∈ V} // x ∈ S} := inferInstance
  set f : {x : {x : (p1 : TopCat) // x ∈ V} // x ∈ S} → Γ(p1, V) :=
    fun i => fp i.1 with hf
  have hDV : ∀ i, p1.basicOpen (f i) ≤ V := fun i => p1.basicOpen_le (f i)
  have hcov : ⨆ i, p1.basicOpen (f i) = V := by
    apply le_antisymm (iSup_le hDV)
    intro y hy
    obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp (hS hy)
    exact (Opens.mem_iSup).mpr ⟨⟨x, hxS⟩, hyx⟩
  set t : ∀ i : {x : {x : (p1 : TopCat) // x ∈ V} // x ∈ S},
      B.obj.obj (op (p1.basicOpen (f i))) := fun i => tp i.1 with ht
  have htlift : ∀ i, g.hom.app (op (p1.basicOpen (f i))) (t i) =
      R.obj.map (homOfLE (hDV i)).op r := fun i => htp i.1
  have hDDV : ∀ i j, p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤ V :=
    fun i j => inf_le_left.trans (hDV i)
  -- 3. kernel-valued differences
  have hdiff : ∀ i j, g.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
      (B.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f i))).op (t i) -
        B.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f j))).op (t j)) = 0 := by
    intro i j
    rw [map_sub]
    have hnatL : g.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
        (B.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f i))).op (t i)) =
        R.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f i))).op (g.hom.app (op (p1.basicOpen (f i))) (t i)) := by
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, g.hom.naturality]
    have hnatR : g.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
        (B.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f j))).op (t j)) =
        R.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f j))).op (g.hom.app (op (p1.basicOpen (f j))) (t j)) := by
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, g.hom.naturality]
    rw [hnatL, hnatR, htlift i, htlift j,
      smap_smap R (hDV i) inf_le_left (hDDV i j) r,
      smap_smap R (hDV j) inf_le_right (hDDV i j) r, sub_self]
  have hker : ∀ i j, ∃ w : structO.obj.obj (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j))),
      fι.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j))) w =
        B.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f i))).op (t i) -
          B.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
            p1.basicOpen (f j))).op (t j) :=
    fun i j => TopCat.Sheaf.sections_exact_of_left_exact hSE.1 hSE.2 _ (hdiff i j)
  choose w hw using hker
  -- 4. the affine-site objects and the ring-language cocycle
  have hDaff : ∀ i, IsAffineOpen (p1.basicOpen (f i)) := fun i => hV.basicOpen (f i)
  have hDDaff : ∀ i j, IsAffineOpen (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)) := by
    intro i j
    rw [(p1.basicOpen_mul (f i) (f j)).symm]
    exact hV.basicOpen (f i * f j)
  -- the w-cocycle on triple overlaps
  have hwcoc : ∀ i j k,
      structO.obj.map (homOfLE (inf_le_left :
        p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ _)).op (w i j) +
      structO.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
        p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
          p1.basicOpen (f j) ⊓ p1.basicOpen (f k))).op (w j k) =
      structO.obj.map (homOfLE (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
        p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
          p1.basicOpen (f i) ⊓ p1.basicOpen (f k))).op (w i k) := by
    intro i j k
    haveI := hSE.mono_f
    apply app_injective_of_mono fι
      (p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k))
    rw [map_add]
    have hpair : ∀ (ii jj) (hle : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓
          p1.basicOpen (f k) ≤ p1.basicOpen (f ii) ⊓ p1.basicOpen (f jj)),
        fι.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k)))
          (structO.obj.map (homOfLE hle).op (w ii jj)) =
        B.obj.map (homOfLE (hle.trans inf_le_left)).op (t ii) -
          B.obj.map (homOfLE (hle.trans inf_le_right)).op (t jj) := by
      intro ii jj hle
      have hnat : fι.hom.app
          (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k)))
          (structO.obj.map (homOfLE hle).op (w ii jj)) =
          B.obj.map (homOfLE hle).op
            (fι.hom.app (op (p1.basicOpen (f ii) ⊓ p1.basicOpen (f jj))) (w ii jj)) := by
        rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, fι.hom.naturality]
      rw [hnat, hw ii jj, map_sub,
        smap_smap B inf_le_left hle (hle.trans inf_le_left) (t ii),
        smap_smap B inf_le_right hle (hle.trans inf_le_right) (t jj)]
    rw [hpair i j inf_le_left,
      hpair j k (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
      hpair i k (le_inf (inf_le_left.trans inf_le_left) inf_le_right)]
    have hnormB : ∀ (ii) (h h' : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓
        p1.basicOpen (f k) ≤ p1.basicOpen (f ii)),
        B.obj.map (homOfLE h).op (t ii) = B.obj.map (homOfLE h').op (t ii) :=
      fun ii h h' => congrArg (fun (hh : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓
        p1.basicOpen (f k) ⟶ p1.basicOpen (f ii)) => B.obj.map hh.op (t ii))
        (Subsingleton.elim _ _)
    rw [hnormB j ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans inf_le_left)
        ((inf_le_left).trans inf_le_right),
      hnormB k ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans inf_le_right)
        ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans inf_le_right),
      hnormB i ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans inf_le_left)
        ((inf_le_left).trans inf_le_left)]
    abel
  have hγcoc : ∀ i j k,
      rmap (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤ _)
        (oToRing ⟨_, hDDaff i j⟩ (w i j)) +
      rmap (le_inf (inf_le_left.trans inf_le_right) inf_le_right)
        (oToRing ⟨_, hDDaff j k⟩ (w j k)) =
      rmap (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (oToRing ⟨_, hDDaff i k⟩ (w i k)) := by
    intro i j k
    have hTaff : IsAffineOpen (p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓
        p1.basicOpen (f k)) := by
      rw [(p1.basicOpen_mul (f i) (f j)).symm, (p1.basicOpen_mul (f i * f j) (f k)).symm]
      exact hV.basicOpen (f i * f j * f k)
    have hnat : ∀ (ii jj) (hDD : IsAffineOpen (p1.basicOpen (f ii) ⊓ p1.basicOpen (f jj)))
        (h : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ⊓ p1.basicOpen (f k) ≤
          p1.basicOpen (f ii) ⊓ p1.basicOpen (f jj)),
        rmap h (oToRing ⟨_, hDD⟩ (w ii jj)) =
          oToRing ⟨_, hTaff⟩ (structO.obj.map (homOfLE h).op (w ii jj)) :=
      fun ii jj hDD h =>
        (oToRing_natural (W' := ⟨_, hTaff⟩) (W := ⟨_, hDD⟩) h (w ii jj)).symm
    rw [hnat i j (hDDaff i j) inf_le_left,
      hnat j k (hDDaff j k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right),
      hnat i k (hDDaff i k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right),
      ← oToRing_add]
    exact congrArg (oToRing ⟨_, hTaff⟩) (hwcoc i j k)
  -- 5. Čech correction
  obtain ⟨c, hc⟩ := cech_correction hV f hcov
    (fun i j => oToRing ⟨_, hDDaff i j⟩ (w i j)) hγcoc
  -- 6. corrected lifts and gluing
  have hucompat : ∀ i j,
      B.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
        p1.basicOpen (f i))).op
        (t i - fι.hom.app (op (p1.basicOpen (f i))) (ringToO ⟨_, hDaff i⟩ (c i))) =
      B.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
        p1.basicOpen (f j))).op
        (t j - fι.hom.app (op (p1.basicOpen (f j))) (ringToO ⟨_, hDaff j⟩ (c j))) := by
    intro i j
    simp only [map_sub]
    have hnatc : ∀ (ii) (h : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤ p1.basicOpen (f ii)),
        B.obj.map (homOfLE h).op
          (fι.hom.app (op (p1.basicOpen (f ii))) (ringToO ⟨_, hDaff ii⟩ (c ii))) =
        fι.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
          (structO.obj.map (homOfLE h).op (ringToO ⟨_, hDaff ii⟩ (c ii))) := by
      intro ii h
      rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, fι.hom.naturality]
    rw [hnatc i inf_le_left, hnatc j inf_le_right]
    have hOc : ∀ (ii) (h : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤ p1.basicOpen (f ii)),
        structO.obj.map (homOfLE h).op (ringToO ⟨_, hDaff ii⟩ (c ii)) =
          ringToO ⟨_, hDDaff i j⟩ (rmap h (c ii)) := by
      intro ii h
      have h1 := oToRing_natural (W' := (⟨_, hDDaff i j⟩ : p1.AffineZariskiSite))
        (W := ⟨_, hDaff ii⟩) h (ringToO ⟨_, hDaff ii⟩ (c ii))
      rw [oToRing_ringToO] at h1
      have h2 := congrArg (ringToO ⟨_, hDDaff i j⟩) h1
      rw [ringToO_oToRing] at h2
      exact h2
    rw [hOc i inf_le_left, hOc j inf_le_right]
    have hcorr : ringToO ⟨_, hDDaff i j⟩
        (rmap (inf_le_left : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f i)) (c i)) -
        ringToO ⟨_, hDDaff i j⟩
        (rmap (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f j)) (c j)) = w i j := by
      rw [← ringToO_sub, hc i j]
      exact ringToO_oToRing ⟨_, hDDaff i j⟩ (w i j)
    have hgoal : B.obj.map (homOfLE (inf_le_left : p1.basicOpen (f i) ⊓
          p1.basicOpen (f j) ≤ p1.basicOpen (f i))).op (t i) -
        B.obj.map (homOfLE (inf_le_right : p1.basicOpen (f i) ⊓ p1.basicOpen (f j) ≤
          p1.basicOpen (f j))).op (t j) =
        fι.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
          (ringToO ⟨_, hDDaff i j⟩ (rmap (inf_le_left : p1.basicOpen (f i) ⊓
            p1.basicOpen (f j) ≤ p1.basicOpen (f i)) (c i))) -
        fι.hom.app (op (p1.basicOpen (f i) ⊓ p1.basicOpen (f j)))
          (ringToO ⟨_, hDDaff i j⟩ (rmap (inf_le_right : p1.basicOpen (f i) ⊓
            p1.basicOpen (f j) ≤ p1.basicOpen (f j)) (c j))) := by
      rw [← map_sub, hcorr, hw i j]
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact hgoal
  have hcomp : TopCat.Presheaf.IsCompatible B.1 (fun i => p1.basicOpen (f i))
      (fun i => t i - fι.hom.app (op (p1.basicOpen (f i))) (ringToO ⟨_, hDaff i⟩ (c i))) :=
    fun i j => hucompat i j
  obtain ⟨tglue, htglue, -⟩ := TopCat.Sheaf.existsUnique_gluing' (F := B)
    (fun i => p1.basicOpen (f i)) V (fun i => homOfLE (hDV i)) (le_of_eq hcov.symm)
    (fun i => t i - fι.hom.app (op (p1.basicOpen (f i))) (ringToO ⟨_, hDaff i⟩ (c i)))
    hcomp
  refine ⟨tglue, ?_⟩
  -- 7. verify on the cover, conclude by locality
  apply TopCat.Sheaf.eq_of_locally_eq' R (fun i => p1.basicOpen (f i)) V
    (fun i => homOfLE (hDV i)) (le_of_eq hcov.symm)
  intro i
  have hnat : R.obj.map (homOfLE (hDV i)).op (g.hom.app (op V) tglue) =
      g.hom.app (op (p1.basicOpen (f i))) (B.obj.map (homOfLE (hDV i)).op tglue) := by
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, g.hom.naturality]
  rw [hnat, htglue i, map_sub]
  have hzero : g.hom.app (op (p1.basicOpen (f i)))
      (fι.hom.app (op (p1.basicOpen (f i))) (ringToO ⟨_, hDaff i⟩ (c i))) = 0 := by
    rw [← CategoryTheory.comp_apply]
    have h0 : fι.hom.app (op (p1.basicOpen (f i))) ≫ g.hom.app (op (p1.basicOpen (f i))) =
        0 := by
      have h1 := congrArg (fun (z : structO ⟶ R) => z.hom.app (op (p1.basicOpen (f i)))) hfg
      simpa using h1
    rw [h0]
    rfl
  rw [hzero, sub_zero, htlift i]

end GammaSurj

/-! ## Part 7. The chart vanishing theorems (stage 1) -/

section Vanishing

/-- **Degree-1 vanishing of the structure-sheaf carrier at every affine
open**: for every affine open `V` of the projective line,
`H'¹(V, 𝒪) = Ext (freeYonedaSheaf JP1 V) 𝒪 1` is a subsingleton, in the sense
of Mathlib's `Sheaf.H'`.  Nothing here makes the Hodge conjecture statable. -/
theorem subsingleton_hPrimeOne_affine {V : Scheme.Opens p1} (hV : IsAffineOpen V) :
    Subsingleton (Ext (freeYonedaSheaf JP1 V) structO 1) := by
  have hS : (ShortComplex.mk (Injective.ι structO) (cokernel.π (Injective.ι structO))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := inferInstanceAs (Mono (Injective.ι structO))
      epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι structO))) }
  haveI : Injective (Injective.under structO) := Injective.injective_under structO
  exact subsingleton_ext_one_of_app_surjective hS V
    (isSectionsSurjectiveKernel_affine hV _ _ _ hS)
    (Ext.subsingleton_of_injective _ _ 0)

/-- **Stage 1, first chart**: `H'¹(U0, 𝒪)` vanishes — the first Mayer–Vietoris
outer term of the interference wave, at its literal anchor. -/
theorem subsingleton_hPrimeOne_U0 :
    Subsingleton (Ext (freeYonedaSheaf JP1 U0) structO 1) :=
  subsingleton_hPrimeOne_affine isAffineOpen_U0

/-- **Stage 1, second chart**: `H'¹(U1, 𝒪)` vanishes. -/
theorem subsingleton_hPrimeOne_U1 :
    Subsingleton (Ext (freeYonedaSheaf JP1 U1) structO 1) :=
  subsingleton_hPrimeOne_affine isAffineOpen_U1

end Vanishing

end AffineVanishing

end HodgePilot

end
