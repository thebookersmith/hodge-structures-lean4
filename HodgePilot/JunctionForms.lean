import HodgePilot.Junction
import HodgePilot.ComparisonAffine

/-! # The forms hookup: the affine-space comparison chain map, transported to
# pushforward form and fed through the junction template

`HodgePilot.ComparisonAffine` constructed the comparison morphism on global
algebraic forms over affine `N`-space: a chain map, on the analytic space
`ℂᴺ`, from the constant-sheaf complex at the global algebraic de Rham complex
`Ω^•_{A/ℂ}` (`A = ℂ[x₁, …, x_N]`) into the holomorphic de Rham complex.
`HodgePilot.Junction` constructed the junction template: for a continuous map
`π : T ⟶ S` and a chain map `u : M ⟶ π_*K`, the transport of hypercohomology
`ℍ^n(S, M) →+ ℍ^n(T, K)`.  This file **plugs the first into the second**: the
comparison chain map is transported to the pushforward form the junction
consumes — a chain map on the Zariski space of `Spec ℂ[x₁, …, x_N]` into the
pushforward of the holomorphic de Rham complex along the analytic-to-Zariski
comparison map — and the junction template is instantiated at it, yielding
the water-crossing leg
`ℍ^n(|Spec A|_Zar, Ω^•_{A/ℂ}-const) →+ ℍ^n(ℂᴺ_an, Ω^•_an)`.

## Main definitions

* `modelToAn N` / `modelToZariski N` — the model identification
  `ℂᴺ ⟶ (Spec A)(ℂ)_an` (`Analytic.mvPolynomialHomeomorph`, inverted) and the
  continuous comparison map `ℂᴺ ⟶ |Spec A|_Zar` obtained by composing it with
  the junction's `analyticToZariskiHom`;
* `reindexZCompatHom F K` — reindexing compatibility (generic): the canonical
  chain map `reindexZ (F(K)) ⟶ F(reindexZ K)` for an additive functor `F`
  applied degreewise to an ℕ-indexed complex `K` (identity components in
  degrees `≥ 0` through the `extend` isomorphisms, zero in negative degrees);
* `zarConstComplexN N` / `zarConstComplex N` — the constant-sheaf complex at
  the global algebraic de Rham complex of `A`, now on the **Zariski** space
  `|Spec A|` (`ComparisonAffine.algConstComplexN` is its twin on `ℂᴺ`);
* `zarComparisonSheaf` / `zarComparisonChainMapN` / `formsInput` — **the
  transported chain map in the pushforward form the junction consumes**:
  degreewise, a global algebraic `p`-form realizes as a holomorphic `p`-form
  on the analytic preimage of each Zariski open
  (`ComparisonAffine.realizeSection`, whiskered along the preimage functor),
  assembled into the chain map
  `u : zarConstComplex N ⟶ π_* Ω^•_an` with `π := modelToZariski N`;
* `pushforwardComparison N` — the raw pushforward transport
  `π_*(Ω^•-const) ⟶ π_*(Ω^•_an)` of the compiled comparison chain map, for
  the record;
* `junctionForms N n` — **the junction leg on global forms**: the junction
  template `Junction.junctionHyperH` instantiated at `formsInput`, a
  constructed additive map
  `ℍ^n(|Spec A|_Zar, Ω^•_{A/ℂ}-const) →+ ℍ^n(ℂᴺ_an, Ω^•_an)`
  from the hypercohomology, on the Zariski space, of the constant-sheaf
  complex at the global algebraic de Rham complex to the hypercohomology of
  the holomorphic de Rham complex on the analytic side of the water;
* `junctionFormsToBettiOfInput N e n` — the composite continued to the sheaf
  cohomology of the constant sheaf `ℂ` on `ℂᴺ`, **conditional on the named
  analytic input** `e` (a quasi-isomorphism `ℂ_const[0] ⟶ Ω^•_an` on `ℂᴺ` —
  the `N`-variable holomorphic Poincaré resolution, future SCV campaign;
  `HodgePilot.DiscResolution` supplies the analogous resolution only in one
  variable, on opens of `ℂ`, and nothing here asserts the `N`-variable
  input exists).

## What lands, and what remains

The generality landed here is the **model space with the global-forms
source**: the source complex is the constant-sheaf complex at the global
algebraic de Rham complex of `ℂ[x₁, …, x_N]`, placed on the Zariski space.
(Classically, constant sheaves on the irreducible space `|Spec A|` have no
higher cohomology, so this source computes the cohomology of the global de
Rham complex itself; **no such statement is formalized, claimed, or used
here** — it is recorded only to calibrate what the source means.)

Two named constructions remain, and nothing here asserts either:

1. **The exact `u`-slot of `Junction.deRhamJunctionAn`** takes as source the
   space-side de Rham *sheaf* complex `DeRhamSheaf.deRhamSheafComplexSpaceN`,
   whose sections over an affine open are the presented de Rham terms of its
   *section ring* (a localization).  Feeding that slot requires the
   **localized realization**: the holomorphic realization of localized
   algebraic forms on the analytic non-vanishing loci (analytic `1/f`, a
   quotient-rule `polyGrad` calculus, and cover-dense naturality across the
   affine site).  Per the junction campaign's design memo this is gated on
   its own design memo; the present file supplies the same junction composite
   with the global-forms source instead, consuming the compiled comparison
   chain map with no analytic input left open on the forms leg.
2. **The `e`-input**: the `N`-variable analytic Poincaré resolution on `ℂᴺ`,
   typed here on the nose by the hypothesis of
   `junctionFormsToBettiOfInput` (SCV campaign).

## Claim discipline

Every map constructed here is a constructed chain map or a constructed
additive map between constructed hypercohomology groups; **no claim is made
anywhere that any of them is an isomorphism or a quasi-isomorphism**, and no
comparison theorem of any kind is stated, implied, or approached.  The word
*Betti* appears, as everywhere in this project, only as a gloss for sheaf
cohomology of a constant sheaf; no relation to singular cohomology is
asserted.  The hypothesis of `junctionFormsToBettiOfInput` is an *input*,
not a theorem: nothing here asserts its existence for any `N`.  Nothing here
makes the Hodge conjecture statable.

## Credits

The comparison chain map is `HodgePilot.ComparisonAffine` on the pin's 2025
differential-forms layer; the junction template, the pushforward functor and
the analytic-to-Zariski map are `HodgePilot.Junction` on Joël Riou's
derived-category and sites infrastructure (`HodgePilot.PullbackExact`,
`HodgePilot.PullbackCohomology`); the analytic point space and the model
identification `𝔸ᴺ(ℂ) ≃ₜ ℂᴺ` are `HodgePilot.Analytic`; the reindexing
machinery is `HodgePilot.Hyper` on Mathlib's `HomologicalComplex.extend`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.JunctionForms

open HodgePilot HodgePilot.Hyper HodgePilot.DeRham HodgePilot.StalkDetect
open HodgePilot.ComparisonAffine HodgePilot.Junction
open HodgePilot.Analytic HodgePilot.Betti

/-! ## 1. Reindexing compatibility for additive functors

`Hyper.reindexZ` extends an ℕ-indexed complex over ℤ; an additive functor
applied degreewise commutes with the extension up to canonical maps.  We
construct the direction needed to feed pushforward complexes to the junction:
`reindexZ (F(K)) ⟶ F(reindexZ K)`, with components the `extend`
isomorphisms in degrees `≥ 0` and zero (out of the zero object) in negative
degrees. -/

section ReindexZCompat

universe w₁ w₂ v₁ v₂

variable {C : Type w₁} [Category.{v₁} C] {D : Type w₂} [Category.{v₂} D]
  [Preadditive C] [HasZeroObject C] [Preadditive D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive]

/-- The degreewise components of the reindexing compatibility map:
through the `extend` isomorphisms in degrees `≥ 0`, zero in negative
degrees. -/
def reindexZCompatF (K : CochainComplex C ℕ) :
    ∀ i : ℤ,
      (Hyper.reindexZ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)).X i ⟶
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Hyper.reindexZ K)).X i
  | Int.ofNat p =>
      (Hyper.reindexZXIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) p).hom ≫
        F.map (Hyper.reindexZXIso K p).inv
  | Int.negSucc _ => 0

lemma reindexZCompatF_natCast (K : CochainComplex C ℕ) (p : ℕ) :
    reindexZCompatF F K (p : ℤ) =
      (Hyper.reindexZXIso ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) p).hom ≫
        F.map (Hyper.reindexZXIso K p).inv :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **Reindexing compatibility**: the canonical chain map
`reindexZ (F(K)) ⟶ F(reindexZ K)` for an additive functor `F` applied
degreewise to an ℕ-indexed cochain complex `K`.  Degreewise it is the
composite of the two `extend` isomorphisms; no claim beyond its
construction is made. -/
def reindexZCompatHom (K : CochainComplex C ℕ) :
    Hyper.reindexZ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Hyper.reindexZ K) where
  f i := reindexZCompatF F K i
  comm' i j hij := by
    have hij' : i + 1 = j := hij
    by_cases hi : i < 0
    · exact (Hyper.isZero_reindexZ_X _ i hi).eq_of_src _ _
    · obtain ⟨p, rfl⟩ : ∃ p : ℕ, i = (p : ℤ) :=
        ⟨i.toNat, (Int.toNat_of_nonneg (not_lt.mp hi)).symm⟩
      obtain rfl : j = ((p + 1 : ℕ) : ℤ) := by omega
      have hdT : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (Hyper.reindexZ K)).d (p : ℤ) ((p + 1 : ℕ) : ℤ)) =
          F.map ((Hyper.reindexZ K).d (p : ℤ) ((p + 1 : ℕ) : ℤ)) := rfl
      have hdS : ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).d p (p + 1) =
          F.map (K.d p (p + 1)) := rfl
      rw [reindexZCompatF_natCast, reindexZCompatF_natCast, hdT,
        Hyper.reindexZ_d_eq K p (p + 1),
        Hyper.reindexZ_d_eq ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
          p (p + 1), hdS]
      simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      rw [cancel_epi]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]

end ReindexZCompat

/-! ## 2. The model identification and the comparison map to the Zariski space -/

section ModelMaps

variable (N : ℕ)

/-- The model identification `ℂᴺ ⟶ 𝔸ᴺ(ℂ)_an`: the inverse of
`Analytic.mvPolynomialHomeomorph`, as a map of `TopCat` into the analytic
point space of the polynomial ring. -/
def modelToAn : TopCat.of (Fin N → ℂ) ⟶ anTop (Poly N) :=
  TopCat.ofHom
    ⟨(mvPolynomialHomeomorph (Fin N)).symm,
      (mvPolynomialHomeomorph (Fin N)).symm.continuous⟩

/-- The continuous comparison map from the model space `ℂᴺ` to the underlying
Zariski space of `Spec ℂ[x₁, …, x_N]`: the junction's `analyticToZariskiHom`
precomposed with the model identification. -/
def modelToZariski :
    TopCat.of (Fin N → ℂ) ⟶
      ((Spec (CommRingCat.of (Poly N)) : Scheme.{0}) : TopCat) :=
  modelToAn N ≫ analyticToZariskiHom (Poly N)

/-- The underlying Zariski space of `Spec ℂ[x₁, …, x_N]`, as a `TopCat`. -/
abbrev zarTop : TopCat :=
  ((Spec (CommRingCat.of (Poly N)) : Scheme.{0}) : TopCat)

/-- The site of opens of the Zariski space of `Spec ℂ[x₁, …, x_N]`. -/
abbrev zarSite := Opens.grothendieckTopology (zarTop N)

/-- Additivity of the pushforward along `modelToZariski`, re-registered at
this head: `Junction.instAdditivePushforwardAb` exists but does not fire by
instance search outside its own file (synthesis-opaque, the G-RA3/GG-G1
pattern); the specialized registration restores ordinary synthesis, and
`PreservesZeroMorphisms` then chains automatically. -/
instance instAdditivePushforwardModel :
    (pushforwardAb (modelToZariski N)).Additive :=
  instAdditivePushforwardAb (modelToZariski N)

end ModelMaps

/-! ## 3. The constant-sheaf complex at global algebraic forms, on the
Zariski space

The twin of `ComparisonAffine.algConstComplexN` with the analytic site
replaced by the Zariski site: the constant sheaf at the global algebraic de
Rham complex `Ω^•_{A/ℂ}` of `A = ℂ[x₁, …, x_N]`, on `|Spec A|`. -/

section ZarConst

variable (N : ℕ)

/-- The global algebraic de Rham complex of affine `N`-space, as a complex of
constant abelian sheaves on the **Zariski** space of `Spec ℂ[x₁, …, x_N]`
(ℕ-indexed). -/
def zarConstComplexN :
    CochainComplex (Sheaf (zarSite N) AddCommGrpCat.{0}) ℕ :=
  CochainComplex.of
    (fun p => (constantSheaf (zarSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) p)))
    (fun p => (constantSheaf (zarSite N) AddCommGrpCat).map (dAb (N := N) p))
    (fun p => by
      rw [← Functor.map_comp, dAb_comp_dAb, Functor.map_zero])

@[simp] lemma zarConstComplexN_X (p : ℕ) :
    (zarConstComplexN N).X p = (constantSheaf (zarSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) p)) :=
  rfl

lemma zarConstComplexN_d (p : ℕ) :
    (zarConstComplexN N).d p (p + 1) =
      (constantSheaf (zarSite N) AddCommGrpCat).map (dAb (N := N) p) :=
  CochainComplex.of_d
    (fun q => (constantSheaf (zarSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) q)))
    (fun q => (constantSheaf (zarSite N) AddCommGrpCat).map (dAb (N := N) q)) p

/-- The ℤ-reindexed constant-sheaf complex (zero in negative degrees). -/
def zarConstComplex : CochainComplex (Sheaf (zarSite N) AddCommGrpCat.{0}) ℤ :=
  Hyper.reindexZ (zarConstComplexN N)

end ZarConst

/-! ## 4. The transported comparison: the chain map in pushforward form

Degreewise, over a Zariski open `U`, a global algebraic `p`-form realizes as
a holomorphic `p`-form on the analytic preimage of `U`
(`ComparisonAffine.realizeSection` at the preimage open); presheaf-level this
is exactly the whiskering of `ComparisonAffine.comparisonPresheaf` along the
preimage functor of `modelToZariski`, and the sheafification adjunction on
the Zariski site produces the sheaf-level morphism into the pushforward. -/

section Transported

variable (N : ℕ)

/-- The presheaf-level transported comparison in degree `p`: from the
constant presheaf at `Ω^p_{A/ℂ}` on the Zariski space to the pushforward of
the presheaf of holomorphic `p`-forms — over each Zariski open, the
realization of global algebraic forms on its analytic preimage. -/
def zarComparisonPresheaf (p : ℕ) :
    (Functor.const (Opens (zarTop N))ᵒᵖ).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)) ⟶
      (Opens.map (modelToZariski N)).op ⋙ omegaPresheafAb N (FormSpace N p) :=
  Functor.whiskerLeft (Opens.map (modelToZariski N)).op
    (comparisonPresheaf N p)

/-- **The transported comparison in degree `p`**, sheaf level: from the
constant sheaf at the global algebraic `p`-forms of affine `N`-space, on the
Zariski space of `Spec ℂ[x₁, …, x_N]`, to the pushforward of the sheaf of
holomorphic `p`-forms along `modelToZariski`.  A constructed morphism of
abelian sheaves; no claim is made that it is an isomorphism. -/
def zarComparisonSheaf (p : ℕ) :
    (constantSheaf (zarSite N) AddCommGrpCat).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)) ⟶
      (pushforwardAb (modelToZariski N)).obj (formSheafAb N p) :=
  ((sheafificationAdjunction (zarSite N) AddCommGrpCat).homEquiv _ _).symm
    (zarComparisonPresheaf N p)

/-- The presheaf-level square: whisker `ComparisonAffine`'s presheaf-level
square along the preimage functor. -/
lemma zarComparisonPresheaf_square (p : ℕ) :
    (Functor.const (Opens (zarTop N))ᵒᵖ).map (dAb (N := N) p) ≫
        zarComparisonPresheaf N (p + 1) =
      zarComparisonPresheaf N p ≫
        Functor.whiskerLeft (Opens.map (modelToZariski N)).op
          (dPresheafAb N p) := by
  have h := congrArg
    (Functor.whiskerLeft (Opens.map (modelToZariski N)).op)
    (comparisonPresheaf_square (N := N) p)
  rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
  exact h

/-- The sheaf-level square, by adjunction from the presheaf-level one (the
two-sided naturality argument of `ComparisonAffine.comparisonSheaf_square`,
run on the Zariski site). -/
lemma zarComparisonSheaf_square (p : ℕ) :
    (constantSheaf (zarSite N) AddCommGrpCat).map (dAb (N := N) p) ≫
        zarComparisonSheaf N (p + 1) =
      zarComparisonSheaf N p ≫
        (pushforwardAb (modelToZariski N)).map (dSheafForms N p) := by
  have hL := Adjunction.homEquiv_naturality_left_symm
    (adj := sheafificationAdjunction (zarSite N) AddCommGrpCat)
    (Y := (pushforwardAb (modelToZariski N)).obj (formSheafAb N (p + 1)))
    ((Functor.const (Opens (zarTop N))ᵒᵖ).map (dAb (N := N) p))
    (zarComparisonPresheaf N (p + 1))
  have hR := Adjunction.homEquiv_naturality_right_symm
    (adj := sheafificationAdjunction (zarSite N) AddCommGrpCat)
    (Y := (pushforwardAb (modelToZariski N)).obj (formSheafAb N p))
    (zarComparisonPresheaf N p)
    ((pushforwardAb (modelToZariski N)).map (dSheafForms N p))
  refine Eq.trans (Eq.trans hL.symm ?_) hR
  exact congrArg
    (fun q => ((sheafificationAdjunction (zarSite N) AddCommGrpCat).homEquiv
      ((Functor.const (Opens (zarTop N))ᵒᵖ).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)))
      ((pushforwardAb (modelToZariski N)).obj (formSheafAb N (p + 1)))).symm q)
    (zarComparisonPresheaf_square N p)

/-- **The transported comparison chain map** (ℕ-indexed): from the
constant-sheaf complex at the global algebraic de Rham complex, on the
Zariski space, to the pushforward of the holomorphic de Rham complex.  A
constructed morphism of complexes; **no claim is made that it is (or
induces) an isomorphism or a quasi-isomorphism.** -/
def zarComparisonChainMapN :
    zarConstComplexN N ⟶
      ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplexN N) where
  f p := zarComparisonSheaf N p
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have hd : (((pushforwardAb (modelToZariski N)).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj (holomorphicDeRhamComplexN N)).d p (p + 1) =
        (pushforwardAb (modelToZariski N)).map
          ((holomorphicDeRhamComplexN N).d p (p + 1)) := rfl
    rw [zarConstComplexN_d, hd, holomorphicDeRhamComplexN_d]
    exact (zarComparisonSheaf_square N p).symm

@[simp] lemma zarComparisonChainMapN_f (p : ℕ) :
    (zarComparisonChainMapN N).f p = zarComparisonSheaf N p :=
  rfl

/-- **The transported chain map in the pushforward form the junction
consumes** (the `u`-input shape of `Junction.junctionHyperH`): the
ℤ-reindexed transported comparison, composed with the reindexing
compatibility.  A constructed morphism of complexes; no claim is made that
it is an isomorphism or a quasi-isomorphism. -/
def formsInput :
    zarConstComplex N ⟶
      ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ N) :=
  Hyper.reindexZMap (zarComparisonChainMapN N) ≫
    reindexZCompatHom (pushforwardAb (modelToZariski N))
      (holomorphicDeRhamComplexN N)

/-- The raw pushforward transport of the compiled comparison chain map of
`HodgePilot.ComparisonAffine`, for the record: `π_*` applied to the whole
chain map, a morphism between pushforward complexes on the Zariski space.
A constructed morphism of complexes; no claim is made that it is an
isomorphism or a quasi-isomorphism. -/
def pushforwardComparison :
    ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (algConstComplex N) ⟶
      ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (holomorphicDeRhamComplexZ N) :=
  ((pushforwardAb (modelToZariski N)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (comparisonChainMap N)

end Transported

/-! ## 5. The junction leg on global forms -/

section JunctionLeg

variable (N : ℕ)

/-- **The junction leg on global forms** — the water-crossing composite: the
junction template of `HodgePilot.Junction` instantiated at the transported
comparison chain map, a constructed additive map
`ℍ^n(|Spec A|_Zar, Ω^•_{A/ℂ}-const) →+ ℍ^n(ℂᴺ_an, Ω^•_an)`
from the hypercohomology, on the Zariski space of `Spec ℂ[x₁, …, x_N]`, of
the constant-sheaf complex at the global algebraic de Rham complex, to the
hypercohomology of the holomorphic de Rham complex on `ℂᴺ` — the same target
group as `ComparisonAffine.comparisonHyperH`, now reached from the Zariski
shore.  **No claim is made that this map is an isomorphism**; replacing the
source by the space-side de Rham sheaf complex (the exact `u`-slot of
`Junction.deRhamJunctionAn`) is the localized-realization construction
described in the module docstring, not performed here. -/
def junctionForms (n : ℤ) :
    spaceHyperH (zarTop N) (zConstSheaf _) (zarConstComplex N) n →+
      spaceHyperH (TopCat.of (Fin N → ℂ)) (zConstSheaf _)
        (holomorphicDeRhamComplexZ N) n :=
  junctionHyperH (modelToZariski N) (zarConstComplex N)
    (holomorphicDeRhamComplexZ N) (formsInput N) n

/-- **The junction leg continued to the constant sheaf, given the named
analytic input**: for a quasi-isomorphism `e : ℂ_const[0] ⟶ Ω^•_an` on `ℂᴺ`
(the `N`-variable analytic Poincaré resolution — the *input this project
names but does not construct*; the SCV campaign owns it, and
`HodgePilot.DiscResolution` provides the analogous resolution only in one
variable, on opens of `ℂ`), the composite additive map from the
hypercohomology of the global-forms constant-sheaf complex on the Zariski
space to the sheaf cohomology of the constant sheaf `ℂ` on `ℂᴺ` ("Betti"
in this project's gloss — sheaf cohomology of a constant sheaf, *not*
singular cohomology).  The hypothesis is an *input*: nothing here asserts
such an `e` exists for any `N`.  A constructed additive map; **no claim is
made that it is an isomorphism**, and no comparison theorem is stated or
implied. -/
def junctionFormsToBettiOfInput
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
          AddCommGrpCat.{0}) 0).obj
        (bettiSheafC (TopCat.of (Fin N → ℂ))) ⟶ holomorphicDeRhamComplexZ N)
    [QuasiIso e] (n : ℕ) :
    spaceHyperH (zarTop N) (zConstSheaf _) (zarConstComplex N) (n : ℤ) →+
      bettiC (TopCat.of (Fin N → ℂ)) n :=
  (((sheafHyperHSingleEquiv
        (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
        (bettiSheafC (TopCat.of (Fin N → ℂ))) n).symm.toAddMonoidHom).comp
      ((StalkDetect.sheafHyperHEquivOfQuasiIso
        (Opens.grothendieckTopology (TopCat.of (Fin N → ℂ)))
        (zConstSheaf _) e (n : ℤ)).symm.toAddMonoidHom)).comp
    (junctionForms N (n : ℤ))

end JunctionLeg

end HodgePilot.JunctionForms

end
