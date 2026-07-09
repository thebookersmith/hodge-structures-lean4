import HodgePilot.Hyper
import HodgePilot.PullbackExact
import Mathlib

/-! # Transport of hypercohomology along exact additive functors

For an exact additive functor `F : C ⥤ D` between abelian categories (with
chosen derived categories), this file constructs the transport of
hypercohomology (in the sense of `HodgePilot.Hyper`) along `F`:

* `mapStupidTrunc` / `mapBrutalTruncGE` — the canonical comparison
  `F(σ K) ⟶ σ(F K)` between the image of a stupid (brutal) truncation and
  the stupid truncation of the image, compatible with the inclusions
  (`mapStupidTrunc_ι`, `mapBrutalTruncGE_ι`);
* `hyperHMapOf F : ℍ^n(Z, K) →+ ℍ^n(F Z, F K)` — transport of
  hypercohomology classes along `F`, assembled from Mathlib's
  `F.mapDerivedCategory` (Riou) with its shift compatibility
  (`Functor.CommShift`), the single-functor compatibility
  (`mapDerivedCategorySingleFunctor`) and the `Q`-factorisation
  (`mapDerivedCategoryFactors`);
* `hyperHMapOf_naturality` — the transport commutes with `hyperHMap` along
  chain maps;
* `hyperHMapOf_hodgeFiltration_le` — the transport is filtered for the
  brutal-truncation filtration `hodgeFiltration`;
* `sheafPullbackHyperHMap` / `sheafPullback_hodgeFiltration_le` — the
  instantiation at `F := TopCat.Sheaf.pullback AddCommGrpCat π` for a
  continuous map `π : X ⟶ Y` (exact and additive by
  `HodgePilot.PullbackExact`): hypercohomology pullback along continuous
  maps, filtration included.

## Design

The generic sections take the `HasDerivedCategory` instances as
*hypotheses*; the only instantiation point in this module is the sheaf
section at the bottom, which always uses `HasDerivedCategory.standard`
(one fixed choice per category, so all types stay relatable — same
discipline as `HodgePilot.Hyper`).

## Claim discipline

This file constructs transport maps for hypercohomology along exact additive
functors and instantiates them at sheaf pullback; that is all.  Every
constructed map is an additive map between hypercohomology groups; **no
claim is made anywhere that any of these maps is an isomorphism**.  The
name `hodgeFiltration` refers to the naive (brutal) filtration of
`HodgePilot.Hyper`; no Hodge-theoretic content is claimed.
-/

open CategoryTheory Category Limits

universe w' w v' v u' u

noncomputable section

namespace HodgePilot.HyperPullback

open HodgePilot.Hyper

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-! ## Transport of the stupid truncation

For a functor `F` preserving zero morphisms, the image of the stupid
truncation compares canonically to the stupid truncation of the image:
degreewise the canonical isomorphisms `stupidTruncXIso` inside the image of
the embedding, and `0` outside.  Only the *map* direction is packaged (it is
all the filtration transport needs). -/

section MapStupidTrunc

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

open Classical in
/-- Auxiliary definition for `mapStupidTrunc`: the degreewise comparison
between the image of the stupid truncation and the stupid truncation of the
image, expressed as the image of the inclusion followed by the inverse of
the degreewise isomorphism of the target truncation (this spelling keeps
every subterm typed at the mapped-complex presentation). -/
def mapStupidTruncF (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] (i' : ι') :
    ((F.mapHomologicalComplex c').obj (K.stupidTrunc e)).X i' ⟶
      (((F.mapHomologicalComplex c').obj K).stupidTrunc e).X i' :=
  if hi' : ∃ i, e.f i = i' then
    ((F.mapHomologicalComplex c').map (ιStupidTrunc K e)).f i' ≫
      (((F.mapHomologicalComplex c').obj K).stupidTruncXIso e hi'.choose_spec).inv
  else 0

lemma mapStupidTruncF_eq (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] {i : ι} {i' : ι'} (hi : e.f i = i') :
    mapStupidTruncF F K e i' =
      ((F.mapHomologicalComplex c').map (ιStupidTrunc K e)).f i' ≫
        (((F.mapHomologicalComplex c').obj K).stupidTruncXIso e hi).inv := by
  have hex : ∃ k, e.f k = i' := ⟨i, hi⟩
  have hc : hex.choose = i := e.injective_f (hex.choose_spec.trans hi.symm)
  unfold mapStupidTruncF
  rw [dif_pos hex]
  subst hc
  rfl

lemma mapStupidTruncF_eq_zero (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] (i' : ι') (hi' : ∀ i, e.f i ≠ i') :
    mapStupidTruncF F K e i' = 0 := by
  unfold mapStupidTruncF
  rw [dif_neg (by rintro ⟨i, hi⟩; exact hi' i hi)]

/-- The canonical comparison `F(σ K) ⟶ σ(F K)` from the image of the stupid
truncation to the stupid truncation of the image, for an embedding of
complex shapes satisfying `e.IsTruncGE`. -/
def mapStupidTrunc (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] :
    (F.mapHomologicalComplex c').obj (K.stupidTrunc e) ⟶
      ((F.mapHomologicalComplex c').obj K).stupidTrunc e where
  f i' := mapStupidTruncF F K e i'
  comm' i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      obtain ⟨j, hj⟩ := e.mem_next (k' := j') (by rw [hi]; exact hij')
      rw [mapStupidTruncF_eq F K e hi, mapStupidTruncF_eq F K e hj,
        stupidTrunc_d_eq ((F.mapHomologicalComplex c').obj K) e hi hj]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc,
        ((F.mapHomologicalComplex c').map (ιStupidTrunc K e)).comm i' j',
        Category.assoc]
    · refine (Functor.map_isZero F
        (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩))).eq_of_src _ _

lemma mapStupidTrunc_f (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] (i' : ι') :
    (mapStupidTrunc F K e).f i' = mapStupidTruncF F K e i' :=
  rfl

/-- The comparison `F(σ K) ⟶ σ(F K)` is compatible with the inclusions of
the stupid truncations. -/
lemma mapStupidTrunc_ι (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] :
    mapStupidTrunc F K e ≫ ιStupidTrunc ((F.mapHomologicalComplex c').obj K) e =
      (F.mapHomologicalComplex c').map (ιStupidTrunc K e) := by
  ext i'
  rw [HomologicalComplex.comp_f]
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [mapStupidTrunc_f, mapStupidTruncF_eq F K e hi,
      ιStupidTrunc_f ((F.mapHomologicalComplex c').obj K) e hi,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · rw [mapStupidTrunc_f, mapStupidTruncF_eq_zero F K e i' (fun i hi => hi' ⟨i, hi⟩),
      zero_comp]
    exact (Functor.map_isZero F
      (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩))).eq_of_src _ _

/-- The canonical comparison `F(σ≥p K) ⟶ σ≥p (F K)` for the brutal
truncation of ℤ-indexed cochain complexes. -/
def mapBrutalTruncGE (K : CochainComplex C ℤ) (p : ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (brutalTruncGE K p) ⟶
      brutalTruncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p :=
  mapStupidTrunc F K (ComplexShape.embeddingUpIntGE p)

/-- The brutal-truncation comparison is compatible with the inclusions. -/
lemma mapBrutalTruncGE_ι (K : CochainComplex C ℤ) (p : ℤ) :
    mapBrutalTruncGE F K p ≫
        ιBrutalTruncGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p =
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).map (ιBrutalTruncGE K p) :=
  mapStupidTrunc_ι F K (ComplexShape.embeddingUpIntGE p)

end MapStupidTrunc

/-! ## Transport of hypercohomology -/

section HyperHMapOf

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Abelian C] [Abelian D] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

set_option backward.isDefEq.respectTransparency false in
/-- Transport of hypercohomology along an exact additive functor `F`:
`ℍ^n(Z, K) →+ ℍ^n(F Z, F K)`, assembled from `F.mapDerivedCategory` (with
its shift compatibility), the single-functor compatibility and the
`Q`-factorisation.  This is a constructed additive map; **no claim is made
that it is an isomorphism** (and for a general exact `F` it is not one). -/
def hyperHMapOf (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    hyperH Z K n →+
      hyperH (F.obj Z) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n :=
  AddMonoidHom.mk' (fun x =>
    (F.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
      F.mapDerivedCategory.map x ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
      (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app K))
    (fun x y => by
      rw [show F.mapDerivedCategory.map (x + y) =
          F.mapDerivedCategory.map x + F.mapDerivedCategory.map y from
          F.mapDerivedCategory.map_add,
        Preadditive.add_comp, Preadditive.comp_add])

set_option backward.isDefEq.respectTransparency false in
lemma hyperHMapOf_apply (Z : C) (K : CochainComplex C ℤ) (n : ℤ) (x : hyperH Z K n) :
    hyperHMapOf F Z K n x =
      (F.mapDerivedCategorySingleFunctor 0).inv.app Z ≫
        F.mapDerivedCategory.map x ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫
        (shiftFunctor (DerivedCategory D) n).map (F.mapDerivedCategoryFactors.hom.app K) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the transport in the complex: transport commutes with
`hyperHMap` along chain maps. -/
lemma hyperHMapOf_naturality (Z : C) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (n : ℤ) (x : hyperH Z K n) :
    hyperHMapOf F Z L n (hyperHMap Z f n x) =
      hyperHMap (F.obj Z) ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f) n
        (hyperHMapOf F Z K n x) := by
  rw [hyperHMapOf_apply, hyperHMapOf_apply, hyperHMap_apply, hyperHMap_apply]
  rw [Functor.map_comp]
  simp only [Category.assoc]
  congr 2
  rw [Functor.commShiftIso_hom_naturality_assoc]
  congr 1
  rw [← Functor.map_comp, ← Functor.map_comp,
    Functor.mapDerivedCategoryFactors_hom_naturality]

/-- The transport of hypercohomology is filtered for the brutal-truncation
filtration: the image of `F^p ℍ^n(Z, K)` lands in `F^p ℍ^n(F Z, F K)`.
(`hodgeFiltration` is the naive filtration of `HodgePilot.Hyper`; no
Hodge-theoretic content is claimed.) -/
lemma hyperHMapOf_hodgeFiltration_le (Z : C) (K : CochainComplex C ℤ) (p n : ℤ) :
    (hodgeFiltration Z K p n).map (hyperHMapOf F Z K n) ≤
      hodgeFiltration (F.obj Z)
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) p n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := (mem_hodgeFiltration_iff Z K p n x).mp hx
  rw [mem_hodgeFiltration_iff]
  refine ⟨hyperHMap (F.obj Z) (mapBrutalTruncGE F K p) n
    (hyperHMapOf F Z (brutalTruncGE K p) n y), ?_⟩
  rw [← hyperHMap_comp, mapBrutalTruncGE_ι, ← hyperHMapOf_naturality, hy]

end HyperHMapOf

/-! ## Instantiation: pullback of abelian sheaves along a continuous map

This is the *only* instantiation point of `HasDerivedCategory` in this
module; it always uses `HasDerivedCategory.standard`, matching
`HodgePilot.Hyper` (ledger G4: one instantiation point per development). -/

section SheafPullback

open TopologicalSpace

variable {X Y : TopCat.{u}} (π : X ⟶ Y)

/-- The pullback of abelian sheaves along `π : X ⟶ Y`, typed at the
site-sheaf presentation used by `HodgePilot.Hyper` and `HodgePilot.Betti`
(definitionally equal to `TopCat.Sheaf.pullback AddCommGrpCat π`; the
retyping makes the instance machinery fire at the site-sheaf categories). -/
def sheafPullbackFunctor :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  TopCat.Sheaf.pullback AddCommGrpCat.{u} π

instance sheafPullbackFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (sheafPullbackFunctor π) :=
  HodgePilot.PullbackExact.pullbackPreservesFiniteLimits π

instance sheafPullbackFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (sheafPullbackFunctor π) :=
  HodgePilot.PullbackExact.pullbackPreservesFiniteColimits π

instance sheafPullbackFunctor_additive : (sheafPullbackFunctor π).Additive :=
  HodgePilot.PullbackExact.pullbackAdditive π

/-- Transport of sheaf-level hypercohomology along the pullback of abelian
sheaves for a continuous map `π : X ⟶ Y` — hypercohomology pullback.  The
pullback functor is exact and additive by `HodgePilot.PullbackExact`.  A
constructed additive map; **no claim is made that it is an isomorphism**. -/
def sheafPullbackHyperHMap
    (Z : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℤ)
    (n : ℤ) :
    sheafHyperH (Opens.grothendieckTopology Y) Z K n →+
      sheafHyperH (Opens.grothendieckTopology X)
        ((sheafPullbackFunctor π).obj Z)
        (((sheafPullbackFunctor π).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) n :=
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  hyperHMapOf (sheafPullbackFunctor π) Z K n

/-- The sheaf-level hypercohomology pullback is filtered for the
brutal-truncation filtration. -/
lemma sheafPullback_hodgeFiltration_le
    (Z : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℤ)
    (p n : ℤ) :
    (sheafHodgeFiltration (Opens.grothendieckTopology Y) Z K p n).map
        (sheafPullbackHyperHMap π Z K n) ≤
      sheafHodgeFiltration (Opens.grothendieckTopology X)
        ((sheafPullbackFunctor π).obj Z)
        (((sheafPullbackFunctor π).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) p n :=
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
  letI := HasDerivedCategory.standard
    (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  hyperHMapOf_hodgeFiltration_le (sheafPullbackFunctor π) Z K p n

end SheafPullback

end HodgePilot.HyperPullback

end
