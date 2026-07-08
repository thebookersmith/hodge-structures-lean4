import Mathlib

/-! # Hypercohomology of complexes at abelian-category generality

For an abelian category `C` with a (chosen) derived category, this file packages
the **hypercohomology** of a cochain complex `K : CochainComplex C ℤ` with
respect to a "unit" object `Z : C` as the type of shifted morphisms
`ℍ^n(Z, K) := (Z[0] ⟶ K[n])` in the derived category:

* `hyperH Z K n` — the hypercohomology type, an `AddCommGroup`;
* `hyperHMap Z f n : hyperH Z K n →+ hyperH Z L n` — functoriality along chain
  maps `f : K ⟶ L`, additive, with identity and composition laws, additive in
  `f` as well;
* `hyperHSingleEquiv : Abelian.Ext Z F n ≃+ hyperH Z (F[0]) n` — on single
  complexes, hypercohomology **provably extends Mathlib's `Ext`** (hence
  `Sheaf.H`, sheaf cohomology) via `Abelian.Ext.homAddEquiv`; natural in `F`;
* `ιStupidTrunc : K.stupidTrunc e ⟶ K` — the inclusion of the stupid (brutal)
  truncation for an embedding of complex shapes `e` satisfying `e.IsTruncGE`
  (this is the TODO of `Mathlib.Algebra.Homology.Embedding.StupidTrunc`),
  packaged also as a natural transformation `stupidTruncNatTrans`;
* `reindexZ`, `reindexZMap`, `reindexZXIso` — reindexing of ℕ-indexed cochain
  complexes as ℤ-indexed ones along `ComplexShape.embeddingUpIntGE 0`;
* `brutalTruncGE K p` (`σ≥p K`), `ιBrutalTruncGE K p : σ≥p K ⟶ K` — the brutal
  truncation of a ℤ-indexed cochain complex and its inclusion;
* `hodgeFiltration Z K p n : AddSubgroup (hyperH Z K n)` — the filtration of
  hypercohomology by brutal truncation, `F^p ℍ^n := im(ℍ^n(Z, σ≥p K) → ℍ^n(Z, K))`;
* `sheafHyperH`/`sheafHyperHMap`/`sheafHyperHSingleEquiv`/`spaceHyperH` — the
  instantiation on abelian sheaves over any site (and over the opens of a
  topological space), where the equivalence with Mathlib's sheaf cohomology
  `Sheaf.H` becomes: hypercohomology of the single complex `F[0]` computed from
  the constant sheaf at `ULift ℤ` **is** `Sheaf.H F n`.

## Design

The derived category instance is a hypothesis (`[HasDerivedCategory.{w} C]`)
throughout the generic sections; the *only* instantiation point in this module
is the sheaf section at the bottom, which always uses
`HasDerivedCategory.standard` (one fixed choice, so all types stay relatable).
The source object of hypercohomology is spelled
`(DerivedCategory.singleFunctor C 0).obj Z`, which is definitionally
`DerivedCategory.Q.obj ((CochainComplex.singleFunctor C 0).obj Z)`; this is
what makes the `Ext`-bridge close definitionally. `hyperH` may live in a larger
universe than `Sheaf.H` (the standard derived category is a constructed
localization); the bridge `hyperHSingleEquiv` is universe-heterogeneous, which
is why this is harmless.

## Claim discipline

This file constructs hypercohomology and its brutal-truncation filtration,
nothing more.  The name `hodgeFiltration` refers to the *naive* ("bête",
brutal) filtration by stupid truncation; **no** Hodge-theoretic content is
claimed: no degeneration statement, no `H^{p,q}` decomposition, no comparison
with any other cohomology theory (only with Mathlib's own sheaf cohomology
`Sheaf.H`, via `Ext.homEquiv`, which is a definitional bridge, not a
comparison theorem).
-/

open CategoryTheory Category Limits

universe w' w v u

namespace HodgePilot.Hyper

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}

/-! ## The inclusion of the stupid truncation

For an embedding of complex shapes `e : c.Embedding c'` with `[e.IsTruncGE]`
(the image of `e.f` is stable under `c'.next`), we construct the inclusion
`K.stupidTrunc e ⟶ K`, degreewise `stupidTruncXIso` in the image of `e.f` and
`0` outside.  This is the TODO item of
`Mathlib.Algebra.Homology.Embedding.StupidTrunc` at this Mathlib. -/

section IotaStupidTrunc

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The commutation of the differential of the stupid truncation with the
degreewise isomorphisms `stupidTruncXIso`, in degrees lying in the image of
the embedding (the analogue for `d` of Mathlib's
`stupidTruncMap_stupidTruncXIso_hom`). -/
lemma stupidTrunc_d_stupidTruncXIso_hom (K : HomologicalComplex C c')
    (e : c.Embedding c') [e.IsRelIff]
    {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' ≫ (K.stupidTruncXIso e hj).hom =
      (K.stupidTruncXIso e hi).hom ≫ K.d i' j' := by
  subst hi hj
  simp [HomologicalComplex.stupidTrunc, HomologicalComplex.stupidTruncXIso,
    (K.restriction e).extend_d_eq e (rfl : e.f i = _) (rfl : e.f j = _)]
  rw [comp_eqToHom_iff, Category.assoc]
  exact (conj_eqToHom_iff_heq' _ _ _ _).2 HEq.rfl

/-- The differential of the stupid truncation, in terms of the differential of
`K`, in degrees lying in the image of the embedding. -/
lemma stupidTrunc_d_eq (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {i j : ι} {i' j' : ι'} (hi : e.f i = i') (hj : e.f j = j') :
    (K.stupidTrunc e).d i' j' =
      (K.stupidTruncXIso e hi).hom ≫ K.d i' j' ≫ (K.stupidTruncXIso e hj).inv := by
  rw [← cancel_mono (K.stupidTruncXIso e hj).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
  exact stupidTrunc_d_stupidTruncXIso_hom K e hi hj

open Classical in
/-- Auxiliary definition for `ιStupidTrunc`: the degreewise inclusion of the
stupid truncation (`stupidTruncXIso` in the image of `e.f`, `0` outside). -/
noncomputable def ιStupidTruncF (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsRelIff] (i' : ι') : (K.stupidTrunc e).X i' ⟶ K.X i' :=
  if hi' : ∃ i, e.f i = i' then (K.stupidTruncXIso e hi'.choose_spec).hom else 0

lemma ιStupidTruncF_eq (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsRelIff]
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    ιStupidTruncF K e i' = (K.stupidTruncXIso e hi).hom := by
  have hex : ∃ k, e.f k = i' := ⟨i, hi⟩
  have hc : hex.choose = i := e.injective_f (hex.choose_spec.trans hi.symm)
  unfold ιStupidTruncF
  rw [dif_pos hex]
  subst hc
  rfl

lemma ιStupidTruncF_eq_zero (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsRelIff] (i' : ι') (hi' : ∀ i, e.f i ≠ i') :
    ιStupidTruncF K e i' = 0 := by
  unfold ιStupidTruncF
  rw [dif_neg (by rintro ⟨i, hi⟩; exact hi' i hi)]

/-- The inclusion `K.stupidTrunc e ⟶ K` of the stupid truncation, for an
embedding of complex shapes satisfying `e.IsTruncGE`. -/
noncomputable def ιStupidTrunc (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] : K.stupidTrunc e ⟶ K where
  f i' := ιStupidTruncF K e i'
  comm' i' j' hij' := by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      obtain ⟨j, hj⟩ := e.mem_next (k' := j') (by rw [hi]; exact hij')
      rw [ιStupidTruncF_eq K e hi, ιStupidTruncF_eq K e hj]
      exact (stupidTrunc_d_stupidTruncXIso_hom K e hi hj).symm
    · exact (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_src _ _

lemma ιStupidTrunc_f (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE]
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (ιStupidTrunc K e).f i' = (K.stupidTruncXIso e hi).hom :=
  ιStupidTruncF_eq K e hi

lemma ιStupidTrunc_f_eq_zero (K : HomologicalComplex C c') (e : c.Embedding c')
    [e.IsTruncGE] (i' : ι') (hi' : ∀ i, e.f i ≠ i') :
    (ιStupidTrunc K e).f i' = 0 :=
  ιStupidTruncF_eq_zero K e i' hi'

/-- Naturality of the inclusion of the stupid truncation. -/
lemma ιStupidTrunc_naturality (e : c.Embedding c') [e.IsTruncGE]
    {K L : HomologicalComplex C c'} (φ : K ⟶ L) :
    HomologicalComplex.stupidTruncMap φ e ≫ ιStupidTrunc L e = ιStupidTrunc K e ≫ φ := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
      ιStupidTrunc_f K e hi, ιStupidTrunc_f L e hi,
      HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom]
  · exact (K.isZero_stupidTrunc_X e i' (fun i hi => hi' ⟨i, hi⟩)).eq_of_src _ _

/-- The inclusion of the stupid truncation, as a natural transformation
`e.stupidTruncFunctor C ⟶ 𝟭 _` (the shape of the TODO of
`Mathlib.Algebra.Homology.Embedding.StupidTrunc`). -/
noncomputable def stupidTruncNatTrans (e : c.Embedding c') [e.IsTruncGE] :
    e.stupidTruncFunctor C ⟶ 𝟭 (HomologicalComplex C c') where
  app K := ιStupidTrunc K e
  naturality _ _ φ := ιStupidTrunc_naturality e φ

end IotaStupidTrunc

/-! ## Reindexing ℕ-indexed cochain complexes over ℤ

`reindexZ` extends a cochain complex indexed by `ℕ` to one indexed by `ℤ`
(zero in negative degrees) along `ComplexShape.embeddingUpIntGE 0`, so that
ℕ-indexed complexes (e.g. de Rham-type complexes) can be fed to
hypercohomology. -/

section ReindexZ

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

lemma embeddingUpIntGE_f (p : ℤ) (i : ℕ) :
    (ComplexShape.embeddingUpIntGE p).f i = p + (i : ℤ) :=
  rfl

lemma embeddingUpIntGE_zero_f (i : ℕ) :
    (ComplexShape.embeddingUpIntGE 0).f i = (i : ℤ) :=
  (embeddingUpIntGE_f 0 i).trans (zero_add _)

/-- A cochain complex indexed by `ℕ`, reindexed as a cochain complex indexed
by `ℤ` (zero in negative degrees). -/
noncomputable def reindexZ (K : CochainComplex C ℕ) : CochainComplex C ℤ :=
  K.extend (ComplexShape.embeddingUpIntGE 0)

/-- Functoriality of `reindexZ`. -/
noncomputable def reindexZMap {K L : CochainComplex C ℕ} (φ : K ⟶ L) :
    reindexZ K ⟶ reindexZ L :=
  HomologicalComplex.extendMap φ (ComplexShape.embeddingUpIntGE 0)

@[simp]
lemma reindexZMap_id (K : CochainComplex C ℕ) :
    reindexZMap (𝟙 K) = 𝟙 (reindexZ K) :=
  HomologicalComplex.extendMap_id K _

@[simp]
lemma reindexZMap_comp {K L M : CochainComplex C ℕ} (φ : K ⟶ L) (ψ : L ⟶ M) :
    reindexZMap (φ ≫ ψ) = reindexZMap φ ≫ reindexZMap ψ :=
  HomologicalComplex.extendMap_comp φ ψ _

/-- In degree `i : ℕ`, the reindexed complex agrees with the original one. -/
noncomputable def reindexZXIso (K : CochainComplex C ℕ) (i : ℕ) :
    (reindexZ K).X (i : ℤ) ≅ K.X i :=
  K.extendXIso _ (embeddingUpIntGE_zero_f i)

lemma isZero_reindexZ_X (K : CochainComplex C ℕ) (n : ℤ) (hn : n < 0) :
    IsZero ((reindexZ K).X n) :=
  K.isZero_extend_X _ n ((ComplexShape.notMem_range_embeddingUpIntGE_iff 0 n).2 hn)

lemma reindexZ_d_eq (K : CochainComplex C ℕ) (i j : ℕ) :
    (reindexZ K).d (i : ℤ) (j : ℤ) =
      (reindexZXIso K i).hom ≫ K.d i j ≫ (reindexZXIso K j).inv :=
  K.extend_d_eq _ (embeddingUpIntGE_zero_f i) (embeddingUpIntGE_zero_f j)

end ReindexZ

/-! ## Brutal truncation of ℤ-indexed cochain complexes -/

section BrutalTrunc

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The brutal (stupid) truncation `σ≥p K` of a cochain complex indexed by `ℤ`:
degrees `< p` are replaced by `0`. -/
noncomputable def brutalTruncGE (K : CochainComplex C ℤ) (p : ℤ) : CochainComplex C ℤ :=
  K.stupidTrunc (ComplexShape.embeddingUpIntGE p)

/-- Functoriality of the brutal truncation. -/
noncomputable def brutalTruncGEMap {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p : ℤ) :
    brutalTruncGE K p ⟶ brutalTruncGE L p :=
  HomologicalComplex.stupidTruncMap φ (ComplexShape.embeddingUpIntGE p)

/-- The inclusion `σ≥p K ⟶ K` of the brutal truncation. -/
noncomputable def ιBrutalTruncGE (K : CochainComplex C ℤ) (p : ℤ) :
    brutalTruncGE K p ⟶ K :=
  ιStupidTrunc K (ComplexShape.embeddingUpIntGE p)

/-- In degrees `n ≥ p`, the brutal truncation `σ≥p K` agrees with `K`. -/
noncomputable def brutalTruncGEXIso (K : CochainComplex C ℤ) (p n : ℤ) (hn : p ≤ n) :
    (brutalTruncGE K p).X n ≅ K.X n :=
  K.stupidTruncXIso (ComplexShape.embeddingUpIntGE p) (i := (n - p).toNat)
    (by rw [embeddingUpIntGE_f]; lia)

lemma isZero_brutalTruncGE_X (K : CochainComplex C ℤ) (p n : ℤ) (hn : n < p) :
    IsZero ((brutalTruncGE K p).X n) :=
  K.isZero_stupidTrunc_X _ n ((ComplexShape.notMem_range_embeddingUpIntGE_iff p n).2 hn)

/-- Naturality of the inclusion of the brutal truncation. -/
lemma ιBrutalTruncGE_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p : ℤ) :
    brutalTruncGEMap φ p ≫ ιBrutalTruncGE L p = ιBrutalTruncGE K p ≫ φ :=
  ιStupidTrunc_naturality _ φ

end BrutalTrunc

/-! ## Hypercohomology -/

section HyperH

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Hypercohomology of a cochain complex `K` with respect to a "unit" object
`Z` (e.g. a constant sheaf): the type of morphisms `Z[0] ⟶ K[n]` in the
derived category. -/
noncomputable def hyperH (Z : C) (K : CochainComplex C ℤ) (n : ℤ) : Type _ :=
  ShiftedHom ((DerivedCategory.singleFunctor C 0).obj Z) (DerivedCategory.Q.obj K) n

noncomputable instance instAddCommGroupHyperH (Z : C) (K : CochainComplex C ℤ) (n : ℤ) :
    AddCommGroup (hyperH Z K n) := by
  unfold hyperH
  infer_instance

/-- Functoriality of hypercohomology along chain maps (e.g. the inclusion of a
brutal truncation, which is what defines the Hodge-type filtration), as an
additive map. -/
noncomputable def hyperHMap (Z : C) {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    hyperH Z K n →+ hyperH Z L n :=
  AddMonoidHom.mk' (fun x => x ≫ (shiftFunctor _ n).map (DerivedCategory.Q.map f))
    (fun _ _ => Preadditive.add_comp _ _ _ _ _ _)

lemma hyperHMap_apply (Z : C) {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    (x : hyperH Z K n) :
    hyperHMap Z f n x = x ≫ (shiftFunctor _ n).map (DerivedCategory.Q.map f) :=
  rfl

@[simp]
lemma hyperHMap_id (Z : C) (K : CochainComplex C ℤ) (n : ℤ) (x : hyperH Z K n) :
    hyperHMap Z (𝟙 K) n x = x := by
  rw [hyperHMap_apply]
  simp

@[simp]
lemma hyperHMap_comp (Z : C) {K L M : CochainComplex C ℤ} (f : K ⟶ L) (g : L ⟶ M)
    (n : ℤ) (x : hyperH Z K n) :
    hyperHMap Z (f ≫ g) n x = hyperHMap Z g n (hyperHMap Z f n x) := by
  rw [hyperHMap_apply, hyperHMap_apply, hyperHMap_apply]
  simp

/-- `hyperHMap` is additive in the chain map. -/
lemma hyperHMap_add (Z : C) {K L : CochainComplex C ℤ} (f g : K ⟶ L) (n : ℤ)
    (x : hyperH Z K n) :
    hyperHMap Z (f + g) n x = hyperHMap Z f n x + hyperHMap Z g n x := by
  rw [hyperHMap_apply, hyperHMap_apply, hyperHMap_apply,
    Functor.map_add, Functor.map_add, Preadditive.comp_add]
  rfl

end HyperH

/-! ## The bridge with `Ext` (hence with Mathlib's sheaf cohomology) -/

section SingleBridge

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [HasExt.{w'} C]

/-- On single complexes, hypercohomology recovers Riou's `Ext` (the definition
underlying Mathlib's sheaf cohomology `Sheaf.H`), additively:
`Ext Z F n ≃+ ℍ^n(Z, F[0])`.  This is `Abelian.Ext.homAddEquiv`; the two sides
agree definitionally. -/
noncomputable def hyperHSingleEquiv (Z F : C) (n : ℕ) :
    Abelian.Ext Z F n ≃+ hyperH Z ((CochainComplex.singleFunctor C 0).obj F) (n : ℤ) :=
  Abelian.Ext.homAddEquiv

/-- Naturality of `hyperHSingleEquiv` in `F`: postcomposition with `φ` on the
`Ext` side corresponds to `hyperHMap` along the single complex of `φ`. -/
lemma hyperHSingleEquiv_naturality (Z : C) {F G : C} (φ : F ⟶ G) (n : ℕ)
    (x : Abelian.Ext Z F n) :
    hyperHSingleEquiv Z G n (x.comp (Abelian.Ext.mk₀ φ) (add_zero n)) =
      hyperHMap Z ((CochainComplex.singleFunctor C 0).map φ) (n : ℤ)
        (hyperHSingleEquiv Z F n x) := by
  change (x.comp (Abelian.Ext.mk₀ φ) (add_zero n)).hom = _
  rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  rfl

end SingleBridge

/-! ## The filtration by brutal truncation -/

section HodgeFiltration

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The filtration of hypercohomology by brutal truncation:
`F^p ℍ^n(Z, K) := im (ℍ^n(Z, σ≥p K) → ℍ^n(Z, K))`.  This is the *naive*
(brutal) filtration; no degeneration or Hodge-theoretic statement is made. -/
noncomputable def hodgeFiltration (Z : C) (K : CochainComplex C ℤ) (p n : ℤ) :
    AddSubgroup (hyperH Z K n) :=
  (hyperHMap Z (ιBrutalTruncGE K p) n).range

lemma mem_hodgeFiltration_iff (Z : C) (K : CochainComplex C ℤ) (p n : ℤ)
    (x : hyperH Z K n) :
    x ∈ hodgeFiltration Z K p n ↔
      ∃ y : hyperH Z (brutalTruncGE K p) n, hyperHMap Z (ιBrutalTruncGE K p) n y = x :=
  AddMonoidHom.mem_range

end HodgeFiltration

/-! ## Exactness (the long-exact-sequence shape)

From a termwise short exact sequence of cochain complexes, the derived
category provides a distinguished triangle (`DerivedCategory.triangleOfSES`),
and hypercohomology is exact at the middle term.  (The connecting
homomorphism and the full long exact sequence are not packaged here.) -/

section Exactness

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open Pretriangulated in
/-- Exactness of hypercohomology at the middle term of a termwise short exact
sequence of cochain complexes: if `x : ℍ^n(Z, S.X₂)` dies in `ℍ^n(Z, S.X₃)`,
it comes from `ℍ^n(Z, S.X₁)`. -/
lemma hyperH_exact₂ (Z : C) {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)
    (n : ℤ) (x : hyperH Z S.X₂ n) (hx : hyperHMap Z S.g n x = 0) :
    ∃ y : hyperH Z S.X₁ n, hyperHMap Z S.f n y = x := by
  have hT := Triangle.shift_distinguished _
    (DerivedCategory.triangleOfSES_distinguished hS) n
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT x (by
    have hx' : x ≫ (shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map S.g) = 0 :=
      hx
    show x ≫ (n.negOnePow •
      ((shiftFunctor (DerivedCategory C) n).map (DerivedCategory.Q.map S.g))) = 0
    rw [Units.smul_def, Preadditive.comp_zsmul, hx', smul_zero])
  refine ⟨n.negOnePow • g, ?_⟩
  have e2 : g ≫ ((shiftFunctor (Triangle (DerivedCategory C)) n).obj
      (DerivedCategory.triangleOfSES hS)).mor₁ =
      (n.negOnePow : ℤ) • (g ≫ (shiftFunctor (DerivedCategory C) n).map
        (DerivedCategory.Q.map S.f)) := by
    exact Preadditive.comp_zsmul _ _ _
  exact (map_zsmul (hyperHMap Z S.f n) _ g).trans (e2.symm.trans hg.symm)

end Exactness

/-! ## Instantiation: abelian sheaves

This section is the *only* place in this module where a `HasDerivedCategory`
instance is chosen; it is always `HasDerivedCategory.standard` (gotcha G4:
one instantiation point per development, so that all types stay relatable). -/

section Sheaves

variable {D : Type u} [Category.{v} D] (J : GrothendieckTopology D)
  [HasSheafify J AddCommGrpCat.{w}]

/-- The constant abelian sheaf at `ULift ℤ`, the "unit" object from which
Mathlib's sheaf cohomology `Sheaf.H` is computed. -/
noncomputable abbrev zConstSheaf : Sheaf J AddCommGrpCat.{w} :=
  (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ))

/-- Hypercohomology of a complex of abelian sheaves on any site, using the
standard (constructed) derived category. -/
noncomputable abbrev sheafHyperH (Z : Sheaf J AddCommGrpCat.{w})
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (n : ℤ) : Type _ :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hyperH Z K n

/-- Functoriality of sheaf-level hypercohomology along chain maps. -/
noncomputable abbrev sheafHyperHMap (Z : Sheaf J AddCommGrpCat.{w})
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ} (f : K ⟶ L) (n : ℤ) :
    sheafHyperH J Z K n →+ sheafHyperH J Z L n :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hyperHMap Z f n

/-- The sheaf-level filtration of hypercohomology by brutal truncation. -/
noncomputable abbrev sheafHodgeFiltration (Z : Sheaf J AddCommGrpCat.{w})
    (K : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ) (p n : ℤ) :
    AddSubgroup (sheafHyperH J Z K n) :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hodgeFiltration Z K p n

/-- Mathlib's sheaf cohomology `Sheaf.H F n` **is** the hypercohomology of the
single complex `F[0]` with respect to the constant sheaf at `ULift ℤ`:
hypercohomology extends sheaf cohomology, via `Ext.homEquiv`. -/
noncomputable def sheafHyperHSingleEquiv [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    (F : Sheaf J AddCommGrpCat.{w}) (n : ℕ) :
    Sheaf.H F n ≃+
      sheafHyperH J (zConstSheaf J)
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).obj F) (n : ℤ) :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hyperHSingleEquiv _ F n

/-- Naturality of `sheafHyperHSingleEquiv` in the sheaf: `Sheaf.H.map`
corresponds to `sheafHyperHMap` along the single complex. -/
lemma sheafHyperHSingleEquiv_naturality [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (n : ℕ) (x : Sheaf.H F n) :
    sheafHyperHSingleEquiv J G n (Sheaf.H.map f n x) =
      sheafHyperHMap J (zConstSheaf J)
        ((CochainComplex.singleFunctor (Sheaf J AddCommGrpCat.{w}) 0).map f) (n : ℤ)
        (sheafHyperHSingleEquiv J F n x) :=
  letI := HasDerivedCategory.standard (Sheaf J AddCommGrpCat.{w})
  hyperHSingleEquiv_naturality _ f n x

end Sheaves

section Spaces

/-- Hypercohomology of a complex of abelian sheaves on (the opens of) a
topological space — e.g. the Zariski site of a scheme or the analytic site of
the ℂ-points of a variety.  All instances (sheafification, Grothendieck
abelianness, `Ext`) synthesize automatically on this small site. -/
noncomputable abbrev spaceHyperH (X : TopCat.{w})
    (Z : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) ℤ)
    (n : ℤ) : Type _ :=
  sheafHyperH (Opens.grothendieckTopology X) Z K n

/-- Sanity check: on a topological space, the bridge with Mathlib's sheaf
cohomology fires with all instances synthesized automatically. -/
noncomputable example (X : TopCat.{w}) (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (n : ℕ) :
    Sheaf.H F n ≃+
      spaceHyperH X (zConstSheaf _)
        ((CochainComplex.singleFunctor _ 0).obj F) (n : ℤ) :=
  sheafHyperHSingleEquiv _ F n

end Spaces

end HodgePilot.Hyper
