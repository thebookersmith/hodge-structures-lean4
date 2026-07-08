import HodgePilot.GradedFin
import HodgePilot.InternalPi

/-! # The convolution tensor product on finitely-supported weight families

This file equips the category `HodgeFamily` of finitely-supported weight
families of pure rational Hodge structures (`GradedFin.lean`, design B) with
its convolution tensor product: the weight-`n` component of `X ⊗ Y` is the
direct sum over all splittings `a + b = n` of the fixed-weight tensor
products `(X_a ⊗ Y_b)` of `Tensor.lean`.

The carrier of the weight-`n` component is `⨁ p : ConvIndex n, X_{p.1} ⊗ Y_{p.2}`
where `ConvIndex n = {p : ℤ × ℤ // p.1 + p.2 = n}` — the splitting is stored
as *data* in the index and the weight equation as a *proposition*, so no
weight casts appear in any carrier (the same weight-as-data device as
`Graded.lean`, one level down). The Hodge structure on the total space is
assembled with the `InternalPi.lean` machinery (`directSumPiece`,
`isInternal_directSumPiece`, `map_sigma_directSumPiece`,
`moduleFinite_directSum_of_finite`).

Main results:

* `HodgeFamily.tensorObj` / `HodgeFamily.tensorHom` — the convolution tensor
  product of objects and of morphisms, with bifunctoriality
  (`tensor_id`, `tensor_comp`);
* `HodgeFamily.unitObj` — the unit: the Tate structure `ℚ(0)` concentrated
  in weight `0`;
* `HodgeFamily.leftUnitor` / `rightUnitor` — genuine unitor isomorphisms
  (the unit's off-`0` components are trivial, so the convolution sum
  collapses onto a single summand);
* `HodgeFamily.associator` — the associator, a genuine direct-sum
  reassociation (distribute, reassociate componentwise, regroup the
  two-level index, factor back);
* `HodgeFamily.monoidalCategory` — a bundled Mathlib `MonoidalCategory`
  instance on `HodgeFamily.{0}`: together with `HodgeFamily.abelian`
  (`GradedFin.lean`), the category of finitely-supported weight families is
  simultaneously abelian and monoidal — the first category of the
  development carrying both bundled structures at once;
* `HodgeFamily.braiding` / `HodgeFamily.braidedCategory` /
  `HodgeFamily.symmetricCategory` — the braiding (swap each summand,
  reflect the index), explicitly involutive, with both hexagons: the
  convolution tensor product is symmetric monoidal.
-/

open scoped TensorProduct DirectSum

open CategoryTheory

noncomputable section

universe u

namespace HodgePilot

/-! ## The convolution index -/

/-- The index of the weight-`n` component of a convolution tensor product:
pairs of weights summing to `n`. The splitting is data; the weight equation
is a proposition. -/
abbrev ConvIndex (n : ℤ) : Type := {p : ℤ × ℤ // p.1 + p.2 = n}

/-! ## Cast helpers

All index arithmetic in the coherence proofs is propositional (`ℤ` addition
does not reduce on variables), so generator-level comparisons of `lof`-terms
end at propositionally-equal indices carrying definitionally-equal elements.
These helpers discharge such comparisons by `subst` on ℤ-parametrized
families — no `Eq.rec` ever survives into data. -/

section CastHelpers

variable {R : Type*} [Semiring R]

/-- `lof` at propositionally equal indices, with `HEq` elements. -/
theorem lof_cast_eq {ι : Type*} [DecidableEq ι] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {i j : ι} (h : i = j) {x : N i} {y : N j} (hxy : HEq x y) :
    DirectSum.lof R ι N i x = DirectSum.lof R ι N j y := by
  subst h
  rw [eq_of_heq hxy]

/-- `HEq` congruence for `⊗ₜ` in the second factor, along a ℤ-parametrized
family of carriers. -/
theorem heq_tmul_right {A : Type*} [AddCommGroup A] [Module ℚ A]
    {C : ℤ → Type u} [∀ m, AddCommGroup (C m)] [∀ m, Module ℚ (C m)]
    {m m' : ℤ} (h : m = m') (a : A) {b : C m} {b' : C m'} (hb : HEq b b') :
    HEq (a ⊗ₜ[ℚ] b) (a ⊗ₜ[ℚ] b') := by
  subst h
  rw [eq_of_heq hb]

/-- `HEq` congruence for `⊗ₜ` in the first factor. -/
theorem heq_tmul_left {A : Type*} [AddCommGroup A] [Module ℚ A]
    {C : ℤ → Type u} [∀ m, AddCommGroup (C m)] [∀ m, Module ℚ (C m)]
    {m m' : ℤ} (h : m = m') {b : C m} {b' : C m'} (hb : HEq b b') (a : A) :
    HEq (b ⊗ₜ[ℚ] a) (b' ⊗ₜ[ℚ] a) := by
  subst h
  rw [eq_of_heq hb]

/-- `HEq` congruence for `lof` over convolution indices of propositionally
equal weights, for a component family depending on the index value only. -/
theorem heq_lof_conv {N : ∀ m : ℤ, ConvIndex m → Type u}
    [∀ m p, AddCommMonoid (N m p)] [∀ m p, Module ℚ (N m p)]
    {m m' : ℤ} (h : m = m') {p : ConvIndex m} {p' : ConvIndex m'}
    (hp : p.val = p'.val) {x : N m p} {y : N m' p'} (hxy : HEq x y) :
    HEq (DirectSum.lof ℚ (ConvIndex m) (N m) p x)
      (DirectSum.lof ℚ (ConvIndex m') (N m') p' y) := by
  subst h
  obtain rfl : p = p' := Subtype.ext hp
  rw [eq_of_heq hxy]

/-- `HEq` congruence for `lof` over convolution indices, for a ternary
carrier family evaluated at the index components and an outer weight
(the source shape of the associator regroup). -/
theorem heq_lof_conv₂ {D : ℤ → ℤ → ℤ → Type u}
    [∀ a b c, AddCommMonoid (D a b c)] [∀ a b c, Module ℚ (D a b c)]
    {v v' c c' : ℤ} (hv : v = v') (hc : c = c')
    {r : ConvIndex v} {r' : ConvIndex v'} (hr : r.val = r'.val)
    {x : D r.val.1 r.val.2 c} {y : D r'.val.1 r'.val.2 c'} (hxy : HEq x y) :
    HEq (DirectSum.lof ℚ (ConvIndex v) (fun r => D r.val.1 r.val.2 c) r x)
      (DirectSum.lof ℚ (ConvIndex v') (fun r => D r.val.1 r.val.2 c') r' y) := by
  subst hv
  subst hc
  obtain rfl : r = r' := Subtype.ext hr
  rw [eq_of_heq hxy]

/-- `HEq` congruence for `lof` over convolution indices, for a ternary
carrier family with a fixed first coordinate (the target shape of the
associator regroup). -/
theorem heq_lof_conv₂' {D : ℤ → ℤ → ℤ → Type u}
    [∀ a b c, AddCommMonoid (D a b c)] [∀ a b c, Module ℚ (D a b c)]
    {a a' v v' : ℤ} (ha : a = a') (hv : v = v')
    {t : ConvIndex v} {t' : ConvIndex v'} (ht : t.val = t'.val)
    {x : D a t.val.1 t.val.2} {y : D a' t'.val.1 t'.val.2} (hxy : HEq x y) :
    HEq (DirectSum.lof ℚ (ConvIndex v) (fun t => D a t.val.1 t.val.2) t x)
      (DirectSum.lof ℚ (ConvIndex v') (fun t => D a' t.val.1 t.val.2) t' y) := by
  subst ha
  subst hv
  obtain rfl : t = t' := Subtype.ext ht
  rw [eq_of_heq hxy]

end CastHelpers

/-! ## Direct-sum helpers -/

section DirectSumHelpers

variable {ι : Type*} [DecidableEq ι]

/-- The canonical inclusion into a direct sum whose other components are all
subsingletons is bijective (the collapse device for the unitors). -/
theorem lof_bijective_of_subsingleton {N : ι → Type*}
    [∀ i, AddCommGroup (N i)] [∀ i, Module ℚ (N i)] (i₀ : ι)
    (hsub : ∀ i, i ≠ i₀ → Subsingleton (N i)) :
    Function.Bijective (DirectSum.lof ℚ ι N i₀) := by
  refine ⟨lof_injective i₀, ?_⟩
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of j m =>
      by_cases hj : j = i₀
      · subst hj
        exact ⟨m, (DirectSum.lof_eq_of ℚ ι N j m).symm ▸ rfl⟩
      · haveI := hsub j hj
        refine ⟨0, ?_⟩
        rw [map_zero, Subsingleton.elim m 0, map_zero]
  | add a b ha hb =>
      obtain ⟨va, hva⟩ := ha
      obtain ⟨vb, hvb⟩ := hb
      exact ⟨va + vb, by rw [map_add, hva, hvb]⟩

/-- Assemble componentwise linear equivalences into an equivalence of
direct sums: the `DirectSum`-native `mapRange`, built on `DirectSum.lmap`
so that its generator lemma and instances match the `⨁` side on the nose
(the `DFinsupp.mapRange.linearEquiv` route puts `DFinsupp` instances into
the coercions, which blocks rewriting at `⨁`-typed goals). -/
noncomputable def lequivOfComponents {R : Type*} [Semiring R]
    {β₁ β₂ : ι → Type*}
    [∀ i, AddCommMonoid (β₁ i)] [∀ i, Module R (β₁ i)]
    [∀ i, AddCommMonoid (β₂ i)] [∀ i, Module R (β₂ i)]
    (φ : ∀ i, β₁ i ≃ₗ[R] β₂ i) : (⨁ i, β₁ i) ≃ₗ[R] ⨁ i, β₂ i :=
  LinearEquiv.ofLinear (DirectSum.lmap fun i => (φ i).toLinearMap)
    (DirectSum.lmap fun i => (φ i).symm.toLinearMap)
    (by
      rw [← DirectSum.lmap_comp,
        show (fun i => (φ i).toLinearMap ∘ₗ (φ i).symm.toLinearMap) =
            fun i => (LinearMap.id : β₂ i →ₗ[R] β₂ i) from
          funext fun i => LinearMap.ext fun x => (φ i).apply_symm_apply x,
        DirectSum.lmap_id])
    (by
      rw [← DirectSum.lmap_comp,
        show (fun i => (φ i).symm.toLinearMap ∘ₗ (φ i).toLinearMap) =
            fun i => (LinearMap.id : β₁ i →ₗ[R] β₁ i) from
          funext fun i => LinearMap.ext fun x => (φ i).symm_apply_apply x,
        DirectSum.lmap_id])

theorem lequivOfComponents_lof {R : Type*} [Semiring R]
    {β₁ β₂ : ι → Type*}
    [∀ i, AddCommMonoid (β₁ i)] [∀ i, Module R (β₁ i)]
    [∀ i, AddCommMonoid (β₂ i)] [∀ i, Module R (β₂ i)]
    (φ : ∀ i, β₁ i ≃ₗ[R] β₂ i) (i : ι) (x : β₁ i) :
    lequivOfComponents φ (DirectSum.lof R ι β₁ i x) =
      DirectSum.lof R ι β₂ i (φ i x) := by
  show DirectSum.lmap (fun i => (φ i).toLinearMap)
    (DirectSum.lof R ι β₁ i x) = _
  rw [DirectSum.lmap_lof]
  rfl

variable {M M' : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)]
  [∀ i, AddCommGroup (M' i)] [∀ i, Module ℚ (M' i)]

/-- The base change of a canonical inclusion, through the direct-sum
base-change equivalence. -/
theorem baseChange_lof_eq (i : ι) (x : ℂ ⊗[ℚ] M i) :
    (DirectSum.lof ℚ ι M i).baseChange ℂ x =
      (directSumBaseChange M).symm
        (DirectSum.lof ℂ ι (fun i => ℂ ⊗[ℚ] M i) i x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c m => rw [LinearMap.baseChange_tmul, directSumBaseChange_symm_lof_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

/-- Naturality of the direct-sum base change against a componentwise map:
the base change of `lmap φ` corresponds to the `lmap` of the componentwise
base changes. -/
theorem directSumBaseChange_baseChange_lmap (φ : ∀ i, M i →ₗ[ℚ] M' i)
    (x : ℂ ⊗[ℚ] ⨁ i, M i) :
    directSumBaseChange M' ((DirectSum.lmap φ).baseChange ℂ x) =
      DirectSum.lmap (fun i => (φ i).baseChange ℂ) (directSumBaseChange M x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v =>
      induction v using DirectSum.induction_on with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | of j m =>
          rw [← DirectSum.lof_eq_of ℚ, LinearMap.baseChange_tmul,
            DirectSum.lmap_lof, directSumBaseChange_tmul_lof,
            directSumBaseChange_tmul_lof, DirectSum.lmap_lof,
            LinearMap.baseChange_tmul]
      | add v w hv hw =>
          rw [TensorProduct.tmul_add, map_add, map_add, map_add, hv, hw,
            map_add]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end DirectSumHelpers

namespace HodgeFamily

/-! ## The convolution tensor object -/

section TensorObj

variable (X Y : HodgeFamily.{u})

/-- The carrier of one summand of the weight-`n` component of `X ⊗ Y`. -/
abbrev convCarrier (n : ℤ) (p : ConvIndex n) : Type u :=
  (X.component p.val.1).carrier ⊗[ℚ] (Y.component p.val.2).carrier

/-- The fixed-weight Hodge structure on one summand: the `Tensor.lean`
tensor product of the two components. Its weight is `p.val.1 + p.val.2`,
which equals `n` by the index constraint — a proposition, consumed only
inside proofs. -/
noncomputable def convStr (n : ℤ) (p : ConvIndex n) :
    QHodgeStructure (p.val.1 + p.val.2) (convCarrier X Y n p) :=
  (X.component p.val.1).str.tensor (Y.component p.val.2).str

/-- Componentwise finiteness of the summand supports: only finitely many
splittings have a non-trivial summand. -/
theorem convCarrier_support_finite (n : ℤ) :
    {p : ConvIndex n | ¬ Subsingleton (convCarrier X Y n p)}.Finite := by
  have hXY : ({a : ℤ | ¬ Subsingleton (X.component a).carrier} ×ˢ
      {b : ℤ | ¬ Subsingleton (Y.component b).carrier}).Finite :=
    X.finite_support.prod Y.finite_support
  refine (hXY.preimage
    (Set.injOn_of_injective Subtype.val_injective)).subset ?_
  intro p hp
  refine Set.mem_preimage.mpr (Set.mem_prod.mpr ⟨?_, ?_⟩)
  · intro hs
    exact hp (by haveI := hs; infer_instance)
  · intro hs
    exact hp (by haveI := hs; infer_instance)

instance instModuleFiniteConvTotal (n : ℤ) :
    Module.Finite ℚ (⨁ p : ConvIndex n, convCarrier X Y n p) :=
  moduleFinite_directSum_of_finite (convCarrier_support_finite X Y n)

/-- **The weight-`n` component of the convolution tensor product**: the
Hodge structure of weight `n` on `⨁ p : ConvIndex n, X_{p.1} ⊗ Y_{p.2}`,
assembled from the componentwise tensor structures by the `InternalPi`
machinery. -/
noncomputable def convStrTotal (n : ℤ) :
    QHodgeStructure n (⨁ p : ConvIndex n, convCarrier X Y n p) where
  H pq := (directSumPiece (fun p => (convStr X Y n p).H) pq).map
    (directSumBaseChange (convCarrier X Y n)).symm.toLinearMap
  supported pq hpq := by
    rw [directSumPiece_eq_bot (fun p => (convStr X Y n p).supported pq
      (by rw [p.property]; exact hpq)), Submodule.map_bot]
  isInternal :=
    (isInternal_directSumPiece fun p => (convStr X Y n p).isInternal).mapEquiv
      (directSumBaseChange (convCarrier X Y n)).symm
  conj_symm p q := by
    rw [map_sigma_directSumPiece]
    exact congrArg
      (Submodule.map (directSumBaseChange (convCarrier X Y n)).symm.toLinearMap)
      (directSumPiece_congr fun i => (convStr X Y n i).conj_symm p q)

theorem convStrTotal_H (n : ℤ) (pq : ℤ × ℤ) :
    (convStrTotal X Y n).H pq =
      (directSumPiece (fun p => (convStr X Y n p).H) pq).map
        (directSumBaseChange (convCarrier X Y n)).symm.toLinearMap := rfl

/-- Support of the convolution: the set of weights with a non-trivial
component sits inside the Minkowski sum of the two supports. -/
theorem tensorObj_finite_support :
    {n : ℤ | ¬ Subsingleton (⨁ p : ConvIndex n, convCarrier X Y n p)}.Finite := by
  refine (finite_conv_support X.finite_support Y.finite_support).subset ?_
  intro n hn
  by_contra hcon
  refine hn ?_
  haveI : ∀ p : ConvIndex n, Subsingleton (convCarrier X Y n p) := by
    intro p
    rcases not_and_or.mp
        (fun h : ¬ Subsingleton (X.component p.val.1).carrier ∧
            ¬ Subsingleton (Y.component (n - p.val.1)).carrier =>
          hcon ⟨p.val.1, h.1, h.2⟩) with h | h
    · haveI : Subsingleton (X.component p.val.1).carrier := not_not.mp h
      infer_instance
    · haveI : Subsingleton (Y.component (n - p.val.1)).carrier := not_not.mp h
      have h2 : p.val.2 = n - p.val.1 := by
        have := p.property
        omega
      show Subsingleton
        ((X.component p.val.1).carrier ⊗[ℚ] (Y.component p.val.2).carrier)
      rw [h2]
      infer_instance
  exact subsingleton_directSum _

/-- **The convolution tensor product of finitely-supported weight
families**: `(X ⊗ Y)_n = ⨁_{a+b=n} X_a ⊗ Y_b`. (Reducible, with structure
literals in both layers, so that component carriers unfold to the direct
sum at reducible transparency — the associator's rewriting depends on
this.) -/
@[reducible] noncomputable def tensorObj : HodgeFamily.{u} where
  component n :=
    { carrier := ⨁ p : ConvIndex n, convCarrier X Y n p
      str := convStrTotal X Y n }
  finite_support := tensorObj_finite_support X Y

@[simp] theorem tensorObj_component (n : ℤ) :
    (tensorObj X Y).component n =
      HodgeStructCat.of (⨁ p : ConvIndex n, convCarrier X Y n p)
        (convStrTotal X Y n) := rfl

end TensorObj

/-! ## The convolution tensor product of morphisms -/

section TensorHom

variable {X X' Y Y' : HodgeFamily.{u}}

/-- One summand of the tensor product of two componentwise morphisms: the
fixed-weight `HodgeHom.tensorHom` of the two relevant components. -/
noncomputable def convHom (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) (p : ConvIndex n) :
    HodgeHom (convStr X Y n p) (convStr X' Y' n p) :=
  HodgeHom.tensorHom (f p.val.1) (g p.val.2)

theorem convHom_toLinearMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) (p : ConvIndex n) :
    (convHom f g n p).toLinearMap =
      TensorProduct.map (f p.val.1).toLinearMap (g p.val.2).toLinearMap := rfl

/-- **The convolution tensor product of morphisms**: componentwise, the
direct sum over all splittings of the fixed-weight tensor products. -/
noncomputable def tensorHom (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' := fun n =>
  { toLinearMap := DirectSum.lmap fun p => (convHom f g n p).toLinearMap
    maps_pieces := fun pq => by
      show ((convStrTotal X Y n).H pq).map
          ((DirectSum.lmap fun p => (convHom f g n p).toLinearMap).baseChange ℂ)
        ≤ (convStrTotal X' Y' n).H pq
      rw [convStrTotal_H, convStrTotal_H]
      intro x hx
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw
      refine Submodule.mem_map.mpr
        ⟨DirectSum.lmap (fun p => ((convHom f g n p).toLinearMap).baseChange ℂ) y,
          ?_, ?_⟩
      · rw [mem_directSumPiece_iff] at hy ⊢
        intro p
        rw [DirectSum.lmap_apply]
        exact (convHom f g n p).maps_pieces pq (Submodule.mem_map_of_mem (hy p))
      · have h1 : directSumBaseChange (convCarrier X' Y' n)
            (((DirectSum.lmap fun p => (convHom f g n p).toLinearMap).baseChange ℂ)
              ((directSumBaseChange (convCarrier X Y n)).symm.toLinearMap y)) =
            DirectSum.lmap (fun p => ((convHom f g n p).toLinearMap).baseChange ℂ) y := by
          rw [directSumBaseChange_baseChange_lmap]
          congr 1
          exact (directSumBaseChange (convCarrier X Y n)).apply_symm_apply y
        rw [← h1]
        exact (directSumBaseChange (convCarrier X' Y' n)).symm_apply_apply _ }

theorem tensorHom_apply_toLinearMap (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) :
    (tensorHom f g n).toLinearMap =
      DirectSum.lmap fun p => (convHom f g n p).toLinearMap := rfl

end TensorHom

/-! ## Bifunctoriality -/

section Bifunctor

variable {X X' X'' Y Y' Y'' : HodgeFamily.{u}}

theorem tensor_id (X Y : HodgeFamily.{u}) :
    tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  show (DirectSum.lmap fun p => (convHom (𝟙 X) (𝟙 Y) n p).toLinearMap) =
    LinearMap.id
  have h : (fun p : ConvIndex n => (convHom (𝟙 X) (𝟙 Y) n p).toLinearMap) =
      fun p : ConvIndex n => LinearMap.id (M := convCarrier X Y n p) := by
    funext p
    rw [convHom_toLinearMap,
      show ((𝟙 X : X ⟶ X) p.val.1).toLinearMap = LinearMap.id from rfl,
      show ((𝟙 Y : Y ⟶ Y) p.val.2).toLinearMap = LinearMap.id from rfl,
      TensorProduct.map_id]
  rw [h, DirectSum.lmap_id]

theorem tensor_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g' := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  show (DirectSum.lmap fun p => (convHom (f ≫ f') (g ≫ g') n p).toLinearMap) =
    (DirectSum.lmap fun p => (convHom f' g' n p).toLinearMap) ∘ₗ
      (DirectSum.lmap fun p => (convHom f g n p).toLinearMap)
  rw [← DirectSum.lmap_comp]
  congr 1
  funext p
  rw [convHom_toLinearMap, convHom_toLinearMap, convHom_toLinearMap,
    show ((f ≫ f') p.val.1).toLinearMap =
      (f' p.val.1).toLinearMap ∘ₗ (f p.val.1).toLinearMap from rfl,
    show ((g ≫ g') p.val.2).toLinearMap =
      (g' p.val.2).toLinearMap ∘ₗ (g p.val.2).toLinearMap from rfl,
    TensorProduct.map_comp]

end Bifunctor

/-! ## The unit object -/

section Unit

/-- **The unit of the convolution tensor product**: the Tate structure
`ℚ(0)` concentrated in weight `0`. -/
noncomputable def unitObj : HodgeFamily.{0} :=
  singleObj 0 (HodgeStructCat.of ℚ hodgeUnit)

/-- The canonical identification of the weight-`0` component of the unit
with `ℚ(0)`, as a morphism (an `eqToHom` in `HodgeStructCat 0`). -/
noncomputable def unitη :
    HodgeStructCat.of ℚ hodgeUnit ⟶ unitObj.component 0 :=
  eqToHom (singleObj_component_self (HodgeStructCat.of ℚ hodgeUnit)).symm

theorem unitη_bijective : Function.Bijective unitη.toLinearMap := by
  have h := HodgeStructCat.iso_hom_toLinearMap_bijective
    (eqToIso (singleObj_component_self (HodgeStructCat.of ℚ hodgeUnit)).symm)
  rwa [eqToIso.hom] at h

/-- Off weight `0`, the components of the unit are trivial. -/
theorem unit_component_subsingleton {m : ℤ} (hm : m ≠ 0) :
    Subsingleton (unitObj.component m).carrier := by
  show Subsingleton
    (((singleObj 0 (HodgeStructCat.of ℚ hodgeUnit)).component m).carrier)
  rw [singleObj_component_of_ne _ hm]
  exact inferInstanceAs (Subsingleton PUnit)

/-- The rational generator of the unit, at the carrier of `ℚ(0)` (an
exactly-typed alias for `1 : ℚ`). -/
noncomputable def unitOne : (HodgeStructCat.of ℚ hodgeUnit).carrier := (1 : ℚ)

/-- The rational generator of the unit's weight-`0` component. -/
noncomputable def unitGen : (unitObj.component 0).carrier :=
  unitη.toLinearMap unitOne

/-- The generator of the unit's weight-`0` component lies in its `(0,0)`
piece. -/
theorem one_tmul_unitGen_mem :
    (1 : ℂ) ⊗ₜ[ℚ] unitGen ∈ (unitObj.component 0).str.H (0, 0) := by
  have h1 : ((1 : ℂ) ⊗ₜ[ℚ] (1 : ℚ)) ∈ hodgeUnit.H ((0 : ℤ), (0 : ℤ)) := by
    rw [hodgeUnit_H, if_pos rfl]
    trivial
  have h2 := unitη.maps_pieces ((0 : ℤ), (0 : ℤ)) (Submodule.mem_map_of_mem h1)
  exact h2

end Unit

/-! ## Generator evaluation of the tensor of morphisms -/

section TensorHomApply

variable {X X' Y Y' : HodgeFamily.{u}}

theorem tensorHom_apply_lof (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ) (p : ConvIndex n)
    (v : convCarrier X Y n p) :
    (tensorHom f g n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X' Y' n) p
        ((convHom f g n p).toLinearMap v) := by
  show DirectSum.lmap (fun p => (convHom f g n p).toLinearMap)
    (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v) = _
  rw [DirectSum.lmap_lof]

end TensorHomApply

/-! ## The left unitor

The unit's off-`0` components are trivial, so the convolution sum
`(𝟙 ⊗ X)_n = ⨁_{a+b=n} 𝟙_a ⊗ X_b` collapses onto the summand `a = 0`,
`b = n`. We construct the *inverse* direction explicitly (insert at the
collapse point) and obtain the unitor by strictness (`isoOfBijective`). -/

section LeftUnitor

variable (X : HodgeFamily.{0})

/-- The collapse point of the left-unit convolution sum at weight `n`. -/
abbrev leftUnitIdx (n : ℤ) : ConvIndex n := ⟨(0, n), zero_add n⟩

/-- Away from the collapse point, all summands of `𝟙 ⊗ X` are trivial. -/
theorem convCarrier_unit_left_subsingleton {n : ℤ} (p : ConvIndex n)
    (hp : p ≠ leftUnitIdx n) : Subsingleton (convCarrier unitObj X n p) := by
  have h0 : p.val.1 ≠ 0 := by
    intro h0
    refine hp (Subtype.ext (Prod.ext h0 ?_))
    show p.val.2 = n
    have := p.property
    omega
  haveI := unit_component_subsingleton h0
  infer_instance

/-- The underlying linear map of the inverse left unitor: insert `X_n` at
the collapse point, tensored against the unit generator. -/
noncomputable def leftUnitorInvLin (n : ℤ) :
    (X.component n).carrier →ₗ[ℚ] ⨁ p : ConvIndex n, convCarrier unitObj X n p :=
  (DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj X n) (leftUnitIdx n)) ∘ₗ
    (TensorProduct.mk ℚ (unitObj.component 0).carrier (X.component n).carrier
      unitGen)

theorem leftUnitorInvLin_apply (n : ℤ) (v : (X.component n).carrier) :
    leftUnitorInvLin X n v =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj X n) (leftUnitIdx n)
        (unitGen ⊗ₜ[ℚ] v) := rfl

/-- The base change of the inverse left unitor, evaluated through the
convolution machinery. -/
theorem leftUnitorInvLin_baseChange (n : ℤ)
    (h : ℂ ⊗[ℚ] (X.component n).carrier) :
    (leftUnitorInvLin X n).baseChange ℂ h =
      (directSumBaseChange (convCarrier unitObj X n)).symm
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier unitObj X n p) (leftUnitIdx n)
          (tensorEquiv (unitObj.component 0).carrier (X.component n).carrier
            (((1 : ℂ) ⊗ₜ[ℚ] unitGen) ⊗ₜ[ℂ] h))) := by
  induction h using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.tmul_zero]
  | tmul c v =>
      rw [LinearMap.baseChange_tmul, leftUnitorInvLin_apply, tensorEquiv_tmul,
        directSumBaseChange_symm_lof_tmul, mul_one]
  | add a b ha hb =>
      rw [map_add, TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb]

/-- The inverse left unitor is a morphism of Hodge structures: the image of
`H^{pq}(X_n)` lands in the `((0,0), pq)`-summand of the collapse-point
tensor piece. -/
noncomputable def leftUnitorInvHom (n : ℤ) :
    HodgeHom (X.component n).str (convStrTotal unitObj X n) where
  toLinearMap := leftUnitorInvLin X n
  maps_pieces := fun pq => by
    intro w hw
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hw
    rw [leftUnitorInvLin_baseChange, convStrTotal_H]
    refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [directSumPiece_def]
    refine (le_iSup (fun p => ((convStr unitObj X n p).H pq).map
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier unitObj X n p) p)) (leftUnitIdx n))
      (Submodule.mem_map_of_mem ?_)
    show tensorEquiv (unitObj.component 0).carrier (X.component n).carrier
        (((1 : ℂ) ⊗ₜ[ℚ] unitGen) ⊗ₜ[ℂ] h) ∈
      tensorPiece (unitObj.component 0).str (X.component n).str pq
    have hle : (LinearMap.range (TensorProduct.mapIncl
          ((unitObj.component 0).str.H (0, 0)) ((X.component n).str.H pq))).map
        (tensorEquiv (unitObj.component 0).carrier
          (X.component n).carrier).toLinearMap ≤
        tensorPiece (unitObj.component 0).str (X.component n).str pq :=
      le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq) =>
        (LinearMap.range (TensorProduct.mapIncl
          ((unitObj.component 0).str.H x.1) ((X.component n).str.H x.2))).map
          (tensorEquiv (unitObj.component 0).carrier
            (X.component n).carrier).toLinearMap)
        ((((0 : ℤ), (0 : ℤ)), pq))
        (Prod.ext (by show (0 : ℤ) + pq.1 = pq.1; omega)
          (by show (0 : ℤ) + pq.2 = pq.2; omega))
    exact hle (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
      ⟨(⟨_, one_tmul_unitGen_mem⟩ : ((unitObj.component 0).str.H (0, 0))) ⊗ₜ[ℂ]
        (⟨h, hh⟩ : ((X.component n).str.H pq)), rfl⟩))

theorem leftUnitorInvLin_bijective (n : ℤ) :
    Function.Bijective (leftUnitorInvLin X n) := by
  have h2 : Function.Bijective (TensorProduct.map unitη.toLinearMap
      (LinearMap.id (M := (X.component n).carrier))) :=
    (TensorProduct.congr (LinearEquiv.ofBijective unitη.toLinearMap unitη_bijective)
      (LinearEquiv.refl ℚ (X.component n).carrier)).bijective
  have h3 : Function.Bijective (DirectSum.lof ℚ (ConvIndex n)
      (convCarrier unitObj X n) (leftUnitIdx n)) :=
    lof_bijective_of_subsingleton _
      (fun p hp => convCarrier_unit_left_subsingleton X p hp)
  have hcoe : ⇑(leftUnitorInvLin X n) =
      ⇑(DirectSum.lof ℚ (ConvIndex n) (convCarrier unitObj X n) (leftUnitIdx n)) ∘
        (⇑(TensorProduct.map unitη.toLinearMap
            (LinearMap.id (M := (X.component n).carrier))) ∘
          ⇑(TensorProduct.lid ℚ (X.component n).carrier).symm) :=
    funext fun v => rfl
  rw [hcoe]
  exact h3.comp (h2.comp
    (TensorProduct.lid ℚ (X.component n).carrier).symm.bijective)

/-- The inverse left unitor, as a morphism of families. -/
noncomputable def leftUnitorInv : X ⟶ tensorObj unitObj X :=
  fun n => leftUnitorInvHom X n

/-- **The left unitor**: `𝟙 ⊗ X ≅ X`, a genuine collapse of the
convolution sum (obtained from the explicit inverse by strictness). -/
noncomputable def leftUnitor : tensorObj unitObj X ≅ X :=
  (isoOfBijective (leftUnitorInv X)
    (fun n => leftUnitorInvLin_bijective X n)).symm

@[simp] theorem leftUnitor_inv : (leftUnitor X).inv = leftUnitorInv X := rfl

end LeftUnitor

/-! ## The right unitor -/

section RightUnitor

variable (X : HodgeFamily.{0})

/-- The collapse point of the right-unit convolution sum at weight `n`. -/
abbrev rightUnitIdx (n : ℤ) : ConvIndex n := ⟨(n, 0), add_zero n⟩

theorem convCarrier_unit_right_subsingleton {n : ℤ} (p : ConvIndex n)
    (hp : p ≠ rightUnitIdx n) : Subsingleton (convCarrier X unitObj n p) := by
  have h0 : p.val.2 ≠ 0 := by
    intro h0
    refine hp (Subtype.ext (Prod.ext ?_ h0))
    show p.val.1 = n
    have := p.property
    omega
  haveI := unit_component_subsingleton h0
  infer_instance

/-- The underlying linear map of the inverse right unitor. -/
noncomputable def rightUnitorInvLin (n : ℤ) :
    (X.component n).carrier →ₗ[ℚ] ⨁ p : ConvIndex n, convCarrier X unitObj n p :=
  (DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n) (rightUnitIdx n)) ∘ₗ
    ((TensorProduct.mk ℚ (X.component n).carrier
      (unitObj.component 0).carrier).flip unitGen)

theorem rightUnitorInvLin_apply (n : ℤ) (v : (X.component n).carrier) :
    rightUnitorInvLin X n v =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n) (rightUnitIdx n)
        (v ⊗ₜ[ℚ] unitGen) := rfl

theorem rightUnitorInvLin_baseChange (n : ℤ)
    (h : ℂ ⊗[ℚ] (X.component n).carrier) :
    (rightUnitorInvLin X n).baseChange ℂ h =
      (directSumBaseChange (convCarrier X unitObj n)).symm
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier X unitObj n p) (rightUnitIdx n)
          (tensorEquiv (X.component n).carrier (unitObj.component 0).carrier
            (h ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] unitGen)))) := by
  induction h using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | tmul c v =>
      rw [LinearMap.baseChange_tmul, rightUnitorInvLin_apply, tensorEquiv_tmul,
        directSumBaseChange_symm_lof_tmul, one_mul]
  | add a b ha hb =>
      rw [map_add, TensorProduct.add_tmul, map_add, map_add, map_add, ha, hb]

noncomputable def rightUnitorInvHom (n : ℤ) :
    HodgeHom (X.component n).str (convStrTotal X unitObj n) where
  toLinearMap := rightUnitorInvLin X n
  maps_pieces := fun pq => by
    intro w hw
    obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.mp hw
    rw [rightUnitorInvLin_baseChange, convStrTotal_H]
    refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
    rw [directSumPiece_def]
    refine (le_iSup (fun p => ((convStr X unitObj n p).H pq).map
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier X unitObj n p) p)) (rightUnitIdx n))
      (Submodule.mem_map_of_mem ?_)
    show tensorEquiv (X.component n).carrier (unitObj.component 0).carrier
        (h ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℚ] unitGen)) ∈
      tensorPiece (X.component n).str (unitObj.component 0).str pq
    have hle : (LinearMap.range (TensorProduct.mapIncl
          ((X.component n).str.H pq) ((unitObj.component 0).str.H (0, 0)))).map
        (tensorEquiv (X.component n).carrier
          (unitObj.component 0).carrier).toLinearMap ≤
        tensorPiece (X.component n).str (unitObj.component 0).str pq :=
      le_iSup₂ (f := fun (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq) =>
        (LinearMap.range (TensorProduct.mapIncl
          ((X.component n).str.H x.1) ((unitObj.component 0).str.H x.2))).map
          (tensorEquiv (X.component n).carrier
            (unitObj.component 0).carrier).toLinearMap)
        ((pq, ((0 : ℤ), (0 : ℤ))))
        (Prod.ext (by show pq.1 + (0 : ℤ) = pq.1; omega)
          (by show pq.2 + (0 : ℤ) = pq.2; omega))
    exact hle (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
      ⟨(⟨h, hh⟩ : ((X.component n).str.H pq)) ⊗ₜ[ℂ]
        (⟨_, one_tmul_unitGen_mem⟩ : ((unitObj.component 0).str.H (0, 0))), rfl⟩))

theorem rightUnitorInvLin_bijective (n : ℤ) :
    Function.Bijective (rightUnitorInvLin X n) := by
  have h2 : Function.Bijective (TensorProduct.map
      (LinearMap.id (M := (X.component n).carrier)) unitη.toLinearMap) :=
    (TensorProduct.congr (LinearEquiv.refl ℚ (X.component n).carrier)
      (LinearEquiv.ofBijective unitη.toLinearMap unitη_bijective)).bijective
  have h3 : Function.Bijective (DirectSum.lof ℚ (ConvIndex n)
      (convCarrier X unitObj n) (rightUnitIdx n)) :=
    lof_bijective_of_subsingleton _
      (fun p hp => convCarrier_unit_right_subsingleton X p hp)
  have hcoe : ⇑(rightUnitorInvLin X n) =
      ⇑(DirectSum.lof ℚ (ConvIndex n) (convCarrier X unitObj n) (rightUnitIdx n)) ∘
        (⇑(TensorProduct.map (LinearMap.id (M := (X.component n).carrier))
            unitη.toLinearMap) ∘
          ⇑(TensorProduct.rid ℚ (X.component n).carrier).symm) :=
    funext fun v => rfl
  rw [hcoe]
  exact h3.comp (h2.comp
    (TensorProduct.rid ℚ (X.component n).carrier).symm.bijective)

/-- The inverse right unitor, as a morphism of families. -/
noncomputable def rightUnitorInv : X ⟶ tensorObj X unitObj :=
  fun n => rightUnitorInvHom X n

/-- **The right unitor**: `X ⊗ 𝟙 ≅ X`. -/
noncomputable def rightUnitor : tensorObj X unitObj ≅ X :=
  (isoOfBijective (rightUnitorInv X)
    (fun n => rightUnitorInvLin_bijective X n)).symm

@[simp] theorem rightUnitor_inv : (rightUnitor X).inv = rightUnitorInv X := rfl

end RightUnitor

/-! ## Naturality of the unitors -/

section UnitorNaturality

variable {X Y : HodgeFamily.{0}}

theorem leftUnitorInv_naturality (f : X ⟶ Y) :
    f ≫ leftUnitorInv Y = leftUnitorInv X ≫ tensorHom (𝟙 unitObj) f := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext (LinearMap.ext fun v => ?_)
  show leftUnitorInvLin Y n ((f n).toLinearMap v) =
    DirectSum.lmap (fun p => (convHom (𝟙 unitObj) f n p).toLinearMap)
      (leftUnitorInvLin X n v)
  rw [leftUnitorInvLin_apply, leftUnitorInvLin_apply, DirectSum.lmap_lof]
  rfl

theorem rightUnitorInv_naturality (f : X ⟶ Y) :
    f ≫ rightUnitorInv Y = rightUnitorInv X ≫ tensorHom f (𝟙 unitObj) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext (LinearMap.ext fun v => ?_)
  show rightUnitorInvLin Y n ((f n).toLinearMap v) =
    DirectSum.lmap (fun p => (convHom f (𝟙 unitObj) n p).toLinearMap)
      (rightUnitorInvLin X n v)
  rw [rightUnitorInvLin_apply, rightUnitorInvLin_apply, DirectSum.lmap_lof]
  rfl

theorem leftUnitor_naturality (f : X ⟶ Y) :
    tensorHom (𝟙 unitObj) f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  rw [← cancel_epi (leftUnitor X).inv, Iso.inv_hom_id_assoc, ← Category.assoc]
  have h : (leftUnitor X).inv ≫ tensorHom (𝟙 unitObj) f =
      f ≫ (leftUnitor Y).inv := by
    rw [leftUnitor_inv, leftUnitor_inv]
    exact (leftUnitorInv_naturality f).symm
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem rightUnitor_naturality (f : X ⟶ Y) :
    tensorHom f (𝟙 unitObj) ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  rw [← cancel_epi (rightUnitor X).inv, Iso.inv_hom_id_assoc, ← Category.assoc]
  have h : (rightUnitor X).inv ≫ tensorHom f (𝟙 unitObj) =
      f ≫ (rightUnitor Y).inv := by
    rw [rightUnitor_inv, rightUnitor_inv]
    exact (rightUnitorInv_naturality f).symm
  rw [h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end UnitorNaturality

/-! ## The associator: carrier level

Reassociating `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)` at weight `n` is a genuine
direct-sum reassociation: distribute the inner sum out of the tensor
product, reassociate each summand, regroup the two-level index
`(a + b = u, u + c = n)` to `(b + c = v, a + v = n)`, and factor the `X`
component back in. Because the convolution index carries its splitting as
data, all index arithmetic is propositional and no carrier casts appear:
the regroup is a pair of `DirectSum.toModule` maps whose component maps
are `lof`s at definitionally-matching carriers. -/

section Associator

variable (X Y Z : HodgeFamily.{u})

/-- The three-fold summand carrier `X_a ⊗ (Y_b ⊗ Z_c)`. -/
abbrev assocMid (a b c : ℤ) : Type u :=
  (X.component a).carrier ⊗[ℚ]
    ((Y.component b).carrier ⊗[ℚ] (Z.component c).carrier)

/-- Outer index of the reassociated summand: `(a, b + c)`. -/
abbrev assocIdxFst {n : ℤ} (q : ConvIndex n) (r : ConvIndex q.val.1) :
    ConvIndex n :=
  ⟨(r.val.1, r.val.2 + q.val.2), by
    show r.val.1 + (r.val.2 + q.val.2) = n
    have h1 := q.property
    have h2 := r.property
    omega⟩

/-- Inner index of the reassociated summand: `(b, c)`. -/
abbrev assocIdxSnd {n : ℤ} (q : ConvIndex n) (r : ConvIndex q.val.1) :
    ConvIndex (assocIdxFst q r).val.2 :=
  ⟨(r.val.2, q.val.2), rfl⟩

/-- Outer index of the un-reassociated summand: `(a + b, c)`. -/
abbrev assocIdxFstInv {n : ℤ} (s : ConvIndex n) (t : ConvIndex s.val.2) :
    ConvIndex n :=
  ⟨(s.val.1 + t.val.1, t.val.2), by
    show s.val.1 + t.val.1 + t.val.2 = n
    have h1 := s.property
    have h2 := t.property
    omega⟩

/-- Inner index of the un-reassociated summand: `(a, b)`. -/
abbrev assocIdxSndInv {n : ℤ} (s : ConvIndex n) (t : ConvIndex s.val.2) :
    ConvIndex (assocIdxFstInv s t).val.1 :=
  ⟨(s.val.1, t.val.1), rfl⟩

/-- The two-level index regroup, forward direction: `lof`-to-`lof` on
definitionally matching carriers. -/
noncomputable def assocRegroupHom (n : ℤ) :
    (⨁ q : ConvIndex n, ⨁ r : ConvIndex q.val.1,
        assocMid X Y Z r.val.1 r.val.2 q.val.2) →ₗ[ℚ]
      ⨁ s : ConvIndex n, ⨁ t : ConvIndex s.val.2,
        assocMid X Y Z s.val.1 t.val.1 t.val.2 :=
  DirectSum.toModule ℚ (ConvIndex n) _ fun q =>
    DirectSum.toModule ℚ (ConvIndex q.val.1) _ fun r =>
      (DirectSum.lof ℚ (ConvIndex n)
        (fun s => ⨁ t : ConvIndex s.val.2,
          assocMid X Y Z s.val.1 t.val.1 t.val.2) (assocIdxFst q r)) ∘ₗ
      (DirectSum.lof ℚ (ConvIndex (assocIdxFst q r).val.2)
        (fun t => assocMid X Y Z (assocIdxFst q r).val.1 t.val.1 t.val.2)
        (assocIdxSnd q r))

/-- The two-level index regroup, inverse direction. -/
noncomputable def assocRegroupInv (n : ℤ) :
    (⨁ s : ConvIndex n, ⨁ t : ConvIndex s.val.2,
        assocMid X Y Z s.val.1 t.val.1 t.val.2) →ₗ[ℚ]
      ⨁ q : ConvIndex n, ⨁ r : ConvIndex q.val.1,
        assocMid X Y Z r.val.1 r.val.2 q.val.2 :=
  DirectSum.toModule ℚ (ConvIndex n) _ fun s =>
    DirectSum.toModule ℚ (ConvIndex s.val.2) _ fun t =>
      (DirectSum.lof ℚ (ConvIndex n)
        (fun q => ⨁ r : ConvIndex q.val.1,
          assocMid X Y Z r.val.1 r.val.2 q.val.2) (assocIdxFstInv s t)) ∘ₗ
      (DirectSum.lof ℚ (ConvIndex (assocIdxFstInv s t).val.1)
        (fun r => assocMid X Y Z r.val.1 r.val.2 (assocIdxFstInv s t).val.2)
        (assocIdxSndInv s t))

theorem assocRegroupHom_lof (n : ℤ) (q : ConvIndex n) (r : ConvIndex q.val.1)
    (v : assocMid X Y Z r.val.1 r.val.2 q.val.2) :
    assocRegroupHom X Y Z n
        (DirectSum.lof ℚ (ConvIndex n)
          (fun q => ⨁ r : ConvIndex q.val.1,
            assocMid X Y Z r.val.1 r.val.2 q.val.2) q
          (DirectSum.lof ℚ (ConvIndex q.val.1)
            (fun r => assocMid X Y Z r.val.1 r.val.2 q.val.2) r v)) =
      DirectSum.lof ℚ (ConvIndex n)
        (fun s => ⨁ t : ConvIndex s.val.2,
          assocMid X Y Z s.val.1 t.val.1 t.val.2) (assocIdxFst q r)
        (DirectSum.lof ℚ (ConvIndex (assocIdxFst q r).val.2)
          (fun t => assocMid X Y Z (assocIdxFst q r).val.1 t.val.1 t.val.2)
          (assocIdxSnd q r) v) := by
  show DirectSum.toModule ℚ (ConvIndex n) _ _
    (DirectSum.lof ℚ (ConvIndex n)
      (fun q => ⨁ r : ConvIndex q.val.1,
        assocMid X Y Z r.val.1 r.val.2 q.val.2) q
      (DirectSum.lof ℚ (ConvIndex q.val.1)
        (fun r => assocMid X Y Z r.val.1 r.val.2 q.val.2) r v)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

theorem assocRegroupInv_lof (n : ℤ) (s : ConvIndex n) (t : ConvIndex s.val.2)
    (w : assocMid X Y Z s.val.1 t.val.1 t.val.2) :
    assocRegroupInv X Y Z n
        (DirectSum.lof ℚ (ConvIndex n)
          (fun s => ⨁ t : ConvIndex s.val.2,
            assocMid X Y Z s.val.1 t.val.1 t.val.2) s
          (DirectSum.lof ℚ (ConvIndex s.val.2)
            (fun t => assocMid X Y Z s.val.1 t.val.1 t.val.2) t w)) =
      DirectSum.lof ℚ (ConvIndex n)
        (fun q => ⨁ r : ConvIndex q.val.1,
          assocMid X Y Z r.val.1 r.val.2 q.val.2) (assocIdxFstInv s t)
        (DirectSum.lof ℚ (ConvIndex (assocIdxFstInv s t).val.1)
          (fun r => assocMid X Y Z r.val.1 r.val.2 (assocIdxFstInv s t).val.2)
          (assocIdxSndInv s t) w) := by
  show DirectSum.toModule ℚ (ConvIndex n) _ _
    (DirectSum.lof ℚ (ConvIndex n)
      (fun s => ⨁ t : ConvIndex s.val.2,
        assocMid X Y Z s.val.1 t.val.1 t.val.2) s
      (DirectSum.lof ℚ (ConvIndex s.val.2)
        (fun t => assocMid X Y Z s.val.1 t.val.1 t.val.2) t w)) = _
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

theorem assocRegroupInv_comp_assocRegroupHom (n : ℤ) :
    (assocRegroupInv X Y Z n) ∘ₗ (assocRegroupHom X Y Z n) = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun q => ?_
  refine DirectSum.linearMap_ext ℚ fun r => ?_
  refine LinearMap.ext fun v => ?_
  show assocRegroupInv X Y Z n (assocRegroupHom X Y Z n
      (DirectSum.lof ℚ (ConvIndex n)
        (fun q => ⨁ r : ConvIndex q.val.1,
          assocMid X Y Z r.val.1 r.val.2 q.val.2) q
        (DirectSum.lof ℚ (ConvIndex q.val.1)
          (fun r => assocMid X Y Z r.val.1 r.val.2 q.val.2) r v))) =
    DirectSum.lof ℚ (ConvIndex n)
      (fun q => ⨁ r : ConvIndex q.val.1,
        assocMid X Y Z r.val.1 r.val.2 q.val.2) q
      (DirectSum.lof ℚ (ConvIndex q.val.1)
        (fun r => assocMid X Y Z r.val.1 r.val.2 q.val.2) r v)
  rw [assocRegroupHom_lof, assocRegroupInv_lof]
  refine lof_cast_eq ?_ ?_
  · exact Subtype.ext (Prod.ext r.property rfl)
  · exact heq_lof_conv₂ (D := assocMid X Y Z) r.property rfl rfl HEq.rfl

theorem assocRegroupHom_comp_assocRegroupInv (n : ℤ) :
    (assocRegroupHom X Y Z n) ∘ₗ (assocRegroupInv X Y Z n) = LinearMap.id := by
  refine DirectSum.linearMap_ext ℚ fun s => ?_
  refine DirectSum.linearMap_ext ℚ fun t => ?_
  refine LinearMap.ext fun w => ?_
  show assocRegroupHom X Y Z n (assocRegroupInv X Y Z n
      (DirectSum.lof ℚ (ConvIndex n)
        (fun s => ⨁ t : ConvIndex s.val.2,
          assocMid X Y Z s.val.1 t.val.1 t.val.2) s
        (DirectSum.lof ℚ (ConvIndex s.val.2)
          (fun t => assocMid X Y Z s.val.1 t.val.1 t.val.2) t w))) =
    DirectSum.lof ℚ (ConvIndex n)
      (fun s => ⨁ t : ConvIndex s.val.2,
        assocMid X Y Z s.val.1 t.val.1 t.val.2) s
      (DirectSum.lof ℚ (ConvIndex s.val.2)
        (fun t => assocMid X Y Z s.val.1 t.val.1 t.val.2) t w)
  rw [assocRegroupInv_lof, assocRegroupHom_lof]
  refine lof_cast_eq ?_ ?_
  · exact Subtype.ext (Prod.ext rfl t.property)
  · exact heq_lof_conv₂' (D := assocMid X Y Z) rfl t.property rfl HEq.rfl

/-- **The associator at the carrier level**: distribute, reassociate
componentwise, regroup the two-level index, factor back. -/
noncomputable def assocCarrierEquiv (n : ℤ) :
    (⨁ q : ConvIndex n, convCarrier (tensorObj X Y) Z n q) ≃ₗ[ℚ]
      ⨁ s : ConvIndex n, convCarrier X (tensorObj Y Z) n s :=
  (lequivOfComponents fun q : ConvIndex n =>
    (TensorProduct.directSumLeft ℚ ℚ
        (fun r : ConvIndex q.val.1 => convCarrier X Y q.val.1 r)
        (Z.component q.val.2).carrier).trans
      (lequivOfComponents fun r : ConvIndex q.val.1 =>
        TensorProduct.assoc ℚ (X.component r.val.1).carrier
          (Y.component r.val.2).carrier (Z.component q.val.2).carrier))
  ≪≫ₗ LinearEquiv.ofLinear (assocRegroupHom X Y Z n) (assocRegroupInv X Y Z n)
        (assocRegroupHom_comp_assocRegroupInv X Y Z n)
        (assocRegroupInv_comp_assocRegroupHom X Y Z n)
  ≪≫ₗ (lequivOfComponents fun s : ConvIndex n =>
        (TensorProduct.directSumRight ℚ ℚ (X.component s.val.1).carrier
          (fun t : ConvIndex s.val.2 => convCarrier Y Z s.val.2 t)).symm)

/-- Generator evaluation of the associator. -/
theorem assocCarrierEquiv_lof (n : ℤ) (q : ConvIndex n) (r : ConvIndex q.val.1)
    (x : (X.component r.val.1).carrier) (y : (Y.component r.val.2).carrier)
    (z : (Z.component q.val.2).carrier) :
    assocCarrierEquiv X Y Z n
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X (tensorObj Y Z) n)
        (assocIdxFst q r)
        (x ⊗ₜ[ℚ] (DirectSum.lof ℚ (ConvIndex (assocIdxFst q r).val.2)
          (convCarrier Y Z (assocIdxFst q r).val.2) (assocIdxSnd q r)
          (y ⊗ₜ[ℚ] z))) := by
  rw [assocCarrierEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    lequivOfComponents_lof, LinearEquiv.trans_apply,
    TensorProduct.directSumLeft_tmul_lof, lequivOfComponents_lof,
    TensorProduct.assoc_tmul, LinearEquiv.ofLinear_apply, assocRegroupHom_lof,
    lequivOfComponents_lof, TensorProduct.directSumRight_symm_lof_tmul]

set_option maxHeartbeats 1600000 in
/-- The base change of the associator, evaluated on the ℂ-generators of the
convolution pieces: reassociating a triple generator moves it to the
regrouped index, with the scalar reassociating by `mul_assoc`. -/
theorem assoc_baseChange_generator (n : ℤ) (q : ConvIndex n)
    (r : ConvIndex q.val.1)
    (a : ℂ ⊗[ℚ] (X.component r.val.1).carrier)
    (b : ℂ ⊗[ℚ] (Y.component r.val.2).carrier)
    (z : ℂ ⊗[ℚ] (Z.component q.val.2).carrier) :
    (assocCarrierEquiv X Y Z n).toLinearMap.baseChange ℂ
        ((directSumBaseChange (convCarrier (tensorObj X Y) Z n)).symm
          (DirectSum.lof ℂ (ConvIndex n)
            (fun p => ℂ ⊗[ℚ] convCarrier (tensorObj X Y) Z n p) q
            (tensorEquiv ((tensorObj X Y).component q.val.1).carrier
              (Z.component q.val.2).carrier
              (((directSumBaseChange (convCarrier X Y q.val.1)).symm
                (DirectSum.lof ℂ (ConvIndex q.val.1)
                  (fun p => ℂ ⊗[ℚ] convCarrier X Y q.val.1 p) r
                  (tensorEquiv (X.component r.val.1).carrier
                    (Y.component r.val.2).carrier (a ⊗ₜ[ℂ] b)))) ⊗ₜ[ℂ] z)))) =
      (directSumBaseChange (convCarrier X (tensorObj Y Z) n)).symm
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier X (tensorObj Y Z) n p) (assocIdxFst q r)
          (tensorEquiv (X.component (assocIdxFst q r).val.1).carrier
            ((tensorObj Y Z).component (assocIdxFst q r).val.2).carrier
            (a ⊗ₜ[ℂ]
              ((directSumBaseChange
                  (convCarrier Y Z (assocIdxFst q r).val.2)).symm
                (DirectSum.lof ℂ (ConvIndex (assocIdxFst q r).val.2)
                  (fun p => ℂ ⊗[ℚ] convCarrier Y Z (assocIdxFst q r).val.2 p)
                  (assocIdxSnd q r)
                  (tensorEquiv (Y.component r.val.2).carrier
                    (Z.component q.val.2).carrier (b ⊗ₜ[ℂ] z))))))) := by
  induction a using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.zero_tmul, map_zero]
  | add a₁ a₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add]
      rw [h₁, h₂]
  | tmul c₁ x =>
      induction b using TensorProduct.induction_on with
      | zero =>
          simp only [TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero]
      | add b₁ b₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add]
          rw [h₁, h₂]
      | tmul c₂ y =>
          induction z using TensorProduct.induction_on with
          | zero => simp only [TensorProduct.tmul_zero, map_zero]
          | add z₁ z₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, map_add]
              rw [h₁, h₂]
          | tmul c₃ w =>
              simp only [tensorEquiv_tmul, directSumBaseChange_symm_lof_tmul,
                LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
              rw [assocCarrierEquiv_lof, mul_assoc]

/-- **The associator respects the convolution pieces** (forward direction;
the inverse follows by strictness). -/
theorem assocCarrierEquiv_maps_pieces (n : ℤ) (pq : ℤ × ℤ) :
    ((convStrTotal (tensorObj X Y) Z n).H pq).map
        ((assocCarrierEquiv X Y Z n).toLinearMap.baseChange ℂ)
      ≤ (convStrTotal X (tensorObj Y Z) n).H pq := by
  rw [convStrTotal_H (tensorObj X Y) Z n pq, directSumPiece_def]
  simp_rw [Submodule.map_iSup]
  refine iSup_le fun q => ?_
  rw [show (convStr (tensorObj X Y) Z n q).H pq =
      tensorPiece ((tensorObj X Y).component q.val.1).str
        (Z.component q.val.2).str pq from rfl,
    tensorPiece_def]
  simp_rw [Submodule.map_iSup]
  refine iSup₂_le fun x hx => ?_
  intro w hw
  obtain ⟨w1, hw1, rfl⟩ := Submodule.mem_map.mp hw
  obtain ⟨w2, hw2, rfl⟩ := Submodule.mem_map.mp hw1
  obtain ⟨w3, hw3, rfl⟩ := Submodule.mem_map.mp hw2
  obtain ⟨w4, hw4, rfl⟩ := Submodule.mem_map.mp hw3
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hw4
  clear hw hw1 hw2 hw3 hw4
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add u₁ u₂ h₁ h₂ => simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul s z =>
      simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
        Submodule.coe_subtype, LinearEquiv.coe_coe]
      have hkey : (((tensorObj X Y).component q.val.1).str.H x.1) ≤
          Submodule.comap
            (((assocCarrierEquiv X Y Z n).toLinearMap.baseChange ℂ) ∘ₗ
              (directSumBaseChange
                (convCarrier (tensorObj X Y) Z n)).symm.toLinearMap ∘ₗ
              (DirectSum.lof ℂ (ConvIndex n)
                (fun p => ℂ ⊗[ℚ] convCarrier (tensorObj X Y) Z n p) q) ∘ₗ
              (tensorEquiv ((tensorObj X Y).component q.val.1).carrier
                (Z.component q.val.2).carrier).toLinearMap ∘ₗ
              ((TensorProduct.mk ℂ
                (ℂ ⊗[ℚ] ((tensorObj X Y).component q.val.1).carrier)
                (ℂ ⊗[ℚ] (Z.component q.val.2).carrier)).flip
                (z : ℂ ⊗[ℚ] (Z.component q.val.2).carrier)))
            ((convStrTotal X (tensorObj Y Z) n).H pq) := by
        show ((directSumPiece (fun r => (convStr X Y q.val.1 r).H) x.1).map
          (directSumBaseChange (convCarrier X Y q.val.1)).symm.toLinearMap) ≤ _
        rw [Submodule.map_le_iff_le_comap, directSumPiece_def]
        refine iSup_le fun r => ?_
        rw [Submodule.map_le_iff_le_comap]
        rw [show (convStr X Y q.val.1 r).H x.1 =
            tensorPiece (X.component r.val.1).str (Y.component r.val.2).str x.1
          from rfl, tensorPiece_def]
        refine iSup₂_le fun x' hx' => ?_
        rw [Submodule.map_le_iff_le_comap]
        intro w' hw'
        obtain ⟨u', rfl⟩ := LinearMap.mem_range.mp hw'
        clear hw'
        induction u' using TensorProduct.induction_on with
        | zero => simp only [map_zero]; exact Submodule.zero_mem _
        | add u₁ u₂ h₁ h₂ =>
            simp only [map_add]; exact Submodule.add_mem _ h₁ h₂
        | tmul a b =>
            simp only [TensorProduct.mapIncl, TensorProduct.map_tmul,
              Submodule.coe_subtype]
            simp only [Submodule.mem_comap, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearMap.flip_apply, TensorProduct.mk_apply]
            rw [assoc_baseChange_generator X Y Z n q r]
            rw [convStrTotal_H X (tensorObj Y Z) n pq]
            refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
            rw [directSumPiece_def]
            refine (le_iSup (fun p => ((convStr X (tensorObj Y Z) n p).H pq).map
                (DirectSum.lof ℂ (ConvIndex n)
                  (fun p => ℂ ⊗[ℚ] convCarrier X (tensorObj Y Z) n p) p))
              (assocIdxFst q r)) (Submodule.mem_map_of_mem ?_)
            have hw2' : (directSumBaseChange
                  (convCarrier Y Z (assocIdxFst q r).val.2)).symm
                (DirectSum.lof ℂ (ConvIndex (assocIdxFst q r).val.2)
                  (fun p => ℂ ⊗[ℚ] convCarrier Y Z (assocIdxFst q r).val.2 p)
                  (assocIdxSnd q r)
                  (tensorEquiv (Y.component r.val.2).carrier
                    (Z.component q.val.2).carrier
                    ((b : ℂ ⊗[ℚ] (Y.component r.val.2).carrier) ⊗ₜ[ℂ]
                      (z : ℂ ⊗[ℚ] (Z.component q.val.2).carrier)))) ∈
                ((tensorObj Y Z).component (assocIdxFst q r).val.2).str.H
                  (x'.2 + x.2) := by
              show _ ∈ (convStrTotal Y Z (assocIdxFst q r).val.2).H (x'.2 + x.2)
              rw [convStrTotal_H Y Z (assocIdxFst q r).val.2 (x'.2 + x.2)]
              refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
              rw [directSumPiece_def]
              refine (le_iSup (fun t =>
                  ((convStr Y Z (assocIdxFst q r).val.2 t).H (x'.2 + x.2)).map
                    (DirectSum.lof ℂ (ConvIndex (assocIdxFst q r).val.2)
                      (fun p => ℂ ⊗[ℚ]
                        convCarrier Y Z (assocIdxFst q r).val.2 p) t))
                (assocIdxSnd q r)) (Submodule.mem_map_of_mem ?_)
              show tensorEquiv (Y.component r.val.2).carrier
                  (Z.component q.val.2).carrier _ ∈
                tensorPiece (Y.component r.val.2).str (Z.component q.val.2).str
                  (x'.2 + x.2)
              have hle3 : (LinearMap.range (TensorProduct.mapIncl
                    ((Y.component r.val.2).str.H x'.2)
                    ((Z.component q.val.2).str.H x.2))).map
                  (tensorEquiv (Y.component r.val.2).carrier
                    (Z.component q.val.2).carrier).toLinearMap ≤
                  tensorPiece (Y.component r.val.2).str (Z.component q.val.2).str
                    (x'.2 + x.2) :=
                le_iSup₂ (f := fun (yy : (ℤ × ℤ) × (ℤ × ℤ))
                    (_ : yy.1 + yy.2 = x'.2 + x.2) =>
                  (LinearMap.range (TensorProduct.mapIncl
                    ((Y.component r.val.2).str.H yy.1)
                    ((Z.component q.val.2).str.H yy.2))).map
                    (tensorEquiv (Y.component r.val.2).carrier
                      (Z.component q.val.2).carrier).toLinearMap)
                  ((x'.2, x.2)) rfl
              exact hle3 (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
                ⟨b ⊗ₜ[ℂ] z, rfl⟩))
            show tensorEquiv (X.component (assocIdxFst q r).val.1).carrier
                ((tensorObj Y Z).component (assocIdxFst q r).val.2).carrier _ ∈
              tensorPiece (X.component (assocIdxFst q r).val.1).str
                ((tensorObj Y Z).component (assocIdxFst q r).val.2).str pq
            have hle' : (LinearMap.range (TensorProduct.mapIncl
                  ((X.component (assocIdxFst q r).val.1).str.H x'.1)
                  (((tensorObj Y Z).component (assocIdxFst q r).val.2).str.H
                    (x'.2 + x.2)))).map
                (tensorEquiv (X.component (assocIdxFst q r).val.1).carrier
                  ((tensorObj Y Z).component
                    (assocIdxFst q r).val.2).carrier).toLinearMap ≤
                tensorPiece (X.component (assocIdxFst q r).val.1).str
                  ((tensorObj Y Z).component (assocIdxFst q r).val.2).str pq :=
              le_iSup₂ (f := fun (yy : (ℤ × ℤ) × (ℤ × ℤ)) (_ : yy.1 + yy.2 = pq) =>
                (LinearMap.range (TensorProduct.mapIncl
                  ((X.component (assocIdxFst q r).val.1).str.H yy.1)
                  (((tensorObj Y Z).component
                    (assocIdxFst q r).val.2).str.H yy.2))).map
                  (tensorEquiv (X.component (assocIdxFst q r).val.1).carrier
                    ((tensorObj Y Z).component
                      (assocIdxFst q r).val.2).carrier).toLinearMap)
                ((x'.1, x'.2 + x.2)) (by
                  have e1 : x'.1.1 + x'.2.1 = x.1.1 := congrArg Prod.fst hx'
                  have e2 : x'.1.2 + x'.2.2 = x.1.2 := congrArg Prod.snd hx'
                  have e3 : x.1.1 + x.2.1 = pq.1 := congrArg Prod.fst hx
                  have e4 : x.1.2 + x.2.2 = pq.2 := congrArg Prod.snd hx
                  exact Prod.ext
                    (by show x'.1.1 + (x'.2.1 + x.2.1) = pq.1; omega)
                    (by show x'.1.2 + (x'.2.2 + x.2.2) = pq.2; omega))
            exact hle' (Submodule.mem_map_of_mem (LinearMap.mem_range.mpr
              ⟨(⟨(a : ℂ ⊗[ℚ] (X.component r.val.1).carrier), a.2⟩ :
                  ((X.component (assocIdxFst q r).val.1).str.H x'.1)) ⊗ₜ[ℂ]
                (⟨_, hw2'⟩ : (((tensorObj Y Z).component
                  (assocIdxFst q r).val.2).str.H (x'.2 + x.2))), rfl⟩))
      have hmem := hkey s.2
      rw [Submodule.mem_comap] at hmem
      simpa only [LinearMap.comp_apply, LinearMap.flip_apply,
        TensorProduct.mk_apply, LinearEquiv.coe_coe] using hmem

/-- The weight-`n` component of the associator, as a morphism of Hodge
structures. -/
noncomputable def associatorHomAux (n : ℤ) :
    HodgeHom (convStrTotal (tensorObj X Y) Z n)
      (convStrTotal X (tensorObj Y Z) n) where
  toLinearMap := (assocCarrierEquiv X Y Z n).toLinearMap
  maps_pieces := fun pq => assocCarrierEquiv_maps_pieces X Y Z n pq

/-- The associator as a morphism of families. -/
noncomputable def associatorHom :
    tensorObj (tensorObj X Y) Z ⟶ tensorObj X (tensorObj Y Z) :=
  fun n => associatorHomAux X Y Z n

theorem associatorHom_bijective (n : ℤ) :
    Function.Bijective ((associatorHom X Y Z n).toLinearMap) :=
  (assocCarrierEquiv X Y Z n).bijective

/-- **The associator isomorphism** `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)`: a genuine
direct-sum reassociation, its inverse a morphism of Hodge structures by
strictness. -/
noncomputable def associator :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  isoOfBijective (associatorHom X Y Z) (associatorHom_bijective X Y Z)

@[simp] theorem associator_hom :
    (associator X Y Z).hom = associatorHom X Y Z := rfl

/-- Generator evaluation of the associator components, in the
`toLinearMap` spelling used by the coherence proofs. -/
theorem associatorHom_apply (n : ℤ) (q : ConvIndex n) (r : ConvIndex q.val.1)
    (x : (X.component r.val.1).carrier) (y : (Y.component r.val.2).carrier)
    (z : (Z.component q.val.2).carrier) :
    (associatorHom X Y Z n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X (tensorObj Y Z) n)
        (assocIdxFst q r)
        (x ⊗ₜ[ℚ] (DirectSum.lof ℚ (ConvIndex (assocIdxFst q r).val.2)
          (convCarrier Y Z (assocIdxFst q r).val.2) (assocIdxSnd q r)
          (y ⊗ₜ[ℚ] z))) :=
  assocCarrierEquiv_lof X Y Z n q r x y z

end Associator

/-! ## Extensionality to convolution generators

Morphisms out of a convolution carrier are determined by their values on
the `lof`-of-elementary-tensor generators; nesting the extensionality
principles removes every induction from the coherence proofs. -/

section CoherenceExt

variable (X Y Z W : HodgeFamily.{u})

theorem tensor_ext {n : ℤ} {T : Type*} [AddCommGroup T] [Module ℚ T]
    {F G : (⨁ p : ConvIndex n, convCarrier X Y n p) →ₗ[ℚ] T}
    (h : ∀ (p : ConvIndex n) (x : (X.component p.val.1).carrier)
      (y : (Y.component p.val.2).carrier),
      F (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)) =
        G (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))) :
    F = G := by
  refine DirectSum.linearMap_ext ℚ fun p => ?_
  refine TensorProduct.ext' fun x y => ?_
  exact h p x y

theorem tensor_left_ext {n : ℤ} {T : Type*} [AddCommGroup T] [Module ℚ T]
    {F G : (⨁ q : ConvIndex n, convCarrier (tensorObj X Y) Z n q) →ₗ[ℚ] T}
    (h : ∀ (q : ConvIndex n) (r : ConvIndex q.val.1)
      (x : (X.component r.val.1).carrier) (y : (Y.component r.val.2).carrier)
      (z : (Z.component q.val.2).carrier),
      F (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)) =
        G (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))) :
    F = G := by
  refine DirectSum.linearMap_ext ℚ fun q => ?_
  refine TensorProduct.ext ?_
  refine DirectSum.linearMap_ext ℚ fun r => ?_
  refine TensorProduct.ext' fun x y => ?_
  refine LinearMap.ext fun z => ?_
  exact h q r x y z

theorem tensor_left_left_ext {n : ℤ} {T : Type*} [AddCommGroup T] [Module ℚ T]
    {F G : (⨁ q : ConvIndex n,
      convCarrier (tensorObj (tensorObj W X) Y) Z n q) →ₗ[ℚ] T}
    (h : ∀ (q : ConvIndex n) (r : ConvIndex q.val.1)
      (p : ConvIndex r.val.1)
      (w : (W.component p.val.1).carrier) (x : (X.component p.val.2).carrier)
      (y : (Y.component r.val.2).carrier) (z : (Z.component q.val.2).carrier),
      F (DirectSum.lof ℚ (ConvIndex n)
          (convCarrier (tensorObj (tensorObj W X) Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1)
            (convCarrier (tensorObj W X) Y q.val.1) r
            ((DirectSum.lof ℚ (ConvIndex r.val.1)
              (convCarrier W X r.val.1) p (w ⊗ₜ[ℚ] x)) ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)) =
        G (DirectSum.lof ℚ (ConvIndex n)
          (convCarrier (tensorObj (tensorObj W X) Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1)
            (convCarrier (tensorObj W X) Y q.val.1) r
            ((DirectSum.lof ℚ (ConvIndex r.val.1)
              (convCarrier W X r.val.1) p (w ⊗ₜ[ℚ] x)) ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))) :
    F = G := by
  refine DirectSum.linearMap_ext ℚ fun q => ?_
  refine TensorProduct.ext ?_
  refine DirectSum.linearMap_ext ℚ fun r => ?_
  refine TensorProduct.ext ?_
  refine DirectSum.linearMap_ext ℚ fun p => ?_
  refine TensorProduct.ext' fun w x => ?_
  refine LinearMap.ext fun y => ?_
  refine LinearMap.ext fun z => ?_
  exact h q r p w x y z

end CoherenceExt

/-! ## Coherence: naturality of the associator, pentagon, triangle -/

section Coherence

variable {X X' Y Y' Z Z' : HodgeFamily.{u}}

theorem tensorHom_apply_lof_tmul (f : X ⟶ X') (g : Y ⟶ Y') (n : ℤ)
    (p : ConvIndex n) (x : (X.component p.val.1).carrier)
    (y : (Y.component p.val.2).carrier) :
    (tensorHom f g n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier X' Y' n) p
        ((f p.val.1).toLinearMap x ⊗ₜ[ℚ] (g p.val.2).toLinearMap y) := by
  rw [tensorHom_apply_lof]
  rfl

/-- Naturality of the associator (hom form). -/
theorem associator_naturality (f₁ : X ⟶ X') (f₂ : Y ⟶ Y') (f₃ : Z ⟶ Z') :
    tensorHom (tensorHom f₁ f₂) f₃ ≫ associatorHom X' Y' Z' =
      associatorHom X Y Z ≫ tensorHom f₁ (tensorHom f₂ f₃) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_left_ext X Y Z (fun q r x y z => ?_)
  show (associatorHom X' Y' Z' n).toLinearMap
      ((tensorHom (tensorHom f₁ f₂) f₃ n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))) =
    (tensorHom f₁ (tensorHom f₂ f₃) n).toLinearMap
      ((associatorHom X Y Z n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
            (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))
  rw [tensorHom_apply_lof_tmul, tensorHom_apply_lof_tmul, associatorHom_apply,
    associatorHom_apply, tensorHom_apply_lof_tmul, tensorHom_apply_lof_tmul]

/-- The pentagon identity, at the level of the explicit associator
morphisms. -/
theorem pentagon_aux (W X Y Z : HodgeFamily.{u}) :
    tensorHom (associatorHom W X Y) (𝟙 Z) ≫
        associatorHom W (tensorObj X Y) Z ≫
          tensorHom (𝟙 W) (associatorHom X Y Z) =
      associatorHom (tensorObj W X) Y Z ≫
        associatorHom W X (tensorObj Y Z) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_left_left_ext X Y Z W (fun q r p w x y z => ?_)
  show (tensorHom (𝟙 W) (associatorHom X Y Z) n).toLinearMap
      ((associatorHom W (tensorObj X Y) Z n).toLinearMap
        ((tensorHom (associatorHom W X Y) (𝟙 Z) n).toLinearMap
          (DirectSum.lof ℚ (ConvIndex n)
            (convCarrier (tensorObj (tensorObj W X) Y) Z n) q
            ((DirectSum.lof ℚ (ConvIndex q.val.1)
              (convCarrier (tensorObj W X) Y q.val.1) r
              ((DirectSum.lof ℚ (ConvIndex r.val.1)
                (convCarrier W X r.val.1) p (w ⊗ₜ[ℚ] x)) ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))) =
    (associatorHom W X (tensorObj Y Z) n).toLinearMap
      ((associatorHom (tensorObj W X) Y Z n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n)
          (convCarrier (tensorObj (tensorObj W X) Y) Z n) q
          ((DirectSum.lof ℚ (ConvIndex q.val.1)
            (convCarrier (tensorObj W X) Y q.val.1) r
            ((DirectSum.lof ℚ (ConvIndex r.val.1)
              (convCarrier W X r.val.1) p (w ⊗ₜ[ℚ] x)) ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))
  rw [tensorHom_apply_lof_tmul, associatorHom_apply, associatorHom_apply,
    associatorHom_apply, tensorHom_apply_lof_tmul, associatorHom_apply,
    associatorHom_apply]
  refine lof_cast_eq ?_ ?_
  · refine Subtype.ext (Prod.ext rfl ?_)
    show p.val.2 + r.val.2 + q.val.2 = p.val.2 + (r.val.2 + q.val.2)
    omega
  · refine heq_tmul_right
      (C := fun m => ⨁ t : ConvIndex m, convCarrier X (tensorObj Y Z) m t)
      (show p.val.2 + r.val.2 + q.val.2 = p.val.2 + (r.val.2 + q.val.2) by omega)
      _ ?_
    exact heq_lof_conv (N := convCarrier X (tensorObj Y Z))
      (show p.val.2 + r.val.2 + q.val.2 = p.val.2 + (r.val.2 + q.val.2) by omega)
      rfl HEq.rfl

end Coherence

/-! ## The triangle -/

section Triangle

/-- The triangle identity in inverse form: inserting the unit on the right
and reassociating is inserting it on the left. Both sides are explicit, so
this is a direct generator computation. -/
theorem triangle_aux (X Y : HodgeFamily.{0}) :
    tensorHom (rightUnitorInv X) (𝟙 Y) ≫ associatorHom X unitObj Y =
      tensorHom (𝟙 X) (leftUnitorInv Y) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_ext X Y (fun p x y => ?_)
  show (associatorHom X unitObj Y n).toLinearMap
      ((tensorHom (rightUnitorInv X) (𝟙 Y) n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))) =
    (tensorHom (𝟙 X) (leftUnitorInv Y) n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))
  rw [tensorHom_apply_lof_tmul, tensorHom_apply_lof_tmul,
    show ((rightUnitorInv X) p.val.1).toLinearMap x =
      DirectSum.lof ℚ (ConvIndex p.val.1) (convCarrier X unitObj p.val.1)
        (rightUnitIdx p.val.1) (x ⊗ₜ[ℚ] unitGen) from rfl,
    associatorHom_apply,
    show ((leftUnitorInv Y) p.val.2).toLinearMap y =
      DirectSum.lof ℚ (ConvIndex p.val.2) (convCarrier unitObj Y p.val.2)
        (leftUnitIdx p.val.2) (unitGen ⊗ₜ[ℚ] y) from rfl]
  refine lof_cast_eq ?_ ?_
  · exact Subtype.ext
      (Prod.ext rfl (by show (0 : ℤ) + p.val.2 = p.val.2; omega))
  · refine heq_tmul_right
      (C := fun m => ⨁ t : ConvIndex m, convCarrier unitObj Y m t)
      (show (0 : ℤ) + p.val.2 = p.val.2 by omega) x ?_
    exact heq_lof_conv (N := convCarrier unitObj Y)
      (show (0 : ℤ) + p.val.2 = p.val.2 by omega) rfl HEq.rfl

/-- The triangle identity, hom form. -/
theorem triangle_hom (X Y : HodgeFamily.{0}) :
    (associator X unitObj Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom =
      tensorHom (rightUnitor X).hom (𝟙 Y) := by
  have hc1 : tensorHom (rightUnitor X).hom (𝟙 Y) ≫
      tensorHom (rightUnitor X).inv (𝟙 Y) =
      𝟙 (tensorObj (tensorObj X unitObj) Y) := by
    rw [← tensor_comp, Iso.hom_inv_id, Category.id_comp, tensor_id]
  have hc2 : tensorHom (𝟙 X) (leftUnitor Y).inv ≫
      tensorHom (𝟙 X) (leftUnitor Y).hom = 𝟙 (tensorObj X Y) := by
    rw [← tensor_comp, Iso.inv_hom_id, Category.id_comp, tensor_id]
  have hT1 := triangle_aux X Y
  rw [← rightUnitor_inv X, ← leftUnitor_inv Y] at hT1
  calc (associator X unitObj Y).hom ≫ tensorHom (𝟙 X) (leftUnitor Y).hom
      = (tensorHom (rightUnitor X).hom (𝟙 Y) ≫
          tensorHom (rightUnitor X).inv (𝟙 Y)) ≫
          (associator X unitObj Y).hom ≫
            tensorHom (𝟙 X) (leftUnitor Y).hom := by
        rw [hc1, Category.id_comp]
    _ = tensorHom (rightUnitor X).hom (𝟙 Y) ≫
          (tensorHom (rightUnitor X).inv (𝟙 Y) ≫
            (associator X unitObj Y).hom) ≫
          tensorHom (𝟙 X) (leftUnitor Y).hom := by
        simp only [Category.assoc]
    _ = tensorHom (rightUnitor X).hom (𝟙 Y) ≫
          tensorHom (𝟙 X) (leftUnitor Y).inv ≫
            tensorHom (𝟙 X) (leftUnitor Y).hom := by
        rw [associator_hom, hT1]
    _ = tensorHom (rightUnitor X).hom (𝟙 Y) ≫ 𝟙 (tensorObj X Y) := by
        rw [hc2]
    _ = tensorHom (rightUnitor X).hom (𝟙 Y) := Category.comp_id _

end Triangle

/-! ## The bundled monoidal instance -/

section MonoidalInstance

/-- The monoidal structure data on `HodgeFamily.{0}`: convolution tensor
product, Tate unit, collapse unitors, reassociation associator. -/
noncomputable instance monoidalCategoryStruct :
    MonoidalCategoryStruct (HodgeFamily.{0}) where
  tensorObj X Y := tensorObj X Y
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom f g := tensorHom f g
  tensorUnit := unitObj
  associator X Y Z := associator X Y Z
  leftUnitor X := leftUnitor X
  rightUnitor X := rightUnitor X

/-- **The category of finitely-supported weight families of pure rational
Hodge structures is a monoidal category** under the convolution tensor
product — a bundled Mathlib instance. Together with `HodgeFamily.abelian`,
`HodgeFamily` is simultaneously abelian and monoidal. -/
noncomputable instance monoidalCategory : MonoidalCategory (HodgeFamily.{0}) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => tensor_id X Y)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ =>
      (tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ => associator_naturality f₁ f₂ f₃)
    (leftUnitor_naturality := fun f => leftUnitor_naturality f)
    (rightUnitor_naturality := fun f => rightUnitor_naturality f)
    (pentagon := fun W X Y Z => pentagon_aux W X Y Z)
    (triangle := fun X Y => triangle_hom X Y)

-- The headline coexistence, as compile-time checks: `HodgeFamily.{0}` is
-- simultaneously abelian and monoidal, as bundled Mathlib instances.
example : CategoryTheory.Abelian (HodgeFamily.{0}) := inferInstance
example : MonoidalCategory (HodgeFamily.{0}) := inferInstance

end MonoidalInstance

/-! ## The braiding

The braiding swaps the two factors of every summand and reflects the
convolution index. Both directions are explicit (`comm` is an involution),
so the braiding isomorphism needs no strictness argument, and the reverse
hexagon follows from the forward one by taking inverses. -/

section Braiding

variable (X Y Z : HodgeFamily.{u})

/-- The reflected convolution index. -/
abbrev swapIdx {n : ℤ} (p : ConvIndex n) : ConvIndex n :=
  ⟨(p.val.2, p.val.1), by
    show p.val.2 + p.val.1 = n
    have := p.property
    omega⟩

/-- The underlying linear map of the braiding: swap each summand and
reflect its index. -/
noncomputable def braidLin (n : ℤ) :
    (⨁ p : ConvIndex n, convCarrier X Y n p) →ₗ[ℚ]
      ⨁ p : ConvIndex n, convCarrier Y X n p :=
  DirectSum.toModule ℚ (ConvIndex n) _ fun p =>
    (DirectSum.lof ℚ (ConvIndex n) (convCarrier Y X n) (swapIdx p)) ∘ₗ
      (TensorProduct.comm ℚ (X.component p.val.1).carrier
        (Y.component p.val.2).carrier).toLinearMap

theorem braidLin_lof (n : ℤ) (p : ConvIndex n) (v : convCarrier X Y n p) :
    braidLin X Y n (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier Y X n) (swapIdx p)
        ((TensorProduct.comm ℚ (X.component p.val.1).carrier
          (Y.component p.val.2).carrier).toLinearMap v) := by
  show DirectSum.toModule ℚ (ConvIndex n) _ _
    (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p v) = _
  rw [DirectSum.toModule_lof]
  rfl

theorem braidLin_lof_tmul (n : ℤ) (p : ConvIndex n)
    (x : (X.component p.val.1).carrier) (y : (Y.component p.val.2).carrier) :
    braidLin X Y n
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier Y X n) (swapIdx p)
        (y ⊗ₜ[ℚ] x) := by
  rw [braidLin_lof]
  rfl

/-- The base change of the braiding on the ℂ-generators. -/
theorem braid_baseChange_lof (n : ℤ) (p : ConvIndex n)
    (w : ℂ ⊗[ℚ] convCarrier X Y n p) :
    (braidLin X Y n).baseChange ℂ
        ((directSumBaseChange (convCarrier X Y n)).symm
          (DirectSum.lof ℂ (ConvIndex n)
            (fun p => ℂ ⊗[ℚ] convCarrier X Y n p) p w)) =
      (directSumBaseChange (convCarrier Y X n)).symm
        (DirectSum.lof ℂ (ConvIndex n)
          (fun p => ℂ ⊗[ℚ] convCarrier Y X n p) (swapIdx p)
          ((TensorProduct.comm ℚ (X.component p.val.1).carrier
            (Y.component p.val.2).carrier).toLinearMap.baseChange ℂ w)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c v =>
      rw [directSumBaseChange_symm_lof_tmul, LinearMap.baseChange_tmul,
        braidLin_lof, LinearMap.baseChange_tmul,
        directSumBaseChange_symm_lof_tmul]
  | add a b ha hb =>
      simp only [map_add]
      rw [ha, hb]

theorem braidLin_maps_pieces (n : ℤ) (pq : ℤ × ℤ) :
    ((convStrTotal X Y n).H pq).map ((braidLin X Y n).baseChange ℂ) ≤
      (convStrTotal Y X n).H pq := by
  rw [convStrTotal_H X Y n pq, Submodule.map_le_iff_le_comap,
    Submodule.map_le_iff_le_comap, directSumPiece_def]
  refine iSup_le fun p => ?_
  intro v hv
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
  simp only [Submodule.mem_comap]
  rw [show (directSumBaseChange (convCarrier X Y n)).symm.toLinearMap
      (DirectSum.lof ℂ (ConvIndex n)
        (fun p => ℂ ⊗[ℚ] convCarrier X Y n p) p u) =
    (directSumBaseChange (convCarrier X Y n)).symm
      (DirectSum.lof ℂ (ConvIndex n)
        (fun p => ℂ ⊗[ℚ] convCarrier X Y n p) p u) from rfl,
    braid_baseChange_lof, convStrTotal_H Y X n pq]
  refine Submodule.mem_map.mpr ⟨_, ?_, rfl⟩
  rw [directSumPiece_def]
  refine (le_iSup (fun p' => ((convStr Y X n p').H pq).map
      (DirectSum.lof ℂ (ConvIndex n)
        (fun p' => ℂ ⊗[ℚ] convCarrier Y X n p') p')) (swapIdx p))
    (Submodule.mem_map_of_mem ?_)
  show (TensorProduct.comm ℚ (X.component p.val.1).carrier
      (Y.component p.val.2).carrier).toLinearMap.baseChange ℂ u ∈
    tensorPiece (Y.component p.val.2).str (X.component p.val.1).str pq
  rw [← map_baseChange_comm_tensorPiece (X.component p.val.1).str
    (Y.component p.val.2).str pq]
  exact Submodule.mem_map_of_mem hu

/-- The weight-`n` component of the braiding, as a morphism of Hodge
structures. -/
noncomputable def braidingHomAux (n : ℤ) :
    HodgeHom (convStrTotal X Y n) (convStrTotal Y X n) where
  toLinearMap := braidLin X Y n
  maps_pieces := fun pq => braidLin_maps_pieces X Y n pq

/-- The braiding as a morphism of families. -/
noncomputable def braidingHom : tensorObj X Y ⟶ tensorObj Y X :=
  fun n => braidingHomAux X Y n

theorem braidingHom_apply_lof_tmul (n : ℤ) (p : ConvIndex n)
    (x : (X.component p.val.1).carrier) (y : (Y.component p.val.2).carrier) :
    (braidingHom X Y n).toLinearMap
        (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)) =
      DirectSum.lof ℚ (ConvIndex n) (convCarrier Y X n) (swapIdx p)
        (y ⊗ₜ[ℚ] x) :=
  braidLin_lof_tmul X Y n p x y

/-- The braiding is involutive. -/
theorem braid_braid : braidingHom X Y ≫ braidingHom Y X = 𝟙 (tensorObj X Y) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_ext X Y (fun p x y => ?_)
  show (braidingHom Y X n).toLinearMap ((braidingHom X Y n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))) =
    DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)
  rw [braidingHom_apply_lof_tmul, braidingHom_apply_lof_tmul]

/-- **The braiding isomorphism** `X ⊗ Y ≅ Y ⊗ X`: both directions are
explicit. -/
noncomputable def braiding : tensorObj X Y ≅ tensorObj Y X where
  hom := braidingHom X Y
  inv := braidingHom Y X
  hom_inv_id := braid_braid X Y
  inv_hom_id := braid_braid Y X

@[simp] theorem braiding_hom : (braiding X Y).hom = braidingHom X Y := rfl

@[simp] theorem braiding_inv : (braiding X Y).inv = braidingHom Y X := rfl

end Braiding

/-! ## Naturality and the hexagons -/

section BraidingCoherence

variable {X Y Z : HodgeFamily.{u}}

theorem braiding_naturality_right (X : HodgeFamily.{u}) (f : Y ⟶ Z) :
    tensorHom (𝟙 X) f ≫ braidingHom X Z = braidingHom X Y ≫ tensorHom f (𝟙 X) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_ext X Y (fun p x y => ?_)
  show (braidingHom X Z n).toLinearMap ((tensorHom (𝟙 X) f n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y))) =
    (tensorHom f (𝟙 X) n).toLinearMap ((braidingHom X Y n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Y n) p (x ⊗ₜ[ℚ] y)))
  rw [tensorHom_apply_lof_tmul, braidingHom_apply_lof_tmul,
    braidingHom_apply_lof_tmul, tensorHom_apply_lof_tmul]

theorem braiding_naturality_left (f : X ⟶ Y) (Z : HodgeFamily.{u}) :
    tensorHom f (𝟙 Z) ≫ braidingHom Y Z = braidingHom X Z ≫ tensorHom (𝟙 Z) f := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_ext X Z (fun p x z => ?_)
  show (braidingHom Y Z n).toLinearMap ((tensorHom f (𝟙 Z) n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Z n) p (x ⊗ₜ[ℚ] z))) =
    (tensorHom (𝟙 Z) f n).toLinearMap ((braidingHom X Z n).toLinearMap
      (DirectSum.lof ℚ (ConvIndex n) (convCarrier X Z n) p (x ⊗ₜ[ℚ] z)))
  rw [tensorHom_apply_lof_tmul, braidingHom_apply_lof_tmul,
    braidingHom_apply_lof_tmul, tensorHom_apply_lof_tmul]

/-- The forward hexagon, with the explicit morphisms. -/
theorem hexagon_forward_aux (X Y Z : HodgeFamily.{u}) :
    associatorHom X Y Z ≫ braidingHom X (tensorObj Y Z) ≫ associatorHom Y Z X =
      tensorHom (braidingHom X Y) (𝟙 Z) ≫ associatorHom Y X Z ≫
        tensorHom (𝟙 Y) (braidingHom X Z) := by
  refine hom_ext fun n => ?_
  refine HodgeStructCat.hom_ext ?_
  refine tensor_left_ext X Y Z (fun q r x y z => ?_)
  show (associatorHom Y Z X n).toLinearMap
      ((braidingHom X (tensorObj Y Z) n).toLinearMap
        ((associatorHom X Y Z n).toLinearMap
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
            ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
              (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z)))) =
    (tensorHom (𝟙 Y) (braidingHom X Z) n).toLinearMap
      ((associatorHom Y X Z n).toLinearMap
        ((tensorHom (braidingHom X Y) (𝟙 Z) n).toLinearMap
          (DirectSum.lof ℚ (ConvIndex n) (convCarrier (tensorObj X Y) Z n) q
            ((DirectSum.lof ℚ (ConvIndex q.val.1) (convCarrier X Y q.val.1) r
              (x ⊗ₜ[ℚ] y)) ⊗ₜ[ℚ] z))))
  rw [associatorHom_apply, braidingHom_apply_lof_tmul, associatorHom_apply,
    tensorHom_apply_lof_tmul, braidingHom_apply_lof_tmul, associatorHom_apply,
    tensorHom_apply_lof_tmul, braidingHom_apply_lof_tmul]
  refine lof_cast_eq ?_ ?_
  · refine Subtype.ext (Prod.ext rfl ?_)
    show q.val.2 + r.val.1 = r.val.1 + q.val.2
    omega
  · refine heq_tmul_right
      (C := fun m => ⨁ t : ConvIndex m, convCarrier Z X m t)
      (show q.val.2 + r.val.1 = r.val.1 + q.val.2 by omega) y ?_
    exact heq_lof_conv (N := convCarrier Z X)
      (show q.val.2 + r.val.1 = r.val.1 + q.val.2 by omega) rfl HEq.rfl

end BraidingCoherence

/-! ## The braided and symmetric instances -/

section BraidedInstance

/-- **The braided structure on `HodgeFamily.{0}`.** The reverse hexagon is
the inverse of the forward hexagon for the reflected triple — legitimate
because our braiding is explicitly involutive. -/
noncomputable instance braidedCategory : BraidedCategory (HodgeFamily.{0}) where
  braiding X Y := braiding X Y
  braiding_naturality_right := fun X {Y Z} f => braiding_naturality_right X f
  braiding_naturality_left := fun {X Y} f Z => braiding_naturality_left f Z
  hexagon_forward X Y Z := by
    have h := hexagon_forward_aux X Y Z
    show (associator X Y Z).hom ≫ braidingHom X (tensorObj Y Z) ≫
        (associator Y Z X).hom =
      tensorHom (braidingHom X Y) (𝟙 Z) ≫ (associator Y X Z).hom ≫
        tensorHom (𝟙 Y) (braidingHom X Z)
    rw [associator_hom, associator_hom, associator_hom]
    exact h
  hexagon_reverse X Y Z := by
    -- Take inverses of the forward hexagon for the triple `(Z, X, Y)`.
    have hiso :
        ((associator Z X Y) ≪≫ (braiding Z (tensorObj X Y)) ≪≫
            (associator X Y Z)) =
          ((⟨tensorHom (braidingHom Z X) (𝟙 Y), tensorHom (braidingHom X Z) (𝟙 Y),
              by rw [← tensor_comp, braid_braid, Category.id_comp, tensor_id],
              by rw [← tensor_comp, braid_braid, Category.id_comp, tensor_id]⟩ :
              tensorObj (tensorObj Z X) Y ≅ tensorObj (tensorObj X Z) Y) ≪≫
            (associator X Z Y) ≪≫
            (⟨tensorHom (𝟙 X) (braidingHom Z Y), tensorHom (𝟙 X) (braidingHom Y Z),
              by rw [← tensor_comp, braid_braid, Category.comp_id, tensor_id],
              by rw [← tensor_comp, braid_braid, Category.comp_id, tensor_id]⟩ :
              tensorObj X (tensorObj Z Y) ≅ tensorObj X (tensorObj Y Z))) := by
      refine Iso.ext ?_
      show (associator Z X Y).hom ≫ braidingHom Z (tensorObj X Y) ≫
          (associator X Y Z).hom =
        tensorHom (braidingHom Z X) (𝟙 Y) ≫ (associator X Z Y).hom ≫
          tensorHom (𝟙 X) (braidingHom Z Y)
      rw [associator_hom, associator_hom, associator_hom]
      exact hexagon_forward_aux Z X Y
    have h2 := congrArg (fun I => I.symm.hom) hiso
    simp only [Iso.trans_symm, Iso.trans_hom, Iso.symm_hom, Iso.trans_assoc,
      braiding_inv] at h2
    show (associator X Y Z).inv ≫ braidingHom (tensorObj X Y) Z ≫
        (associator Z X Y).inv =
      tensorHom (𝟙 X) (braidingHom Y Z) ≫ (associator X Z Y).inv ≫
        tensorHom (braidingHom X Z) (𝟙 Y)
    simpa only [Category.assoc] using h2

/-- **The symmetric structure on `HodgeFamily.{0}`**: the braiding is
involutive. -/
noncomputable instance symmetricCategory : SymmetricCategory (HodgeFamily.{0}) where
  symmetry X Y := by
    show braidingHom X Y ≫ braidingHom Y X = 𝟙 (tensorObj X Y)
    exact braid_braid X Y

end BraidedInstance

end HodgeFamily

#check @HodgeFamily.tensorObj
#check @HodgeFamily.tensorHom
#check @HodgeFamily.tensor_id
#check @HodgeFamily.tensor_comp
#check @HodgeFamily.unitObj
#check @HodgeFamily.leftUnitor
#check @HodgeFamily.rightUnitor
#check @HodgeFamily.associator
#check @HodgeFamily.pentagon_aux
#check @HodgeFamily.triangle_hom
#check @HodgeFamily.monoidalCategory
#check @HodgeFamily.braiding
#check @HodgeFamily.braidedCategory
#check @HodgeFamily.symmetricCategory

end HodgePilot
