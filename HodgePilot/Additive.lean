import HodgePilot.Tensor
import HodgePilot.CategoryInstance

/-! # Additive structure on morphisms of Hodge structures

This file provides the additive half of the abelian layer:

* an `AddCommGroup` structure on `HodgeHom hV hW` for two weight-`n`
  structures (the pieces are submodules, hence closed under `0`, `+`, `-`);
* additivity of composition in each argument, and a
  `CategoryTheory.Preadditive` instance for `HodgeStructCat n`;
* the binary direct sum `QHodgeStructure.prod` of two weight-`n` Hodge
  structures, realized on `V × W` by pulling back the products of the pieces
  along the base-change equivalence `ℂ ⊗[ℚ] (V × W) ≃ (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W)`
  (`TensorProduct.prodRight`);
* `inl`/`inr`/`fst`/`snd` as morphisms of Hodge structures, with the four
  biproduct identities.

The general internality transport (an internal decomposition on each factor
gives an internal decomposition of the product by `Submodule.prod` of the
pieces) is proved as standalone lemmas `iSupIndep_prod`, `iSup_prod_eq_top`,
`isInternal_prod` — upstream candidates in the spirit of
`biSup_inf_biSup_le_of_iSupIndep`. -/

open scoped TensorProduct

open CategoryTheory

noncomputable section

namespace HodgePilot

/-! ## The additive group of Hodge morphisms -/

variable {n : ℤ} {V W U : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]

namespace HodgeHom

variable {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}
  {hU : QHodgeStructure n U}

/-- Hodge morphisms are determined by their underlying linear maps (the
`maps_pieces` field is a `Prop`). Unlike `HodgeStructCat.hodgeHom_ext`, this
version places no universe constraint on the two carriers. -/
theorem ext {f g : HodgeHom hV hW} (h : f.toLinearMap = g.toLinearMap) :
    f = g := by
  cases f; cases g; cases h; rfl

/-- The zero morphism of Hodge structures. -/
instance instZero : Zero (HodgeHom hV hW) :=
  ⟨{ toLinearMap := 0
     maps_pieces := fun pq => by
       rw [LinearMap.baseChange_zero, Submodule.map_zero]
       exact bot_le }⟩

@[simp] theorem zero_toLinearMap : (0 : HodgeHom hV hW).toLinearMap = 0 := rfl

/-- Pointwise addition of morphisms of Hodge structures: each piece is a
submodule, hence closed under addition. -/
instance instAdd : Add (HodgeHom hV hW) :=
  ⟨fun f g =>
    { toLinearMap := f.toLinearMap + g.toLinearMap
      maps_pieces := fun pq => by
        rw [LinearMap.baseChange_add]
        rintro - ⟨x, hx, rfl⟩
        simp only [LinearMap.add_apply]
        exact (hW.H pq).add_mem
          (f.maps_pieces pq (Submodule.mem_map_of_mem hx))
          (g.maps_pieces pq (Submodule.mem_map_of_mem hx)) }⟩

@[simp] theorem add_toLinearMap (f g : HodgeHom hV hW) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

/-- Pointwise negation of morphisms of Hodge structures. -/
instance instNeg : Neg (HodgeHom hV hW) :=
  ⟨fun f =>
    { toLinearMap := -f.toLinearMap
      maps_pieces := fun pq => by
        rw [LinearMap.baseChange_neg, Submodule.map_neg]
        exact f.maps_pieces pq }⟩

@[simp] theorem neg_toLinearMap (f : HodgeHom hV hW) :
    (-f).toLinearMap = -f.toLinearMap := rfl

/-- Morphisms of Hodge structures between two fixed weight-`n` structures form
an additive abelian group under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (HodgeHom hV hW) where
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-! ### Composition is additive in each argument -/

theorem comp_add (g : HodgeHom hW hU) (f f' : HodgeHom hV hW) :
    g.comp (f + f') = g.comp f + g.comp f' :=
  ext (LinearMap.comp_add _ _ _)

theorem add_comp (g g' : HodgeHom hW hU) (f : HodgeHom hV hW) :
    (g + g').comp f = g.comp f + g'.comp f :=
  ext (LinearMap.add_comp _ _ _)

@[simp] theorem comp_zero (g : HodgeHom hW hU) :
    g.comp (0 : HodgeHom hV hW) = 0 :=
  ext (LinearMap.comp_zero _)

@[simp] theorem zero_comp (f : HodgeHom hV hW) :
    (0 : HodgeHom hW hU).comp f = 0 :=
  ext (LinearMap.zero_comp _)

end HodgeHom

/-! ## The preadditive category structure -/

universe u

namespace HodgeStructCat

variable {n : ℤ}

/-- `HodgeStructCat n` is a preadditive category: hom-sets are the additive
groups of `HodgeHom`s, and composition is bilinear. -/
instance preadditive : Preadditive (HodgeStructCat.{u} n) where
  homGroup P Q := inferInstanceAs (AddCommGroup (HodgeHom P.str Q.str))
  add_comp _ _ _ f f' g := HodgeHom.comp_add g f f'
  comp_add _ _ _ f g g' := HodgeHom.add_comp g g' f

@[simp] theorem add_toLinearMap {X Y : HodgeStructCat.{u} n} (f g : X ⟶ Y) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] theorem zero_toLinearMap' (X Y : HodgeStructCat.{u} n) :
    (0 : X ⟶ Y).toLinearMap = 0 := rfl

@[simp] theorem neg_toLinearMap {X Y : HodgeStructCat.{u} n} (f : X ⟶ Y) :
    (-f).toLinearMap = -f.toLinearMap := rfl

end HodgeStructCat

/-! ## Internal direct sums of products

General transport lemmas: an internal decomposition on each factor of a
product module gives an internal decomposition of the product by
`Submodule.prod` of the pieces. Stated over an arbitrary `Ring R`; upstream
candidates. -/

section InternalProd

variable {R : Type*} [Ring R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {ι : Type*}

/-- Independence of the products of two independent families of submodules. -/
theorem iSupIndep_prod {A : ι → Submodule R M} {B : ι → Submodule R N}
    (hA : iSupIndep A) (hB : iSupIndep B) :
    iSupIndep fun i => (A i).prod (B i) := by
  intro i
  have hle : (⨆ (j) (_ : j ≠ i), (A j).prod (B j)) ≤
      (⨆ (j) (_ : j ≠ i), A j).prod (⨆ (j) (_ : j ≠ i), B j) :=
    iSup₂_le fun j hj => Submodule.prod_mono
      (le_iSup₂ (f := fun j (_ : j ≠ i) => A j) j hj)
      (le_iSup₂ (f := fun j (_ : j ≠ i) => B j) j hj)
  have hdisj : Disjoint ((A i).prod (B i))
      ((⨆ (j) (_ : j ≠ i), A j).prod (⨆ (j) (_ : j ≠ i), B j)) := by
    rw [disjoint_iff, Submodule.prod_inf_prod, disjoint_iff.mp (hA i),
      disjoint_iff.mp (hB i), Submodule.prod_bot]
  exact hdisj.mono_right hle

/-- If two families of submodules each span their ambient module, then the
products of the members span the product module. -/
theorem iSup_prod_eq_top {A : ι → Submodule R M} {B : ι → Submodule R N}
    (hA : (⨆ i, A i) = ⊤) (hB : (⨆ i, B i) = ⊤) :
    (⨆ i, (A i).prod (B i)) = ⊤ := by
  have h1 : (Submodule.prod (⨆ i, A i) (⨆ i, B i)) ≤
      ⨆ i, (A i).prod (B i) := by
    rw [LinearMap.prod_eq_sup_map, Submodule.map_iSup, Submodule.map_iSup]
    refine sup_le (iSup_le fun i => ?_) (iSup_le fun i => ?_)
    · rw [Submodule.map_inl]
      exact le_trans (Submodule.prod_mono le_rfl bot_le)
        (le_iSup (fun i => (A i).prod (B i)) i)
    · rw [Submodule.map_inr]
      exact le_trans (Submodule.prod_mono bot_le le_rfl)
        (le_iSup (fun i => (A i).prod (B i)) i)
  rw [eq_top_iff]
  calc (⊤ : Submodule R (M × N))
      = Submodule.prod (⊤ : Submodule R M) (⊤ : Submodule R N) :=
        Submodule.prod_top.symm
    _ = Submodule.prod (⨆ i, A i) (⨆ i, B i) := by rw [hA, hB]
    _ ≤ ⨆ i, (A i).prod (B i) := h1

/-- **Internality of products**: internal direct-sum decompositions of `M` and
`N` indexed by the same type combine to an internal decomposition of `M × N`
whose pieces are the `Submodule.prod`s of the original pieces. -/
theorem isInternal_prod [DecidableEq ι] {A : ι → Submodule R M}
    {B : ι → Submodule R N} (hA : DirectSum.IsInternal A)
    (hB : DirectSum.IsInternal B) :
    DirectSum.IsInternal fun i => (A i).prod (B i) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_prod hA.submodule_iSupIndep hB.submodule_iSupIndep)
    (iSup_prod_eq_top hA.submodule_iSup_eq_top hB.submodule_iSup_eq_top)

end InternalProd

/-! ## The base-change equivalence for products

`ℂ ⊗[ℚ] (V × W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W)` (Mathlib's
`TensorProduct.prodRight`), and its compatibility with conjugation `σ`. -/

section ProdBaseChange

variable (V W : Type*) [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- The base-change equivalence for a binary product:
`ℂ ⊗[ℚ] (V × W) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W)`. -/
def prodBaseChange : (ℂ ⊗[ℚ] (V × W)) ≃ₗ[ℂ] (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W) :=
  TensorProduct.prodRight ℚ ℂ ℂ V W

theorem prodBaseChange_tmul (c : ℂ) (p : V × W) :
    prodBaseChange V W (c ⊗ₜ[ℚ] p) = (c ⊗ₜ[ℚ] p.1, c ⊗ₜ[ℚ] p.2) := rfl

/-- `_pair` variant with explicit components (literal pairs leave unreduced
projections otherwise). -/
@[simp] theorem prodBaseChange_tmul_pair (c : ℂ) (v : V) (w : W) :
    prodBaseChange V W (c ⊗ₜ[ℚ] (v, w)) = (c ⊗ₜ[ℚ] v, c ⊗ₜ[ℚ] w) := rfl

@[simp] theorem prodBaseChange_symm_tmul (c : ℂ) (v : V) (w : W) :
    (prodBaseChange V W).symm (c ⊗ₜ[ℚ] v, c ⊗ₜ[ℚ] w) = c ⊗ₜ[ℚ] (v, w) :=
  TensorProduct.prodRight_symm_tmul ℚ ℂ ℂ V W c v w

/-- Naturality of conjugation with respect to the product base-change
equivalence: `σ` on `ℂ ⊗[ℚ] (V × W)` corresponds to `σ × σ` on the product.
Same double-induction pattern as `sigmaQR_tensorEquiv`. -/
theorem prodBaseChange_sigmaQR (x : ℂ ⊗[ℚ] (V × W)) :
    prodBaseChange V W (sigmaQR (V × W) x) =
      LinearMap.prodMap (sigmaQR V) (sigmaQR W) (prodBaseChange V W x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul c p =>
      simp only [sigmaQR_tmul, prodBaseChange_tmul, LinearMap.prodMap_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The `symm` form of `prodBaseChange_sigmaQR`. -/
theorem sigmaQR_prodBaseChange_symm (y : (ℂ ⊗[ℚ] V) × (ℂ ⊗[ℚ] W)) :
    sigmaQR (V × W) ((prodBaseChange V W).symm y) =
      (prodBaseChange V W).symm (sigmaQR V y.1, sigmaQR W y.2) := by
  apply (prodBaseChange V W).injective
  rw [prodBaseChange_sigmaQR, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply]

/-- Conjugation carries the pullback of `P × Q` along `prodBaseChange` to the
pullback of `σ(P) × σ(Q)`. This is the piece-level conjugation transport for
the direct sum. -/
theorem map_sigma_prodPiece (P : Submodule ℂ (ℂ ⊗[ℚ] V))
    (Q : Submodule ℂ (ℂ ⊗[ℚ] W)) :
    ((P.prod Q).map (prodBaseChange V W).symm.toLinearMap).map
        (sigmaQ (V × W)) =
      ((P.map (sigmaQ V)).prod (Q.map (sigmaQ W))).map
        (prodBaseChange V W).symm.toLinearMap := by
  ext x
  constructor
  · rintro ⟨-, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨(sigmaQR V s.1, sigmaQR W s.2),
      ⟨Submodule.mem_map_of_mem hs.1, Submodule.mem_map_of_mem hs.2⟩,
      (sigmaQR_prodBaseChange_symm V W s).symm⟩
  · rintro ⟨⟨t1, t2⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, rfl⟩
    exact ⟨(prodBaseChange V W).symm (a, b),
      ⟨(a, b), Submodule.mem_prod.mpr ⟨ha, hb⟩, rfl⟩,
      sigmaQR_prodBaseChange_symm V W (a, b)⟩

end ProdBaseChange

/-! ## The binary direct sum of Hodge structures -/

section DirectSumHodge

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- The binary direct sum of two pure rational Hodge structures of weight `n`,
realized on `V × W`: the `(p,q)`-piece is the product of the two `(p,q)`-pieces,
pulled back along the base-change equivalence `prodBaseChange`. -/
def QHodgeStructure.prod (M : QHodgeStructure n V) (K : QHodgeStructure n W) :
    QHodgeStructure n (V × W) where
  H pq := ((M.H pq).prod (K.H pq)).map (prodBaseChange V W).symm.toLinearMap
  supported pq hpq := by
    rw [M.supported pq hpq, K.supported pq hpq, Submodule.prod_bot,
      Submodule.map_bot]
  isInternal :=
    (isInternal_prod M.isInternal K.isInternal).mapEquiv (prodBaseChange V W).symm
  conj_symm p q := by
    rw [map_sigma_prodPiece, M.conj_symm p q, K.conj_symm p q]

theorem QHodgeStructure.prod_H (M : QHodgeStructure n V)
    (K : QHodgeStructure n W) (pq : ℤ × ℤ) :
    (M.prod K).H pq =
      ((M.H pq).prod (K.H pq)).map (prodBaseChange V W).symm.toLinearMap :=
  rfl

/-! ### The four structural maps under base change -/

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
theorem prodBaseChange_baseChange_inl (x : ℂ ⊗[ℚ] V) :
    prodBaseChange V W ((LinearMap.inl ℚ V W).baseChange ℂ x) = (x, 0) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul c v =>
      rw [LinearMap.baseChange_tmul, LinearMap.inl_apply,
        prodBaseChange_tmul_pair, TensorProduct.tmul_zero]
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      exact Prod.ext rfl (add_zero (0 : ℂ ⊗[ℚ] W))

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
theorem prodBaseChange_baseChange_inr (y : ℂ ⊗[ℚ] W) :
    prodBaseChange V W ((LinearMap.inr ℚ V W).baseChange ℂ y) = (0, y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul c w =>
      rw [LinearMap.baseChange_tmul, LinearMap.inr_apply,
        prodBaseChange_tmul_pair, TensorProduct.tmul_zero]
  | add x y hx hy =>
      rw [map_add, map_add, hx, hy]
      exact Prod.ext (add_zero (0 : ℂ ⊗[ℚ] V)) rfl

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
theorem baseChange_fst (z : ℂ ⊗[ℚ] (V × W)) :
    (LinearMap.fst ℚ V W).baseChange ℂ z = (prodBaseChange V W z).1 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul c p => rw [LinearMap.baseChange_tmul, LinearMap.fst_apply,
      prodBaseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.fst_add]

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
theorem baseChange_snd (z : ℂ ⊗[ℚ] (V × W)) :
    (LinearMap.snd ℚ V W).baseChange ℂ z = (prodBaseChange V W z).2 := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul c p => rw [LinearMap.baseChange_tmul, LinearMap.snd_apply,
      prodBaseChange_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, Prod.snd_add]

/-! ### `inl`/`inr`/`fst`/`snd` as morphisms of Hodge structures -/

namespace QHodgeStructure

variable (M : QHodgeStructure n V) (K : QHodgeStructure n W)

/-- The first inclusion `V → V × W` as a morphism of Hodge structures. -/
def inlHom : HodgeHom M (M.prod K) where
  toLinearMap := LinearMap.inl ℚ V W
  maps_pieces pq := by
    rintro - ⟨x, hx, rfl⟩
    exact ⟨(x, 0), Submodule.mem_prod.mpr ⟨hx, (K.H pq).zero_mem⟩,
      ((prodBaseChange V W).symm_apply_eq).mpr
        (prodBaseChange_baseChange_inl x).symm⟩

/-- The second inclusion `W → V × W` as a morphism of Hodge structures. -/
def inrHom : HodgeHom K (M.prod K) where
  toLinearMap := LinearMap.inr ℚ V W
  maps_pieces pq := by
    rintro - ⟨y, hy, rfl⟩
    exact ⟨(0, y), Submodule.mem_prod.mpr ⟨(M.H pq).zero_mem, hy⟩,
      ((prodBaseChange V W).symm_apply_eq).mpr
        (prodBaseChange_baseChange_inr y).symm⟩

/-- The first projection `V × W → V` as a morphism of Hodge structures. -/
def fstHom : HodgeHom (M.prod K) M where
  toLinearMap := LinearMap.fst ℚ V W
  maps_pieces pq := by
    rintro - ⟨-, ⟨s, hs, rfl⟩, rfl⟩
    have h1 : (LinearMap.fst ℚ V W).baseChange ℂ
        ((prodBaseChange V W).symm.toLinearMap s) = s.1 := by
      rw [baseChange_fst]
      exact congrArg Prod.fst ((prodBaseChange V W).apply_symm_apply s)
    rw [h1]
    exact hs.1

/-- The second projection `V × W → W` as a morphism of Hodge structures. -/
def sndHom : HodgeHom (M.prod K) K where
  toLinearMap := LinearMap.snd ℚ V W
  maps_pieces pq := by
    rintro - ⟨-, ⟨s, hs, rfl⟩, rfl⟩
    have h2 : (LinearMap.snd ℚ V W).baseChange ℂ
        ((prodBaseChange V W).symm.toLinearMap s) = s.2 := by
      rw [baseChange_snd]
      exact congrArg Prod.snd ((prodBaseChange V W).apply_symm_apply s)
    rw [h2]
    exact hs.2

@[simp] theorem inlHom_toLinearMap :
    (M.inlHom K).toLinearMap = LinearMap.inl ℚ V W := rfl

@[simp] theorem inrHom_toLinearMap :
    (M.inrHom K).toLinearMap = LinearMap.inr ℚ V W := rfl

@[simp] theorem fstHom_toLinearMap :
    (M.fstHom K).toLinearMap = LinearMap.fst ℚ V W := rfl

@[simp] theorem sndHom_toLinearMap :
    (M.sndHom K).toLinearMap = LinearMap.snd ℚ V W := rfl

/-! ### The biproduct identities -/

@[simp] theorem fstHom_comp_inlHom :
    (M.fstHom K).comp (M.inlHom K) = HodgeHom.id M :=
  HodgeHom.ext rfl

@[simp] theorem sndHom_comp_inrHom :
    (M.sndHom K).comp (M.inrHom K) = HodgeHom.id K :=
  HodgeHom.ext rfl

@[simp] theorem fstHom_comp_inrHom :
    (M.fstHom K).comp (M.inrHom K) = 0 :=
  HodgeHom.ext rfl

@[simp] theorem sndHom_comp_inlHom :
    (M.sndHom K).comp (M.inlHom K) = 0 :=
  HodgeHom.ext rfl

theorem inlHom_fstHom_add_inrHom_sndHom :
    (M.inlHom K).comp (M.fstHom K) + (M.inrHom K).comp (M.sndHom K) =
      HodgeHom.id (M.prod K) :=
  HodgeHom.ext (LinearMap.ext fun x =>
    Prod.ext (by simp) (by simp))

end QHodgeStructure

end DirectSumHodge

/-! ## The zero object -/

section ZeroObject

/-- The zero Hodge structure of weight `n`, on the zero ℚ-vector space `PUnit`:
every piece is `⊥` (equivalently `⊤`: the ambient complexification is a
singleton). -/
def QHodgeStructure.zero (n : ℤ) : QHodgeStructure n PUnit where
  H _ := ⊥
  supported _ _ := rfl
  isInternal := by
    refine isInternal_of_eq_bot (i₀ := ((0 : ℤ), (0 : ℤ)))
      (fun _ _ => rfl) ?_
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem ⊥
  conj_symm _ _ := Submodule.map_bot _

instance instModuleFinitePUnit : Module.Finite ℚ PUnit :=
  Module.Finite.of_surjective (0 : ℚ →ₗ[ℚ] PUnit)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)

namespace HodgeStructCat

variable {n : ℤ}

/-- The zero object of `HodgeStructCat n`. -/
def zeroObj (n : ℤ) : HodgeStructCat.{u} n :=
  HodgeStructCat.of PUnit (QHodgeStructure.zero n)

theorem isZero_zeroObj (n : ℤ) : Limits.IsZero (zeroObj.{u} n) := by
  haveI hsub : Subsingleton (zeroObj.{u} n).carrier :=
    inferInstanceAs (Subsingleton PUnit)
  constructor
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    apply hom_ext
    refine LinearMap.ext fun x => ?_
    rw [Subsingleton.elim x 0]
    simp
  · intro Y
    refine ⟨⟨0⟩, fun f => ?_⟩
    apply hom_ext
    exact LinearMap.ext fun x => Subsingleton.elim _ _

instance hasZeroObject : Limits.HasZeroObject (HodgeStructCat.{u} n) :=
  ⟨zeroObj n, isZero_zeroObj n⟩

end HodgeStructCat

end ZeroObject

/-! ## Binary biproducts -/

section Biproducts

namespace HodgeStructCat

variable {n : ℤ}

/-- The binary bicone on `X Y : HodgeStructCat n` built from the direct sum
`X.str.prod Y.str` and the four structural Hodge morphisms. -/
def binaryBicone (X Y : HodgeStructCat.{u} n) : Limits.BinaryBicone X Y where
  pt := HodgeStructCat.of (X.carrier × Y.carrier) (X.str.prod Y.str)
  fst := X.str.fstHom Y.str
  snd := X.str.sndHom Y.str
  inl := X.str.inlHom Y.str
  inr := X.str.inrHom Y.str
  inl_fst := X.str.fstHom_comp_inlHom Y.str
  inl_snd := X.str.sndHom_comp_inlHom Y.str
  inr_fst := X.str.fstHom_comp_inrHom Y.str
  inr_snd := X.str.sndHom_comp_inrHom Y.str

/-- `HodgeStructCat n` has binary biproducts, realized on products of the
underlying vector spaces. -/
instance hasBinaryBiproducts :
    Limits.HasBinaryBiproducts (HodgeStructCat.{u} n) where
  has_binary_biproduct X Y :=
    Limits.hasBinaryBiproduct_of_total (binaryBicone X Y)
      (X.str.inlHom_fstHom_add_inrHom_sndHom Y.str)

end HodgeStructCat

end Biproducts

end HodgePilot
