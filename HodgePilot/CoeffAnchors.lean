import HodgePilot.CoeffGroupScheme
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Bialgebra.Equiv

/-! # Anchor computations for the coefficient Hopf algebra

Track B stage B6 of the reconstruction campaign
(`reconstruction_design_memo.md` §6 Stage 7, the anchor list; substrate in
`CoeffCoalgebra.lean`/`CoeffHopf.lean`/`CoeffAntipode.lean`/
`CoeffGroupScheme.lean`). Two anchor computations for the coefficient Hopf
algebra of the tensor-word diagram:

* **The unit object** (the weight-0 unit `𝟙`, the Tate structure `ℚ(0)`):
  every tensor word of the unit object is isomorphic to the empty word
  (`unitWordIso`), so every matrix coefficient collapses to a rational
  multiple of the unit (`matrixCoeff_unitWord`, through the empty-word
  collapse `matrixCoeff_emptyWord`, which is generic in `V`). Consequently
  **the coefficient Hopf algebra of the unit object is computed: it is `ℚ`**
  — `unitCoeffAlgEquiv : mtCoalgebra 𝟙 ≃ₐ[ℚ] ℚ` (the counit is the
  equivalence, the algebra unit its inverse), upgraded to a bialgebra
  equivalence `unitCoeffBialgEquiv : mtCoalgebra 𝟙 ≃ₐc[ℚ] ℚ`, with the
  antipode the identity (`unit_antipode_apply`) — **and its group of points
  is identified as the trivial group**: for every commutative `ℚ`-algebra
  `B` the convolution group `CoeffPoints 𝟙 B` is a `Unique` type
  (`coeffPoints_unit_eq_one`), and the Hom-groups of the associated group
  scheme `coeffGroupScheme 𝟙` are subsingletons
  (`unitCoeffGroupScheme_points_subsingleton`).

* **The multiplicative anchor** (the target isomorphism class for the Tate
  anchors, per the memo: `LaurentPolynomial.instHopfAlgebra`): for the pin's
  Laurent Hopf algebra `LaurentPolynomial R` — the coordinate ring of `𝔾ₘ`
  in the pin's own words — **the group of points is identified as the unit
  group**: the convolution group of algebra maps
  `LaurentPolynomial R →ₐ[R] B` is isomorphic to `Bˣ`
  (`laurentPointsUnitsEquiv`, generic over commutative `R` and `B`; a point
  is determined by its value on `T 1`, that value is a unit, and convolution
  multiplies these values because `T 1` is group-like: `comul_T`). The
  packaging mirrors `CoeffGroupScheme.lean`: `gmGroupScheme :
  Grp (CommAlgCat ℚ)ᵒᵖ` — the affine group scheme of the Laurent Hopf
  algebra in the group-object spelling — with
  `gmPointsMulEquiv : (op (CommAlgCat.of ℚ B) ⟶ gmGroupScheme.X) ≃* Bˣ` and
  the functor of points `gmPointsFunctor`.

## Staging (deliberately NOT claimed here)

Identifying the coefficient Hopf algebra of the word diagram of a Tate
structure `ℚ(m)`, `m ≠ 0`, against this Laurent target requires the
re-instantiation of the generic coefficient spine on the graded category
(the `HodgeFamily` fiber-functor follow-up of the memo §6 Stage 7); the
weight-0 CM-type anchor (rank-1 torus) is likewise staged later. Nothing in
this file claims Tannaka reconstruction, an equivalence of categories, a
comparison with tensor-automorphisms of the fiber functor, or any classical
group-naming for `coeffGroupScheme V` at general `V`. -/

open CategoryTheory Limits Opposite Module MonoidalCategory
  CartesianMonoidalCategory MonObj

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-- The unit object of the weight-0 category (the Tate structure `ℚ(0)`),
under a plain name — the anchor object of the first computation. (A custom
notation is deliberately avoided: `abbrev` keeps every use site reducibly
equal to `𝟙_ (HodgeStructCat.{0} 0)`.) -/
abbrev unitHodgeObj : HodgeStructCat.{0} 0 := 𝟙_ (HodgeStructCat.{0} 0)

/-! ## The empty-word collapse (generic in `V`)

The fiber of the empty word `(0, 0)` is one-dimensional, so every matrix
coefficient at the empty word is a rational multiple of `mtUnit V`. -/

section EmptyWord

variable (V : HodgeStructCat.{0} 0)

/-- **Matrix coefficients at the empty word are scalars**: the empty-word
fiber is one-dimensional (basis `wordUnitBasis`), so the matrix coefficient
of `g` against `w` at `(0, 0)` is `g w • mtUnit V`. Generic in `V`; the
engine of the unit-object anchor below. -/
theorem matrixCoeff_emptyWord
    (g : Module.Dual ℚ ((wordFiber V).obj ((0, 0) : WordCat V)))
    (w : (wordFiber V).obj ((0, 0) : WordCat V)) :
    matrixCoeff (wordFiber V) ((0, 0) : WordCat V) (g ⊗ₜ[ℚ] w) =
      g w • mtUnit V := by
  have hbd : wordUnitBasis V default = wordUnitVec V :=
    (wordMulData V).unitBasis_default
  have hbc : ∀ x, (wordUnitBasis V).coord default x = wordUnitFunc V x :=
    (wordMulData V).unitBasis_coord
  have hfv : wordUnitFunc V (wordUnitVec V) = 1 :=
    (wordMulData V).unitFunc_unitVec
  -- the vector is a multiple of the unit vector
  have hw : wordUnitFunc V w • wordUnitVec V = w := by
    have h := (wordUnitBasis V).sum_repr w
    rwa [Finset.univ_unique, Finset.sum_singleton, ← Basis.coord_apply, hbc,
      hbd] at h
  -- the functional is a multiple of the unit functional
  have hg : g = g (wordUnitVec V) • wordUnitFunc V := by
    refine Basis.ext (wordUnitBasis V) fun i => ?_
    have hi : wordUnitBasis V i = wordUnitVec V := by
      rw [show i = default from Subsingleton.elim i default, hbd]
    rw [hi, LinearMap.smul_apply, hfv, smul_eq_mul, _root_.mul_one]
  have hone : matrixCoeff (wordFiber V) ((0, 0) : WordCat V)
      (wordUnitFunc V ⊗ₜ[ℚ] wordUnitVec V) = mtUnit V := rfl
  conv_lhs => rw [hg, ← hw]
  rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, map_smul,
    hone, smul_smul]
  congr 1
  conv_rhs => rw [← hw]
  rw [map_smul, smul_eq_mul]

end EmptyWord

/-! ## Anchor 1: the unit object

Every tensor word of the unit object is isomorphic (in `HodgeStructCat 0`)
to the empty word, so the coend relations collapse the whole coefficient
Hopf algebra onto the empty-word component. -/

section UnitAnchor

/-- Tensor powers of the unit object collapse to the unit object (fixed
association, left unitors). -/
def unitPowIso : (n : ℕ) → tensorPow unitHodgeObj n ≅ unitHodgeObj
  | 0 => Iso.refl unitHodgeObj
  | n + 1 =>
      MonoidalCategory.whiskerRightIso (unitPowIso n) unitHodgeObj ≪≫ λ_ unitHodgeObj

/-- Tensor powers of the dual of the unit object collapse to the unit
object (through `dualUnitIso` and `unitPowIso`). -/
def dualUnitPowIso (n : ℕ) :
    tensorPow (HodgeStructCat.dualObj unitHodgeObj) n ≅ unitHodgeObj :=
  tensorPowIso HodgeStructCat.dualUnitIso.symm n ≪≫ unitPowIso n

/-- **Every tensor word of the unit object is isomorphic to the empty
word.** -/
def unitWordIso (p : ℕ × ℕ) : word unitHodgeObj p ≅ word unitHodgeObj (0, 0) :=
  tensorIso (unitPowIso p.1) (dualUnitPowIso p.2)

/-- **The matrix-coefficient collapse for the unit object**: every matrix
coefficient of the word diagram of `𝟙` is a rational multiple of the unit —
the coend relation along `unitWordIso` moves it to the empty word, where
`matrixCoeff_emptyWord` reads off the scalar. -/
theorem matrixCoeff_unitWord (p : WordCat unitHodgeObj)
    (f : Module.Dual ℚ ((wordFiber unitHodgeObj).obj p))
    (v : (wordFiber unitHodgeObj).obj p) :
    matrixCoeff (wordFiber unitHodgeObj) p (f ⊗ₜ[ℚ] v) = f v • mtUnit unitHodgeObj := by
  -- All steps are term-mode `congrArg`/`trans` on purpose: `rw`-style keyed
  -- matching fails on these terms, which mix the `WordCat`-object and
  -- `word`-carrier spellings of the fibers (the `InducedCategory` type
  -- synonym is opaque at the matcher's transparency; full defeq is not).
  have hcomp : (f ∘ₗ (unitWordIso p).inv.toLinearMap) ∘ₗ
      (unitWordIso p).hom.toLinearMap = f :=
    LinearMap.ext fun x =>
      congrArg f (HodgeStructCat.iso_inv_hom_apply (unitWordIso p) x)
  have key := matrixCoeff_word_naturality unitHodgeObj (unitWordIso p).hom
    (f ∘ₗ (unitWordIso p).inv.toLinearMap) v
  have hempty : matrixCoeff (wordFiber unitHodgeObj) ((0, 0) : WordCat unitHodgeObj)
      ((f ∘ₗ (unitWordIso p).inv.toLinearMap) ⊗ₜ[ℚ]
        (unitWordIso p).hom.toLinearMap v) =
      (f ∘ₗ (unitWordIso p).inv.toLinearMap)
        ((unitWordIso p).hom.toLinearMap v) • mtUnit unitHodgeObj :=
    matrixCoeff_emptyWord unitHodgeObj _ _
  have hval : (f ∘ₗ (unitWordIso p).inv.toLinearMap)
      ((unitWordIso p).hom.toLinearMap v) = f v :=
    congrArg f (HodgeStructCat.iso_inv_hom_apply (unitWordIso p) v)
  have h1 : matrixCoeff (wordFiber unitHodgeObj) p
      (((f ∘ₗ (unitWordIso p).inv.toLinearMap) ∘ₗ
        (unitWordIso p).hom.toLinearMap) ⊗ₜ[ℚ] v) =
      matrixCoeff (wordFiber unitHodgeObj) p (f ⊗ₜ[ℚ] v) :=
    congrArg (fun g : Module.Dual ℚ ((wordFiber unitHodgeObj).obj p) =>
      matrixCoeff (wordFiber unitHodgeObj) p (g ⊗ₜ[ℚ] v)) hcomp
  exact h1.symm.trans (key.trans (hempty.trans
    (congrArg (fun c : ℚ => c • mtUnit unitHodgeObj) hval)))

/-- **The coefficient Hopf algebra of the unit object is spanned by its
unit**: every element is its counit value times `1`. -/
theorem unit_counit_smul_one (x : mtCoalgebra unitHodgeObj) :
    coeffCounit (wordFiber unitHodgeObj) x • (1 : mtCoalgebra unitHodgeObj) = x := by
  have h : LinearMap.toSpanSingleton ℚ (mtCoalgebra unitHodgeObj) 1 ∘ₗ
      coeffCounit (wordFiber unitHodgeObj) = LinearMap.id := by
    apply CoeffCoalgebra.lhom_ext
    intro p
    apply TensorProduct.ext'
    intro f v
    simp only [LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.toSpanSingleton_apply]
    rw [coeffCounit_matrixCoeff]
    have hcol : matrixCoeff (wordFiber unitHodgeObj) p (f ⊗ₜ[ℚ] v) =
        f v • mtUnit unitHodgeObj := matrixCoeff_unitWord p f v
    rw [hcol, mtCoalgebra_one_def]
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply] using hx

/-- Any two `ℚ`-algebra maps out of the coefficient Hopf algebra of the
unit object agree: every element is a scalar multiple of `1`. -/
theorem unitCoeffAlgHom_ext {B : Type*} [Semiring B] [Algebra ℚ B]
    (φ ψ : mtCoalgebra unitHodgeObj →ₐ[ℚ] B) : φ = ψ :=
  AlgHom.ext fun x => by
    rw [← unit_counit_smul_one x, map_smul, map_smul, map_one, map_one]

instance instSubsingletonUnitCoeffAlgHom {B : Type*} [Semiring B]
    [Algebra ℚ B] : Subsingleton (mtCoalgebra unitHodgeObj →ₐ[ℚ] B) :=
  ⟨unitCoeffAlgHom_ext⟩

/-- There is exactly one `ℚ`-algebra map out of the coefficient Hopf
algebra of the unit object into any `ℚ`-algebra. -/
instance instUniqueUnitCoeffAlgHom {B : Type*} [Semiring B] [Algebra ℚ B] :
    Unique (mtCoalgebra unitHodgeObj →ₐ[ℚ] B) :=
  uniqueOfSubsingleton
    ((Algebra.ofId ℚ B).comp (Bialgebra.counitAlgHom ℚ (mtCoalgebra unitHodgeObj)))

/-- **The coefficient Hopf algebra of the unit object is `ℚ`**, as
`ℚ`-algebras: the counit is an algebra isomorphism, with the algebra unit
`ℚ → mtCoalgebra 𝟙` as its inverse. -/
def unitCoeffAlgEquiv : mtCoalgebra unitHodgeObj ≃ₐ[ℚ] ℚ :=
  AlgEquiv.ofAlgHom (Bialgebra.counitAlgHom ℚ (mtCoalgebra unitHodgeObj))
    (Algebra.ofId ℚ (mtCoalgebra unitHodgeObj))
    (AlgHom.ext fun c => by
      have h1 : (Bialgebra.counitAlgHom ℚ (mtCoalgebra unitHodgeObj)).comp
          (Algebra.ofId ℚ (mtCoalgebra unitHodgeObj)) c = algebraMap ℚ ℚ c := by
        rw [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.commutes]
      exact h1.trans rfl)
    (Subsingleton.elim _ _)

@[simp]
theorem unitCoeffAlgEquiv_apply (x : mtCoalgebra unitHodgeObj) :
    unitCoeffAlgEquiv x = coeffCounit (wordFiber unitHodgeObj) x := rfl

@[simp]
theorem unitCoeffAlgEquiv_symm_apply (c : ℚ) :
    unitCoeffAlgEquiv.symm c = algebraMap ℚ (mtCoalgebra unitHodgeObj) c := rfl

/-- **The coefficient Hopf algebra of the unit object is `ℚ`**, as
`ℚ`-bialgebras (the counit and comultiplication compatibilities are
automatic: any two algebra maps out of `mtCoalgebra 𝟙` agree). -/
def unitCoeffBialgEquiv : mtCoalgebra unitHodgeObj ≃ₐc[ℚ] ℚ :=
  BialgEquiv.ofAlgEquiv unitCoeffAlgEquiv (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)

/-- The antipode of the coefficient Hopf algebra of the unit object is the
identity. -/
theorem unit_antipode_apply (x : mtCoalgebra unitHodgeObj) :
    HopfAlgebra.antipode ℚ x = x := by
  conv_lhs => rw [← unit_counit_smul_one x]
  rw [map_smul, HopfAlgebra.antipode_one]
  exact unit_counit_smul_one x

/-- **The group of points of the unit-object anchor is trivial**: every
`B`-point of the coefficient Hopf algebra of the unit object is the
identity of the convolution group. -/
theorem coeffPoints_unit_eq_one (B : Type) [CommRing B] [Algebra ℚ B]
    (f : CoeffPoints unitHodgeObj B) : f = 1 :=
  Subsingleton.elim f 1

/-- Compile-time witness: the `B`-points of the unit-object anchor form a
`Unique` type by instance search (through `WithConv`'s `Unique`
instance). -/
noncomputable example (B : Type) [CommRing B] [Algebra ℚ B] :
    Unique (CoeffPoints unitHodgeObj B) := inferInstance

/-- **Scheme-side triviality of the unit-object anchor**: the Hom-group of
`B`-points of the group scheme associated to the coefficient Hopf algebra
of the unit object is a subsingleton, for every commutative `ℚ`-algebra
`B`. -/
theorem unitCoeffGroupScheme_points_subsingleton (B : Type) [CommRing B]
    [Algebra ℚ B] :
    Subsingleton (op (CommAlgCat.of ℚ B) ⟶ (coeffGroupScheme unitHodgeObj).X) :=
  (coeffPointsMulEquiv (V := unitHodgeObj) B).symm.toEquiv.subsingleton

end UnitAnchor

/-! ## Anchor 2 target: the Laurent Hopf algebra and its points

The pin's `LaurentPolynomial.instHopfAlgebra` is the coordinate Hopf
algebra of the multiplicative group: an algebra map out of it is determined
by its value on `T 1`, that value is a unit, and the convolution product
multiplies these values because `T 1` is group-like. This is the target
isomorphism class for the Tate anchors of the memo. Generic over a
commutative base `R` and a commutative target algebra `B`. -/

section LaurentPoints

variable {R : Type*} [CommSemiring R] {B : Type*} [CommSemiring B]
  [Algebra R B]

/-- Evaluation of Laurent polynomials at a unit of `B`, as an `R`-algebra
map (`T 1 ↦ u`, `T (-1) ↦ u⁻¹`): the pin's `LaurentPolynomial.eval₂` with
its `algebraMap`-compatibility made explicit. -/
def laurentEvalAlgHom (u : Bˣ) : LaurentPolynomial R →ₐ[R] B :=
  { toRingHom := LaurentPolynomial.eval₂ (algebraMap R B) u
    commutes' := fun r => by
      show LaurentPolynomial.eval₂ (algebraMap R B) u
        (algebraMap R (LaurentPolynomial R) r) = algebraMap R B r
      rw [← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.eval₂_C] }

@[simp]
theorem laurentEvalAlgHom_apply (u : Bˣ) (x : LaurentPolynomial R) :
    laurentEvalAlgHom u x = LaurentPolynomial.eval₂ (algebraMap R B) u x :=
  rfl

@[simp]
theorem laurentEvalAlgHom_T (u : Bˣ) (n : ℤ) :
    laurentEvalAlgHom (R := R) u (LaurentPolynomial.T n) = (u ^ n).val :=
  LaurentPolynomial.eval₂_T _ _ _

/-- The unit of `B` attached to an algebra map out of the Laurent Hopf
algebra: the value on `T 1`, with inverse the value on `T (-1)`. -/
def laurentUnit (φ : LaurentPolynomial R →ₐ[R] B) : Bˣ where
  val := φ (LaurentPolynomial.T 1)
  inv := φ (LaurentPolynomial.T (-1))
  val_inv := by
    rw [← map_mul, ← LaurentPolynomial.T_add,
      show (1 : ℤ) + -1 = 0 by norm_num, LaurentPolynomial.T_zero, map_one]
  inv_val := by
    rw [← map_mul, ← LaurentPolynomial.T_add,
      show (-1 : ℤ) + 1 = 0 by norm_num, LaurentPolynomial.T_zero, map_one]

@[simp]
theorem laurentUnit_val (φ : LaurentPolynomial R →ₐ[R] B) :
    (laurentUnit φ).val = φ (LaurentPolynomial.T 1) := rfl

@[simp]
theorem laurentUnit_inv (φ : LaurentPolynomial R →ₐ[R] B) :
    (laurentUnit φ).inv = φ (LaurentPolynomial.T (-1)) := rfl

/-- **An algebra map out of the Laurent Hopf algebra is determined by its
value on `T 1`**: on `T n` it takes the `n`-th power of the attached
unit. -/
theorem algHom_laurent_T_zpow (φ : LaurentPolynomial R →ₐ[R] B) (n : ℤ) :
    φ (LaurentPolynomial.T n) = ((laurentUnit φ) ^ n).val := by
  induction n using Int.induction_on with
  | zero =>
      rw [LaurentPolynomial.T_zero, map_one, zpow_zero, Units.val_one]
  | succ k ih =>
      rw [LaurentPolynomial.T_add, map_mul, ih, zpow_add_one, Units.val_mul]
      rfl
  | pred k ih =>
      rw [LaurentPolynomial.T_sub, map_mul, ih, zpow_sub_one, Units.val_mul]
      rfl

/-- Extensionality for algebra maps out of the Laurent Hopf algebra:
agreement on `T 1` suffices. -/
theorem algHom_laurent_ext {φ ψ : LaurentPolynomial R →ₐ[R] B}
    (h : φ (LaurentPolynomial.T 1) = ψ (LaurentPolynomial.T 1)) : φ = ψ := by
  have hu : laurentUnit φ = laurentUnit ψ := Units.ext h
  exact AddMonoidAlgebra.algHom_ext fun n => by
    show φ (LaurentPolynomial.T n) = ψ (LaurentPolynomial.T n)
    rw [algHom_laurent_T_zpow, algHom_laurent_T_zpow, hu]

/-- **The group of points of the Laurent Hopf algebra is the unit group**:
the convolution group of algebra maps `LaurentPolynomial R →ₐ[R] B` is
isomorphic to `Bˣ`, by evaluation at the group-like element `T 1`. This is
the memo's target isomorphism class for the Tate anchors. -/
def laurentPointsUnitsEquiv :
    WithConv (LaurentPolynomial R →ₐ[R] B) ≃* Bˣ where
  toFun f := laurentUnit f.ofConv
  invFun u := WithConv.toConv (laurentEvalAlgHom u)
  left_inv f := WithConv.ext (algHom_laurent_ext (by
    rw [laurentEvalAlgHom_T, zpow_one, laurentUnit_val]))
  right_inv u := Units.ext (by
    show laurentEvalAlgHom u (LaurentPolynomial.T 1) = (u : B)
    rw [laurentEvalAlgHom_T, zpow_one])
  map_mul' f g := Units.ext (by
    show (f * g).ofConv (LaurentPolynomial.T 1) =
      (laurentUnit f.ofConv).val * (laurentUnit g.ofConv).val
    rw [AlgHom.convMul_apply, LaurentPolynomial.comul_T,
      Algebra.TensorProduct.lift_tmul, laurentUnit_val, laurentUnit_val])

@[simp]
theorem laurentPointsUnitsEquiv_apply
    (f : WithConv (LaurentPolynomial R →ₐ[R] B)) :
    laurentPointsUnitsEquiv f = laurentUnit f.ofConv := rfl

@[simp]
theorem laurentPointsUnitsEquiv_symm_apply (u : Bˣ) :
    (laurentPointsUnitsEquiv (R := R) (B := B)).symm u =
      WithConv.toConv (laurentEvalAlgHom u) := rfl

/-- The points identification transports convolution inverses to unit
inverses (both sides are genuine groups: the convolution side by
`convGroupOfCommAlgebra`, the Laurent Hopf algebra being commutative). -/
theorem laurentPointsUnitsEquiv_inv
    (f : WithConv (LaurentPolynomial R →ₐ[R] B)) :
    laurentPointsUnitsEquiv f⁻¹ = (laurentPointsUnitsEquiv f)⁻¹ :=
  map_inv laurentPointsUnitsEquiv f

end LaurentPoints

/-! ## The multiplicative group scheme and its functor of points

The `Grp (CommAlgCat ℚ)ᵒᵖ` packaging of the Laurent Hopf algebra, mirroring
`CoeffGroupScheme.lean`: the affine group scheme whose points are the unit
groups. This is the comparison target that the Tate-anchor computations of
the staged `HodgeFamily` re-instantiation will be measured against. -/

section GmScheme

/-- The Laurent Hopf algebra as an object of the bundled category of
commutative `ℚ`-Hopf algebras. -/
def gmHopfObj : CommHopfAlgCat ℚ :=
  CommHopfAlgCat.of ℚ (LaurentPolynomial ℚ)

/-- **The multiplicative group scheme**: the affine group scheme associated
to the Laurent Hopf algebra, in the pin's group-object spelling of "affine
group scheme over `ℚ`" (the same spelling as `coeffGroupScheme`). -/
def gmGroupScheme : Grp (CommAlgCat ℚ)ᵒᵖ :=
  ((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj gmHopfObj).unop

/-- The underlying object of the multiplicative group scheme is (the
spectrum of) the Laurent Hopf algebra, on the nose. -/
theorem gmGroupScheme_X :
    gmGroupScheme.X = op (CommAlgCat.of ℚ (LaurentPolynomial ℚ)) := rfl

/-- The multiplication of the multiplicative group scheme is the
comultiplication of the Laurent Hopf algebra, on the nose. -/
theorem gmGroupScheme_mul_unop_hom :
    μ[gmGroupScheme.X].unop.hom =
      Bialgebra.comulAlgHom ℚ (LaurentPolynomial ℚ) := rfl

/-- The unit of the multiplicative group scheme is the counit of the
Laurent Hopf algebra, on the nose. -/
theorem gmGroupScheme_one_unop_hom :
    η[gmGroupScheme.X].unop.hom =
      Bialgebra.counitAlgHom ℚ (LaurentPolynomial ℚ) := rfl

/-- The inversion of the multiplicative group scheme is the antipode of the
Laurent Hopf algebra (`T ↦ T⁻¹`), on the nose. -/
theorem gmGroupScheme_inv_unop_hom :
    ι[gmGroupScheme.X].unop.hom =
      HopfAlgebra.antipodeAlgHom ℚ (LaurentPolynomial ℚ) := rfl

/-- Round trip through the pin's equivalence: the commutative Hopf algebra
recovered from the multiplicative group scheme is the Laurent Hopf algebra,
on the nose. -/
theorem inverse_gmGroupScheme :
    (commHopfAlgCatEquivCogrpCommAlgCat ℚ).inverse.obj (op gmGroupScheme) =
      gmHopfObj := rfl

/-- Compile-time witness: the group-object structure on the spectrum of the
Laurent Hopf algebra is found by instance search. -/
noncomputable example :
    GrpObj (op (CommAlgCat.of ℚ (LaurentPolynomial ℚ))) := inferInstance

/-- Compile-time witness: the convolution group of `B`-points of the
Laurent Hopf algebra is found by instance search (through
`convGroupOfCommAlgebra`). -/
noncomputable example (B : Type) [CommRing B] [Algebra ℚ B] :
    Group (WithConv (LaurentPolynomial ℚ →ₐ[ℚ] B)) := inferInstance

/-- **The points of the multiplicative group scheme are the unit groups**:
the Hom-group of `B`-points of `gmGroupScheme` is isomorphic to `Bˣ`, for
every commutative `ℚ`-algebra `B`. -/
def gmPointsMulEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    (op (CommAlgCat.of ℚ B) ⟶ gmGroupScheme.X) ≃* Bˣ :=
  (convPointsMulEquiv ℚ (LaurentPolynomial ℚ) B).symm.trans
    laurentPointsUnitsEquiv

/-- Generator formula for the points identification: a `B`-point of the
multiplicative group scheme maps to its value on `T 1`. -/
theorem gmPointsMulEquiv_apply_val (B : Type) [CommRing B] [Algebra ℚ B]
    (x : op (CommAlgCat.of ℚ B) ⟶ gmGroupScheme.X) :
    (gmPointsMulEquiv B x).val = x.unop.hom (LaurentPolynomial.T 1) := rfl

/-- **The functor of points of the multiplicative group scheme**: the
covariant functor from commutative `ℚ`-algebras to groups sending `B` to
the Hom-group of `B`-points (mirroring `coeffPointsFunctor`); each value is
identified with the unit group by `gmPointsMulEquiv`. -/
def gmPointsFunctor : CommAlgCat ℚ ⥤ GrpCat :=
  opOp (CommAlgCat ℚ) ⋙ yonedaGrpObj gmGroupScheme.X

theorem gmPointsFunctor_obj (B : CommAlgCat ℚ) :
    gmPointsFunctor.obj B = GrpCat.of (op B ⟶ gmGroupScheme.X) := rfl

end GmScheme

end HodgePilot
