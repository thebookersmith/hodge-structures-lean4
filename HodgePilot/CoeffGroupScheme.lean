import HodgePilot.CoeffAntipode
import Mathlib.Algebra.Category.CommHopfAlgCat
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! # The affine group scheme of the coefficient Hopf algebra

Stage 4b (B5) of the reconstruction campaign (`reconstruction_design_memo.md`
§6; Hopf substrate and gotchas in `CoeffHopf.lean`/`CoeffAntipode.lean`). The
coefficient Hopf algebra `mtCoalgebra V` of the tensor-word diagram of a
weight-0 rational Hodge structure `V` (commutative over `ℚ`, completed in
`CoeffAntipode.lean`) is passed through the pin's own theorem
"commutative Hopf algebras = affine group schemes"
(`commHopfAlgCatEquivCogrpCommAlgCat : CommHopfAlgCat R ≌
(Grp (CommAlgCat R)ᵒᵖ)ᵒᵖ`) to produce

* **`coeffGroupScheme V : Grp (CommAlgCat ℚ)ᵒᵖ`** — the affine group scheme
  associated to the coefficient Hopf algebra, in Mathlib's group-object
  spelling of "affine group scheme over `ℚ`" (a group object in the opposite
  of commutative `ℚ`-algebras; no `Scheme` machinery is needed, and the
  underlying object, multiplication, unit and inversion are *definitionally*
  the coefficient Hopf algebra, its comultiplication, counit and antipode —
  `coeffGroupScheme_X` and the three `coeffGroupScheme_*_unop_hom` lemmas
  hold by `rfl`);
* **its functor of points**: for every commutative `ℚ`-algebra `B` the
  `B`-points `CoeffPoints V B := WithConv (mtCoalgebra V →ₐ[ℚ] B)` form a
  **group under convolution** (`f * g = (mul) ∘ (f ⊗ g) ∘ Δ`, inverse by
  precomposition with the antipode), and `coeffPointsMulEquiv` is a group
  isomorphism between this convolution group and the Hom-group
  `op (CommAlgCat.of ℚ B) ⟶ (coeffGroupScheme V).X` of the group object —
  Mathlib's Yoneda-for-group-objects then packages the whole assignment as
  `coeffPointsFunctor V : CommAlgCat ℚ ⥤ GrpCat`;
* **generator formulas** for the group of points in the matrix-coefficient
  vocabulary of Stage 3: a point is determined by its values on matrix
  coefficients (`CoeffPoints.ext_matrixCoeff`), the identity evaluates
  matrix coefficients (`coeffPoints_one_matrixCoeff`), products multiply
  matrix coefficients through the dual-basis expansion
  (`coeffPoints_mul_matrixCoeff`), and inverses transpose to the dual word
  (`coeffPoints_inv_matrixCoeff`).

The generic layer is Hodge-free: `convGroupOfCommAlgebra` upgrades the pin's
convolution monoid on `WithConv (A →ₐ[R] B)` to a group for **any**
commutative target algebra `B` (the pin's `AlgHom.convGroup` carries a
mathematically unnecessary `[Bialgebra R B]` hypothesis on the target — a
variable-inclusion wart; the instance here has the correct hypotheses and
agrees with the pin's on the nose where both apply), and
`convPointsMulEquiv` identifies the convolution group with the Hom-group of
the cogroup object `op (CommAlgCat.of R A)` for any commutative Hopf
`R`-algebra `A`.

Convention note: the open Mathlib PR #40500 builds `Scheme`-level affine
group schemes from Hopf algebras (`algSpec`/`bialgSpec`/`hopfSpec`); this pin
predates it, and the `Grp (CommAlgCat R)ᵒᵖ` spelling used here is the
Hopf-algebra-side vocabulary that `Spec` transports — the functor of points
(`B`-points = `A →ₐ[R] B` under convolution) agrees with that PR's
convention.

Nothing here claims Tannaka reconstruction, an equivalence of categories, a
comparison with tensor-automorphisms of the fiber functor, or any classical
name for this group scheme (naming it requires the anchor computations and a
definitional audit — later stages); the anchor examples (trivial group, `𝔾ₘ`
via `LaurentPolynomial`) are staged at Stage 7 of the memo and are
deliberately not shipped here. -/

open CategoryTheory Limits Opposite Module CartesianMonoidalCategory MonObj

open scoped TensorProduct

universe u

noncomputable section

namespace HodgePilot

/-! ## The convolution group over an arbitrary commutative target

The pin's convolution *monoid* on `WithConv (A →ₐ[R] B)` (source a bialgebra,
target any commutative algebra) is upgraded to a *group* when the source is a
commutative Hopf algebra: the inverse is precomposition with the antipode.
The pin's own `AlgHom.convGroup` proves exactly this but demands
`[Bialgebra R B]` on the target (variable-inclusion wart, memo §8.1); the
instance below is the same construction with the correct hypotheses, and it
agrees with the pin's instance on the nose where both apply. -/

section ConvGroup

variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A]
  [CommSemiring B] [Algebra R B]

/-- Convolution inverse of an algebra map out of a commutative Hopf algebra:
precomposition with the antipode. -/
instance convInvOfCommAlgebra : Inv (WithConv (A →ₐ[R] B)) where
  inv f := WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R A))

theorem conv_inv_def (f : WithConv (A →ₐ[R] B)) :
    f⁻¹ = WithConv.toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R A)) :=
  rfl

/-- **The algebra maps out of a commutative Hopf algebra into any commutative
algebra form a group under convolution** — the group of `B`-points of the
affine group scheme `Spec A`. (The pin's `AlgHom.convGroup` with the spurious
target-bialgebra hypothesis removed; the proof is the pin's own.) -/
instance convGroupOfCommAlgebra : Group (WithConv (A →ₐ[R] B)) where
  inv_mul_cancel f := by
    have H : (Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map f.ofConv f.ofConv) =
          f.ofConv.comp (Algebra.TensorProduct.lmul' R) := by ext <;> simp
    trans WithConv.toConv <| ((Algebra.TensorProduct.lmul' R).comp
        (Algebra.TensorProduct.map f.ofConv f.ofConv)).comp
      ((Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom R A)
        (.id _ _)).comp (Bialgebra.comulAlgHom R A))
    · rw [AlgHom.comp_assoc,
        ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.ofConv f.ofConv),
        ← Algebra.TensorProduct.map_comp]
      rfl
    rw [H, AlgHom.comp_assoc, WithConv.ext_iff,
      ← AlgHom.toLinearMap_injective.eq_iff]
    change f.ofConv.toLinearMap.comp
        (WithConv.toConv (HopfAlgebra.antipode R (A := A)) *
          WithConv.toConv LinearMap.id).ofConv =
      WithConv.ofConv (1 : WithConv (A →ₗ[R] B))
    rw [LinearMap.antipode_mul_id]
    ext
    simp

end ConvGroup

/-- Compile-time witness: at a bialgebra target the instance agrees with the
pin's `AlgHom.convGroup` on the nose (no diamond where both apply). -/
example {R A B : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A]
    [CommSemiring B] [Bialgebra R B] :
    (convGroupOfCommAlgebra : Group (WithConv (A →ₐ[R] B))) =
      AlgHom.convGroup := rfl

/-! ## The points of the cogroup object are the convolution group

For a commutative Hopf `R`-algebra `A`, the pin makes `op (CommAlgCat.of R A)`
a group object of the cartesian monoidal category `(CommAlgCat R)ᵒᵖ`
(`CommAlgCat.grpObjOpOf`), so each Hom-set into it carries a group structure
(`CategoryTheory.Hom.group`). That Hom-group *is* the convolution group of
algebra maps: multiplication `lift f g ≫ μ` unops to `(mul) ∘ (f ⊗ g) ∘ Δ`
and inversion `f ≫ ι` unops to precomposition with the antipode. -/

section PointsEquiv

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
  (B : Type u) [CommRing B] [Algebra R B]

/-- **The points of the cogroup object of a commutative Hopf algebra are the
convolution group of algebra maps**: the tautological bijection
`WithConv (A →ₐ[R] B) ≃ (op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R A))`
is a group isomorphism from the convolution group to the Hom-group of the
group object. -/
def convPointsMulEquiv :
    WithConv (A →ₐ[R] B) ≃*
      (op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R A)) where
  toFun f := (CommAlgCat.ofHom f.ofConv).op
  invFun g := WithConv.toConv g.unop.hom
  left_inv f := rfl
  right_inv g := rfl
  map_mul' f g := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    rw [Hom.mul_def]
    simp only [unop_comp, unop_tensorObj, CommAlgCat.hom_comp,
      CommAlgCat.coe_tensorObj, CommAlgCat.lift_unop_hom, Quiver.Hom.unop_op,
      CommAlgCat.hom_ofHom, CommAlgCat.mul_op_of_unop_hom,
      ← Algebra.TensorProduct.lmul'_comp_map]
    rw [AlgHom.comp_assoc]
    rfl

variable {R A B}

@[simp]
theorem convPointsMulEquiv_apply (f : WithConv (A →ₐ[R] B)) :
    convPointsMulEquiv R A B f = (CommAlgCat.ofHom f.ofConv).op := rfl

@[simp]
theorem convPointsMulEquiv_symm_apply
    (g : op (CommAlgCat.of R B) ⟶ op (CommAlgCat.of R A)) :
    (convPointsMulEquiv R A B).symm g = WithConv.toConv g.unop.hom := rfl

/-- The equivalence transports convolution inverses to group-object inverses
(both sides are genuine groups, so `map_inv` applies). -/
theorem convPointsMulEquiv_inv (f : WithConv (A →ₐ[R] B)) :
    convPointsMulEquiv R A B f⁻¹ = (convPointsMulEquiv R A B f)⁻¹ :=
  map_inv (convPointsMulEquiv R A B) f

end PointsEquiv

/-! ## The affine group scheme of the coefficient Hopf algebra -/

section GroupScheme

variable (V : HodgeStructCat.{0} 0)

/-- **The affine group scheme associated to the coefficient Hopf algebra of
the tensor-word diagram of `V`**, in the pin's group-object spelling of
"affine group scheme over `ℚ`": the image of the bundled commutative Hopf
algebra `mtCommHopfObj V` under Mathlib's equivalence
`CommHopfAlgCat ℚ ≌ (Grp (CommAlgCat ℚ)ᵒᵖ)ᵒᵖ`. Its underlying object is the
coefficient Hopf algebra itself (`coeffGroupScheme_X`), and its
multiplication, unit and inversion are the comultiplication, counit and
antipode on the nose. -/
def coeffGroupScheme : Grp (CommAlgCat ℚ)ᵒᵖ :=
  ((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj (mtCommHopfObj V)).unop

/-- The underlying object of the group scheme is (the spectrum of) the
coefficient Hopf algebra, on the nose. -/
theorem coeffGroupScheme_X :
    (coeffGroupScheme V).X = op (CommAlgCat.of ℚ (mtCoalgebra V)) := rfl

/-- The multiplication of the group scheme is the comultiplication of the
coefficient Hopf algebra, on the nose. -/
theorem coeffGroupScheme_mul_unop_hom :
    μ[(coeffGroupScheme V).X].unop.hom =
      Bialgebra.comulAlgHom ℚ (mtCoalgebra V) := rfl

/-- The unit of the group scheme is the counit of the coefficient Hopf
algebra, on the nose. -/
theorem coeffGroupScheme_one_unop_hom :
    η[(coeffGroupScheme V).X].unop.hom =
      Bialgebra.counitAlgHom ℚ (mtCoalgebra V) := rfl

/-- The inversion of the group scheme is the antipode of the coefficient
Hopf algebra, on the nose. -/
theorem coeffGroupScheme_inv_unop_hom :
    ι[(coeffGroupScheme V).X].unop.hom =
      HopfAlgebra.antipodeAlgHom ℚ (mtCoalgebra V) := rfl

/-- Compile-time witness: the group-object structure on the spectrum of the
coefficient Hopf algebra is found by instance search. -/
example : GrpObj (op (CommAlgCat.of ℚ (mtCoalgebra V))) := inferInstance

/-- Round trip through the pin's equivalence: the commutative Hopf algebra
recovered from the group scheme is the coefficient Hopf algebra, on the
nose. -/
theorem inverse_coeffGroupScheme :
    (commHopfAlgCatEquivCogrpCommAlgCat ℚ).inverse.obj
      (op (coeffGroupScheme V)) = mtCommHopfObj V := rfl

end GroupScheme

/-! ## The functor of points

`B`-points of the group scheme, for `B` a commutative `ℚ`-algebra: the
convolution group of algebra maps `mtCoalgebra V →ₐ[ℚ] B`, identified with
the Hom-group into the group object, functorially in `B`. -/

section Points

variable (V : HodgeStructCat.{0} 0)

/-- The **`B`-points of the affine group scheme of `V`**: algebra maps from
the coefficient Hopf algebra into `B`, as a convolution group (multiplication
`(f * g) = (mul_B) ∘ (f ⊗ g) ∘ Δ`, inverse by precomposition with the
antipode — the `Group` instance is `convGroupOfCommAlgebra`). -/
abbrev CoeffPoints (B : Type) [CommRing B] [Algebra ℚ B] : Type :=
  WithConv (mtCoalgebra V →ₐ[ℚ] B)

/-- The **rational points** of the affine group scheme of `V`. -/
abbrev coeffRatPoints : Type := CoeffPoints V ℚ

/-- Compile-time witness: the points form a group by instance search. -/
example (B : Type) [CommRing B] [Algebra ℚ B] : Group (CoeffPoints V B) :=
  inferInstance

/-- Compile-time witness: on the rational points the pin's own convolution
group instance applies (`ℚ` is a bialgebra over itself through
`CommSemiring.toBialgebra`) and agrees with ours on the nose. -/
example : (convGroupOfCommAlgebra : Group (coeffRatPoints V)) =
    AlgHom.convGroup := rfl

variable {V}

/-- **The `B`-points of the group scheme are the convolution group**: the
group isomorphism between the convolution group of algebra maps and the
Hom-group into the underlying group object of `coeffGroupScheme V`. -/
def coeffPointsMulEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    CoeffPoints V B ≃* (op (CommAlgCat.of ℚ B) ⟶ (coeffGroupScheme V).X) :=
  convPointsMulEquiv ℚ (mtCoalgebra V) B

/-- Naturality of the points identification in the algebra `B`:
postcomposition with `φ` on the convolution side is precomposition with
`(Spec φ)` on the scheme side. -/
theorem coeffPointsMulEquiv_naturality {B B' : Type}
    [CommRing B] [Algebra ℚ B] [CommRing B'] [Algebra ℚ B']
    (φ : B →ₐ[ℚ] B') (f : CoeffPoints V B) :
    coeffPointsMulEquiv B' (WithConv.toConv (φ.comp f.ofConv)) =
      (CommAlgCat.ofHom φ).op ≫ coeffPointsMulEquiv B f := rfl

variable (V)

/-- Functoriality of the points in the algebra: postcomposition with an
algebra map `φ : B →ₐ[ℚ] B'` is a group homomorphism of convolution groups
(`AlgHom.comp_convMul_distrib`). -/
def coeffPointsMap {B B' : Type} [CommRing B] [Algebra ℚ B] [CommRing B']
    [Algebra ℚ B'] (φ : B →ₐ[ℚ] B') : CoeffPoints V B →* CoeffPoints V B' where
  toFun f := WithConv.toConv (φ.comp f.ofConv)
  map_one' := by
    apply WithConv.ext
    ext x
    simp
  map_mul' f g := WithConv.ext (AlgHom.comp_convMul_distrib φ f g)

@[simp]
theorem coeffPointsMap_apply {B B' : Type} [CommRing B] [Algebra ℚ B]
    [CommRing B'] [Algebra ℚ B'] (φ : B →ₐ[ℚ] B') (f : CoeffPoints V B) :
    coeffPointsMap V φ f = WithConv.toConv (φ.comp f.ofConv) := rfl

/-- **The functor of points of the affine group scheme of `V`**: the
covariant functor from commutative `ℚ`-algebras to groups sending `B` to the
Hom-group of `B`-points of the group scheme (Mathlib's
Yoneda-for-group-objects, whiskered through `Cᵒᵖᵒᵖ ≌ C`); each value is
identified with the convolution group by `coeffPointsMulEquiv`. -/
def coeffPointsFunctor : CommAlgCat ℚ ⥤ GrpCat :=
  opOp (CommAlgCat ℚ) ⋙ yonedaGrpObj ((coeffGroupScheme V).X)

theorem coeffPointsFunctor_obj (B : CommAlgCat ℚ) :
    (coeffPointsFunctor V).obj B =
      GrpCat.of (op B ⟶ (coeffGroupScheme V).X) := rfl

theorem coeffPointsFunctor_map {B B' : CommAlgCat ℚ} (φ : B ⟶ B')
    (x : op B ⟶ (coeffGroupScheme V).X) :
    ((coeffPointsFunctor V).map φ).hom x = φ.op ≫ x := rfl

/-- The functor of points evaluated on a bundled algebra, in convolution
vocabulary: the value at `CommAlgCat.of ℚ B` is the convolution group of
`B`-points, along `coeffPointsMulEquiv`. -/
theorem coeffPointsFunctor_map_ofHom {B B' : Type} [CommRing B] [Algebra ℚ B]
    [CommRing B'] [Algebra ℚ B'] (φ : B →ₐ[ℚ] B') (f : CoeffPoints V B) :
    ((coeffPointsFunctor V).map (CommAlgCat.ofHom φ)).hom
        (coeffPointsMulEquiv B f) =
      coeffPointsMulEquiv B' (coeffPointsMap V φ f) := rfl

end Points

/-! ## Generator formulas for the points

The values of points on the matrix coefficients of Stage 3: points are
determined by them, the identity evaluates them, products expand them
through the dual basis, and inverses transpose them to the dual word. -/

section Generators

variable (V : HodgeStructCat.{0} 0)

/-- **A point of the group scheme is determined by its values on matrix
coefficients** (the matrix coefficients generate the coefficient Hopf
algebra as a `ℚ`-module: `CoeffCoalgebra.lhom_ext`). -/
theorem CoeffPoints.ext_matrixCoeff {B : Type} [CommRing B] [Algebra ℚ B]
    {f g : CoeffPoints V B}
    (h : ∀ (p : WordCat V)
      (x : Module.Dual ℚ ((wordFiber V).obj p) ⊗[ℚ] (wordFiber V).obj p),
      f.ofConv (matrixCoeff (wordFiber V) p x) =
        g.ofConv (matrixCoeff (wordFiber V) p x)) : f = g := by
  apply WithConv.ext
  apply AlgHom.toLinearMap_injective
  apply CoeffCoalgebra.lhom_ext
  intro p
  exact LinearMap.ext fun x => h p x

/-- **The identity point evaluates matrix coefficients**: the unit of the
convolution group sends `ι_p(f ⊗ v)` to `f v`. -/
theorem coeffPoints_one_matrixCoeff (B : Type) [CommRing B] [Algebra ℚ B]
    (p : WordCat V) (f : Module.Dual ℚ ((wordFiber V).obj p))
    (v : (wordFiber V).obj p) :
    (1 : CoeffPoints V B).ofConv (matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v)) =
      algebraMap ℚ B (f v) := by
  rw [show ((1 : CoeffPoints V B).ofConv (matrixCoeff (wordFiber V) p
      (f ⊗ₜ[ℚ] v))) = algebraMap ℚ B (Coalgebra.counit (matrixCoeff
      (wordFiber V) p (f ⊗ₜ[ℚ] v))) from AlgHom.convOne_apply _]
  rw [show (Coalgebra.counit : mtCoalgebra V →ₗ[ℚ] ℚ) =
    coeffCounit (wordFiber V) from rfl, coeffCounit_matrixCoeff]

/-- **Products of points multiply matrix coefficients**: the convolution
product evaluates `ι_p(h ⊗ v)` as the dual-basis sum
`∑ᵢ f(ι_p(h ⊗ eᵢ)) · g(ι_p(eⁱ ⊗ v))` — matrix multiplication of the
representing matrices. -/
theorem coeffPoints_mul_matrixCoeff (B : Type) [CommRing B] [Algebra ℚ B]
    (f g : CoeffPoints V B) (p : WordCat V)
    (h : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    (f * g).ofConv (matrixCoeff (wordFiber V) p (h ⊗ₜ[ℚ] v)) =
      ∑ i, f.ofConv (matrixCoeff (wordFiber V) p
          (h ⊗ₜ[ℚ] coeffBasis (wordFiber V) p i)) *
        g.ofConv (matrixCoeff (wordFiber V) p
          ((coeffBasis (wordFiber V) p).coord i ⊗ₜ[ℚ] v)) := by
  rw [AlgHom.convMul_apply]
  rw [show (Coalgebra.comul : mtCoalgebra V →ₗ[ℚ] _) =
    coeffComul (wordFiber V) from rfl, coeffComul_matrixCoeff, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.TensorProduct.lift_tmul]

/-- The inverse of a point is evaluation through the antipode. -/
theorem coeffPoints_inv_apply (B : Type) [CommRing B] [Algebra ℚ B]
    (f : CoeffPoints V B) (x : mtCoalgebra V) :
    (f⁻¹).ofConv x = f.ofConv (HopfAlgebra.antipode ℚ x) := rfl

/-- **Inverses of points transpose matrix coefficients to the dual word**:
composing with the antipode formula `antipode_matrixCoeff` of
`CoeffAntipode.lean`. -/
theorem coeffPoints_inv_matrixCoeff (B : Type) [CommRing B] [Algebra ℚ B]
    (f : CoeffPoints V B) (p : WordCat V)
    (h : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    (f⁻¹).ofConv (matrixCoeff (wordFiber V) p (h ⊗ₜ[ℚ] v)) =
      f.ofConv (matrixCoeff (wordFiber V) (dualWord V p)
        ((wordDualHom V p).flip v ⊗ₜ[ℚ] wordDualInv V p h)) := by
  rw [coeffPoints_inv_apply, antipode_matrixCoeff]

end Generators

end HodgePilot
