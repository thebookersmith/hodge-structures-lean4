import HodgePilot.CoeffAnchors

/-! # The Mumford–Tate group scheme of a weight-0 rational Hodge structure

Track B stage B7 of the reconstruction campaign
(`reconstruction_design_memo.md` §6 Stage 7 and §7; substrate in
`CoeffCoalgebra.lean`/`CoeffHopf.lean`/`CoeffAntipode.lean`/
`CoeffGroupScheme.lean`, anchor computations in `CoeffAnchors.lean`). This
module is the **definition** module: it names the affine group scheme of the
coefficient Hopf algebra of the tensor-word diagram of a weight-0 rational
Hodge structure `V`

* **`mumfordTateGroup V : Grp (CommAlgCat ℚ)ᵒᵖ`** — *the Mumford–Tate group
  scheme of `V` in the sense of the reconstruction design memo §7* (the
  coefficient-Hopf-algebra definition, `mumfordTateGroup V =
  coeffGroupScheme V` on the nose), with coordinate Hopf algebra
  **`mumfordTateHopf V : CommHopfAlgCat ℚ`** and points vocabulary
  `MumfordTatePoints`/`mumfordTatePointsMulEquiv`/`mumfordTatePointsFunctor`
  re-expressing the B5 functor of points under the new name —

and calibrates the definition on the two anchors of `CoeffAnchors.lean`:

* **the trivial anchor holds as a theorem**: the Mumford–Tate group scheme of
  the unit object (the Tate structure `ℚ(0)`) is isomorphic, as a group
  object, to the trivial group scheme `Spec ℚ` (`mumfordTateGroupUnitIso`)
  and to the pin's own trivial group object `Grp.trivial`
  (`mumfordTateGroupUnitIsoGrpTrivial`), and all its point groups are
  trivial (`mumfordTatePoints_unit_eq_one`);
* **the multiplicative anchor is stated as a named comparison `Prop` and the
  two anchors are distinguished**: `MumfordTateIsGm V` is the staged
  comparison shape against the memo's target isomorphism class (the Laurent
  Hopf algebra of `𝔾ₘ`); if it holds, the points of `mumfordTateGroup V` are
  the unit groups (`mumfordTatePoints_units_of_isGm`); and it provably FAILS
  on the unit object (`not_mumfordTateIsGm_unit`) — the definition genuinely
  separates the two anchor isomorphism classes through its functor of points.

The generic layer is Hodge-free: an isomorphism of commutative Hopf algebras
induces an isomorphism of the associated affine group schemes
(`groupSchemeIsoOfBialgEquiv`), and an isomorphism of group objects
transports the Hom-groups of points (`pointsMulEquivOfGrpIso`, through the
pin's `yonedaGrp`).

**CAVEAT (definitional honesty, standing for every use of the name):** the
agreement of `mumfordTateGroup V` with the *classical* Mumford–Tate group of
`V` — the smallest `ℚ`-algebraic subgroup of `GL(V)` whose real points
contain the image of the Deligne torus, equivalently the Zariski closure of
that image — is **not proven** here and is not asserted anywhere in this
development. The Deligne-torus side is not formalized (the memo §5 rejected
that route as formalization-hostile), and the memo stages no classical-
agreement statement; the name is used strictly in the memo-§7 sense. Nothing
in this file claims Tannaka reconstruction, an equivalence of categories, a
comparison with tensor-automorphisms of the fiber functor, or that any
particular `V` satisfies the staged comparison `Prop`s beyond the unit-object
theorems listed above. -/

open CategoryTheory Limits Opposite Module MonoidalCategory
  CartesianMonoidalCategory MonObj

open scoped TensorProduct

universe u

noncomputable section

namespace HodgePilot

/-! ## Generic transport: Hopf-algebra isomorphisms and group-scheme points

Hodge-free. An isomorphism of commutative Hopf algebras induces an
isomorphism of the associated affine group schemes through the pin's
equivalence, and an isomorphism of group objects in a cartesian monoidal
category transports the group structure on points through the pin's
`yonedaGrp`. -/

section GenericTransport

/-- **An isomorphism of commutative Hopf algebras induces an isomorphism of
the associated affine group schemes** (as group objects in the opposite of
commutative `R`-algebras): the image of `CommHopfAlgCat.isoMk e` under the
pin's equivalence `commHopfAlgCatEquivCogrpCommAlgCat`, unopped. -/
def groupSchemeIsoOfBialgEquiv {R : Type u} [CommRing R] {A B : Type u}
    [CommRing A] [HopfAlgebra R A] [CommRing B] [HopfAlgebra R B]
    (e : A ≃ₐc[R] B) :
    ((commHopfAlgCatEquivCogrpCommAlgCat R).functor.obj
        (CommHopfAlgCat.of R A)).unop ≅
      ((commHopfAlgCatEquivCogrpCommAlgCat R).functor.obj
        (CommHopfAlgCat.of R B)).unop :=
  ((commHopfAlgCatEquivCogrpCommAlgCat R).functor.mapIso
    (CommHopfAlgCat.isoMk e)).unop.symm

/-- **An isomorphism of group objects transports the Hom-groups of points**:
for `i : G ≅ H` in `Grp C` and any `X : C`, the group isomorphism
`(X ⟶ G.X) ≃* (X ⟶ H.X)` obtained by mapping `i` through the pin's yoneda
embedding `yonedaGrp : Grp C ⥤ Cᵒᵖ ⥤ GrpCat`. -/
def pointsMulEquivOfGrpIso {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {G H : Grp C} (i : G ≅ H) (X : C) :
    (X ⟶ G.X) ≃* (X ⟶ H.X) :=
  ((yonedaGrp.mapIso i).app (op X)).groupIsoToMulEquiv

end GenericTransport

/-! ## The definition -/

section Definition

variable (V : HodgeStructCat.{0} 0)

/-- **The coordinate Hopf algebra of the Mumford–Tate group scheme of `V`**
(in the sense of the reconstruction design memo §7): the coefficient Hopf
algebra of the tensor-word diagram of `V`, as an object of the bundled
category of commutative `ℚ`-Hopf algebras — `mtCommHopfObj V` under its
licensed name. The classical-agreement caveat of `mumfordTateGroup` applies
verbatim. -/
def mumfordTateHopf : CommHopfAlgCat ℚ := mtCommHopfObj V

/-- The coordinate Hopf algebra is the coefficient Hopf algebra, on the
nose. -/
theorem mumfordTateHopf_def : mumfordTateHopf V = mtCommHopfObj V := rfl

/-- **The Mumford–Tate group scheme of the weight-0 rational Hodge structure
`V`, in the sense of the reconstruction design memo §7** (the
coefficient-Hopf-algebra definition): the affine group scheme over `ℚ` — in
the pin's group-object spelling `Grp (CommAlgCat ℚ)ᵒᵖ` — whose coordinate
ring is the coefficient Hopf algebra `mtCoalgebra V` of the tensor-word
diagram of `V`; definitionally `coeffGroupScheme V` of `CoeffGroupScheme.lean`
under its licensed name.

**CAVEAT:** the agreement of this object with the *classical* Mumford–Tate
group of `V` — the smallest `ℚ`-algebraic subgroup of `GL(V)` whose real
points contain the image of the Deligne torus, equivalently the Zariski
closure of that image — is **not proven** and not asserted anywhere in this
development; the Deligne-torus side is not formalized, and no
classical-agreement statement is staged. What *is* proven: the coordinate
ring, comultiplication, counit and antipode are the coefficient Hopf algebra
data on the nose (`mumfordTateGroup_X`, `coeffGroupScheme_mul_unop_hom` and
its siblings), the functor of points is the convolution group of algebra
maps out of the coefficient Hopf algebra (`mumfordTatePointsMulEquiv`), and
the definition specializes correctly on the anchor computations of
`CoeffAnchors.lean` (`mumfordTateGroupUnitIso`, `not_mumfordTateIsGm_unit`). -/
def mumfordTateGroup : Grp (CommAlgCat ℚ)ᵒᵖ := coeffGroupScheme V

/-- The Mumford–Tate group scheme is the affine group scheme of the
coefficient Hopf algebra, on the nose. -/
theorem mumfordTateGroup_eq_coeffGroupScheme :
    mumfordTateGroup V = coeffGroupScheme V := rfl

/-- The memo-§7 shape of the definition: the Mumford–Tate group scheme is
the image of the coordinate Hopf algebra under the pin's equivalence
"commutative Hopf algebras = affine group schemes", unopped. -/
theorem mumfordTateGroup_def :
    mumfordTateGroup V =
      ((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj
        (mumfordTateHopf V)).unop := rfl

/-- The underlying object of the Mumford–Tate group scheme is (the spectrum
of) the coefficient Hopf algebra, on the nose. -/
theorem mumfordTateGroup_X :
    (mumfordTateGroup V).X = op (CommAlgCat.of ℚ (mtCoalgebra V)) := rfl

/-- Round trip through the pin's equivalence: the commutative Hopf algebra
recovered from the Mumford–Tate group scheme is its coordinate Hopf algebra,
on the nose. -/
theorem inverse_mumfordTateGroup :
    (commHopfAlgCatEquivCogrpCommAlgCat ℚ).inverse.obj
      (op (mumfordTateGroup V)) = mumfordTateHopf V := rfl

/-- The **`B`-points of the Mumford–Tate group scheme of `V`**: the
convolution group of algebra maps from the coordinate Hopf algebra into `B`
(`CoeffPoints V B` of `CoeffGroupScheme.lean` under the licensed name). -/
abbrev MumfordTatePoints (B : Type) [CommRing B] [Algebra ℚ B] : Type :=
  CoeffPoints V B

/-- The **rational points** of the Mumford–Tate group scheme of `V`. -/
abbrev mumfordTateRatPoints : Type := MumfordTatePoints V ℚ

variable {V}

/-- **The `B`-points of the Mumford–Tate group scheme are the convolution
group**: the group isomorphism between the convolution group of algebra maps
and the Hom-group into the underlying group object. -/
def mumfordTatePointsMulEquiv (B : Type) [CommRing B] [Algebra ℚ B] :
    MumfordTatePoints V B ≃*
      (op (CommAlgCat.of ℚ B) ⟶ (mumfordTateGroup V).X) :=
  coeffPointsMulEquiv B

/-- **A point of the Mumford–Tate group scheme is determined by its values
on matrix coefficients** (the memo-§7 vocabulary for "determined by the
effect on the tensor spaces of `V`"). -/
theorem MumfordTatePoints.ext_matrixCoeff {B : Type} [CommRing B]
    [Algebra ℚ B] {f g : MumfordTatePoints V B}
    (h : ∀ (p : WordCat V)
      (x : Module.Dual ℚ ((wordFiber V).obj p) ⊗[ℚ] (wordFiber V).obj p),
      f.ofConv (matrixCoeff (wordFiber V) p x) =
        g.ofConv (matrixCoeff (wordFiber V) p x)) : f = g :=
  CoeffPoints.ext_matrixCoeff V h

variable (V)

/-- **The functor of points of the Mumford–Tate group scheme of `V`**:
`coeffPointsFunctor V` under the licensed name. -/
def mumfordTatePointsFunctor : CommAlgCat ℚ ⥤ GrpCat := coeffPointsFunctor V

theorem mumfordTatePointsFunctor_obj (B : CommAlgCat ℚ) :
    (mumfordTatePointsFunctor V).obj B =
      GrpCat.of (op B ⟶ (mumfordTateGroup V).X) := rfl

end Definition

/-! ## The trivial group scheme

`Spec ℚ` as a group object — the comparison target of the trivial anchor —
with its identification against the pin's own trivial group object and the
triviality of its points. -/

section TrivialScheme

/-- **The trivial affine group scheme over `ℚ`** (`Spec ℚ`): the affine
group scheme of the trivial commutative Hopf algebra `ℚ`, in the same
group-object spelling as `mumfordTateGroup`. -/
def trivialGroupScheme : Grp (CommAlgCat ℚ)ᵒᵖ :=
  ((commHopfAlgCatEquivCogrpCommAlgCat ℚ).functor.obj
    (CommHopfAlgCat.of ℚ ℚ)).unop

/-- The underlying object of the trivial group scheme is (the spectrum of)
`ℚ`, on the nose. -/
theorem trivialGroupScheme_X :
    trivialGroupScheme.X = op (CommAlgCat.of ℚ ℚ) := rfl

/-- The underlying object of the trivial group scheme is the monoidal unit
of `(CommAlgCat ℚ)ᵒᵖ` — the terminal object — on the nose. -/
theorem trivialGroupScheme_X_eq_tensorUnit :
    trivialGroupScheme.X = 𝟙_ ((CommAlgCat ℚ)ᵒᵖ) := rfl

/-- **The trivial group scheme is the pin's trivial group object**: the
isomorphism in `Grp (CommAlgCat ℚ)ᵒᵖ` whose underlying morphisms are
identities (the two group structures on the terminal object agree because
every morphism into a terminal object is unique). -/
def trivialGroupSchemeIsoGrpTrivial :
    trivialGroupScheme ≅ Grp.trivial ((CommAlgCat ℚ)ᵒᵖ) where
  hom :=
    haveI : IsMonHom (show trivialGroupScheme.X ⟶
        (Grp.trivial ((CommAlgCat ℚ)ᵒᵖ)).X from 𝟙 trivialGroupScheme.X) :=
      { one_hom := isTerminalTensorUnit.hom_ext _ _
        mul_hom := isTerminalTensorUnit.hom_ext _ _ }
    Grp.homMk (show trivialGroupScheme.X ⟶
      (Grp.trivial ((CommAlgCat ℚ)ᵒᵖ)).X from 𝟙 trivialGroupScheme.X)
  inv :=
    haveI : IsMonHom (show (Grp.trivial ((CommAlgCat ℚ)ᵒᵖ)).X ⟶
        trivialGroupScheme.X from 𝟙 trivialGroupScheme.X) :=
      { one_hom := isTerminalTensorUnit.hom_ext _ _
        mul_hom := isTerminalTensorUnit.hom_ext _ _ }
    Grp.homMk (show (Grp.trivial ((CommAlgCat ℚ)ᵒᵖ)).X ⟶
      trivialGroupScheme.X from 𝟙 trivialGroupScheme.X)
  hom_inv_id := Grp.hom_ext _ _ (Category.id_comp _)
  inv_hom_id := Grp.hom_ext _ _ (Category.id_comp _)

/-- **The points of the trivial group scheme are trivial**: the Hom-group of
`B`-points is a subsingleton for every commutative `ℚ`-algebra `B` (an
algebra map out of `ℚ` is unique). -/
theorem trivialGroupScheme_points_subsingleton (B : Type) [CommRing B]
    [Algebra ℚ B] :
    Subsingleton (op (CommAlgCat.of ℚ B) ⟶ trivialGroupScheme.X) := by
  haveI : Subsingleton (WithConv (ℚ →ₐ[ℚ] B)) :=
    (WithConv.equiv (ℚ →ₐ[ℚ] B)).subsingleton
  exact ((convPointsMulEquiv ℚ ℚ B).symm.toEquiv).subsingleton

end TrivialScheme

/-! ## Calibration on the trivial anchor

The Mumford–Tate group scheme of the unit object (the Tate structure `ℚ(0)`)
is the trivial group scheme — as coordinate Hopf algebras, as group objects,
and on points — riding on the anchor computation `unitCoeffBialgEquiv` of
`CoeffAnchors.lean`. -/

section UnitAnchor

/-- **The coordinate Hopf algebra of the Mumford–Tate group scheme of the
unit object is `ℚ`**: the anchor computation `unitCoeffBialgEquiv`, as an
isomorphism in `CommHopfAlgCat ℚ`. -/
def mumfordTateHopfUnitIso : mumfordTateHopf unitHodgeObj ≅ CommHopfAlgCat.of ℚ ℚ :=
  CommHopfAlgCat.isoMk unitCoeffBialgEquiv

/-- **The trivial-anchor calibration theorem: the Mumford–Tate group scheme
of the unit object is the trivial group scheme**, as group objects in
`(CommAlgCat ℚ)ᵒᵖ`. -/
def mumfordTateGroupUnitIso : mumfordTateGroup unitHodgeObj ≅ trivialGroupScheme :=
  groupSchemeIsoOfBialgEquiv unitCoeffBialgEquiv

/-- The Mumford–Tate group scheme of the unit object is the pin's own
trivial group object (chaining the anchor iso with
`trivialGroupSchemeIsoGrpTrivial`). -/
def mumfordTateGroupUnitIsoGrpTrivial :
    mumfordTateGroup unitHodgeObj ≅ Grp.trivial ((CommAlgCat ℚ)ᵒᵖ) :=
  mumfordTateGroupUnitIso ≪≫ trivialGroupSchemeIsoGrpTrivial

/-- **Every point of the Mumford–Tate group scheme of the unit object is the
identity** (restating the anchor computation under the licensed name). -/
theorem mumfordTatePoints_unit_eq_one (B : Type) [CommRing B] [Algebra ℚ B]
    (f : MumfordTatePoints unitHodgeObj B) : f = 1 :=
  coeffPoints_unit_eq_one B f

/-- Compile-time witness: the points of the Mumford–Tate group scheme of the
unit object form a `Unique` type by instance search. -/
noncomputable example (B : Type) [CommRing B] [Algebra ℚ B] :
    Unique (MumfordTatePoints unitHodgeObj B) := inferInstance

/-- Scheme-side triviality of the unit anchor, under the licensed name. -/
theorem mumfordTateGroup_unit_points_subsingleton (B : Type) [CommRing B]
    [Algebra ℚ B] :
    Subsingleton (op (CommAlgCat.of ℚ B) ⟶ (mumfordTateGroup unitHodgeObj).X) :=
  unitCoeffGroupScheme_points_subsingleton B

end UnitAnchor

/-! ## The staged comparison `Prop`s and the anchor separation

Two named comparison shapes — triviality and the memo's multiplicative
target isomorphism class — with their group-scheme and points consequences,
and the theorem that the unit object satisfies the first and provably NOT
the second: the definition separates the two anchor isomorphism classes. -/

section ComparisonProps

/-- **The staged triviality comparison**: the coordinate Hopf algebra of the
Mumford–Tate group scheme of `V` is isomorphic, as a `ℚ`-bialgebra, to the
trivial Hopf algebra `ℚ`. Proven for the unit object
(`mumfordTateIsTrivial_unit`); no other instance is claimed. -/
def MumfordTateIsTrivial (V : HodgeStructCat.{0} 0) : Prop :=
  Nonempty (mtCoalgebra V ≃ₐc[ℚ] ℚ)

/-- **The staged multiplicative comparison** (the memo's Stage-7 target
isomorphism class for the Tate anchors): the coordinate Hopf algebra of the
Mumford–Tate group scheme of `V` is isomorphic, as a `ℚ`-bialgebra, to the
Laurent Hopf algebra — the pin's coordinate ring of `𝔾ₘ`. This `Prop` is a
comparison *shape*: no `V` is claimed to satisfy it (the memo's Tate-anchor
identification at nonzero weight is staged after the graded re-instantiation
of the coefficient spine, and the weight-0 CM-type computation is likewise
staged later); the unit object provably does NOT satisfy it
(`not_mumfordTateIsGm_unit`). -/
def MumfordTateIsGm (V : HodgeStructCat.{0} 0) : Prop :=
  Nonempty (mtCoalgebra V ≃ₐc[ℚ] LaurentPolynomial ℚ)

/-- **The unit object satisfies the triviality comparison** (the trivial
anchor, in `Prop` form). -/
theorem mumfordTateIsTrivial_unit : MumfordTateIsTrivial unitHodgeObj :=
  ⟨unitCoeffBialgEquiv⟩

/-- A triviality witness upgrades to an isomorphism of group schemes onto
the trivial group scheme. -/
theorem nonempty_iso_trivial_of_isTrivial {V : HodgeStructCat.{0} 0}
    (h : MumfordTateIsTrivial V) :
    Nonempty (mumfordTateGroup V ≅ trivialGroupScheme) :=
  h.map fun e => groupSchemeIsoOfBialgEquiv e

/-- A multiplicative-comparison witness upgrades to an isomorphism of group
schemes onto the multiplicative group scheme of `CoeffAnchors.lean`. -/
theorem nonempty_iso_gm_of_isGm {V : HodgeStructCat.{0} 0}
    (h : MumfordTateIsGm V) :
    Nonempty (mumfordTateGroup V ≅ gmGroupScheme) :=
  h.map fun e => groupSchemeIsoOfBialgEquiv e

/-- **If the multiplicative comparison holds for `V`, the points of its
Mumford–Tate group scheme are the unit groups**: for every commutative
`ℚ`-algebra `B`, the `B`-points are group-isomorphic to `Bˣ` (through the
generic points transport and the anchor identification
`gmPointsMulEquiv`). -/
theorem mumfordTatePoints_units_of_isGm {V : HodgeStructCat.{0} 0}
    (h : MumfordTateIsGm V) (B : Type) [CommRing B] [Algebra ℚ B] :
    Nonempty (MumfordTatePoints V B ≃* Bˣ) :=
  h.map fun e =>
    (mumfordTatePointsMulEquiv B).trans
      ((pointsMulEquivOfGrpIso (groupSchemeIsoOfBialgEquiv e)
        (op (CommAlgCat.of ℚ B))).trans (gmPointsMulEquiv B))

/-- **The trivial Hopf algebra is not the Laurent Hopf algebra**: there is
no `ℚ`-bialgebra equivalence `ℚ ≃ₐc[ℚ] LaurentPolynomial ℚ` — the engine of
the anchor separation, proved through the points: such an equivalence would
transport the (subsingleton) rational points of `Spec ℚ` onto `ℚˣ`. -/
theorem bialgEquiv_rat_laurent_false (e : ℚ ≃ₐc[ℚ] LaurentPolynomial ℚ) :
    False := by
  have i : trivialGroupScheme ≅ gmGroupScheme := groupSchemeIsoOfBialgEquiv e
  haveI hsub : Subsingleton (op (CommAlgCat.of ℚ ℚ) ⟶ trivialGroupScheme.X) :=
    trivialGroupScheme_points_subsingleton ℚ
  have equiv := (pointsMulEquivOfGrpIso i (op (CommAlgCat.of ℚ ℚ))).trans
    (gmPointsMulEquiv ℚ)
  haveI : Subsingleton ℚˣ := (equiv.symm.toEquiv).subsingleton
  have h2 : (Units.mk0 (2 : ℚ) (by norm_num)) = 1 := Subsingleton.elim _ _
  have h3 := congrArg Units.val h2
  norm_num at h3

/-- **The two staged comparisons are mutually exclusive**: no `V` satisfies
both the triviality and the multiplicative comparison. -/
theorem not_mumfordTateIsGm_of_isTrivial {V : HodgeStructCat.{0} 0}
    (hT : MumfordTateIsTrivial V) : ¬ MumfordTateIsGm V := by
  intro hG
  obtain ⟨eT⟩ := hT
  obtain ⟨eG⟩ := hG
  exact bialgEquiv_rat_laurent_false (eT.symm.trans eG)

/-- **The anchor-separation theorem**: the Mumford–Tate group scheme of the
unit object does NOT satisfy the multiplicative comparison — the definition
distinguishes the trivial anchor from the memo's multiplicative target
isomorphism class. -/
theorem not_mumfordTateIsGm_unit : ¬ MumfordTateIsGm unitHodgeObj :=
  not_mumfordTateIsGm_of_isTrivial mumfordTateIsTrivial_unit

end ComparisonProps

/-! ## The staged generation statement (memo §7 remark (iii))

The vocabulary-level surrogate, in this development, for "the Mumford–Tate
group scheme is a closed subgroup scheme of `GL(V)`": the matrix
coefficients of the two single-letter words generate the coordinate Hopf
algebra as a `ℚ`-algebra. Stated as a named `Prop` only — the memo stages it
as a statement (Hopf-image machinery is not in the pin), and nothing here
claims it holds. -/

section GenerationProp

/-- **The staged single-letter generation statement**: the coordinate Hopf
algebra of the Mumford–Tate group scheme of `V` is generated, as a
`ℚ`-algebra, by the matrix coefficients of the two single-letter words
`(1, 0)` (the word `V`) and `(0, 1)` (the word `V^∨`). This is the
vocabulary-level surrogate for the classical "the Mumford–Tate group is a
closed subgroup scheme of `GL(V)`" (memo §7 remark (iii)); it is a named
`Prop` only, and no proof is claimed anywhere in this development. -/
def MumfordTateWordGenerated (V : HodgeStructCat.{0} 0) : Prop :=
  Algebra.adjoin ℚ
      (Set.range ⇑(matrixCoeff (wordFiber V) ((1, 0) : WordCat V)) ∪
        Set.range ⇑(matrixCoeff (wordFiber V) ((0, 1) : WordCat V))) = ⊤

end GenerationProp

end HodgePilot
