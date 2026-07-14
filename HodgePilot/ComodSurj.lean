import HodgePilot.ComodEquiv
import HodgePilot.ComodFull

/-! # Stage-6 essential-surjectivity substrate: matrix-coefficient comodule
homomorphisms and the cofree embedding

Track B unit B9, Branch A items E2b/E2a (the comodule-side substrate of the
Stage-6 ladder of `reconstruction_design_memo.md` §6 Stage 6, §11 R3 —
citations of the memo's names), building on the proven E1
(`toComod_full_of_polarizable` in `HodgePilot.ComodFull`).

Main results:

* **`matrixCoeffComodHom`** (E2b device) — for a word `p` and a functional
  `f` on the word fiber, the map `v ↦ matrixCoeff (f ⊗ v)` is a comodule
  homomorphism from the tautological word comodule to the regular comodule
  of `mtCoalgebra V` (the licensed name carries the Mumford–Tate caveat
  below, verbatim); the intertwining law is a generator computation through
  `coeffCoaction_apply` and `coeffComul_matrixCoeff`.

* **`iSup_range_matrixCoeffComodHom_eq_top`** (E2b) — the matrix-coefficient
  comodule homomorphisms out of the tautological word comodules have ranges
  jointly spanning the regular comodule. A generator computation; no
  decomposition of the regular comodule into summands is claimed.

* **`coactionCoordHom` / `exists_mono_biproduct_regular`** (E2a) — the
  coaction coordinates of a finite-dimensional comodule against the
  coordinate functionals of a basis are comodule homomorphisms into the
  regular comodule, jointly injective by the counit law; hence every
  finite-dimensional `mtCoalgebra V`-comodule admits a comodule monomorphism
  into a finite biproduct of copies of the regular comodule. A comodule-side
  statement only; no functor-level claim.

* **`essSurj_toComod_of_polarizable`** (E3) — for polarizable `V`, every
  finite-dimensional `mtCoalgebra V`-comodule is isomorphic to a value of
  `toComod V` [staged codomain per reconstruction memo §6 Stage 6 — do not
  exceed]. Stated in existence form; no equivalence is packaged here. The
  proof route: the coaction embeds `M` into the cofree comodule
  `M ⊗ mtCoalgebra V` (`cofreeComodule`); by E2b its image is covered by the
  range of a comodule homomorphism out of a member of `⟨V⟩`
  (`coverProp_range_coactionCofreeHom`); comodule-hom preimages of
  coaction-stable submodules are sub-Hodge-structures on members
  (`comapSubHodge`, through the member implementation identity
  `mixLeft_pieceFunctional_memberCoaction`), so the polarization splitting of
  `Semisimple.lean` cuts out a member mapped bijectively onto the image.

* **`toComod_isEquivalence` / `toComod_isEquivalence_of_polarizable`**
  (E4) — for polarizable `V`, the comparison functor `toComod V` is an
  equivalence of `⟨V⟩` with the category of finite-dimensional comodules
  over the coalgebra underlying its coefficient Hopf algebra (the
  'Mumford–Tate' object strictly in the reconstruction-memo-§7 sense; the
  definitional caveat — no proven agreement with the classical Mumford–Tate
  group — propagates verbatim). The functor-level
  `(toComod V).IsEquivalence` is exported; the `Nonempty` existence form is
  kept as a corollary for the device surface. Fullness and faithfulness
  hold unconditionally (`toComod_full`, `toComod_faithful`); the
  polarizability hypothesis is consumed only by essential surjectivity,
  discharged as a local fact — never as a global instance. The equivalence
  is plain `ℚ`-linear; the monoidal/tensor structures of the two sides are
  not compared. No unqualified Tannaka-type or duality-type claim is made.

## What is NOT claimed (standing claim ceilings)

* **This is not a Tannaka reconstruction or duality theorem.** The codomain
  `FComodCat ℚ (mtCoalgebra V)` is the category of finite-dimensional
  comodules over the CONSTRUCTED coefficient coalgebra of the word diagram
  of `V` — a staged object built in `CoeffCoalgebra.lean`, recovered from
  the word fiber functor as its coend (that much IS constructed and is not
  disclaimed). What is NOT claimed is the strong Tannakian content: no
  `Aut^⊗(ω)` identification and no tensor content is claimed — the
  equivalence is plain `ℚ`-linear; the monoidal/tensor structures of the
  two sides are not compared (equivalently, the codomain is comodules over
  the coalgebra underlying the constructed Hopf algebra). An equivalence
  with this staged codomain in this plain-linear sense is not a
  reconstruction statement, and none is asserted. "Tannaka", "Tannakian",
  "reconstruction" and "duality" appear in this module only inside
  negations or citations of the design memo's names.
* Every statement here carries explicit per-object polarizability
  hypotheses (`hV : V.Polarizable`, or the polarization data it yields). No
  category-level semisimplicity is asserted anywhere: the splitting steps
  quantify over the polarized objects actually in hand.
* **CAVEAT (definitional honesty, standing for every use of the name):** the
  agreement of `mumfordTateGroup V` with the *classical* Mumford–Tate group
  of `V` — the smallest `ℚ`-algebraic subgroup of `GL(V)` whose real points
  contain the image of the Deligne torus, equivalently the Zariski closure
  of that image — is **not proven** here and is not asserted anywhere in
  this development. The Deligne-torus side is not formalized (the memo §5
  rejected that route as formalization-hostile), and the memo stages no
  classical-agreement statement; the name is used strictly in the memo-§7
  sense.
* The finite-biproduct instances installed on `ComodCat ℚ (mtCoalgebra V)`
  below are derived from the binary biproducts and zero object of
  `ComodCat.lean`; no abelian structure on `ComodCat` is constructed or
  claimed. Nothing here makes the Hodge conjecture statable.
-/

open CategoryTheory Limits Opposite Module MonoidalCategory

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Pairing helpers

Two composition laws for the scalar-extraction pairing `pairLeft` of
`ComodEquiv.lean`, and the basis expansion of an arbitrary element of
`M ⊗ A` through `pairLeft` against coordinate functionals. -/

section PairingMore

variable {M A A' : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup A'] [Module ℚ A']

/-- `pairLeft` absorbs the inverse associator: pairing the left factor after
reassociating `M ⊗ (A ⊗ A')` is pairing the left factor directly. -/
theorem rTensor_pairLeft_assoc_symm (f : Module.Dual ℚ M) :
    LinearMap.rTensor A' (pairLeft f) ∘ₗ
        (TensorProduct.assoc ℚ M A A').symm.toLinearMap =
      pairLeft (A := A ⊗[ℚ] A') f := by
  refine TensorProduct.ext' fun m w => ?_
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a a' =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, pairLeft_tmul,
        TensorProduct.smul_tmul']
  | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add] at hx hy ⊢
      rw [hx, hy]

/-- `pairLeft` intertwines maps applied to the right factor. -/
theorem pairLeft_lTensor (f : Module.Dual ℚ M) (g : A →ₗ[ℚ] A') :
    pairLeft f ∘ₗ LinearMap.lTensor M g = g ∘ₗ pairLeft f := by
  refine TensorProduct.ext' fun m a => ?_
  simp

/-- Basis expansion through `pairLeft`: any element of `M ⊗ A` is recovered
from its pairings against the coordinate functionals of a basis of `M`. -/
theorem sum_tmul_pairLeft {ι : Type} [Fintype ι] (b : Basis ι ℚ M)
    (w : M ⊗[ℚ] A) :
    ∑ i, b i ⊗ₜ[ℚ] pairLeft (b.coord i) w = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul m a =>
      have hstep : ∀ i : ι,
          b i ⊗ₜ[ℚ] pairLeft (b.coord i) (m ⊗ₜ[ℚ] a)
            = (b.coord i m • b i) ⊗ₜ[ℚ] a := fun i => by
        rw [pairLeft_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hm : (∑ i, b.coord i m • b i) = m := by
        simp only [Basis.coord_apply]
        exact b.sum_repr m
      rw [Finset.sum_congr rfl fun i _ => hstep i, ← TensorProduct.sum_tmul,
        hm]
  | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx,
        hy]

end PairingMore

/-! ## The matrix-coefficient comodule homomorphisms (E2b device)

For a functional `f` on a word fiber, `v ↦ matrixCoeff (f ⊗ v)` intertwines
the tautological coaction with the comultiplication of the regular comodule:
the generator identity `coeffComul_matrixCoeff` says exactly that the
comultiplication of a matrix coefficient is its expansion through the dual
basis, which is the image of the tautological coaction under pairing. -/

section MatrixCoeffHom

variable (V : HodgeStructCat.{0} 0)

/-- **The matrix-coefficient comodule homomorphism** (E2b device): for a word
`p` and a functional `f` on its fiber, the map `v ↦ matrixCoeff (f ⊗ v)`
from the tautological word comodule to the regular comodule of
`mtCoalgebra V` (Mumford–Tate caveat as in the module docstring). -/
def matrixCoeffComodHom (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) :
    ComodHom ℚ (mtCoalgebra V) ((wordFiber V).obj p) (mtCoalgebra V) where
  toLinearMap := matrixCoeff (wordFiber V) p ∘ₗ
    TensorProduct.mk ℚ (Module.Dual ℚ ((wordFiber V).obj p))
      ((wordFiber V).obj p) f
  coaction_comm := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, coeffComodule_coaction,
      coeffCoaction_apply, TensorProduct.mk_apply, map_sum,
      LinearMap.rTensor_tmul, Comodule.coaction_eq_comul,
      CoeffCoalgebra.comul_def, coeffComul_matrixCoeff]

@[simp] theorem matrixCoeffComodHom_toLinearMap (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) :
    (matrixCoeffComodHom V p f).toLinearMap = matrixCoeff (wordFiber V) p ∘ₗ
      TensorProduct.mk ℚ (Module.Dual ℚ ((wordFiber V).obj p))
        ((wordFiber V).obj p) f := rfl

@[simp] theorem matrixCoeffComodHom_apply (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    matrixCoeffComodHom V p f v = matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v) :=
  rfl

/-- **E2b**: the matrix-coefficient comodule homomorphisms out of the
tautological word comodules have ranges jointly spanning the regular
comodule. A generator computation; no decomposition of the regular comodule
into summands is claimed. -/
theorem iSup_range_matrixCoeffComodHom_eq_top :
    (⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
      LinearMap.range (matrixCoeffComodHom V p f).toLinearMap) = ⊤ := by
  set S : Submodule ℚ (mtCoalgebra V) :=
    ⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
      LinearMap.range (matrixCoeffComodHom V p f).toLinearMap with hSdef
  have hq : S.mkQ = (0 : mtCoalgebra V →ₗ[ℚ] mtCoalgebra V ⧸ S) := by
    apply CoeffCoalgebra.lhom_ext
    intro p
    refine TensorProduct.ext' fun f v => ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    have hmem : matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v)
        ∈ LinearMap.range (matrixCoeffComodHom V p f).toLinearMap :=
      ⟨v, rfl⟩
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem f hmem)
  rw [Submodule.eq_top_iff']
  intro x
  have hx := LinearMap.congr_fun hq x
  rw [Submodule.mkQ_apply, LinearMap.zero_apply] at hx
  exact (Submodule.Quotient.mk_eq_zero S).mp hx

end MatrixCoeffHom

/-! ## Coaction coordinates and the cofree embedding (E2a)

For a finite-dimensional comodule `M` over any `ℚ`-coalgebra `A`, the
coaction coordinates `m ↦ (f ⊗ 1)(ρ m)` against functionals `f` are comodule
homomorphisms into the regular comodule (coassociativity), and against the
coordinate functionals of a basis they are jointly injective (the counit
law). -/

section CoordHom

variable {A : Type} [AddCommGroup A] [Module ℚ A] [Coalgebra ℚ A]
  {M : Type} [AddCommGroup M] [Module ℚ M] [Comodule ℚ A M]

/-- **The coaction coordinate** of a comodule against a functional:
`m ↦ (f ⊗ 1)(ρ m)`, a comodule homomorphism into the regular comodule. The
intertwining law is coassociativity. -/
def coactionCoordHom (f : Module.Dual ℚ M) : ComodHom ℚ A M A where
  toLinearMap := pairLeft f ∘ₗ Comodule.coaction (R := ℚ) (A := A) (M := M)
  coaction_comm := by
    refine LinearMap.ext fun m => ?_
    simp only [LinearMap.comp_apply, Comodule.coaction_eq_comul]
    rw [LinearMap.rTensor_comp_apply, Comodule.coaction_coassoc_apply]
    have h1 := LinearMap.congr_fun
      (rTensor_pairLeft_assoc_symm (A := A) (A' := A) f)
      (LinearMap.lTensor M (Coalgebra.comul (R := ℚ) (A := A))
        (Comodule.coaction (R := ℚ) (A := A) m))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1]
    exact LinearMap.congr_fun
      (pairLeft_lTensor f (Coalgebra.comul (R := ℚ) (A := A)))
      (Comodule.coaction (R := ℚ) (A := A) m)

@[simp] theorem coactionCoordHom_apply (f : Module.Dual ℚ M) (m : M) :
    coactionCoordHom (A := A) f m
      = pairLeft f (Comodule.coaction (R := ℚ) (A := A) m) := rfl

/-- Basis expansion of the coaction through its coordinates. -/
theorem coaction_eq_sum_coordHom {ι : Type} [Fintype ι] (b : Basis ι ℚ M)
    (m : M) :
    Comodule.coaction (R := ℚ) (A := A) m
      = ∑ i, b i ⊗ₜ[ℚ] coactionCoordHom (A := A) (b.coord i) m :=
  (sum_tmul_pairLeft b (Comodule.coaction (R := ℚ) (A := A) m)).symm

/-- **Joint injectivity of the coaction coordinates** (the counit law): an
element killed by every basis coordinate of the coaction is zero. -/
theorem eq_zero_of_forall_coactionCoordHom_eq_zero {ι : Type} [Fintype ι]
    (b : Basis ι ℚ M) {m : M}
    (h : ∀ i, coactionCoordHom (A := A) (b.coord i) m = 0) : m = 0 := by
  have hm := Comodule.coaction_counit_apply (R := ℚ) (A := A) m
  rw [coaction_eq_sum_coordHom b m] at hm
  simp only [map_sum, LinearMap.lTensor_tmul] at hm
  have hterm : ∀ i : ι,
      TensorProduct.rid ℚ M
          (b i ⊗ₜ[ℚ] Coalgebra.counit (R := ℚ) (A := A)
            (coactionCoordHom (A := A) (b.coord i) m)) = 0 := fun i => by
    rw [h i, map_zero, TensorProduct.tmul_zero, map_zero]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_const_zero] at hm
  exact hm.symm

end CoordHom

/-! ## Finite biproducts on the bundled comodule category

Derived from the binary biproducts and zero object of `ComodCat.lean`
through the pin's binary-and-terminal construction. -/

section ComodBiproducts

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
  [Coalgebra R A]

instance comodCatHasFiniteProducts : HasFiniteProducts (ComodCat R A) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance comodCatHasFiniteBiproducts : HasFiniteBiproducts (ComodCat R A) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end ComodBiproducts

/-! ## E2a: the cofree embedding into a finite biproduct of regulars -/

section EmbedRegular

variable (V : HodgeStructCat.{0} 0)

/-- **E2a**: every finite-dimensional `mtCoalgebra V`-comodule admits a
comodule monomorphism into a finite biproduct of copies of the regular
comodule. A comodule-side statement only; no functor-level claim. -/
theorem exists_mono_biproduct_regular (M : FComodCat ℚ (mtCoalgebra V)) :
    ∃ (n : ℕ)
      (φ : (ObjectProperty.ι (ComodCat.isFinite ℚ (mtCoalgebra V))).obj M ⟶
        ⨁ (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))),
      Mono φ := by
  set b := Module.finBasis ℚ M.carrier with hb
  refine ⟨Module.finrank ℚ M.carrier,
    biproduct.lift (fun i =>
      (⟨coactionCoordHom (A := mtCoalgebra V) (b.coord i)⟩ :
        (ObjectProperty.ι (ComodCat.isFinite ℚ (mtCoalgebra V))).obj M ⟶
          ComodCat.regular ℚ (mtCoalgebra V))), ?_⟩
  constructor
  intro Z g h w
  refine ComodCat.hom_ext _ _ (ComodHom.ext fun z => ?_)
  set gx : M.carrier := g.toComodHom z with hgx
  set hx : M.carrier := h.toComodHom z with hhx
  have key : ∀ i, coactionCoordHom (A := mtCoalgebra V) (b.coord i) gx
      = coactionCoordHom (A := mtCoalgebra V) (b.coord i) hx := by
    intro i
    have hw := congrArg
      (fun t : Z ⟶ ⨁ (fun _ : Fin (Module.finrank ℚ M.carrier) =>
        ComodCat.regular ℚ (mtCoalgebra V)) => t ≫ biproduct.π _ i) w
    simp only [Category.assoc, biproduct.lift_π] at hw
    exact congrArg
      (fun t : Z ⟶ ComodCat.regular ℚ (mtCoalgebra V) =>
        t.toComodHom z) hw
  have hsub : ∀ i, coactionCoordHom (A := mtCoalgebra V) (b.coord i)
      (gx - hx) = 0 := fun i => by
    rw [map_sub, key i, sub_self]
  have h0 := eq_zero_of_forall_coactionCoordHom_eq_zero b hsub
  show gx = hx
  exact sub_eq_zero.mp h0

end EmbedRegular

/-! ## The member implementation identity

The implementation identity of `ComodFull.lean` (`mixLeft` against the piece
functional implements the Hodge piece projections through the tautological
coaction), extended from word objects to every member of `⟨V⟩` through the
presentation legs. -/

section MemberImplementation

variable (V : HodgeStructCat.{0} 0)

/-- **The member implementation identity**: mixing the transported coaction
of a member of `⟨V⟩` against the piece functional implements the Hodge piece
projection on rational vectors of the member's carrier. -/
theorem mixLeft_pieceFunctional_memberCoaction (ab : ℤ × ℤ)
    (X : GeneratedSub V) (x : X.obj.carrier) :
    mixLeft (pieceFunctional V ab) ((thePresentation V X).coaction x)
      = pieceMap X.obj ab x := by
  rw [(thePresentation V X).coaction_apply, map_sum]
  have hj : ∀ j, mixLeft (pieceFunctional V ab)
      (LinearMap.rTensor (mtCoalgebra V)
        ((thePresentation V X).inj j).toLinearMap
        (wordCoaction V ((thePresentation V X).w j)
          (((thePresentation V X).proj j).toLinearMap x)))
      = pieceMap X.obj ab
          (((thePresentation V X).inj j).toLinearMap
            (((thePresentation V X).proj j).toLinearMap x)) := by
    intro j
    have h1 := LinearMap.congr_fun
      (mixLeft_rTensor (pieceFunctional V ab)
        ((thePresentation V X).inj j).toLinearMap)
      (wordCoaction V ((thePresentation V X).w j)
        (((thePresentation V X).proj j).toLinearMap x))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, mixLeft_pieceFunctional_wordCoaction]
    exact (pieceMap_naturality ((thePresentation V X).inj j) ab _).symm
  rw [Finset.sum_congr rfl fun j _ => hj j, ← map_sum]
  exact congrArg (pieceMap X.obj ab) ((thePresentation V X).total_apply x)

end MemberImplementation

/-! ## Kernels of tensored maps over a field -/

section KerTensor

variable {M₁ M₂ Q : Type} [AddCommGroup M₁] [Module ℚ M₁]
  [AddCommGroup M₂] [Module ℚ M₂] [AddCommGroup Q] [Module ℚ Q]

/-- Over `ℚ`, the kernel of `f ⊗ 1_Q` is the image of `(ker f) ⊗ Q`
(flatness of every module over a field). -/
theorem ker_rTensor_eq_range_rTensor_subtype (f : M₁ →ₗ[ℚ] M₂) :
    LinearMap.ker (LinearMap.rTensor Q f)
      = LinearMap.range (LinearMap.rTensor Q (LinearMap.ker f).subtype) := by
  have hex : Function.Exact ((LinearMap.ker f).subtype) f.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict,
      Submodule.range_subtype]
  have hT := rTensor_exact (R := ℚ) Q hex (LinearMap.surjective_rangeRestrict f)
  have hcomp : LinearMap.rTensor Q f
      = LinearMap.rTensor Q
          ((LinearMap.range f).subtype ∘ₗ f.rangeRestrict) := by
    rw [subtype_comp_rangeRestrict]
  rw [hcomp, LinearMap.rTensor_comp]
  refine (LinearMap.ker_comp_of_ker_eq_bot _ ?_).trans hT.linearMap_ker_eq
  rw [LinearMap.ker_eq_bot]
  exact Module.Flat.rTensor_preserves_injective_linearMap _
    (Submodule.injective_subtype _)

end KerTensor

/-! ## Comodule-hom preimages of stable submodules are sub-Hodge-structures

For a member `X` of `⟨V⟩`, a comodule homomorphism `g` out of the
transported comodule on its carrier, and a coaction-stable submodule `S` of
the target, the preimage of `S` is projection-stable: the piece projections
are implemented through the coaction (member implementation identity), the
coaction of a preimage element lands in `ker(mkQ ∘ g) ⊗ A` by field
exactness, and `mixLeft` carries that tensor factorization to the base
change of the preimage. -/

section ComapSubHodge

variable (V : HodgeStructCat.{0} 0)
variable {T : Type} [AddCommGroup T] [Module ℚ T]
  [Comodule ℚ (mtCoalgebra V) T]

/-- The core computation for `comapSubHodge`: the piece maps of a member
carry the (kernel-of-`mkQ` spelling of the) preimage of a coaction-stable
submodule into its own base change. -/
theorem pieceMap_mem_of_comodHom (X : GeneratedSub V)
    (g : ComodHom ℚ (mtCoalgebra V) X.obj.carrier T) (S : Submodule ℚ T)
    (hS : ∀ t ∈ S, Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
      ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V) S.subtype))
    (ab : ℤ × ℤ) {x : X.obj.carrier}
    (hx : x ∈ LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap)) :
    pieceMap X.obj ab x ∈ LinearMap.range
      ((LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap)).subtype.baseChange ℂ) := by
  set N := LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap) with hN
  have hgx : g.toLinearMap x ∈ S := by
    have hx' := hx
    rw [hN, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hx'
    exact hx'
  have hker : LinearMap.rTensor (mtCoalgebra V) (S.mkQ ∘ₗ g.toLinearMap)
      ((thePresentation V X).coaction x) = 0 := by
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply]
    have hg := LinearMap.congr_fun g.coaction_comm x
    simp only [LinearMap.comp_apply] at hg
    rw [memberComodule_coaction] at hg
    rw [hg]
    obtain ⟨u, hu⟩ := hS _ hgx
    rw [← hu, ← LinearMap.rTensor_comp_apply]
    have hz : S.mkQ ∘ₗ S.subtype = 0 := by
      refine LinearMap.ext fun s => ?_
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
        LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact s.2
    rw [hz, LinearMap.rTensor_zero, LinearMap.zero_apply]
  have hmem : (thePresentation V X).coaction x
      ∈ LinearMap.ker
          (LinearMap.rTensor (mtCoalgebra V) (S.mkQ ∘ₗ g.toLinearMap)) :=
    hker
  rw [ker_rTensor_eq_range_rTensor_subtype] at hmem
  obtain ⟨w, hw⟩ := hmem
  rw [← mixLeft_pieceFunctional_memberCoaction V ab X x, ← hw]
  have hmix := LinearMap.congr_fun
    (mixLeft_rTensor (pieceFunctional V ab) N.subtype) w
  simp only [LinearMap.comp_apply] at hmix
  rw [hmix]
  refine ⟨mixLeft (pieceFunctional V ab) w, ?_⟩
  exact congrFun (LinearMap.baseChange_eq_ltensor _) _

/-- **Comodule-hom preimages are sub-Hodge-structures**: the preimage of a
coaction-stable submodule of the target under a comodule homomorphism out of
a member of `⟨V⟩` is projection-stable. (Membership unfolds through
`mem_comapSubHodge_iff`.) -/
def comapSubHodge (X : GeneratedSub V)
    (g : ComodHom ℚ (mtCoalgebra V) X.obj.carrier T) (S : Submodule ℚ T)
    (hS : ∀ t ∈ S, Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
      ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V) S.subtype)) :
    SubHodge X.obj.str where
  toSubmodule := LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap)
  proj_stable := by
    intro pq z hz
    obtain ⟨w, rfl⟩ := hz
    induction w using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero]
        exact Submodule.zero_mem _
    | tmul c y =>
        rw [LinearMap.baseChange_tmul]
        have h1 : (c ⊗ₜ[ℚ]
              ((LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap)).subtype y) :
              ℂ ⊗[ℚ] X.obj.carrier)
            = c • ((1 : ℂ) ⊗ₜ[ℚ]
                (LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap)).subtype y) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, Submodule.coe_smul]
        exact Submodule.smul_mem _ c
          (pieceMap_mem_of_comodHom V X g S hS pq y.2)
    | add x₁ x₂ hx₁ hx₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx₁ hx₂

theorem mem_comapSubHodge_iff (X : GeneratedSub V)
    (g : ComodHom ℚ (mtCoalgebra V) X.obj.carrier T) (S : Submodule ℚ T)
    (hS : ∀ t ∈ S, Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
      ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V) S.subtype))
    {x : X.obj.carrier} :
    x ∈ (comapSubHodge V X g S hS).toSubmodule ↔ g.toLinearMap x ∈ S := by
  show x ∈ LinearMap.ker (S.mkQ ∘ₗ g.toLinearMap) ↔ _
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]

end ComapSubHodge

/-! ## Members from sub-Hodge-structures: polarization-split retracts -/

section SubMember

variable (V : HodgeStructCat.{0} 0)

/-- The induced object of a sub-Hodge-structure of a member is again a
member: the polarization splitting exhibits it as a retract of the member,
and `⟨V⟩` is closed under retracts. -/
def subMember (X : GeneratedSub V) (P : Polarization X.obj.str)
    (N : SubHodge X.obj.str) : GeneratedSub V :=
  ⟨HodgeStructCat.of ↥N.toSubmodule (X.obj.str.sub N),
    mem_of_retract V N.inclHom ((P.splitIso' N).inv ≫ P.splitFst N)
      (by
        rw [P.splitInl_comp_splitIso_hom N, Category.assoc,
          Iso.hom_inv_id_assoc]
        exact P.splitInl_comp_splitFst N)
      X.property⟩

/-- The inclusion of a sub-Hodge-structure member into the ambient member. -/
def subMemberIncl (X : GeneratedSub V) (P : Polarization X.obj.str)
    (N : SubHodge X.obj.str) : subMember V X P N ⟶ X :=
  ObjectProperty.homMk N.inclHom

/-- The concrete binary product of two members, as a member (closure of
`⟨V⟩` under biproducts, transported along `prodIsoBiprod`). -/
def prodMember (X Y : GeneratedSub V) : GeneratedSub V :=
  ⟨HodgeStructCat.of (X.obj.carrier × Y.obj.carrier)
      (X.obj.str.prod Y.obj.str),
    mem_of_iso V (HodgeStructCat.prodIsoBiprod X.obj Y.obj)
      (biprod_mem V X.property Y.property)⟩

/-- The first projection of the product member. -/
def prodMemberFst (X Y : GeneratedSub V) : prodMember V X Y ⟶ X :=
  ObjectProperty.homMk (X.obj.str.fstHom Y.obj.str)

/-- The second projection of the product member. -/
def prodMemberSnd (X Y : GeneratedSub V) : prodMember V X Y ⟶ Y :=
  ObjectProperty.homMk (X.obj.str.sndHom Y.obj.str)

end SubMember

/-! ## The covering property (internal device for E3)

A submodule of a comodule `T` is *covered* if it lies inside the range of a
comodule homomorphism out of a polarized member of `⟨V⟩`. Covered submodules
are closed under `⊔` (the product member) and finite suprema; the base cases
for E3 are the matrix-coefficient homomorphisms composed with the biproduct
injections. -/

section Cover

variable (V : HodgeStructCat.{0} 0)
variable {T : Type} [AddCommGroup T] [Module ℚ T]
  [Comodule ℚ (mtCoalgebra V) T]

/-- `S` is covered by the range of a comodule homomorphism out of a
polarized member of `⟨V⟩` (internal device for E3; proven and consumed in
this module). -/
def CoveredSub (S : Submodule ℚ T) : Prop :=
  ∃ (X : GeneratedSub V) (_ : Polarization X.obj.str)
    (g : ComodHom ℚ (mtCoalgebra V) X.obj.carrier T),
    S ≤ LinearMap.range g.toLinearMap

theorem coveredSub_mono {S₁ S₂ : Submodule ℚ T} (h : S₁ ≤ S₂)
    (hc : CoveredSub V S₂) : CoveredSub V S₁ := by
  obtain ⟨X, P, g, hg⟩ := hc
  exact ⟨X, P, g, le_trans h hg⟩

theorem coveredSub_bot (P₀ : Polarization V.str) :
    CoveredSub V (⊥ : Submodule ℚ T) :=
  ⟨(wordIncl V).obj ((0, 0) : WordCat V), wordPolarization P₀ (0, 0), 0,
    bot_le⟩

theorem coveredSub_sup {S₁ S₂ : Submodule ℚ T} (h₁ : CoveredSub V S₁)
    (h₂ : CoveredSub V S₂) : CoveredSub V (S₁ ⊔ S₂) := by
  obtain ⟨X, P, g, hg⟩ := h₁
  obtain ⟨Y, Q, k, hk⟩ := h₂
  refine ⟨prodMember V X Y, P.prod Q,
    g.comp (memberComodHom (prodMemberFst V X Y)) +
      k.comp (memberComodHom (prodMemberSnd V X Y)), sup_le ?_ ?_⟩
  · intro t ht
    obtain ⟨x, rfl⟩ := hg ht
    refine ⟨((x, 0) : X.obj.carrier × Y.obj.carrier), ?_⟩
    show (g.comp (memberComodHom (prodMemberFst V X Y)) +
        k.comp (memberComodHom (prodMemberSnd V X Y))) (x, 0)
      = g.toLinearMap x
    have hf : (memberComodHom (prodMemberFst V X Y)) ((x, 0) :
        X.obj.carrier × Y.obj.carrier) = x := rfl
    have hs : (memberComodHom (prodMemberSnd V X Y)) ((x, 0) :
        X.obj.carrier × Y.obj.carrier) = 0 := rfl
    rw [ComodHom.add_apply, ComodHom.comp_apply, ComodHom.comp_apply, hf, hs,
      map_zero, add_zero]
    rfl
  · intro t ht
    obtain ⟨y, rfl⟩ := hk ht
    refine ⟨((0, y) : X.obj.carrier × Y.obj.carrier), ?_⟩
    show (g.comp (memberComodHom (prodMemberFst V X Y)) +
        k.comp (memberComodHom (prodMemberSnd V X Y))) (0, y)
      = k.toLinearMap y
    have hf : (memberComodHom (prodMemberFst V X Y)) ((0, y) :
        X.obj.carrier × Y.obj.carrier) = 0 := rfl
    have hs : (memberComodHom (prodMemberSnd V X Y)) ((0, y) :
        X.obj.carrier × Y.obj.carrier) = y := rfl
    rw [ComodHom.add_apply, ComodHom.comp_apply, ComodHom.comp_apply, hf, hs,
      map_zero, zero_add]
    rfl

theorem coveredSub_biSup {ι : Type} (P₀ : Polarization V.str) (s : Finset ι)
    (Q : ι → Submodule ℚ T) (hQ : ∀ i, CoveredSub V (Q i)) :
    CoveredSub V (⨆ i ∈ s, Q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hempty : (⨆ i ∈ (∅ : Finset ι), Q i) = (⊥ : Submodule ℚ T) := by
        simp
      rw [hempty]
      exact coveredSub_bot V P₀
  | insert a s ha ih =>
      rw [Finset.iSup_insert]
      exact coveredSub_sup V (hQ a) ih

end Cover

/-! ## The split-and-corestrict step (the E3 hard joint)

Two single-member lemmas (each stated at an opaque member, per the retyping
discipline): cutting the range of a covering map down to a coaction-stable
submodule through the preimage sub-Hodge-structure, and splitting off the
kernel by the polarization-orthogonal complement to reach an injective
comodule homomorphism with the same range. Together with the linear-algebra
corestriction they produce, from an injective covered `Φ` out of `M`, a
member whose transported comodule is isomorphic to `M`. -/

section SplitStep

variable (V : HodgeStructCat.{0} 0)
variable {T : Type} [AddCommGroup T] [Module ℚ T]
  [Comodule ℚ (mtCoalgebra V) T]

/-- The zero submodule is coaction-stable. -/
theorem bot_coaction_stable : ∀ t ∈ (⊥ : Submodule ℚ T),
    Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
      ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V)
          (⊥ : Submodule ℚ T).subtype) := by
  intro t ht
  rw [Submodule.mem_bot] at ht
  rw [ht, map_zero]
  exact Submodule.zero_mem _

/-- **Range cutting**: a coaction-stable submodule below the range of a
comodule homomorphism out of a polarized member is exactly the range of a
comodule homomorphism out of a (polarized) member — the preimage
sub-Hodge-structure, split off as a retract. -/
theorem exists_comodHom_range_eq (X : GeneratedSub V)
    (P : Polarization X.obj.str)
    (g : ComodHom ℚ (mtCoalgebra V) X.obj.carrier T) (S : Submodule ℚ T)
    (hS : ∀ t ∈ S, Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
      ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V) S.subtype))
    (hle : S ≤ LinearMap.range g.toLinearMap) :
    ∃ (Y : GeneratedSub V) (_ : Polarization Y.obj.str)
      (u : ComodHom ℚ (mtCoalgebra V) Y.obj.carrier T),
      LinearMap.range u.toLinearMap = S := by
  refine ⟨subMember V X P (comapSubHodge V X g S hS),
    P.restrict (comapSubHodge V X g S hS),
    g.comp (memberComodHom (subMemberIncl V X P (comapSubHodge V X g S hS))),
    le_antisymm ?_ ?_⟩
  · rintro t ⟨y, rfl⟩
    exact (mem_comapSubHodge_iff V X g S hS).mp (Submodule.coe_mem y)
  · intro t ht
    obtain ⟨x, hx⟩ := hle ht
    have hxN : x ∈ (comapSubHodge V X g S hS).toSubmodule :=
      (mem_comapSubHodge_iff V X g S hS).mpr (by rw [hx]; exact ht)
    exact ⟨⟨x, hxN⟩, hx⟩

/-- **Kernel splitting**: the range of a comodule homomorphism out of a
polarized member is achieved injectively out of a member — split off the
kernel (a sub-Hodge-structure by `comapSubHodge` at `⊥`) along its
polarization-orthogonal complement. -/
theorem exists_injective_comodHom_range_eq (Y : GeneratedSub V)
    (PY : Polarization Y.obj.str)
    (u : ComodHom ℚ (mtCoalgebra V) Y.obj.carrier T) :
    ∃ (Z : GeneratedSub V)
      (v : ComodHom ℚ (mtCoalgebra V) Z.obj.carrier T),
      Function.Injective v.toLinearMap ∧
        LinearMap.range v.toLinearMap = LinearMap.range u.toLinearMap := by
  classical
  set K : SubHodge Y.obj.str := comapSubHodge V Y u ⊥ (bot_coaction_stable V)
    with hKdef
  set W : SubHodge Y.obj.str := PY.orthoComplement K with hWdef
  refine ⟨subMember V Y PY W,
    u.comp (memberComodHom (subMemberIncl V Y PY W)), ?_, le_antisymm ?_ ?_⟩
  · -- injectivity
    have hker0 : ∀ z : (subMember V Y PY W).obj.carrier,
        (u.comp (memberComodHom (subMemberIncl V Y PY W))).toLinearMap z = 0
          → z = 0 := by
      intro z hz0
      have hmemK : W.toSubmodule.subtype z ∈ K.toSubmodule :=
        (mem_comapSubHodge_iff V Y u ⊥ (bot_coaction_stable V)).mpr
          ((Submodule.mem_bot ℚ).mpr hz0)
      have hmemW : W.toSubmodule.subtype z
          ∈ PY.form.orthogonal K.toSubmodule := z.2
      have h0 : W.toSubmodule.subtype z = 0 :=
        Submodule.disjoint_def.mp (PY.isCompl_orthogonal K).disjoint _
          hmemK hmemW
      exact Subtype.ext h0
    intro a b hab
    have h0 := hker0 (a - b) (by rw [map_sub, hab, sub_self])
    exact sub_eq_zero.mp h0
  · -- range ≤
    rintro t ⟨z, rfl⟩
    exact ⟨W.toSubmodule.subtype z, rfl⟩
  · -- range ≥
    rintro t ⟨y, rfl⟩
    have hsup2 : K.toSubmodule ⊔ W.toSubmodule = ⊤ :=
      (PY.isCompl_orthogonal K).sup_eq_top
    have hsup : y ∈ K.toSubmodule ⊔ W.toSubmodule := by
      rw [hsup2]
      exact Submodule.mem_top
    obtain ⟨k, hk, w, hw, hkw⟩ := Submodule.mem_sup.mp hsup
    refine ⟨⟨w, hw⟩, ?_⟩
    have huk : u.toLinearMap k = 0 :=
      (Submodule.mem_bot ℚ).mp
        ((mem_comapSubHodge_iff V Y u ⊥ (bot_coaction_stable V)).mp hk)
    have hvw : (u.comp (memberComodHom (subMemberIncl V Y PY W))).toLinearMap
        (⟨w, hw⟩ : ↥W.toSubmodule) = u.toLinearMap w := rfl
    have hadd := map_add u.toLinearMap k w
    have hw2 : u.toLinearMap w = u.toLinearMap y := by
      rw [← hkw, hadd, huk, zero_add]
    rw [hvw, hw2]

/-- **The split-and-corestrict step**: an injective comodule homomorphism
out of a finite-dimensional comodule `M` with covered range exhibits `M` as
isomorphic to the transported comodule of a member of `⟨V⟩`. -/
theorem exists_iso_of_injective_covered (M : FComodCat ℚ (mtCoalgebra V))
    (Φ : ComodHom ℚ (mtCoalgebra V) M.carrier T)
    (hΦinj : Function.Injective Φ.toLinearMap)
    (hcov : CoveredSub V (LinearMap.range Φ.toLinearMap)) :
    ∃ Z : GeneratedSub V, Nonempty ((toComod V).obj Z ≅ M) := by
  classical
  obtain ⟨X, P, g, hle⟩ := hcov
  -- the range of a comodule hom is coaction-stable
  have hSstable : ∀ t ∈ LinearMap.range Φ.toLinearMap,
      Comodule.coaction (R := ℚ) (A := mtCoalgebra V) t
        ∈ LinearMap.range (LinearMap.rTensor (mtCoalgebra V)
            (LinearMap.range Φ.toLinearMap).subtype) := by
    rintro t ⟨x, rfl⟩
    have hco : LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap
        (Comodule.coaction (R := ℚ) (A := mtCoalgebra V) x)
        = Comodule.coaction (R := ℚ) (A := mtCoalgebra V)
            (Φ.toLinearMap x) := ComodHom.coaction_comm_apply Φ x
    refine ⟨LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap.rangeRestrict
      (Comodule.coaction (R := ℚ) (A := mtCoalgebra V) x), ?_⟩
    rw [← LinearMap.rTensor_comp_apply, subtype_comp_rangeRestrict]
    exact hco
  obtain ⟨Y, PY, u, hrangeu⟩ := exists_comodHom_range_eq V X P g
    (LinearMap.range Φ.toLinearMap) hSstable hle
  obtain ⟨Z, v, hvinj, hrangev0⟩ :=
    exists_injective_comodHom_range_eq V Y PY u
  have hrangev : LinearMap.range v.toLinearMap
      = LinearMap.range Φ.toLinearMap := hrangev0.trans hrangeu
  -- the linear equivalence `Z ≃ M`
  have hvres_mem : ∀ z : Z.obj.carrier,
      v.toLinearMap z ∈ LinearMap.range Φ.toLinearMap := by
    intro z
    rw [← hrangev]
    exact ⟨z, rfl⟩
  set vres : Z.obj.carrier →ₗ[ℚ] ↥(LinearMap.range Φ.toLinearMap) :=
    v.toLinearMap.codRestrict (LinearMap.range Φ.toLinearMap) hvres_mem
    with hvres
  have hvres_bij : Function.Bijective vres := by
    constructor
    · intro a b hab
      exact hvinj (congrArg Subtype.val hab)
    · rintro ⟨t, ht⟩
      rw [← hrangev] at ht
      obtain ⟨z, hz⟩ := ht
      exact ⟨z, Subtype.ext hz⟩
  set eS : M.carrier ≃ₗ[ℚ] ↥(LinearMap.range Φ.toLinearMap) :=
    LinearEquiv.ofInjective Φ.toLinearMap hΦinj with heS
  set θ : Z.obj.carrier →ₗ[ℚ] M.carrier :=
    (eS.symm : ↥(LinearMap.range Φ.toLinearMap) →ₗ[ℚ] M.carrier) ∘ₗ vres
    with hθ
  have hθbij : Function.Bijective θ := by
    have h := Function.Bijective.comp eS.symm.bijective hvres_bij
    exact h
  -- the intertwining `Φ ∘ θ = v`
  have hΦsymm : ∀ s : ↥(LinearMap.range Φ.toLinearMap),
      Φ.toLinearMap (eS.symm s) = (s : T) := by
    intro s
    conv_rhs => rw [← eS.apply_symm_apply s]
    exact (LinearEquiv.ofInjective_apply Φ.toLinearMap (eS.symm s)).symm
  have hΦθ : Φ.toLinearMap ∘ₗ θ = v.toLinearMap := by
    refine LinearMap.ext fun z => ?_
    exact hΦsymm (vres z)
  -- `θ` is a comodule homomorphism
  have hθcomod : LinearMap.rTensor (mtCoalgebra V) θ ∘ₗ
      Comodule.coaction (R := ℚ) (A := mtCoalgebra V) (M := Z.obj.carrier)
      = Comodule.coaction (R := ℚ) (A := mtCoalgebra V) (M := M.carrier)
          ∘ₗ θ := by
    have hinj : Function.Injective
        (LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap) :=
      Module.Flat.rTensor_preserves_injective_linearMap _ hΦinj
    refine LinearMap.ext fun z => hinj ?_
    simp only [LinearMap.comp_apply]
    have hL : LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap
        (LinearMap.rTensor (mtCoalgebra V) θ
          (Comodule.coaction (R := ℚ) (A := mtCoalgebra V) z))
        = Comodule.coaction (R := ℚ) (A := mtCoalgebra V)
            (v.toLinearMap z) := by
      rw [← LinearMap.rTensor_comp_apply, hΦθ]
      exact ComodHom.coaction_comm_apply v z
    have hR : LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap
        (Comodule.coaction (R := ℚ) (A := mtCoalgebra V) (θ z))
        = Comodule.coaction (R := ℚ) (A := mtCoalgebra V)
            (v.toLinearMap z) := by
      have hco : LinearMap.rTensor (mtCoalgebra V) Φ.toLinearMap
          (Comodule.coaction (R := ℚ) (A := mtCoalgebra V) (θ z))
          = Comodule.coaction (R := ℚ) (A := mtCoalgebra V)
              (Φ.toLinearMap (θ z)) := ComodHom.coaction_comm_apply Φ (θ z)
      rw [hco]
      exact congrArg _ (LinearMap.congr_fun hΦθ z)
    rw [hL, hR]
  set θc : ComodHom ℚ (mtCoalgebra V) Z.obj.carrier M.carrier :=
    ⟨θ, hθcomod⟩ with hθc
  set eθ : Z.obj.carrier ≃ₗ[ℚ] M.carrier :=
    LinearEquiv.ofBijective θ hθbij with heθ
  set θinv : ComodHom ℚ (mtCoalgebra V) M.carrier Z.obj.carrier :=
    θc.inverse eθ.symm.toLinearMap
      (LinearMap.ext fun z => eθ.symm_apply_apply z)
      (LinearMap.ext fun m => eθ.apply_symm_apply m) with hθinv
  refine ⟨Z, ⟨?_⟩⟩
  refine ⟨ObjectProperty.homMk ⟨θc⟩, ObjectProperty.homMk ⟨θinv⟩, ?_, ?_⟩
  · exact ObjectProperty.hom_ext _ (ComodCat.hom_ext _ _ (ComodHom.ext
      fun z => eθ.symm_apply_apply z))
  · exact ObjectProperty.hom_ext _ (ComodCat.hom_ext _ _ (ComodHom.ext
      fun m => eθ.apply_symm_apply m))

end SplitStep

/-! ## E3: essential surjectivity at polarizable scope -/

section EssSurj

/-- Evaluation of bundled comodule-category morphisms at a point, as an
additive homomorphism (device for pushing `biproduct.total` to elements). -/
private def homEvalAddHom {A : Type} [AddCommGroup A] [Module ℚ A]
    [Coalgebra ℚ A] {X Y : ComodCat ℚ A} (x : X) : (X ⟶ Y) →+ Y :=
  AddMonoidHom.mk' (fun h => h.toComodHom x) fun _ _ => rfl

variable (V : HodgeStructCat.{0} 0)

/-- **E3, essential surjectivity at polarizable scope**: for polarizable
`V`, every finite-dimensional `mtCoalgebra V`-comodule is isomorphic to a
value of `toComod V` [staged codomain per reconstruction memo §6 Stage 6 —
do not exceed]. Stated in existence form; no equivalence is packaged here.
The Mumford–Tate caveat of the module docstring applies verbatim to every
mention of the licensed name; this is not a Tannaka-type or
reconstruction-type statement (see the module docstring). -/
theorem essSurj_toComod_of_polarizable (hV : V.Polarizable)
    (M : FComodCat ℚ (mtCoalgebra V)) :
    ∃ Z : GeneratedSub V, Nonempty ((toComod V).obj Z ≅ M) := by
  classical
  obtain ⟨P₀⟩ := hV
  set n : ℕ := Module.finrank ℚ M.carrier with hn
  set b : Basis (Fin n) ℚ M.carrier := Module.finBasis ℚ M.carrier with hb
  set Treg := ⨁ (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
    with hTreg
  -- the cofree embedding, as a comodule homomorphism into the biproduct
  set comps : ∀ _ : Fin n,
      ((ObjectProperty.ι (ComodCat.isFinite ℚ (mtCoalgebra V))).obj M ⟶
        ComodCat.regular ℚ (mtCoalgebra V)) := fun i =>
    (⟨coactionCoordHom (A := mtCoalgebra V) (b.coord i)⟩ :
      (ObjectProperty.ι (ComodCat.isFinite ℚ (mtCoalgebra V))).obj M ⟶
        ComodCat.regular ℚ (mtCoalgebra V)) with hcomps
  set Φ : ComodHom ℚ (mtCoalgebra V) M.carrier ↥Treg :=
    (biproduct.lift comps).toComodHom with hΦ
  have hπΦ : ∀ (i : Fin n) (x : M.carrier),
      (biproduct.π (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
          i).toComodHom (Φ x)
        = coactionCoordHom (A := mtCoalgebra V) (b.coord i) x := by
    intro i x
    have hlift := biproduct.lift_π comps i
    exact congrArg (fun t : (ObjectProperty.ι
      (ComodCat.isFinite ℚ (mtCoalgebra V))).obj M ⟶
        ComodCat.regular ℚ (mtCoalgebra V) => t.toComodHom x) hlift
  have hΦinj : Function.Injective Φ.toLinearMap := by
    intro x y hxy
    have hcoord : ∀ i, coactionCoordHom (A := mtCoalgebra V) (b.coord i) x
        = coactionCoordHom (A := mtCoalgebra V) (b.coord i) y := by
      intro i
      rw [← hπΦ i x, ← hπΦ i y]
      exact congrArg (fun t : ↥Treg =>
        (biproduct.π (fun _ : Fin n =>
          ComodCat.regular ℚ (mtCoalgebra V)) i).toComodHom t) hxy
    have hsub : ∀ i, coactionCoordHom (A := mtCoalgebra V) (b.coord i)
        (x - y) = 0 := fun i => by
      rw [map_sub, hcoord i, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_forall_coactionCoordHom_eq_zero b hsub)
  -- the covering family: biproduct injections after matrix coefficients
  set fam : (Fin n × Σ p : ℕ × ℕ,
        Module.Dual ℚ ((wordFiber V).obj p)) → Submodule ℚ ↥Treg :=
    fun σ => LinearMap.range
      (((biproduct.ι (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
          σ.1).toComodHom.comp
        (matrixCoeffComodHom V σ.2.1 σ.2.2)).toLinearMap) with hfam
  have hfamCov : ∀ σ, CoveredSub V (fam σ) := by
    intro σ
    refine ⟨(wordIncl V).obj (σ.2.1 : WordCat V),
      wordPolarization P₀ σ.2.1,
      ((biproduct.ι (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
          σ.1).toComodHom.comp
        (matrixCoeffComodHom V σ.2.1 σ.2.2)).comp (wordCompare V σ.2.1), ?_⟩
    rintro t ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  have hmemFam : ∀ x : M.carrier, Φ x ∈ ⨆ σ, fam σ := by
    intro x
    have htot : Φ x = ∑ i,
        (biproduct.ι (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
            i).toComodHom
          ((biproduct.π (fun _ : Fin n =>
              ComodCat.regular ℚ (mtCoalgebra V)) i).toComodHom (Φ x)) := by
      calc Φ x
          = ((𝟙 Treg : Treg ⟶ Treg)).toComodHom (Φ x) := rfl
        _ = ((∑ i, biproduct.π (fun _ : Fin n =>
              ComodCat.regular ℚ (mtCoalgebra V)) i ≫
              biproduct.ι (fun _ : Fin n =>
                ComodCat.regular ℚ (mtCoalgebra V)) i :
              Treg ⟶ Treg)).toComodHom (Φ x) := by
            rw [biproduct.total]
        _ = ∑ i, (biproduct.π (fun _ : Fin n =>
              ComodCat.regular ℚ (mtCoalgebra V)) i ≫
              biproduct.ι (fun _ : Fin n =>
                ComodCat.regular ℚ (mtCoalgebra V)) i).toComodHom (Φ x) :=
            map_sum (homEvalAddHom (Φ x)) _ _
        _ = ∑ i, (biproduct.ι (fun _ : Fin n =>
              ComodCat.regular ℚ (mtCoalgebra V)) i).toComodHom
                ((biproduct.π (fun _ : Fin n =>
                  ComodCat.regular ℚ (mtCoalgebra V)) i).toComodHom (Φ x)) :=
            Finset.sum_congr rfl fun _ _ => rfl
    rw [htot]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hπΦ i x]
    have hc0 : coactionCoordHom (A := mtCoalgebra V) (b.coord i) x
        ∈ (⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
          LinearMap.range (matrixCoeffComodHom V p f).toLinearMap) := by
      rw [iSup_range_matrixCoeffComodHom_eq_top V]
      exact Submodule.mem_top
    set ℓ : mtCoalgebra V →ₗ[ℚ] ↥Treg :=
      (biproduct.ι (fun _ : Fin n => ComodCat.regular ℚ (mtCoalgebra V))
        i).toComodHom.toLinearMap with hℓ
    have h1 : ℓ (coactionCoordHom (A := mtCoalgebra V) (b.coord i) x)
        ∈ Submodule.map ℓ
          (⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
            LinearMap.range (matrixCoeffComodHom V p f).toLinearMap) :=
      Submodule.mem_map_of_mem hc0
    rw [Submodule.map_iSup] at h1
    have h2 : (⨆ (p : ℕ × ℕ), Submodule.map ℓ
          (⨆ (f : Module.Dual ℚ ((wordFiber V).obj p)),
            LinearMap.range (matrixCoeffComodHom V p f).toLinearMap))
        = ⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
            Submodule.map ℓ
              (LinearMap.range (matrixCoeffComodHom V p f).toLinearMap) :=
      iSup_congr fun p => Submodule.map_iSup _ _
    rw [h2] at h1
    have h3 : (⨆ (p : ℕ × ℕ) (f : Module.Dual ℚ ((wordFiber V).obj p)),
          Submodule.map ℓ
            (LinearMap.range (matrixCoeffComodHom V p f).toLinearMap))
        ≤ ⨆ σ, fam σ := by
      refine iSup_le fun p => iSup_le fun f => ?_
      refine le_trans (le_of_eq (LinearMap.range_comp _ _).symm) ?_
      exact le_iSup fam ⟨i, ⟨p, f⟩⟩
    exact h3 h1
  -- range Φ is covered: finite-dimensionality extracts a finite subfamily
  have hcov : CoveredSub V (LinearMap.range Φ.toLinearMap) := by
    have hgen : ∀ j : Fin n, ∃ s : Finset (Fin n × Σ p : ℕ × ℕ,
        Module.Dual ℚ ((wordFiber V).obj p)),
        Φ.toLinearMap (b j) ∈ ⨆ σ ∈ s, fam σ :=
      fun j => Submodule.exists_finset_of_mem_iSup fam (hmemFam (b j))
    choose sfun hsfun using hgen
    have hspan : LinearMap.range Φ.toLinearMap
        = Submodule.span ℚ (Set.range (Φ.toLinearMap ∘ b)) := by
      rw [← Submodule.map_top, ← b.span_eq, Submodule.map_span,
        ← Set.range_comp]
    have hle : LinearMap.range Φ.toLinearMap
        ≤ ⨆ σ ∈ Finset.univ.biUnion sfun, fam σ := by
      rw [hspan, Submodule.span_le]
      rintro t ⟨j, rfl⟩
      have hj : (⨆ σ ∈ sfun j, fam σ)
          ≤ ⨆ σ ∈ Finset.univ.biUnion sfun, fam σ :=
        biSup_mono fun σ hσ =>
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hσ⟩
      exact hj (hsfun j)
    exact coveredSub_mono V hle
      (coveredSub_biSup V P₀ (Finset.univ.biUnion sfun) fam
        fun σ => hfamCov σ)
  exact exists_iso_of_injective_covered V M Φ hΦinj hcov

end EssSurj

/-! ## E4: the staged equivalence at polarizable scope -/

section Packaging

/-- **E4, functor-level form: the comparison functor is an equivalence at
polarizable scope** — for polarizable `V`, `toComod V` itself is full,
faithful and essentially surjective, hence an equivalence onto the staged
codomain `FComodCat ℚ (mtCoalgebra V)`. Fullness and faithfulness hold
unconditionally (`toComod_full`, `toComod_faithful`); the polarizability
hypothesis is consumed only by essential surjectivity
(`essSurj_toComod_of_polarizable`) — each discharged as a local fact, never
installed as a global instance. The equivalence is plain `ℚ`-linear; the
monoidal/tensor structures of the two sides are not compared. No
unqualified Tannaka-type or duality-type claim is made; the codomain is the
CONSTRUCTED staged coalgebra — its recovery from the word fiber functor as
a coend is the constructed content, and no `Aut^⊗(ω)` identification and no
tensor content is claimed (see the module docstring); the Mumford–Tate
caveat propagates verbatim; nothing here makes the Hodge conjecture
statable. -/
theorem toComod_isEquivalence (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) : (toComod V).IsEquivalence := by
  haveI hfull : (toComod V).Full :=
    ⟨fun {X Y} φ => toComod_full V X Y φ⟩
  haveI hsurj : (toComod V).EssSurj :=
    ⟨fun M => essSurj_toComod_of_polarizable V hV M⟩
  exact {}

/-- **E4, the staged equivalence at polarizable scope, in `Nonempty`
packaging** (kept for the device surface): for polarizable `V`, the
generated subcategory `⟨V⟩` is equivalent to the category of
finite-dimensional comodules over the coalgebra underlying its coefficient
Hopf algebra (the 'Mumford–Tate' object strictly in the
reconstruction-memo-§7 sense; the definitional caveat — no proven agreement
with the classical Mumford–Tate group — propagates verbatim). The witness
is the comparison functor itself, by `toComod_isEquivalence`; the
`Nonempty` form erases that witness, so consume the functor-level theorem
when the witness matters. The equivalence is plain `ℚ`-linear; the
monoidal/tensor structures of the two sides are not compared. No
unqualified Tannaka-type or duality-type claim is made; nothing here makes
the Hodge conjecture statable. -/
theorem toComod_isEquivalence_of_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) :
    Nonempty (GeneratedSub V ≌ FComodCat.{0} ℚ (mtCoalgebra V)) := by
  haveI := toComod_isEquivalence V hV
  exact ⟨(toComod V).asEquivalence⟩

end Packaging

end HodgePilot
