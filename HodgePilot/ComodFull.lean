import HodgePilot.ComodEquiv

/-! # Stage-6 fullness: `toComod V` is full — unconditionally

Track B unit B9 (item E1 of the Stage-6 ladder of
`reconstruction_design_memo.md` §6 Stage 6, §4(c) — citations of the memo's
names): the comparison functor is proved **full with no polarizability
hypothesis** (`toComod_full`). The named `Prop`
`ToComodFullAtPolarizableWords` of `GeneratedSub.lean` is **proved** here
(`toComodFullAtPolarizableWords`), which retires it, and the
polarizable-`V` corollary `toComod_full_of_polarizable` is kept via
`forall_word_polarizable`; both are corollaries of `toComod_full` (kept per
the named-`Prop` retirement discipline — their hypotheses are not needed by
the underlying proof).

Main results:

* **`pieceFunctional`** — for each bidegree `(a, b)`, the `ℂ`-valued linear
  functional on `mtCoalgebra V` (the licensed name carries the Mumford–Tate
  caveat below, verbatim) obtained by descending the legs
  `f ⊗ v ↦ f_ℂ (π^{a,b} (1 ⊗ v))` along the coend, where `π^{a,b}` is the
  Hodge piece projection (`pieceProj`, from the internal-direct-sum
  projections of `DirectSum.IsInternal.proj`); the descent is licensed by
  `pieceProj_naturality` — morphisms of Hodge structures commute with every
  piece projection. Generator identity: `pieceFunctional_matrixCoeff`.

* **`mixLeft_pieceFunctional_wordCoaction`** — the implementation identity:
  pairing the tautological coaction of a word fiber against
  `pieceFunctional V ab` implements the piece projection `π^{a,b}` on that
  fiber. This replaces both the memo's Schur/isotypic route and the staged
  antipode-side encode step: neither the antipode nor any internal-hom
  transport is used anywhere in this module.

* **`intertwiner_maps_pieces` / `homOfIntertwiner`** — a linear map between
  word fibers intertwining the tautological coactions commutes with every
  operator implemented through the coaction by a coalgebra functional, in
  particular with all Hodge piece projections; hence it is the underlying
  map of a morphism of Hodge structures between the words.

* **`toComod_full`** — fullness of the comparison functor, with **no
  polarizability hypothesis**: every morphism of transported comodules
  between members of `⟨V⟩` is the image of a morphism of `⟨V⟩` (conjugation
  by the presentation legs reduces to word-to-word intertwiners, which
  `homOfIntertwiner` bundles; the sum over the legs reassembles by the
  retract totality identities and lands on the nose through the
  identity-on-carriers `toComod`). The staged `Prop` is retired as the
  corollary `toComodFullAtPolarizableWords`, and the polarizable-`V` form
  `toComod_full_of_polarizable` is likewise kept as a corollary.

## What is NOT claimed (standing claim ceilings)

* Fullness of `toComod V` holds **unconditionally** (`toComod_full`
  consumes no polarizability hypothesis), hence with the unconditional
  `toComod_faithful` of `GeneratedSub.lean` the comparison functor is fully
  faithful unconditionally. Polarizability is consumed only by essential
  surjectivity (classically expected: only essential surjectivity needs the
  semisimplicity that polarizations provide). **No essential surjectivity
  and no equivalence of categories is proved in THIS module**; items E2–E4
  of the Stage-6 ladder are shipped in the sibling `HodgePilot.ComodSurj`
  at their own scopes — the memo's first R3 lemma
  (`exists_mono_biproduct_regular`), the covering-route replacement of the
  second (`iSup_range_matrixCoeffComodHom_eq_top`), essential surjectivity
  at polarizable scope, and a plain `ℚ`-linear equivalence at polarizable
  scope with no monoidal/tensor comparison. No Tannaka-type or
  reconstruction-type statement is proved or claimed anywhere: "Tannaka",
  "Tannakian" and "reconstruction" appear in this module only inside
  negations or citations of the design memo's names.
* **CAVEAT (definitional honesty, standing for every use of the name):** the
  agreement of `mumfordTateGroup V` with the *classical* Mumford–Tate group
  of `V` — the smallest `ℚ`-algebraic subgroup of `GL(V)` whose real points
  contain the image of the Deligne torus, equivalently the Zariski closure
  of that image — is **not proven** here and is not asserted anywhere in
  this development. The Deligne-torus side is not formalized (the memo §5
  rejected that route as formalization-hostile), and the memo stages no
  classical-agreement statement; the name is used strictly in the memo-§7
  sense.
* No category-level semisimplicity is asserted anywhere (the fullness
  hypothesis quantifies polarizability per word object only, exactly as the
  `Prop` states it), and `pieceFunctional` is a linear functional only —
  nothing is claimed about its compatibility with the Hopf structure.
  Nothing here makes the Hodge conjecture statable.
-/

open CategoryTheory Limits Opposite Module MonoidalCategory

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Pairing the complexification against a rational functional -/

section PairRight

variable {M N : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- Pair the right tensor factor of the complexification against a rational
functional: `s ⊗ v ↦ f v • s`. -/
def pairRight (f : Module.Dual ℚ M) : ℂ ⊗[ℚ] M →ₗ[ℚ] ℂ :=
  (TensorProduct.rid ℚ ℂ).toLinearMap ∘ₗ LinearMap.lTensor ℂ f

@[simp] theorem pairRight_tmul (f : Module.Dual ℚ M) (s : ℂ) (v : M) :
    pairRight f (s ⊗ₜ[ℚ] v) = f v • s := by
  simp [pairRight]

theorem pairRight_add (f g : Module.Dual ℚ M) (w : ℂ ⊗[ℚ] M) :
    pairRight (f + g) w = pairRight f w + pairRight g w := by
  have h : pairRight (f + g) = pairRight f + pairRight g := by
    refine TensorProduct.ext' fun s v => ?_
    simp [add_smul]
  rw [h, LinearMap.add_apply]

theorem pairRight_smul (c : ℚ) (f : Module.Dual ℚ M) (w : ℂ ⊗[ℚ] M) :
    pairRight (c • f) w = c • pairRight f w := by
  have h : pairRight (c • f) = c • pairRight f := by
    refine TensorProduct.ext' fun s v => ?_
    simp [smul_smul]
  rw [h, LinearMap.smul_apply]

theorem pairRight_comp_apply (f : Module.Dual ℚ N) (g : M →ₗ[ℚ] N)
    (w : ℂ ⊗[ℚ] M) :
    pairRight (f ∘ₗ g) w = pairRight f (LinearMap.lTensor ℂ g w) := by
  have h : pairRight (f ∘ₗ g) = pairRight f ∘ₗ LinearMap.lTensor ℂ g := by
    refine TensorProduct.ext' fun s v => ?_
    simp
  rw [h, LinearMap.comp_apply]

theorem tmul_eq_smul_one_tmul (s : ℂ) (m : M) :
    s ⊗ₜ[ℚ] m = s • ((1 : ℂ) ⊗ₜ[ℚ] m) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- Complexified dual-basis resummation: expanding any element of `ℂ ⊗ M`
against the coordinate functionals of a basis recovers the element. -/
theorem sum_pairRight_coord_smul {ι : Type} [Fintype ι] (b : Basis ι ℚ M)
    (w : ℂ ⊗[ℚ] M) :
    ∑ i, pairRight (b.coord i) w • ((1 : ℂ) ⊗ₜ[ℚ] b i) = w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
      have hstep : ∀ i : ι,
          pairRight (b.coord i) (s ⊗ₜ[ℚ] v) • ((1 : ℂ) ⊗ₜ[ℚ] b i)
            = s ⊗ₜ[ℚ] (b.coord i v • b i) := fun i => by
        rw [pairRight_tmul, smul_assoc, TensorProduct.smul_tmul', smul_eq_mul,
          mul_one, ← TensorProduct.tmul_smul]
      have hv : (∑ i, b.coord i v • b i) = v := by
        simp only [Basis.coord_apply]
        exact b.sum_repr v
      rw [Finset.sum_congr rfl fun i _ => hstep i, ← TensorProduct.tmul_sum,
        hv]
  | add x y hx hy =>
      simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]

end PairRight

/-! ## The Hodge piece projections and their naturality

The internal-direct-sum projections `DirectSum.IsInternal.proj` of the Hodge
decomposition, retyped once (`pieceProj`, `pieceMap`) per the retyping
discipline; every morphism of weight-0 Hodge structures commutes with them
(`pieceProj_naturality` — the `maps_pieces` field plus internality). -/

section PieceProj

/-- The Hodge piece projection of the complexified carrier onto the
`(a,b)`-piece, as a `ℂ`-linear endomorphism (composite of the internal
direct-sum projection with the inclusion). -/
def pieceProj (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ) :
    (ℂ ⊗[ℚ] X.carrier) →ₗ[ℂ] ℂ ⊗[ℚ] X.carrier :=
  (X.str.H ab).subtype ∘ₗ X.str.isInternal.proj ab

@[simp] theorem pieceProj_apply (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ)
    (w : ℂ ⊗[ℚ] X.carrier) :
    pieceProj X ab w
      = ((X.str.isInternal.proj ab w : X.str.H ab) : ℂ ⊗[ℚ] X.carrier) := rfl

theorem pieceProj_mem (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ)
    (w : ℂ ⊗[ℚ] X.carrier) : pieceProj X ab w ∈ X.str.H ab := by
  rw [pieceProj_apply]
  exact Submodule.coe_mem _

theorem pieceProj_of_mem {X : HodgeStructCat.{0} 0} {ab : ℤ × ℤ}
    {w : ℂ ⊗[ℚ] X.carrier} (hw : w ∈ X.str.H ab) : pieceProj X ab w = w := by
  rw [pieceProj_apply, X.str.isInternal.proj_of_mem hw]

theorem pieceProj_of_mem_ne {X : HodgeStructCat.{0} 0} {ab cd : ℤ × ℤ}
    (hne : cd ≠ ab) {w : ℂ ⊗[ℚ] X.carrier} (hw : w ∈ X.str.H cd) :
    pieceProj X ab w = 0 := by
  rw [pieceProj_apply, X.str.isInternal.proj_of_mem_ne hne hw]
  simp

/-- The piece projection evaluated on rational vectors: `v ↦ π^{ab}(1 ⊗ v)`,
as a `ℚ`-linear map from the carrier into its complexification. -/
def pieceMap (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ) :
    X.carrier →ₗ[ℚ] ℂ ⊗[ℚ] X.carrier :=
  (pieceProj X ab).restrictScalars ℚ ∘ₗ TensorProduct.mk ℚ ℂ X.carrier 1

@[simp] theorem pieceMap_apply (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ)
    (v : X.carrier) :
    pieceMap X ab v = pieceProj X ab ((1 : ℂ) ⊗ₜ[ℚ] v) := rfl

theorem pieceMap_mem (X : HodgeStructCat.{0} 0) (ab : ℤ × ℤ)
    (v : X.carrier) : pieceMap X ab v ∈ X.str.H ab := by
  rw [pieceMap_apply]
  exact pieceProj_mem X ab _

/-- **Morphisms of Hodge structures commute with the piece projections**:
the `maps_pieces` condition plus internality of the decomposition (the two
composites agree on every piece, and the pieces span). -/
theorem pieceProj_naturality {X Y : HodgeStructCat.{0} 0} (g : X ⟶ Y)
    (ab : ℤ × ℤ) :
    pieceProj Y ab ∘ₗ g.toLinearMap.baseChange ℂ
      = g.toLinearMap.baseChange ℂ ∘ₗ pieceProj X ab := by
  have hker : ∀ cd : ℤ × ℤ, X.str.H cd ≤ LinearMap.ker
      (pieceProj Y ab ∘ₗ g.toLinearMap.baseChange ℂ
        - g.toLinearMap.baseChange ℂ ∘ₗ pieceProj X ab) := by
    intro cd w hw
    have hgw : g.toLinearMap.baseChange ℂ w ∈ Y.str.H cd :=
      g.maps_pieces cd (Submodule.mem_map_of_mem hw)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply]
    by_cases hcd : cd = ab
    · subst hcd
      rw [pieceProj_of_mem hgw, pieceProj_of_mem hw, sub_self]
    · rw [pieceProj_of_mem_ne hcd hgw, pieceProj_of_mem_ne hcd hw, map_zero,
        sub_zero]
  have htop : (⊤ : Submodule ℂ (ℂ ⊗[ℚ] X.carrier)) ≤ LinearMap.ker
      (pieceProj Y ab ∘ₗ g.toLinearMap.baseChange ℂ
        - g.toLinearMap.baseChange ℂ ∘ₗ pieceProj X ab) := by
    rw [← X.str.isInternal.submodule_iSup_eq_top]
    exact iSup_le hker
  refine LinearMap.ext fun w => ?_
  have h0 := htop (Submodule.mem_top (x := w))
  rw [LinearMap.mem_ker, LinearMap.sub_apply] at h0
  exact sub_eq_zero.mp h0

theorem pieceProj_naturality_apply {X Y : HodgeStructCat.{0} 0} (g : X ⟶ Y)
    (ab : ℤ × ℤ) (w : ℂ ⊗[ℚ] X.carrier) :
    pieceProj Y ab (g.toLinearMap.baseChange ℂ w)
      = g.toLinearMap.baseChange ℂ (pieceProj X ab w) :=
  LinearMap.congr_fun (pieceProj_naturality g ab) w

theorem pieceMap_naturality {X Y : HodgeStructCat.{0} 0} (g : X ⟶ Y)
    (ab : ℤ × ℤ) (v : X.carrier) :
    pieceMap Y ab (g.toLinearMap v)
      = LinearMap.lTensor ℂ g.toLinearMap (pieceMap X ab v) := by
  have h1 : (1 : ℂ) ⊗ₜ[ℚ] g.toLinearMap v
      = g.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] v) := by
    rw [LinearMap.baseChange_tmul]
  rw [pieceMap_apply, pieceMap_apply, h1, pieceProj_naturality_apply]
  exact congrFun (LinearMap.baseChange_eq_ltensor _) _

end PieceProj

/-! ## Mixing a coalgebra-valued expansion against a `ℂ`-valued functional -/

section MixLeft

variable {M N A : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N] [AddCommGroup A] [Module ℚ A]

/-- Mix the right factor against a `ℂ`-valued functional and swap:
`m ⊗ c ↦ ℓ c ⊗ m`. -/
def mixLeft (ℓ : A →ₗ[ℚ] ℂ) : M ⊗[ℚ] A →ₗ[ℚ] ℂ ⊗[ℚ] M :=
  (TensorProduct.comm ℚ M ℂ).toLinearMap ∘ₗ LinearMap.lTensor M ℓ

@[simp] theorem mixLeft_tmul (ℓ : A →ₗ[ℚ] ℂ) (m : M) (c : A) :
    mixLeft ℓ (m ⊗ₜ[ℚ] c) = ℓ c ⊗ₜ[ℚ] m := by
  simp [mixLeft]

theorem mixLeft_rTensor (ℓ : A →ₗ[ℚ] ℂ) (ψ : M →ₗ[ℚ] N) :
    mixLeft (M := N) ℓ ∘ₗ LinearMap.rTensor A ψ
      = LinearMap.lTensor ℂ ψ ∘ₗ mixLeft (M := M) ℓ := by
  refine TensorProduct.ext' fun m c => ?_
  simp

end MixLeft

/-! ## The piece functionals on the coefficient coalgebra

For each bidegree, the legs `f ⊗ v ↦ f_ℂ (π^{ab} (1 ⊗ v))` form a cowedge
(by `pieceProj_naturality`) and descend along the coend to a `ℂ`-valued
linear functional on `mtCoalgebra V` (Mumford–Tate caveat as in the module
docstring). A linear functional only: nothing is claimed about compatibility
with the Hopf structure. -/

section PieceFunctional

variable (V : HodgeStructCat.{0} 0)

/-- The piece-functional legs before descent, as a linear map:
`f ⊗ v ↦ f_ℂ (π^{ab} (1 ⊗ v))` at the word `p`. -/
def pieceLegMap (ab : ℤ × ℤ) (p : WordCat V) :
    Module.Dual ℚ ((word V p).carrier) ⊗[ℚ] (word V p).carrier →ₗ[ℚ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ
    (fun f v => pairRight f (pieceMap (word V p) ab v))
    (fun f g v => pairRight_add f g _)
    (fun c f v => pairRight_smul c f _)
    (fun f v w => by simp only [map_add])
    (fun c f v => by simp only [map_smul]))

@[simp] theorem pieceLegMap_tmul (ab : ℤ × ℤ) (p : WordCat V)
    (f : Module.Dual ℚ ((word V p).carrier)) (v : (word V p).carrier) :
    pieceLegMap V ab p (f ⊗ₜ[ℚ] v)
      = pairRight f (pieceMap (word V p) ab v) := by
  simp [pieceLegMap]

/-- The piece-functional legs, as morphisms of `ModuleCat ℚ`. -/
def pieceLeg (ab : ℤ × ℤ) (p : WordCat V) :
    ((coeffDiagram (wordFiber V)).obj (op p)).obj p ⟶ ModuleCat.of ℚ ℂ :=
  ModuleCat.ofHom (pieceLegMap V ab p)

/-- The legs form a cowedge: dinaturality, from `pieceProj_naturality`. -/
theorem pieceLeg_dinatural (ab : ℤ × ℤ) ⦃p q : WordCat V⦄ (u : p ⟶ q) :
    ((coeffDiagram (wordFiber V)).map u.op).app p ≫ pieceLeg V ab p =
      ((coeffDiagram (wordFiber V)).obj (op q)).map u ≫ pieceLeg V ab q := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun f v => ?_
  show pairRight (f ∘ₗ u.hom.toLinearMap) (pieceMap (word V p) ab v)
      = pairRight f (pieceMap (word V q) ab (u.hom.toLinearMap v))
  calc pairRight (f ∘ₗ u.hom.toLinearMap) (pieceMap (word V p) ab v)
      = pairRight f
          (LinearMap.lTensor ℂ u.hom.toLinearMap (pieceMap (word V p) ab v)) :=
        pairRight_comp_apply f u.hom.toLinearMap _
    _ = pairRight f (pieceMap (word V q) ab (u.hom.toLinearMap v)) :=
        congrArg (pairRight f) (pieceMap_naturality u.hom ab v).symm

/-- **The piece functional** at bidegree `(a,b)` on the coefficient coalgebra
of the words of `V`: the descent of `f ⊗ v ↦ f_ℂ (π^{ab} (1 ⊗ v))` along the
coend. A linear functional only — see the section docstring for what is NOT
claimed. -/
def pieceFunctional (ab : ℤ × ℤ) : mtCoalgebra V →ₗ[ℚ] ℂ :=
  (coend.desc (fun p => pieceLeg V ab p) (pieceLeg_dinatural V ab)).hom

theorem pieceFunctional_comp_matrixCoeff (ab : ℤ × ℤ) (p : WordCat V) :
    pieceFunctional V ab ∘ₗ matrixCoeff (wordFiber V) p
      = pieceLegMap V ab p := by
  have h := congrArg ModuleCat.Hom.hom
    (coend.ι_desc (fun p => pieceLeg V ab p) (pieceLeg_dinatural V ab) p)
  rw [ModuleCat.hom_comp] at h
  exact h

/-- The piece functional restricts on generators to evaluation after the
piece projection. -/
@[simp]
theorem pieceFunctional_matrixCoeff (ab : ℤ × ℤ) (p : WordCat V)
    (f : Module.Dual ℚ ((wordFiber V).obj p)) (v : (wordFiber V).obj p) :
    pieceFunctional V ab (matrixCoeff (wordFiber V) p (f ⊗ₜ[ℚ] v))
      = pairRight f (pieceMap (word V p) ab v) := by
  have h := LinearMap.congr_fun (pieceFunctional_comp_matrixCoeff V ab p)
    (f ⊗ₜ[ℚ] v)
  simp only [LinearMap.comp_apply] at h
  exact h.trans (pieceLegMap_tmul V ab p f v)

/-- **The implementation identity**: mixing the tautological coaction of a
word fiber against the piece functional implements the Hodge piece
projection on rational vectors of that fiber. -/
theorem mixLeft_pieceFunctional_wordCoaction (ab : ℤ × ℤ) (p : WordCat V)
    (v : (word V p).carrier) :
    mixLeft (pieceFunctional V ab) (wordCoaction V p v)
      = pieceMap (word V p) ab v := by
  have h1 : mixLeft (pieceFunctional V ab) (wordCoaction V p v)
      = ∑ i, mixLeft (pieceFunctional V ab) (coeffBasis (wordFiber V) p i ⊗ₜ[ℚ]
          matrixCoeff (wordFiber V) p
            ((coeffBasis (wordFiber V) p).coord i ⊗ₜ[ℚ] v)) := by
    rw [show wordCoaction V p v = ∑ i, coeffBasis (wordFiber V) p i ⊗ₜ[ℚ]
        matrixCoeff (wordFiber V) p
          ((coeffBasis (wordFiber V) p).coord i ⊗ₜ[ℚ] v)
      from coeffCoaction_apply (wordFiber V) p v]
    exact map_sum _ _ _
  have h2 : ∀ i, mixLeft (pieceFunctional V ab)
        (coeffBasis (wordFiber V) p i ⊗ₜ[ℚ] matrixCoeff (wordFiber V) p
          ((coeffBasis (wordFiber V) p).coord i ⊗ₜ[ℚ] v))
      = pairRight ((coeffBasis (wordFiber V) p).coord i)
          (pieceMap (word V p) ab v)
          • ((1 : ℂ) ⊗ₜ[ℚ] coeffBasis (wordFiber V) p i) := fun i =>
    (mixLeft_tmul _ _ _).trans
      ((congrArg (fun s : ℂ => s ⊗ₜ[ℚ] coeffBasis (wordFiber V) p i)
          (pieceFunctional_matrixCoeff V ab p
            ((coeffBasis (wordFiber V) p).coord i) v)).trans
        (tmul_eq_smul_one_tmul _ _))
  refine h1.trans ((Finset.sum_congr rfl fun i _ => h2 i).trans ?_)
  exact sum_pairRight_coord_smul (coeffBasis (wordFiber V) p)
    (pieceMap (word V p) ab v)

end PieceFunctional

/-! ## Coaction intertwiners between word fibers are Hodge morphisms

An intertwiner commutes with every operator implemented through the coaction
by a coalgebra functional; by the implementation identity this includes all
Hodge piece projections, which is exactly the `maps_pieces` condition. -/

section Intertwiner

variable (V : HodgeStructCat.{0} 0)

/-- A coaction intertwiner between word fibers commutes with the piece maps. -/
theorem pieceMap_intertwiner {p q : ℕ × ℕ}
    (ψ : (word V p).carrier →ₗ[ℚ] (word V q).carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ wordCoaction V p
      = wordCoaction V q ∘ₗ ψ) (ab : ℤ × ℤ) (v : (word V p).carrier) :
    pieceMap (word V q) ab (ψ v)
      = LinearMap.lTensor ℂ ψ (pieceMap (word V p) ab v) := by
  have h0 : wordCoaction V q (ψ v)
      = LinearMap.rTensor (mtCoalgebra V) ψ (wordCoaction V p v) :=
    (LinearMap.congr_fun hψ v).symm
  calc pieceMap (word V q) ab (ψ v)
      = mixLeft (pieceFunctional V ab) (wordCoaction V q (ψ v)) :=
        (mixLeft_pieceFunctional_wordCoaction V ab q (ψ v)).symm
    _ = mixLeft (pieceFunctional V ab)
          (LinearMap.rTensor (mtCoalgebra V) ψ (wordCoaction V p v)) := by
        rw [h0]
    _ = LinearMap.lTensor ℂ ψ
          (mixLeft (pieceFunctional V ab) (wordCoaction V p v)) := by
        have h2 := LinearMap.congr_fun
          (mixLeft_rTensor (pieceFunctional V ab) ψ) (wordCoaction V p v)
        simpa using h2
    _ = LinearMap.lTensor ℂ ψ (pieceMap (word V p) ab v) := by
        rw [mixLeft_pieceFunctional_wordCoaction]

/-- **A coaction intertwiner between word fibers maps Hodge pieces to Hodge
pieces** — the `maps_pieces` condition of a morphism of Hodge structures. -/
theorem intertwiner_maps_pieces {p q : ℕ × ℕ}
    (ψ : (word V p).carrier →ₗ[ℚ] (word V q).carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ wordCoaction V p
      = wordCoaction V q ∘ₗ ψ) (ab : ℤ × ℤ) :
    ((word V p).str.H ab).map (ψ.baseChange ℂ) ≤ (word V q).str.H ab := by
  have hgen : ∀ w : ℂ ⊗[ℚ] (word V p).carrier,
      ψ.baseChange ℂ (pieceProj (word V p) ab w) ∈ (word V q).str.H ab := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero =>
        simp only [map_zero]
        exact Submodule.zero_mem _
    | tmul s v =>
        have h1 : s ⊗ₜ[ℚ] v = s • ((1 : ℂ) ⊗ₜ[ℚ] v) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [h1, map_smul, map_smul]
        refine Submodule.smul_mem _ s ?_
        have h2 : pieceProj (word V p) ab ((1 : ℂ) ⊗ₜ[ℚ] v)
            = pieceMap (word V p) ab v := rfl
        have h3 : ψ.baseChange ℂ (pieceMap (word V p) ab v)
            = LinearMap.lTensor ℂ ψ (pieceMap (word V p) ab v) :=
          congrFun (LinearMap.baseChange_eq_ltensor _) _
        rw [h2, h3, ← pieceMap_intertwiner V ψ hψ ab v]
        exact pieceMap_mem (word V q) ab (ψ v)
    | add x y hx hy =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hx hy
  rintro _ ⟨z, hz, rfl⟩
  have hz' : pieceProj (word V p) ab z = z := pieceProj_of_mem hz
  have h4 := hgen z
  rwa [hz'] at h4

/-- A coaction intertwiner between word fibers, bundled as a morphism of the
word objects. -/
def homOfIntertwiner {p q : ℕ × ℕ}
    (ψ : (word V p).carrier →ₗ[ℚ] (word V q).carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ wordCoaction V p
      = wordCoaction V q ∘ₗ ψ) : word V p ⟶ word V q where
  toLinearMap := ψ
  maps_pieces := fun ab => intertwiner_maps_pieces V ψ hψ ab

@[simp] theorem homOfIntertwiner_toLinearMap {p q : ℕ × ℕ}
    (ψ : (word V p).carrier →ₗ[ℚ] (word V q).carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ wordCoaction V p
      = wordCoaction V q ∘ₗ ψ) :
    (homOfIntertwiner V ψ hψ).toLinearMap = ψ := rfl

end Intertwiner

/-! ## Fullness at polarizable words

Conjugating a morphism of transported comodules by the presentation legs
yields word-to-word coaction intertwiners; bundling them and summing over
the legs reassembles the original underlying map by the retract totality
identities. -/

section Fullness

variable (V : HodgeStructCat.{0} 0)

/-- Transported coactions intertwine with morphisms INTO word objects (the
outbound counterpart of `WordPresentation.coaction_comp_word`). -/
theorem rTensor_coaction_toWord {X : HodgeStructCat.{0} 0}
    (π : WordPresentation V X) {r : ℕ × ℕ} (h : X ⟶ word V r) :
    LinearMap.rTensor (mtCoalgebra V) h.toLinearMap ∘ₗ π.coaction
      = wordCoaction V r ∘ₗ h.toLinearMap := by
  have hnat := WordPresentation.coaction_naturality π
    (Classical.choice (generatedBy_iff_nonempty.mp (word_mem V r))) h
  rwa [WordPresentation.coaction_word r] at hnat

/-- The presentation-leg conjugates of an intertwiner of the transported
coactions intertwine the tautological word coactions. -/
theorem component_intertwines {X Y : GeneratedSub V}
    (ψ : X.obj.carrier →ₗ[ℚ] Y.obj.carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ (thePresentation V X).coaction
      = (thePresentation V Y).coaction ∘ₗ ψ)
    (j : Fin (thePresentation V X).k) (i : Fin (thePresentation V Y).k) :
    LinearMap.rTensor (mtCoalgebra V)
        (((thePresentation V Y).proj i).toLinearMap ∘ₗ ψ ∘ₗ
          ((thePresentation V X).inj j).toLinearMap) ∘ₗ
      wordCoaction V ((thePresentation V X).w j)
    = wordCoaction V ((thePresentation V Y).w i) ∘ₗ
        (((thePresentation V Y).proj i).toLinearMap ∘ₗ ψ ∘ₗ
          ((thePresentation V X).inj j).toLinearMap) := by
  refine LinearMap.ext fun m => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply]
  rw [← WordPresentation.coaction_comp_word_apply (thePresentation V X)
    ((thePresentation V X).inj j) m]
  rw [show LinearMap.rTensor (mtCoalgebra V) ψ
        ((thePresentation V X).coaction
          (((thePresentation V X).inj j).toLinearMap m))
      = (thePresentation V Y).coaction
          (ψ (((thePresentation V X).inj j).toLinearMap m)) from
    LinearMap.congr_fun hψ _]
  exact LinearMap.congr_fun (rTensor_coaction_toWord V (thePresentation V Y)
    ((thePresentation V Y).proj i)) _

/-- The `(j, i)`-component of an intertwiner of the transported coactions,
bundled as a morphism of word objects. -/
def compHom {X Y : GeneratedSub V}
    (ψ : X.obj.carrier →ₗ[ℚ] Y.obj.carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ (thePresentation V X).coaction
      = (thePresentation V Y).coaction ∘ₗ ψ)
    (j : Fin (thePresentation V X).k) (i : Fin (thePresentation V Y).k) :
    word V ((thePresentation V X).w j) ⟶ word V ((thePresentation V Y).w i) :=
  homOfIntertwiner V _ (component_intertwines V ψ hψ j i)

@[simp] theorem compHom_toLinearMap {X Y : GeneratedSub V}
    (ψ : X.obj.carrier →ₗ[ℚ] Y.obj.carrier)
    (hψ : LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ (thePresentation V X).coaction
      = (thePresentation V Y).coaction ∘ₗ ψ)
    (j : Fin (thePresentation V X).k) (i : Fin (thePresentation V Y).k) :
    (compHom V ψ hψ j i).toLinearMap
      = ((thePresentation V Y).proj i).toLinearMap ∘ₗ ψ ∘ₗ
          ((thePresentation V X).inj j).toLinearMap := rfl

private def toLinearMapAddHom (X Y : HodgeStructCat.{0} 0) :
    (X ⟶ Y) →+ (X.carrier →ₗ[ℚ] Y.carrier) :=
  AddMonoidHom.mk' HodgeHom.toLinearMap fun _ _ => rfl

/-- **Fullness of the comparison functor — unconditional**: for every
weight-0 rational Hodge structure `V`, with **no polarizability
hypothesis**, every morphism of transported comodules between members of
`⟨V⟩` is the image of a morphism of `⟨V⟩`. Together with the unconditional
`toComod_faithful` of `GeneratedSub.lean`, `toComod V` is fully faithful
unconditionally; polarizability is consumed only by essential surjectivity
(`HodgePilot.ComodSurj`). No essential surjectivity and no equivalence of
categories is proved in this module, and no Tannaka-type or
reconstruction-type statement is proved or claimed. The Mumford–Tate caveat
of `MumfordTate.lean` applies verbatim to every mention of the licensed
name. Nothing here makes the Hodge conjecture statable. -/
theorem toComod_full (V : HodgeStructCat.{0} 0)
    (X Y : GeneratedSub V) (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ := by
  obtain ⟨ψ, hψ, hψeq⟩ : ∃ ψ : X.obj.carrier →ₗ[ℚ] Y.obj.carrier,
      (LinearMap.rTensor (mtCoalgebra V) ψ ∘ₗ (thePresentation V X).coaction
        = (thePresentation V Y).coaction ∘ₗ ψ)
      ∧ ψ = φ.hom.toComodHom.toLinearMap :=
    ⟨φ.hom.toComodHom.toLinearMap, φ.hom.toComodHom.coaction_comm, rfl⟩
  refine ⟨ObjectProperty.homMk (∑ j, ∑ i, (thePresentation V X).proj j ≫
    compHom V ψ hψ j i ≫ (thePresentation V Y).inj i), ?_⟩
  have hlin : (∑ j, ∑ i, (thePresentation V X).proj j ≫ compHom V ψ hψ j i ≫
        (thePresentation V Y).inj i).toLinearMap
      = ∑ j, ∑ i, ((thePresentation V X).proj j ≫ compHom V ψ hψ j i ≫
          (thePresentation V Y).inj i).toLinearMap := by
    refine (map_sum (toLinearMapAddHom X.obj Y.obj) _ _).trans ?_
    exact Finset.sum_congr rfl fun j _ =>
      map_sum (toLinearMapAddHom X.obj Y.obj) _ _
  have hmain : (∑ j, ∑ i, (thePresentation V X).proj j ≫ compHom V ψ hψ j i ≫
        (thePresentation V Y).inj i).toLinearMap = ψ := by
    refine LinearMap.ext fun x => ?_
    rw [hlin]
    simp only [LinearMap.sum_apply, HodgeStructCat.comp_toLinearMap,
      compHom_toLinearMap, LinearMap.comp_apply]
    refine (Finset.sum_congr rfl fun j _ => (thePresentation V Y).total_apply
      (ψ (((thePresentation V X).inj j).toLinearMap
        (((thePresentation V X).proj j).toLinearMap x)))).trans ?_
    refine (map_sum ψ _ _).symm.trans ?_
    exact congrArg ψ ((thePresentation V X).total_apply x)
  exact ObjectProperty.hom_ext _ (ComodCat.hom_ext _ _ (ComodHom.ext fun x =>
    LinearMap.congr_fun (hmain.trans hψeq) x))

/-- **The staged fullness `Prop` of `GeneratedSub.lean`, proved — and
thereby retired.** Kept per the named-`Prop` retirement discipline; the
per-word polarizability antecedent it quantifies is **not needed by the
proof** — this is a corollary of the unconditional `toComod_full`, which
discards the antecedent. Same claim ceilings as `toComod_full`: no
essential surjectivity, no equivalence of categories, and no Tannaka-type
or reconstruction-type statement is proved or claimed in this module. The
Mumford–Tate caveat of `MumfordTate.lean` applies verbatim to every mention
of the licensed name. Nothing here makes the Hodge conjecture statable. -/
theorem toComodFullAtPolarizableWords (V : HodgeStructCat.{0} 0) :
    ToComodFullAtPolarizableWords V := by
  intro _ X Y φ
  exact toComod_full V X Y φ

/-- **Fullness of the comparison functor for polarizable `V`** — the
historical polarizable-scope form, kept for its consumers; it is a
corollary of the unconditional `toComod_full` (through the retired staged
`Prop`), and its `hV` is **not needed by the underlying proof**. Same claim
ceilings as `toComod_full`: no essential surjectivity, no equivalence of
categories, and no Tannaka-type or reconstruction-type statement is proved
or claimed in this module. -/
theorem toComod_full_of_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) (X Y : GeneratedSub V)
    (φ : (toComod V).obj X ⟶ (toComod V).obj Y) :
    ∃ f : X ⟶ Y, (toComod V).map f = φ :=
  toComodFullAtPolarizableWords V (forall_word_polarizable V hV) X Y φ

end Fullness

end HodgePilot
