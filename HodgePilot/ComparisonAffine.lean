import HodgePilot.DeRham
import HodgePilot.JacobianBridge
import HodgePilot.StalkDetect
import Mathlib

/-! # The comparison morphism on affine space: global algebraic de Rham forms
# into the holomorphic de Rham complex on `ℂⁿ`

For affine `N`-space over `ℂ` (coordinate ring `A = ℂ[x₁, …, x_N]`,
`ℂ`-points `ℂᴺ` with the euclidean topology), this file constructs the
**comparison morphism on global algebraic forms**: a morphism of complexes of
abelian sheaves on `ℂᴺ` from the constant-sheaf complex at the global
algebraic de Rham complex `Ω^•_{A/ℂ}` (`HodgePilot.DeRham`) to the
holomorphic de Rham complex `Ω^•_an` (`HodgePilot.StalkDetect`), together
with the induced additive maps on hypercohomology, compatible with the naive
(brutal-truncation) filtrations on both sides.

Every constructed map in this file is exactly that — a constructed morphism.
**No claim is made anywhere that any of these maps is an isomorphism or a
quasi-isomorphism**; the classical statements comparing algebraic and
holomorphic de Rham cohomology are theorems of an entirely different order
(they are not formalized, assumed, stated, or implied here).

## Main definitions

* `HodgePilot.ComparisonAffine.wedge1` / `formOfTuple` — the wedge of a
  continuous linear functional with a continuous alternating form, and the
  iterated wedge `dℓ₀ ∧ … ∧ dℓ_{p-1}` of a `p`-tuple of functionals, with its
  multilinearity (`formOfTupleML`) and alternation
  (`formOfTuple_eq_zero_of_eq`);
* `HodgePilot.ComparisonAffine.algForm s t` — the holomorphic realization of
  the presented algebraic form `s • dt₀ ∧ … ∧ dt_{p-1}`: the analytic
  `p`-form `z ↦ eval z s • (d(t₀)(z) ∧ … ∧ d(t_{p-1})(z))` on `ℂᴺ`;
* `HodgePilot.ComparisonAffine.drRealize p : DR ℂ A p →ₗ[A] …` — the
  realization map from the degree-`p` term of the algebraic de Rham complex
  (the presented module of `HodgePilot.DeRham`) to holomorphic `p`-form
  functions on `ℂᴺ`, well defined because evaluation kills all four defining
  relations of the presentation;
* `HodgePilot.ComparisonAffine.extDeriv_drRealize` — **the differentials
  intertwine**: `extDeriv (drRealize p x) = drRealize (p+1) (d x)`.  The
  proof exhibits `algForm s t` as the pullback of the universal form
  `w₀ • dw₁ ∧ … ∧ dw_p` on `ℂ^{p+1}` along the polynomial map
  `z ↦ (eval z s, eval z t₀, …)` and applies `extDeriv_pullback`;
* `HodgePilot.ComparisonAffine.comparisonSheaf p` — the morphism of abelian
  sheaves on `ℂᴺ` from the constant sheaf at `Ω^p_{A/ℂ}` to the sheaf
  `Ω^p_an` of holomorphic `p`-forms;
* `HodgePilot.ComparisonAffine.comparisonChainMapN` /
  `comparisonChainMap` — **the comparison morphism on global algebraic
  forms**, as a morphism of (ℕ-indexed, then ℤ-reindexed) complexes of
  abelian sheaves on `ℂᴺ` into the holomorphic de Rham complex;
* `HodgePilot.ComparisonAffine.comparisonHyperH` — the induced additive map
  on hypercohomology, with `comparisonHyperH_hodgeFiltration_le` its
  compatibility with the naive filtrations (via the generic
  `hyperHMap_hodgeFiltration_le`, proved here for any chain map).

## Design

The algebraic de Rham complex of `HodgePilot.DeRham` is *presented*: its
degree-`p` term is the free module on `p`-tuples `t` (standing for
`dt₀ ∧ … ∧ dt_{p-1}`) modulo slot-wise Kähler relations and alternation.
This presentation makes the comparison map generator-level: a tuple is sent
to the wedge of the differentials of the evaluation functions, and the four
relations die because evaluation is a ring homomorphism into analytic
functions (`polyGrad` calculus of `HodgePilot.JacobianBridge`) and the wedge
is multilinear and alternating.  The wedge itself is the iterated
`alternatizeUncurryFin (ℓ.smulRight ω)`, so continuity is inherited from
Mathlib's bundled operators, and its alternation reduces to the vanishing of
the double alternatization of a symmetric bilinear map.

The source of the sheaf-level morphism is the *constant-sheaf* complex at
the global algebraic de Rham complex.  On affine space, global algebraic
forms are a faithful presentation of the algebraic side of the comparison;
the pulled-back-sheaf source (`π⁻¹Ω^•_alg` along
`HodgePilot.Analytic.toZariski`) is a separate, later stage and is **not**
constructed here.

## Claim discipline

This file constructs morphisms; that is all.  It contains **no theorem
comparing the two complexes**: no statement that any constructed map is
injective, surjective, an isomorphism, or a quasi-isomorphism appears
anywhere, and none is implied.  The name `hodgeFiltration` refers to the naive (brutal-truncation)
filtration of `HodgePilot.Hyper`; no Hodge-theoretic content is claimed.
Nothing here relates the holomorphic de Rham complex to any other cohomology
theory.

## Credits

The presented algebraic de Rham complex is `HodgePilot.DeRham`; the
holomorphic de Rham complex on `ℂⁿ` is `HodgePilot.StalkDetect` on the
pin's 2025 differential-forms layer (`extDeriv`, `alternatizeUncurryFin`,
by Y. Kudryashov and S. Lindauer), whose `extDeriv_pullback` powers the
d-compatibility; the `pderiv`-to-`fderiv` bridge is
`HodgePilot.JacobianBridge`; hypercohomology and the brutal truncation are
`HodgePilot.Hyper` on J. Riou's derived-category infrastructure.
-/

open CategoryTheory Opposite TopologicalSpace MvPolynomial ContinuousAlternatingMap

noncomputable section

namespace HodgePilot.ComparisonAffine

/-! ## The wedge calculus of continuous alternating forms

The wedge of a continuous linear functional with a continuous alternating
`p`-form, and the iterated wedge of a tuple of functionals.  Everything is
built from `alternatizeUncurryFin` and `ContinuousLinearMap.smulRight`, so
all continuity is inherited from Mathlib's bundled operators. -/

section Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The wedge `ℓ ∧ ω` of a continuous linear functional with a continuous
alternating `p`-form, normalized as the alternatization of `x ↦ ℓ x • ω`. -/
def wedge1 {p : ℕ} (ℓ : E →L[ℂ] ℂ) (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    E [⋀^Fin (p + 1)]→L[ℂ] ℂ :=
  alternatizeUncurryFin (ℓ.smulRight ω)

lemma wedge1_add_left {p : ℕ} (ℓ ℓ' : E →L[ℂ] ℂ) (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 (ℓ + ℓ') ω = wedge1 ℓ ω + wedge1 ℓ' ω := by
  rw [wedge1, wedge1, wedge1, show (ℓ + ℓ').smulRight ω =
    ℓ.smulRight ω + ℓ'.smulRight ω from ContinuousLinearMap.ext fun x => by
      simp [add_smul], alternatizeUncurryFin_add]

lemma wedge1_smul_left {p : ℕ} (c : ℂ) (ℓ : E →L[ℂ] ℂ)
    (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 (c • ℓ) ω = c • wedge1 ℓ ω := by
  rw [wedge1, wedge1, show (c • ℓ).smulRight ω = c • ℓ.smulRight ω from
    ContinuousLinearMap.ext fun x => by simp [smul_smul]]
  exact alternatizeUncurryFin_smul c (ℓ.smulRight ω)

lemma wedge1_add_right {p : ℕ} (ℓ : E →L[ℂ] ℂ) (ω ω' : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 ℓ (ω + ω') = wedge1 ℓ ω + wedge1 ℓ ω' := by
  rw [wedge1, wedge1, wedge1, show ℓ.smulRight (ω + ω') =
    ℓ.smulRight ω + ℓ.smulRight ω' from ContinuousLinearMap.ext fun x => by
      simp, alternatizeUncurryFin_add]

lemma wedge1_smul_right {p : ℕ} (c : ℂ) (ℓ : E →L[ℂ] ℂ)
    (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 ℓ (c • ω) = c • wedge1 ℓ ω := by
  rw [wedge1, wedge1, show ℓ.smulRight (c • ω) = c • ℓ.smulRight ω from
    ContinuousLinearMap.ext fun x => smul_comm (ℓ x) c ω]
  exact alternatizeUncurryFin_smul c (ℓ.smulRight ω)

lemma wedge1_zero_right {p : ℕ} (ℓ : E →L[ℂ] ℂ) :
    wedge1 ℓ (0 : E [⋀^Fin p]→L[ℂ] ℂ) = 0 := by
  have h := wedge1_add_right ℓ (0 : E [⋀^Fin p]→L[ℂ] ℂ) 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- Auxiliary identity: postcomposing the alternatization operator with
`ℓ.smulRight (m.smulRight ω)` is `ℓ.smulRight (wedge1 m ω)`. -/
lemma comp_smulRight_smulRight {p : ℕ} (ℓ m : E →L[ℂ] ℂ)
    (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    alternatizeUncurryFinCLM ℂ E ℂ ∘L ℓ.smulRight (m.smulRight ω) =
      ℓ.smulRight (wedge1 m ω) := by
  refine ContinuousLinearMap.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_smul (ℓ x) (m.smulRight ω), wedge1]

/-- The wedge of a functional with itself (through any form) vanishes. -/
lemma wedge1_wedge1_self {p : ℕ} (ℓ : E →L[ℂ] ℂ) (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 ℓ (wedge1 ℓ ω) = 0 := by
  have hsymm : ∀ x y, (ℓ.smulRight (ℓ.smulRight ω)) x y =
      (ℓ.smulRight (ℓ.smulRight ω)) y x := fun x y => by
    simp [smul_smul, mul_comm]
  have h := alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric hsymm
  rwa [comp_smulRight_smulRight, ← wedge1] at h

/-- Anticommutativity of iterated wedges of functionals, by polarization of
`wedge1_wedge1_self` at `ℓ + m`. -/
lemma wedge1_wedge1_anticomm {p : ℕ} (ℓ m : E →L[ℂ] ℂ)
    (ω : E [⋀^Fin p]→L[ℂ] ℂ) :
    wedge1 ℓ (wedge1 m ω) = - wedge1 m (wedge1 ℓ ω) := by
  have h := wedge1_wedge1_self (ℓ + m) ω
  rw [wedge1_add_left, wedge1_add_left, wedge1_add_right, wedge1_add_right,
    wedge1_wedge1_self, wedge1_wedge1_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The iterated wedge `ℓ₀ ∧ … ∧ ℓ_{p-1}` of a tuple of continuous linear
functionals, as a continuous alternating `p`-form (`1` in degree `0`). -/
def formOfTuple : ∀ {p : ℕ}, (Fin p → (E →L[ℂ] ℂ)) → (E [⋀^Fin p]→L[ℂ] ℂ)
  | 0, _ => constOfIsEmpty ℂ E (Fin 0) 1
  | _ + 1, L => wedge1 (L 0) (formOfTuple (Fin.tail L))

@[simp] lemma formOfTuple_cons {p : ℕ} (ℓ : E →L[ℂ] ℂ)
    (L : Fin p → (E →L[ℂ] ℂ)) :
    formOfTuple (Fin.cons ℓ L) = wedge1 ℓ (formOfTuple L) := by
  rw [formOfTuple, Fin.cons_zero, Fin.tail_cons]

lemma formOfTuple_succ {p : ℕ} (L : Fin (p + 1) → (E →L[ℂ] ℂ)) :
    formOfTuple L = wedge1 (L 0) (formOfTuple (Fin.tail L)) :=
  rfl

/-- Slot-wise additivity of the iterated wedge. -/
lemma formOfTuple_update_add {p : ℕ} (L : Fin p → (E →L[ℂ] ℂ)) (i : Fin p)
    (x y : E →L[ℂ] ℂ) :
    formOfTuple (Function.update L i (x + y)) =
      formOfTuple (Function.update L i x) +
        formOfTuple (Function.update L i y) := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
      induction i using Fin.cases with
      | zero =>
          have hc : ∀ c : E →L[ℂ] ℂ,
              Function.update L 0 c = Fin.cons c (Fin.tail L) := fun c => by
            conv_lhs => rw [← Fin.cons_self_tail L, Fin.update_cons_zero]
          rw [hc (x + y), hc x, hc y, formOfTuple_cons, formOfTuple_cons,
            formOfTuple_cons, wedge1_add_left]
      | succ j =>
          have hc : ∀ c : E →L[ℂ] ℂ, Function.update L j.succ c =
              Fin.cons (L 0) (Function.update (Fin.tail L) j c) := fun c => by
            conv_lhs => rw [← Fin.cons_self_tail L]
            rw [Fin.cons_update]
          rw [hc (x + y), hc x, hc y, formOfTuple_cons, formOfTuple_cons,
            formOfTuple_cons, ih (Fin.tail L) j, wedge1_add_right]

/-- Slot-wise homogeneity of the iterated wedge. -/
lemma formOfTuple_update_smul {p : ℕ} (L : Fin p → (E →L[ℂ] ℂ)) (i : Fin p)
    (c : ℂ) (x : E →L[ℂ] ℂ) :
    formOfTuple (Function.update L i (c • x)) =
      c • formOfTuple (Function.update L i x) := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
      induction i using Fin.cases with
      | zero =>
          have hc : ∀ y : E →L[ℂ] ℂ,
              Function.update L 0 y = Fin.cons y (Fin.tail L) := fun y => by
            conv_lhs => rw [← Fin.cons_self_tail L, Fin.update_cons_zero]
          rw [hc (c • x), hc x, formOfTuple_cons, formOfTuple_cons,
            wedge1_smul_left]
      | succ j =>
          have hc : ∀ y : E →L[ℂ] ℂ, Function.update L j.succ y =
              Fin.cons (L 0) (Function.update (Fin.tail L) j y) := fun y => by
            conv_lhs => rw [← Fin.cons_self_tail L]
            rw [Fin.cons_update]
          rw [hc (c • x), hc x, formOfTuple_cons, formOfTuple_cons,
            ih (Fin.tail L) j, wedge1_smul_right]

variable (E) in
/-- The iterated wedge as a multilinear map in the tuple of functionals. -/
def formOfTupleML (p : ℕ) :
    MultilinearMap ℂ (fun _ : Fin p => E →L[ℂ] ℂ) (E [⋀^Fin p]→L[ℂ] ℂ) where
  toFun := formOfTuple
  map_update_add' := by
    intro dec L i x y
    obtain rfl := Subsingleton.elim dec (instDecidableEqFin p)
    exact formOfTuple_update_add L i x y
  map_update_smul' := by
    intro dec L i c x
    obtain rfl := Subsingleton.elim dec (instDecidableEqFin p)
    exact formOfTuple_update_smul L i c x

@[simp] lemma formOfTupleML_apply {p : ℕ} (L : Fin p → (E →L[ℂ] ℂ)) :
    formOfTupleML E p L = formOfTuple L :=
  rfl

/-- Auxiliary alternation: a wedge `ℓ ∧ (ℓ₀ ∧ … ∧ ℓ_{p-1})` vanishes as soon
as `ℓ` occurs among the `ℓⱼ`. -/
lemma wedge1_formOfTuple_eq_zero_of_mem {p : ℕ} (ℓ : E →L[ℂ] ℂ)
    (L : Fin p → (E →L[ℂ] ℂ)) (j : Fin p) (hj : L j = ℓ) :
    wedge1 ℓ (formOfTuple L) = 0 := by
  induction p with
  | zero => exact j.elim0
  | succ p ih =>
      induction j using Fin.cases with
      | zero =>
          rw [formOfTuple_succ, hj, wedge1_wedge1_self]
      | succ j =>
          rw [formOfTuple_succ, wedge1_wedge1_anticomm,
            ih (Fin.tail L) j hj, wedge1_zero_right, neg_zero]

/-- **Alternation of the iterated wedge**: a tuple with a repeated functional
wedges to zero. -/
lemma formOfTuple_eq_zero_of_eq {p : ℕ} (L : Fin p → (E →L[ℂ] ℂ))
    (i j : Fin p) (hL : L i = L j) (hij : i ≠ j) :
    formOfTuple L = 0 := by
  induction p with
  | zero => exact i.elim0
  | succ p ih =>
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j =>
              rw [formOfTuple_succ]
              exact wedge1_formOfTuple_eq_zero_of_mem (L 0) (Fin.tail L) j hL.symm
      | succ i =>
          induction j using Fin.cases with
          | zero =>
              rw [formOfTuple_succ]
              exact wedge1_formOfTuple_eq_zero_of_mem (L 0) (Fin.tail L) i hL
          | succ j =>
              rw [formOfTuple_succ,
                ih (Fin.tail L) i j hL (fun h => hij (congrArg Fin.succ h)),
                wedge1_zero_right]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']

lemma smul_compContinuousLinearMap {p : ℕ} (c : ℂ) (ω : E [⋀^Fin p]→L[ℂ] ℂ)
    (T : E' →L[ℂ] E) :
    (c • ω).compContinuousLinearMap T = c • ω.compContinuousLinearMap T := by
  ext v
  simp

lemma wedge1_compContinuousLinearMap {p : ℕ} (ℓ : E →L[ℂ] ℂ)
    (ω : E [⋀^Fin p]→L[ℂ] ℂ) (T : E' →L[ℂ] E) :
    (wedge1 ℓ ω).compContinuousLinearMap T =
      wedge1 (ℓ.comp T) (ω.compContinuousLinearMap T) := by
  ext v
  rw [compContinuousLinearMap_apply, wedge1, wedge1,
    alternatizeUncurryFin_apply, alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousLinearMap.comp_apply, compContinuousLinearMap_apply]
  rfl

/-- The iterated wedge pulls back along a continuous linear map by composing
each functional. -/
lemma formOfTuple_compContinuousLinearMap {p : ℕ}
    (L : Fin p → (E →L[ℂ] ℂ)) (T : E' →L[ℂ] E) :
    (formOfTuple L).compContinuousLinearMap T =
      formOfTuple (fun j => (L j).comp T) := by
  induction p with
  | zero =>
      ext v
      rw [compContinuousLinearMap_apply]
      rfl
  | succ p ih =>
      rw [formOfTuple_succ, wedge1_compContinuousLinearMap, ih (Fin.tail L),
        formOfTuple_succ (fun j => (L j).comp T)]
      rfl

end Wedge

/-! ## The `polyGrad` calculus

`HodgePilot.JacobianBridge.polyGrad p z` is the differential of the
polynomial evaluation function of `p` at `z`; here we record the Leibniz
rule (via the Fréchet product rule and uniqueness of derivatives). -/

section PolyGradCalc

open HodgePilot.JacobianBridge

variable {ι : Type*} [Fintype ι]

lemma fderiv_eval (p : MvPolynomial ι ℂ) (v : ι → ℂ) :
    fderiv ℂ (fun w : ι → ℂ => eval w p) v = polyGrad p v :=
  (hasFDerivAt_eval p v).fderiv

lemma polyGrad_mul (p q : MvPolynomial ι ℂ) (v : ι → ℂ) :
    polyGrad (p * q) v = eval v p • polyGrad q v + eval v q • polyGrad p v := by
  have h1 := (hasFDerivAt_eval p v).mul (hasFDerivAt_eval q v)
  have h2 : ((fun w : ι → ℂ => eval w p) * fun w : ι → ℂ => eval w q) =
      fun w : ι → ℂ => eval w (p * q) :=
    funext fun w => (map_mul (eval w) p q).symm
  rw [h2] at h1
  exact (h1.unique (hasFDerivAt_eval (p * q) v)).symm

lemma polyGrad_algebraMap (a : ℂ) (v : ι → ℂ) :
    polyGrad (algebraMap ℂ (MvPolynomial ι ℂ) a) v = 0 := by
  rw [MvPolynomial.algebraMap_eq]
  exact polyGrad_C a v

end PolyGradCalc

/-! ## The holomorphic realization of presented algebraic forms

For `A = ℂ[x₁, …, x_N]`, the presented generator `s • dt₀ ∧ … ∧ dt_{p-1}` of
`HodgePilot.DeRham.DR ℂ A p` is realized as the analytic `p`-form
`z ↦ eval z s • (polyGrad t₀ z ∧ … ∧ polyGrad t_{p-1} z)` on `ℂᴺ`. -/

section Realize

open HodgePilot.DeRham HodgePilot.JacobianBridge HodgePilot.StalkDetect

variable (N : ℕ)

/-- The coordinate ring of affine `N`-space over `ℂ`. -/
abbrev Poly := MvPolynomial (Fin N) ℂ

/-- `p`-form-valued functions on `ℂᴺ` (the ambient carrier of the
realization; analyticity is a separate theorem). -/
abbrev FormFn (p : ℕ) := (Fin N → ℂ) → FormSpace N p

/-- Evaluation of polynomials, as a ring homomorphism into the function
ring on `ℂᴺ`. -/
def evRing : Poly N →+* ((Fin N → ℂ) → ℂ) :=
  RingHom.pi fun z => eval z

/-- Form-valued functions are a module over the coordinate ring, via
evaluation. -/
instance instModulePolyFormFn (p : ℕ) : Module (Poly N) (FormFn N p) :=
  Module.compHom _ (evRing N)

variable {N}

lemma poly_smul_apply {p : ℕ} (s : Poly N) (ω : FormFn N p) (z : Fin N → ℂ) :
    (s • ω) z = eval z s • ω z :=
  rfl

/-- The holomorphic realization of the presented algebraic form
`s • dt₀ ∧ … ∧ dt_{p-1}`. -/
def algForm {p : ℕ} (s : Poly N) (t : Fin p → Poly N) : FormFn N p :=
  fun z => eval z s • formOfTuple (fun j => polyGrad (t j) z)

lemma algForm_apply {p : ℕ} (s : Poly N) (t : Fin p → Poly N)
    (z : Fin N → ℂ) :
    algForm s t z = eval z s • formOfTuple (fun j => polyGrad (t j) z) :=
  rfl

/-- The realization of a generator-with-coefficient, as an `A`-linear map in
the coefficient. -/
def algFormLin {p : ℕ} (t : Fin p → Poly N) : Poly N →ₗ[Poly N] FormFn N p where
  toFun s := algForm s t
  map_add' s s' := by
    funext z
    rw [Pi.add_apply, algForm_apply, algForm_apply, algForm_apply, map_add]
    exact add_smul (eval z s) (eval z s')
      (formOfTuple fun j => polyGrad (t j) z)
  map_smul' a s := by
    funext z
    rw [RingHom.id_apply, poly_smul_apply, algForm_apply, algForm_apply,
      smul_eq_mul, map_mul, mul_smul]

@[simp] lemma algFormLin_apply {p : ℕ} (t : Fin p → Poly N) (s : Poly N) :
    algFormLin t s = algForm s t :=
  rfl

/-- Expansion of the realization over the constant coordinate wedges: the
coefficient of `dz_{r 0} ∧ … ∧ dz_{r (p-1)}` is a single polynomial
evaluation.  This is the multilinear expansion of the iterated wedge along
`polyGrad p z = ∑ k, eval z (pderiv k p) • proj k`. -/
lemma algForm_eq_sum {p : ℕ} (s : Poly N) (t : Fin p → Poly N) :
    algForm s t = fun z => ∑ r : Fin p → Fin N,
      eval z (s * ∏ j, pderiv (r j) (t j)) •
        formOfTuple (fun j =>
          (ContinuousLinearMap.proj (r j) : (Fin N → ℂ) →L[ℂ] ℂ)) := by
  funext z
  rw [algForm_apply]
  have h1 : (fun j => polyGrad (t j) z) = fun j =>
      ∑ k, eval z (pderiv k (t j)) •
        (ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℂ] ℂ) := by
    funext j
    rw [polyGrad]
  rw [h1, show formOfTuple (fun j => ∑ k, eval z (pderiv k (t j)) •
      (ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℂ] ℂ)) =
    formOfTupleML (Fin N → ℂ) p (fun j => ∑ k, eval z (pderiv k (t j)) •
      (ContinuousLinearMap.proj k : (Fin N → ℂ) →L[ℂ] ℂ)) from rfl,
    MultilinearMap.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [MultilinearMap.map_smul_univ, formOfTupleML_apply, map_mul, smul_smul,
    map_prod]

/-- **The realization is analytic** (on all of `ℂᴺ`). -/
theorem analyticOnNhd_algForm {p : ℕ} (s : Poly N) (t : Fin p → Poly N) :
    AnalyticOnNhd ℂ (algForm s t) Set.univ := by
  rw [algForm_eq_sum]
  refine Finset.analyticOnNhd_fun_sum _ fun r _ => ?_
  exact (AnalyticOnNhd.eval_mvPolynomial (s * ∏ j, pderiv (r j) (t j))).smul
    analyticOnNhd_const

variable (N) in
/-- The realization on the free module of the presentation: `single t s` is
sent to `algForm s t`. -/
def preRealize (p : ℕ) : DRFree (Poly N) p →ₗ[Poly N] FormFn N p :=
  Finsupp.lsum ℕ fun t => algFormLin t

@[simp] lemma preRealize_single {p : ℕ} (t : Fin p → Poly N) (s : Poly N) :
    preRealize N p (Finsupp.single t s) = algForm s t := by
  rw [preRealize, Finsupp.lsum_single]
  rfl

/-- Translation of a slot update through `polyGrad`. -/
lemma polyGrad_comp_update {p : ℕ} (t : Fin p → Poly N) (i : Fin p)
    (c : Poly N) (z : Fin N → ℂ) :
    (fun j => polyGrad (Function.update t i c j) z) =
      Function.update (fun j => polyGrad (t j) z) i (polyGrad c z) := by
  funext j
  rcases eq_or_ne j i with rfl | hji
  · rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hji, Function.update_of_ne hji]

/-- **The relations die**: the defining relations of the presented de Rham
module are killed by the realization. -/
theorem preRealize_eq_zero_of_mem_relSet {p : ℕ} {w : DRFree (Poly N) p}
    (hw : w ∈ relSet ℂ (Poly N) p) :
    preRealize N p w = 0 := by
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · -- slot-wise additivity
    rw [map_sub, map_add, preRealize_single, preRealize_single,
      preRealize_single]
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, algForm_apply,
      map_one, one_smul]
    rw [polyGrad_comp_update, polyGrad_comp_update, polyGrad_comp_update,
      polyGrad_add,
      formOfTuple_update_add (fun j => polyGrad (t j) z) i (polyGrad x z)
        (polyGrad y z), sub_self]
  · -- the Leibniz rule
    rw [map_sub, map_add, preRealize_single, preRealize_single,
      preRealize_single]
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, algForm_apply,
      map_one, one_smul]
    rw [polyGrad_comp_update, polyGrad_comp_update, polyGrad_comp_update,
      polyGrad_mul,
      formOfTuple_update_add (fun j => polyGrad (t j) z) i
        (eval z x • polyGrad y z) (eval z y • polyGrad x z),
      formOfTuple_update_smul (fun j => polyGrad (t j) z) i (eval z x)
        (polyGrad y z),
      formOfTuple_update_smul (fun j => polyGrad (t j) z) i (eval z y)
        (polyGrad x z), sub_self]
  · -- constants from `ℂ` die
    rw [preRealize_single]
    funext z
    simp only [algForm_apply, map_one, one_smul, Pi.zero_apply]
    rw [polyGrad_comp_update, polyGrad_algebraMap]
    have h := formOfTuple_update_add (fun j => polyGrad (t j) z) i 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  · -- alternation
    rw [preRealize_single]
    funext z
    simp only [algForm_apply, map_one, one_smul, Pi.zero_apply]
    exact formOfTuple_eq_zero_of_eq (fun k => polyGrad (t k) z) i j
      (congrArg (fun b => polyGrad b z) htij) hij

theorem rel_le_ker_preRealize (p : ℕ) :
    rel ℂ (Poly N) p ≤ LinearMap.ker (preRealize N p) := by
  rw [rel, Submodule.span_le]
  intro w hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  exact preRealize_eq_zero_of_mem_relSet hw

variable (N) in
/-- **The realization map**: from the degree-`p` term of the presented
algebraic de Rham complex of `ℂ[x₁, …, x_N]` to `p`-form-valued functions on
`ℂᴺ`.  A constructed linear map; no claim is made that it is injective or
surjective. -/
def drRealize (p : ℕ) : DR ℂ (Poly N) p →ₗ[Poly N] FormFn N p :=
  Submodule.liftQ (rel ℂ (Poly N) p) (preRealize N p) (rel_le_ker_preRealize p)

@[simp] lemma drRealize_mk {p : ℕ} (y : DRFree (Poly N) p) :
    drRealize N p (Submodule.Quotient.mk y) = preRealize N p y :=
  rfl

lemma drRealize_mk_single {p : ℕ} (t : Fin p → Poly N) (s : Poly N) :
    drRealize N p (Submodule.Quotient.mk (Finsupp.single t s)) = algForm s t := by
  rw [drRealize_mk, preRealize_single]

/-- Canonicity witness: the realization of the generator
`dt₀ ∧ … ∧ dt_{p-1}` is the wedge of the differentials of the evaluation
functions of the `tⱼ` (the characterizing identity of the construction). -/
lemma drRealize_gen {p : ℕ} (t : Fin p → Poly N) :
    drRealize N p (gen ℂ (Poly N) t) =
      fun z => formOfTuple (fun j => polyGrad (t j) z) := by
  rw [gen, drRealize_mk_single]
  funext z
  rw [algForm_apply, map_one, one_smul]

/-- The realization of any element of the presented module is analytic. -/
theorem analyticOnNhd_drRealize {p : ℕ} (x : DR ℂ (Poly N) p) :
    AnalyticOnNhd ℂ (drRealize N p x) Set.univ := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [drRealize_mk]
  induction y using Finsupp.induction_linear with
  | zero =>
      rw [_root_.map_zero]
      exact analyticOnNhd_const
  | add f g hf hg =>
      rw [map_add]
      exact hf.add hg
  | single t s =>
      rw [preRealize_single]
      exact analyticOnNhd_algForm s t

end Realize

/-! ## The differentials intertwine

The realization of `s • dt` is the pullback of the universal form
`w₀ • dw₁ ∧ … ∧ dw_p` on `ℂ^{p+1}` along the polynomial map
`z ↦ (eval z s, eval z t₀, …, eval z t_{p-1})`; `extDeriv_pullback` and the
computation of the exterior derivative of the universal form then give the
d-compatibility on generators, and linearity extends it to the whole
module. -/

section DCompat

open HodgePilot.DeRham HodgePilot.JacobianBridge HodgePilot.StalkDetect

variable {N : ℕ}

/-- The constant `p`-form `dw₁ ∧ … ∧ dw_p` on `ℂ^{p+1}`. -/
def tailProjForm (p : ℕ) : (Fin (p + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
  formOfTuple fun j =>
    (ContinuousLinearMap.proj j.succ : (Fin (p + 1) → ℂ) →L[ℂ] ℂ)

/-- The universal coefficient form `w₀ • dw₁ ∧ … ∧ dw_p` on `ℂ^{p+1}`. -/
def coeffForm (p : ℕ) : (Fin (p + 1) → ℂ) → ((Fin (p + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ) :=
  fun w => (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
    (Fin (p + 1) → ℂ) →L[ℂ] ℂ) w • tailProjForm p

/-- The exterior derivative of the universal coefficient form (spelled as
the smul-of-projection lambda, the shape produced by
`DifferentiableAt.smul_const`) is the full coordinate wedge
`dw₀ ∧ dw₁ ∧ … ∧ dw_p`. -/
lemma extDeriv_coeffForm (p : ℕ) (w : Fin (p + 1) → ℂ) :
    extDeriv (fun v => (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ) v • tailProjForm p) w =
      formOfTuple (fun k =>
        (ContinuousLinearMap.proj k : (Fin (p + 1) → ℂ) →L[ℂ] ℂ)) := by
  show alternatizeUncurryFin
    (fderiv ℂ (fun v => (ContinuousLinearMap.proj (0 : Fin (p + 1)) :
      (Fin (p + 1) → ℂ) →L[ℂ] ℂ) v • tailProjForm p) w) = _
  rw [fderiv_smul_const
    ((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
      (Fin (p + 1) → ℂ) →L[ℂ] ℂ).differentiableAt) (tailProjForm p),
    ContinuousLinearMap.fderiv]
  rfl

/-- Evaluation of a tuple of polynomials, as a map `ℂᴺ → ℂ^q`. -/
def evalPi {q : ℕ} (u : Fin q → Poly N) : (Fin N → ℂ) → (Fin q → ℂ) :=
  fun z k => eval z (u k)

lemma fderiv_evalPi {q : ℕ} (u : Fin q → Poly N) (z : Fin N → ℂ) :
    fderiv ℂ (evalPi u) z =
      ContinuousLinearMap.pi fun k => polyGrad (u k) z :=
  (hasStrictFDerivAt_eval_pi u z).hasFDerivAt.fderiv

lemma analyticAt_evalPi {q : ℕ} (u : Fin q → Poly N) (z : Fin N → ℂ) :
    AnalyticAt ℂ (evalPi u) z :=
  analyticAt_eval_pi u z

/-- **The pullback presentation of the realization**: `algForm s t` is the
pullback of the universal coefficient form along the evaluation map of the
tuple `(s, t)`. -/
lemma algForm_eq_pullback {p : ℕ} (s : Poly N) (t : Fin p → Poly N) :
    algForm s t = fun z =>
      (coeffForm p (evalPi (Fin.cons s t) z)).compContinuousLinearMap
        (fderiv ℂ (evalPi (Fin.cons s t)) z) := by
  funext z
  rw [algForm_apply, coeffForm, smul_compContinuousLinearMap, tailProjForm,
    formOfTuple_compContinuousLinearMap, fderiv_evalPi]
  congr 1

/-- **The differentials intertwine on generators**: the exterior derivative
of the realization of `s • dt` is the realization of `ds ∧ dt`. -/
theorem extDeriv_algForm {p : ℕ} (s : Poly N) (t : Fin p → Poly N) :
    extDeriv (algForm s t) = algForm (1 : Poly N) (Fin.cons s t) := by
  funext z
  have h1 : algForm s t = fun x =>
      ((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
          (Fin (p + 1) → ℂ) →L[ℂ] ℂ) (evalPi (Fin.cons s t) x) •
        tailProjForm p).compContinuousLinearMap
        (fderiv ℂ (evalPi (Fin.cons s t)) x) :=
    algForm_eq_pullback s t
  rw [h1]
  rw [extDeriv_pullback (𝕜 := ℂ) (r := minSmoothness ℂ 2)
    (((ContinuousLinearMap.proj (0 : Fin (p + 1)) :
        (Fin (p + 1) → ℂ) →L[ℂ] ℂ).differentiableAt).smul_const
      (tailProjForm p))
    ((analyticAt_evalPi (Fin.cons s t) z).contDiffAt) le_rfl]
  rw [extDeriv_coeffForm, formOfTuple_compContinuousLinearMap, fderiv_evalPi,
    algForm_apply, map_one, one_smul]
  refine congrArg formOfTuple (funext fun k => ?_)
  rw [ContinuousLinearMap.proj_pi]

/-- **The differentials intertwine**: the exterior derivative of the
realization is the realization of the algebraic exterior differential. -/
theorem extDeriv_drRealize {p : ℕ} (x : DR ℂ (Poly N) p) :
    extDeriv (drRealize N p x) = drRealize N (p + 1) (d ℂ (Poly N) p x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero, _root_.map_zero, _root_.map_zero]
      funext z
      exact extDeriv_const_eq_zero (0 : FormSpace N p) z
  | add f g hf hg =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, map_add]
      funext z
      have h1 : (drRealize N p (Submodule.Quotient.mk f) +
          drRealize N p (Submodule.Quotient.mk g)) = fun w =>
          drRealize N p (Submodule.Quotient.mk f) w +
            drRealize N p (Submodule.Quotient.mk g) w := rfl
      rw [h1, extDeriv_fun_add
        ((analyticOnNhd_drRealize (Submodule.Quotient.mk f) z
          (Set.mem_univ z)).differentiableAt)
        ((analyticOnNhd_drRealize (Submodule.Quotient.mk g) z
          (Set.mem_univ z)).differentiableAt)]
      rw [congrFun hf z, congrFun hg z]
      rfl
  | single t s =>
      rw [drRealize_mk_single, d_mk_single, gen, drRealize_mk_single]
      exact extDeriv_algForm s t

end DCompat

/-! ## The comparison morphism of complexes of sheaves on `ℂᴺ`

The realization packages into a morphism of abelian sheaves on `ℂᴺ` from the
constant sheaf at `Ω^p_{A/ℂ}` into `Ω^p_an`, and the d-compatibility makes
these a morphism of complexes — the comparison morphism on global algebraic
forms over affine `N`-space.  A constructed morphism of complexes; **no
claim is made that it is (or induces) an isomorphism or a
quasi-isomorphism.** -/

section SheafLevel

open HodgePilot.DeRham HodgePilot.StalkDetect

variable (N : ℕ)

/-- The site of the analytic affine space `ℂᴺ`. -/
abbrev anSite := Opens.grothendieckTopology (TopCat.of (Fin N → ℂ))

variable {N}

/-- The section of the holomorphic `p`-forms sheaf over `U` determined by a
global algebraic form: restrict its (analytic) realization to `U`. -/
def realizeSection {p : ℕ} (U : (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ)
    (x : DR ℂ (Poly N) p) :
    (omegaSheaf N (FormSpace N p)).presheaf.obj U :=
  sectionOfAnalyticOnNhdV
    ((analyticOnNhd_drRealize x).mono (Set.subset_univ _))

lemma realizeSection_val {p : ℕ} (U : (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ)
    (x : DR ℂ (Poly N) p) (y : ↥(unop U)) :
    (realizeSection U x).1 y = drRealize N p x ↑y :=
  rfl

lemma realizeSection_add {p : ℕ} (U : (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ)
    (x x' : DR ℂ (Poly N) p) :
    realizeSection U (x + x') = realizeSection U x + realizeSection U x' := by
  refine Subtype.ext (funext fun y => ?_)
  show drRealize N p (x + x') ↑y = drRealize N p x ↑y + drRealize N p x' ↑y
  rw [map_add]
  rfl

variable (N) in
/-- The presheaf-level comparison in degree `p`: from the constant presheaf
at `Ω^p_{A/ℂ}` to the presheaf of holomorphic `p`-forms on `ℂᴺ`. -/
def comparisonPresheaf (p : ℕ) :
    (Functor.const (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)) ⟶
      omegaPresheafAb N (FormSpace N p) where
  app U := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun x => realizeSection U x)
      (fun x x' => realizeSection_add U x x'))
  naturality U V h := by
    ext x
    refine Subtype.ext (funext fun y => ?_)
    rfl

variable (N) in
/-- **The comparison morphism in degree `p`**, sheaf level: from the constant
sheaf at the global algebraic `p`-forms `Ω^p_{A/ℂ}` of affine `N`-space to
the sheaf of holomorphic `p`-forms on `ℂᴺ`.  A constructed morphism of
abelian sheaves; no claim is made that it is an isomorphism. -/
def comparisonSheaf (p : ℕ) :
    (constantSheaf (anSite N) AddCommGrpCat).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)) ⟶ formSheafAb N p :=
  ((sheafificationAdjunction (anSite N) AddCommGrpCat).homEquiv _ _).symm
    (comparisonPresheaf N p)

lemma comparisonSheaf_homEquiv (p : ℕ) :
    ((sheafificationAdjunction (anSite N) AddCommGrpCat).homEquiv _ _)
      (comparisonSheaf N p) = comparisonPresheaf N p :=
  Equiv.apply_symm_apply _ _

/-- The algebraic exterior differential, as a morphism of abelian groups. -/
def dAb (p : ℕ) : AddCommGrpCat.of (DR ℂ (Poly N) p) ⟶
    AddCommGrpCat.of (DR ℂ (Poly N) (p + 1)) :=
  AddCommGrpCat.ofHom (d ℂ (Poly N) p).toAddMonoidHom

lemma dAb_comp_dAb (p : ℕ) : dAb (N := N) p ≫ dAb (p + 1) = 0 := by
  ext x
  show d ℂ (Poly N) (p + 1) (d ℂ (Poly N) p x) = 0
  exact LinearMap.congr_fun (d_comp_d ℂ (Poly N) p) x

/-- The presheaf-level square: the comparison intertwines the algebraic and
holomorphic differentials over every open. -/
lemma comparisonPresheaf_square (p : ℕ) :
    (Functor.const (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ).map (dAb p) ≫
        comparisonPresheaf N (p + 1) =
      comparisonPresheaf N p ≫ dPresheafAb N p := by
  ext U x
  show realizeSection U (d ℂ (Poly N) p x) = dSection (realizeSection U x)
  refine Subtype.ext (funext fun y => ?_)
  rw [realizeSection_val]
  show drRealize N (p + 1) (d ℂ (Poly N) p x) ↑y =
    extDeriv (sectionExtendV (realizeSection U x)) ↑y
  have heq : sectionExtendV (realizeSection U x) =ᶠ[nhds (↑y : Fin N → ℂ)]
      drRealize N p x :=
    Filter.eventuallyEq_of_mem ((unop U).isOpen.mem_nhds y.2)
      (fun z hz => sectionExtendV_apply_of_mem (realizeSection U x) hz)
  rw [heq.extDeriv_eq, ← extDeriv_drRealize]

/-- The sheaf-level square, by adjunction from the presheaf-level one: both
composites are the adjuncts of the two legs of the presheaf-level square. -/
lemma comparisonSheaf_square (p : ℕ) :
    (constantSheaf (anSite N) AddCommGrpCat).map (dAb p) ≫
        comparisonSheaf N (p + 1) =
      comparisonSheaf N p ≫ dSheafForms N p := by
  have hL := Adjunction.homEquiv_naturality_left_symm
    (adj := sheafificationAdjunction (anSite N) AddCommGrpCat)
    (Y := formSheafAb N (p + 1))
    ((Functor.const (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ).map (dAb p))
    (comparisonPresheaf N (p + 1))
  have hR := Adjunction.homEquiv_naturality_right_symm
    (adj := sheafificationAdjunction (anSite N) AddCommGrpCat)
    (Y := formSheafAb N p)
    (comparisonPresheaf N p) (dSheafForms N p)
  refine Eq.trans (Eq.trans hL.symm ?_) hR
  exact congrArg
    (fun q => ((sheafificationAdjunction (anSite N) AddCommGrpCat).homEquiv
      ((Functor.const (Opens (TopCat.of (Fin N → ℂ)))ᵒᵖ).obj
        (AddCommGrpCat.of (DR ℂ (Poly N) p)))
      (formSheafAb N (p + 1))).symm q)
    (comparisonPresheaf_square p)

variable (N)

/-- The global algebraic de Rham complex of affine `N`-space, as a complex
of *constant* abelian sheaves on the analytic space `ℂᴺ` (ℕ-indexed). -/
def algConstComplexN :
    CochainComplex (Sheaf (anSite N) AddCommGrpCat) ℕ :=
  CochainComplex.of
    (fun p => (constantSheaf (anSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) p)))
    (fun p => (constantSheaf (anSite N) AddCommGrpCat).map (dAb p))
    (fun p => by
      rw [← Functor.map_comp, dAb_comp_dAb, Functor.map_zero])

@[simp] lemma algConstComplexN_X (p : ℕ) :
    (algConstComplexN N).X p = (constantSheaf (anSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) p)) :=
  rfl

lemma algConstComplexN_d (p : ℕ) :
    (algConstComplexN N).d p (p + 1) =
      (constantSheaf (anSite N) AddCommGrpCat).map (dAb p) :=
  CochainComplex.of_d
    (fun q => (constantSheaf (anSite N) AddCommGrpCat).obj
      (AddCommGrpCat.of (DR ℂ (Poly N) q)))
    (fun q => (constantSheaf (anSite N) AddCommGrpCat).map (dAb q)) p

/-- **The comparison morphism on global algebraic forms** (ℕ-indexed): the
morphism of complexes of abelian sheaves on `ℂᴺ` from the constant-sheaf
complex at the global algebraic de Rham complex of affine `N`-space to the
holomorphic de Rham complex.  A constructed morphism of complexes; **no
claim is made that it is (or induces) an isomorphism or a
quasi-isomorphism.** -/
def comparisonChainMapN : algConstComplexN N ⟶ holomorphicDeRhamComplexN N where
  f p := comparisonSheaf N p
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    rw [algConstComplexN_d, holomorphicDeRhamComplexN_d]
    exact (comparisonSheaf_square p).symm

@[simp] lemma comparisonChainMapN_f (p : ℕ) :
    (comparisonChainMapN N).f p = comparisonSheaf N p :=
  rfl

/-- The ℤ-reindexed source complex (zero in negative degrees). -/
def algConstComplex : CochainComplex (Sheaf (anSite N) AddCommGrpCat) ℤ :=
  Hyper.reindexZ (algConstComplexN N)

/-- **The comparison morphism on global algebraic forms** (ℤ-reindexed),
ready for the hypercohomology machinery of `HodgePilot.Hyper`.  A
constructed morphism of complexes; no claim is made that it is an
isomorphism or a quasi-isomorphism. -/
def comparisonChainMap : algConstComplex N ⟶ holomorphicDeRhamComplexZ N :=
  Hyper.reindexZMap (comparisonChainMapN N)

end SheafLevel

/-! ## The induced map on hypercohomology, with its filtration -/

section HyperLevel

open HodgePilot.Hyper HodgePilot.StalkDetect

/-- Hypercohomology transport along any chain map respects the naive
(brutal-truncation) filtration.  Generic in the abelian category; stated
here because `HodgePilot.Hyper` provides `brutalTruncGEMap` and the
naturality of the inclusions.  (`hodgeFiltration` is the naive filtration;
no Hodge-theoretic content is claimed.) -/
lemma hyperHMap_hodgeFiltration_le {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (Z : C) {K L : CochainComplex C ℤ} (f : K ⟶ L)
    (p n : ℤ) :
    (hodgeFiltration Z K p n).map (hyperHMap Z f n) ≤
      hodgeFiltration Z L p n := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy⟩ := (mem_hodgeFiltration_iff Z K p n x).mp hx
  rw [mem_hodgeFiltration_iff]
  refine ⟨hyperHMap Z (brutalTruncGEMap f p) n y, ?_⟩
  rw [← hyperHMap_comp, ιBrutalTruncGE_naturality, hyperHMap_comp, hy]

variable (N : ℕ)

/-- The induced additive map on hypercohomology over `ℂᴺ`: from the
hypercohomology of the constant-sheaf complex at the global algebraic de
Rham complex to the hypercohomology of the holomorphic de Rham complex.  A
constructed additive map; **no claim is made that it is an isomorphism**. -/
def comparisonHyperH (n : ℤ) :
    sheafHyperH (anSite N) (zConstSheaf (anSite N)) (algConstComplex N) n →+
      sheafHyperH (anSite N) (zConstSheaf (anSite N))
        (holomorphicDeRhamComplexZ N) n :=
  sheafHyperHMap (anSite N) (zConstSheaf (anSite N)) (comparisonChainMap N) n

/-- The induced map on hypercohomology is filtered for the naive
(brutal-truncation) filtrations on both sides. -/
lemma comparisonHyperH_hodgeFiltration_le (p n : ℤ) :
    (sheafHodgeFiltration (anSite N) (zConstSheaf (anSite N))
        (algConstComplex N) p n).map (comparisonHyperH N n) ≤
      sheafHodgeFiltration (anSite N) (zConstSheaf (anSite N))
        (holomorphicDeRhamComplexZ N) p n :=
  letI := HasDerivedCategory.standard (Sheaf (anSite N) AddCommGrpCat)
  hyperHMap_hodgeFiltration_le (zConstSheaf (anSite N))
    (comparisonChainMap N) p n

end HyperLevel

end HodgePilot.ComparisonAffine

end
