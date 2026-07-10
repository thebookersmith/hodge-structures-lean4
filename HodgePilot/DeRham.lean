import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Polynomial.Derivative

/-! # The algebraic de Rham complex and de Rham cohomology of a commutative algebra

For a commutative algebra `B` over a commutative ring `A`, this file constructs
the algebraic de Rham complex `Ω^•_{B/A}` as a cochain complex of `A`-modules,
with the exterior differential extending the universal derivation and
`d ∘ d = 0`, defines its de Rham cohomology `H^n_dR(B/A)` functorially in `B`,
identifies the complex in degrees ≤ 1 with `B` and Mathlib's module of Kähler
differentials `Ω[B⁄A]`, and computes `H⁰_dR` of a polynomial algebra.

The pinned Mathlib has no algebraic de Rham complex, exterior differential, or
de Rham cohomology in any form (the only neighbours are the *analytic*
`extDeriv` for normed spaces, the p-adic period ring `BDeRham`, and the unused
`Fin.Parity` sign lemma of Y. Kudryashov intended for a smooth de Rham
complex). This file supplies the affine (ring-level) theory; scheme-level
hypercohomology is deliberately out of scope.

## Design: the presented complex

The classical subtlety is that `d : Ω^n → Ω^{n+1}` is only `A`-linear, while
the universal property of exterior powers classifies `B`-linear maps. We avoid
this entirely by *presenting* the degree-`n` term: `DR A B n` is the free
`B`-module on `n`-tuples of elements of `B` (the tuple `t` standing for
`dt₀ ∧ … ∧ dt_{n-1}`), modulo, in each slot, the three Kähler relations of
`KaehlerDifferential.kerTotal` (additivity, Leibniz, vanishing of constants
from `A`) together with alternation (tuples with a repeated entry die). The
differential is then generator-level (`s • dt ↦ ds ∧ dt`, i.e. prepend the
coefficient to the tuple), well-definedness is a finite relation check, and
`d ∘ d = 0` falls out of the relation `d1 = 0` — no Koszul signs appear
anywhere. In degree `1` the presentation *is* Mathlib's `kerTotal`
presentation of `Ω[B⁄A]`, which makes the degree-≤1 comparison essentially
free.

## Main definitions

* `HodgePilot.DeRham.DR A B n` — degree-`n` term of the de Rham complex, a
  presented `B`-module (hence `A`-module by restriction);
* `HodgePilot.DeRham.d A B n : DR A B n →ₗ[A] DR A B (n+1)` — the exterior
  differential, with `HodgePilot.DeRham.d_comp_d : d ∘ d = 0`;
* `HodgePilot.deRhamComplex A B : CochainComplex (ModuleCat A) ℕ` — the
  algebraic de Rham complex `Ω^•_{B/A}`;
* `HodgePilot.deRhamCohomology A B n : ModuleCat A` — algebraic de Rham
  cohomology `H^n_dR(B/A)`;
* `HodgePilot.DeRham.drZeroEquiv : DR A B 0 ≃ₗ[B] B` and
  `HodgePilot.DeRham.drOneEquiv : DR A B 1 ≃ₗ[B] Ω[B⁄A]` — the degree-≤1
  identifications, with `d⁰` corresponding to the universal derivation `D A B`
  (`HodgePilot.DeRham.drOneEquiv_d`);
* `HodgePilot.deRhamMap φ` — the chain map induced by an `A`-algebra map
  `φ : B →ₐ[A] B'`, and `HodgePilot.deRhamCohomologyMap φ n` on cohomology,
  with identity and composition laws (functoriality in `B`);
* `HodgePilot.deRhamH0Iso` — `H⁰_dR(B/A) ≅ ker (D A B)`, the closed 0-forms;
* `HodgePilot.deRhamH0PolynomialIso` — `H⁰_dR(A[X]/A) ≅ A` when `A` is
  add-torsion-free (constants are the only polynomials with zero derivative).

## Claim discipline

Everything here is ring-level ("affine"). No Hodge-theoretic content, no
`H^{p,q}`, no comparison with singular/analytic cohomology, no smoothness, no
degeneration statements are formalized or claimed.

## Credits

The design builds directly on Mathlib's Kähler differential presentation
(`KaehlerDifferential.kerTotal`, by A. Cavalleri and A. Yang) and, for the
degree-≤1 comparison, on the `quotKerTotalEquiv` API. The homological
packaging uses J. Riou's `ShortComplex`/homology framework, and the exterior
power API of S. Morel and J. Riou informs the identification of
higher-degree terms with `⋀[B]^n Ω[B⁄A]`, staged and shipped in
`HodgePilot.DeRhamExterior` (`DeRham.exteriorPowerEquiv`).

This file's design is independent: the pinned Mathlib (manifest `fabf563a`)
contains no algebraic de Rham complex or algebraic de Rham cohomology in any
form (see above). Joël Riou's Mathlib PR **#18551** ("algebraic de Rham
cohomology"), open and dormant since November 2024, is prior public work in
the same direction and is acknowledged here as such; this file was not
developed from it and makes no claim of overlap or compatibility with its
eventual design.
-/

noncomputable section

open Finsupp Function KaehlerDifferential CategoryTheory

namespace HodgePilot

namespace DeRham

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- The free `B`-module on `n`-tuples of elements of `B`; the tuple `t`
stands for the formal `n`-form `dt₀ ∧ … ∧ dt_{n-1}`, and a Finsupp value
`single t s` for `s • dt₀ ∧ … ∧ dt_{n-1}`. -/
abbrev DRFree (n : ℕ) : Type v :=
  (Fin n → B) →₀ B

/-- The de Rham relation set, mirroring `KaehlerDifferential.kerTotal`
slot-wise, plus alternation: in each slot `i` we impose additivity, the
Leibniz rule and vanishing of constants from `A`; and any tuple with two
equal entries dies. -/
def relSet (n : ℕ) : Set (DRFree B n) :=
  {w | (∃ t : Fin n → B, ∃ i : Fin n, ∃ x y : B,
          w = single (update t i x) 1 + single (update t i y) 1
            - single (update t i (x + y)) 1) ∨
       (∃ t : Fin n → B, ∃ i : Fin n, ∃ x y : B,
          w = single (update t i y) x + single (update t i x) y
            - single (update t i (x * y)) 1) ∨
       (∃ t : Fin n → B, ∃ i : Fin n, ∃ a : A,
          w = single (update t i (algebraMap A B a)) 1) ∨
       (∃ t : Fin n → B, ∃ i j : Fin n, i ≠ j ∧ t i = t j ∧ w = single t 1)}

/-- The `B`-submodule of relations defining the degree-`n` de Rham term. -/
def rel (n : ℕ) : Submodule B (DRFree B n) :=
  Submodule.span B (relSet A B n)

/-- The degree-`n` term of the algebraic de Rham complex of `B` over `A`:
the free `B`-module on `n`-tuples modulo the slot-wise Kähler relations and
alternation. `DR A B 0 ≃ B` (`drZeroEquiv`) and `DR A B 1 ≃ Ω[B⁄A]`
(`drOneEquiv`). -/
abbrev DR (n : ℕ) :=
  DRFree B n ⧸ rel A B n

/-- The generator `dt₀ ∧ … ∧ dt_{n-1}` of `DR A B n` attached to an
`n`-tuple `t`. -/
def gen {n : ℕ} (t : Fin n → B) : DR A B n :=
  Submodule.Quotient.mk (single t 1)

theorem mk_single_eq_smul_gen {n : ℕ} (t : Fin n → B) (s : B) :
    (Submodule.Quotient.mk (single t s) : DR A B n) = s • gen A B t := by
  rw [gen, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

section RelMembership

variable {n : ℕ}

theorem mem_rel_add (t : Fin n → B) (i : Fin n) (x y : B) :
    single (update t i x) 1 + single (update t i y) 1
      - single (update t i (x + y)) 1 ∈ rel A B n := by
  refine Submodule.subset_span ?_
  simp only [relSet, Set.mem_setOf_eq]
  exact Or.inl ⟨t, i, x, y, rfl⟩

theorem mem_rel_mul (t : Fin n → B) (i : Fin n) (x y : B) :
    x • single (update t i y) 1 + y • single (update t i x) 1
      - single (update t i (x * y)) 1 ∈ rel A B n := by
  refine Submodule.subset_span ?_
  simp only [relSet, Set.mem_setOf_eq]
  refine Or.inr (Or.inl ⟨t, i, x, y, ?_⟩)
  simp

theorem mem_rel_algebraMap (t : Fin n → B) (i : Fin n) (a : A) :
    single (update t i (algebraMap A B a)) 1 ∈ rel A B n := by
  refine Submodule.subset_span ?_
  simp only [relSet, Set.mem_setOf_eq]
  exact Or.inr (Or.inr (Or.inl ⟨t, i, a, rfl⟩))

theorem mem_rel_alternate {t : Fin n → B} {i j : Fin n} (hij : i ≠ j)
    (htij : t i = t j) : single t (1 : B) ∈ rel A B n := by
  refine Submodule.subset_span ?_
  simp only [relSet, Set.mem_setOf_eq]
  exact Or.inr (Or.inr (Or.inr ⟨t, i, j, hij, htij, rfl⟩))

end RelMembership

section GenLemmas

variable {n : ℕ}

/-- Additivity in each slot. -/
theorem gen_update_add (t : Fin n → B) (i : Fin n) (x y : B) :
    gen A B (update t i (x + y)) = gen A B (update t i x) + gen A B (update t i y) := by
  rw [gen, gen, gen, ← Submodule.Quotient.mk_add, eq_comm, Submodule.Quotient.eq]
  exact mem_rel_add A B t i x y

/-- The Leibniz rule in each slot. -/
theorem gen_update_mul (t : Fin n → B) (i : Fin n) (x y : B) :
    gen A B (update t i (x * y)) =
      x • gen A B (update t i y) + y • gen A B (update t i x) := by
  rw [gen, gen, gen, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_add, eq_comm, Submodule.Quotient.eq]
  exact mem_rel_mul A B t i x y

/-- Constants from `A` die in each slot. -/
theorem gen_update_algebraMap (t : Fin n → B) (i : Fin n) (a : A) :
    gen A B (update t i (algebraMap A B a)) = 0 := by
  rw [gen, Submodule.Quotient.mk_eq_zero]
  exact mem_rel_algebraMap A B t i a

/-- Alternation: a tuple with a repeated entry dies. -/
theorem gen_eq_zero {t : Fin n → B} {i j : Fin n} (hij : i ≠ j)
    (htij : t i = t j) : gen A B t = 0 := by
  rw [gen, Submodule.Quotient.mk_eq_zero]
  exact mem_rel_alternate A B hij htij

/-- Generator-level antisymmetry in any two distinct slots, by polarization
from alternation and slot-wise additivity. -/
theorem gen_update_swap (t : Fin n → B) (i j : Fin n) (hij : i ≠ j) (x y : B) :
    gen A B (update (update t i x) j y) = - gen A B (update (update t i y) j x) := by
  have key : gen A B (update (update t i (x + y)) j (x + y)) = 0 :=
    gen_eq_zero A B hij (by simp [Function.update_of_ne hij])
  rw [gen_update_add] at key
  rw [update_comm hij (x + y) x t, update_comm hij (x + y) y t] at key
  rw [gen_update_add, gen_update_add] at key
  have h1 : gen A B (update (update t j x) i x) = 0 :=
    gen_eq_zero A B hij (by simp [Function.update_of_ne hij.symm])
  have h4 : gen A B (update (update t j y) i y) = 0 :=
    gen_eq_zero A B hij (by simp [Function.update_of_ne hij.symm])
  rw [h1, h4, zero_add, add_zero, add_comm] at key
  rw [update_comm hij x y t, update_comm hij y x t]
  exact eq_neg_of_add_eq_zero_left key

/-- Slot-0 additivity in `Fin.cons` form. -/
theorem gen_cons_add (s s' : B) (t : Fin n → B) :
    gen A B (Fin.cons (s + s') t) = gen A B (Fin.cons s t) + gen A B (Fin.cons s' t) := by
  simpa [Fin.update_cons_zero] using gen_update_add A B (Fin.cons s t) 0 s s'

/-- Slot-0 Leibniz rule in `Fin.cons` form. -/
theorem gen_cons_mul (x y : B) (t : Fin n → B) :
    gen A B (Fin.cons (x * y) t) =
      x • gen A B (Fin.cons y t) + y • gen A B (Fin.cons x t) := by
  simpa [Fin.update_cons_zero] using gen_update_mul A B (Fin.cons x t) 0 x y

/-- Constants die in slot 0, `Fin.cons` form. -/
theorem gen_cons_algebraMap (a : A) (t : Fin n → B) :
    gen A B (Fin.cons (algebraMap A B a) t) = 0 := by
  simpa [Fin.update_cons_zero] using gen_update_algebraMap A B (Fin.cons 1 t) 0 a

theorem gen_cons_one (t : Fin n → B) : gen A B (Fin.cons (1 : B) t) = 0 := by
  simpa using gen_cons_algebraMap A B 1 t

/-- `A`-homogeneity in slot 0. -/
theorem gen_cons_smul (a : A) (s : B) (t : Fin n → B) :
    gen A B (Fin.cons (a • s) t) = a • gen A B (Fin.cons s t) := by
  rw [Algebra.smul_def, gen_cons_mul, gen_cons_algebraMap, smul_zero, add_zero,
    algebraMap_smul]

/-- Antisymmetry between slot 0 and slot `i+1`, the form needed for
well-definedness of the differential. -/
theorem gen_cons_cons_swap (x y : B) (t : Fin n → B) (i : Fin n) :
    gen A B (Fin.cons x (update t i y)) + gen A B (Fin.cons y (update t i x)) = 0 := by
  have h := gen_update_swap A B (Fin.cons x t) 0 i.succ (Fin.succ_ne_zero i).symm x y
  rw [Fin.update_cons_zero, Fin.update_cons_zero, ← Fin.cons_update, ← Fin.cons_update] at h
  rw [h, neg_add_cancel]

end GenLemmas

/-! ## The differential -/

section Differential

/-- Per-tuple slot-0 assembly map for the differential: `s ↦ [s, t]`
(that is, `s • dt ↦ ds ∧ dt`). -/
def dAux {n : ℕ} (t : Fin n → B) : B →ₗ[A] DR A B (n + 1) where
  toFun s := gen A B (Fin.cons s t)
  map_add' s s' := gen_cons_add A B s s' t
  map_smul' a s := by rw [RingHom.id_apply, gen_cons_smul]

/-- The pre-differential on the free module: `single t s ↦ [s, t]`. -/
def preD (n : ℕ) : DRFree B n →ₗ[A] DR A B (n + 1) :=
  Finsupp.lsum ℕ (dAux A B)

@[simp] theorem preD_single {n : ℕ} (t : Fin n → B) (s : B) :
    preD A B n (single t s) = gen A B (Fin.cons s t) := by
  rw [preD, Finsupp.lsum_single]; rfl

/-- The `B`-submodule of elements all of whose `B`-multiples `preD` kills.
This is the "killer submodule" device: `preD` is only `A`-linear, but this
carrier is a `B`-submodule, letting a generator check kill the whole
`B`-span of the relations. -/
def killer (n : ℕ) : Submodule B (DRFree B n) where
  carrier := {x | ∀ b : B, preD A B n (b • x) = 0}
  zero_mem' := fun b => by rw [smul_zero, map_zero]
  add_mem' := fun {x y} hx hy b => by rw [smul_add, map_add, hx b, hy b, add_zero]
  smul_mem' := fun c x hx b => by rw [smul_smul]; exact hx (b * c)

/-- The crux: the relations are killed (as a `B`-submodule) by `preD`. -/
theorem rel_le_killer (n : ℕ) : rel A B n ≤ killer A B n := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw <;> intro b
  · -- additivity relation
    simp only [smul_add, smul_sub, map_add, map_sub, Finsupp.smul_single, smul_eq_mul,
      mul_one, preD_single]
    rw [Fin.cons_update, Fin.cons_update, Fin.cons_update, gen_update_add]
    exact sub_self _
  · -- Leibniz relation
    simp only [smul_add, smul_sub, map_add, map_sub, Finsupp.smul_single, smul_eq_mul,
      mul_one, preD_single]
    have h3 : gen A B (Fin.cons b (update t i (x * y))) =
        x • gen A B (Fin.cons b (update t i y)) + y • gen A B (Fin.cons b (update t i x)) := by
      rw [Fin.cons_update, gen_update_mul, ← Fin.cons_update, ← Fin.cons_update]
    have h2 : gen A B (Fin.cons x (update t i y)) = - gen A B (Fin.cons y (update t i x)) :=
      eq_neg_of_add_eq_zero_left (gen_cons_cons_swap A B x y t i)
    rw [gen_cons_mul A B b x (update t i y), gen_cons_mul A B b y (update t i x), h3, h2]
    module
  · -- constants relation
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, preD_single]
    rw [Fin.cons_update]
    exact gen_update_algebraMap A B _ i.succ a
  · -- alternation relation
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, preD_single]
    exact gen_eq_zero A B (i := i.succ) (j := j.succ)
      (fun h => hij (Fin.succ_injective _ h)) (by simp [Fin.cons_succ, htij])

theorem preD_eq_zero_of_mem_rel {n : ℕ} (x : DRFree B n) (hx : x ∈ rel A B n) :
    preD A B n x = 0 := by
  simpa using rel_le_killer A B n hx 1

/-- **The exterior differential** in degree `n`, an `A`-linear map
`d : Ω^n_{B/A} → Ω^{n+1}_{B/A}` sending `s • dt₀∧…∧dt_{n-1}` to
`ds ∧ dt₀∧…∧dt_{n-1}`. -/
def d (n : ℕ) : DR A B n →ₗ[A] DR A B (n + 1) :=
  (Submodule.liftQ ((rel A B n).restrictScalars A) (preD A B n)
      (fun x hx => preD_eq_zero_of_mem_rel A B x hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv A (rel A B n)).symm.toLinearMap

/-- Defining formula of the differential on generators-with-coefficient. -/
@[simp] theorem d_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    d A B n (Submodule.Quotient.mk (single t s)) = gen A B (Fin.cons s t) := by
  simp only [d, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply, preD_single]

theorem d_gen {n : ℕ} (t : Fin n → B) :
    d A B n (gen A B t) = gen A B (Fin.cons 1 t) := by
  rw [gen, d_mk_single]

theorem d_d_apply_mk {n : ℕ} (y : DRFree B n) :
    d A B (n + 1) (d A B n (Submodule.Quotient.mk y)) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [Submodule.Quotient.mk_add, map_add, map_add, hf, hg, add_zero]
  | single t s =>
      rw [d_mk_single, gen, d_mk_single]
      exact gen_cons_one A B _

/-- `d ∘ d = 0`. -/
theorem d_comp_d (n : ℕ) : (d A B (n + 1)).comp (d A B n) = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simpa using d_d_apply_mk A B y

end Differential

/-! ## Degrees 0 and 1: `B` and the Kähler differentials -/

section DegreeLow

omit [CommRing B] in
theorem update_fin_one_apply (t : Fin 1 → B) (i : Fin 1) (x : B) (j : Fin 1) :
    update t i x j = x := by
  rw [Subsingleton.elim j i, Function.update_self]

theorem rel_zero_eq_bot : rel A B 0 = ⊥ := by
  rw [rel, Submodule.span_eq_bot]
  intro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, -⟩ | ⟨t, i, -⟩ | ⟨t, i, -⟩ | ⟨t, i, -⟩ := hw <;> exact i.elim0

/-- In degree 0 the de Rham complex is `B` itself. -/
def drZeroEquiv : DR A B 0 ≃ₗ[B] B :=
  ((rel A B 0).quotEquivOfEqBot (rel_zero_eq_bot A B)).trans
    (Finsupp.uniqueLinearEquiv B B (default : Fin 0 → B))

@[simp] theorem drZeroEquiv_mk_single (t : Fin 0 → B) (s : B) :
    drZeroEquiv A B (Submodule.Quotient.mk (single t s)) = s := by
  rw [drZeroEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_apply_mk,
    Finsupp.uniqueLinearEquiv_apply,
    show (default : Fin 0 → B) = t from Subsingleton.elim _ _, Finsupp.single_eq_same]

/-- Reindexing along `(Fin 1 → B) ≃ B`: the free module on 1-tuples is the
free module on `B` on which Mathlib presents `Ω[B⁄A]`. -/
def drFreeOneEquiv : DRFree B 1 ≃ₗ[B] (B →₀ B) :=
  Finsupp.domLCongr (Equiv.funUnique (Fin 1) B)

@[simp] theorem drFreeOneEquiv_single (t : Fin 1 → B) (s : B) :
    drFreeOneEquiv B (single t s) = single (t 0) s := by
  rw [drFreeOneEquiv, Finsupp.domLCongr_single]; rfl

/-- At `n = 1` the de Rham relations become exactly Mathlib's `kerTotal`
presentation of the Kähler differentials. -/
theorem map_rel_one :
    (rel A B 1).map (drFreeOneEquiv B : DRFree B 1 →ₗ[B] B →₀ B) = kerTotal A B := by
  refine le_antisymm ?_ ?_
  · rw [rel, Submodule.map_span, Submodule.span_le]
    rintro w ⟨v, hv, rfl⟩
    simp only [relSet, Set.mem_setOf_eq] at hv
    obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
      ⟨t, i, j, hij, htij, rfl⟩ := hv
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨(x, y), by
        simp [map_add, map_sub, update_fin_one_apply]⟩))
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨(x, y), by
        simp [map_add, map_sub, update_fin_one_apply]⟩))
    · exact Submodule.subset_span (Or.inr ⟨a, by simp [update_fin_one_apply]⟩)
    · exact absurd (Subsingleton.elim i j) hij
  · rw [kerTotal, Submodule.span_le]
    rintro w ((⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨a, rfl⟩)
    · exact Submodule.mem_map.mpr ⟨_, mem_rel_add A B (fun _ => 1) 0 x y, by
        simp [map_add, map_sub]⟩
    · exact Submodule.mem_map.mpr ⟨_, mem_rel_mul A B (fun _ => 1) 0 x y, by
        simp [map_add, map_sub]⟩
    · exact Submodule.mem_map.mpr ⟨_, mem_rel_algebraMap A B (fun _ => 1) 0 a, by
        simp⟩

/-- In degree 1 the de Rham complex is the module of Kähler differentials. -/
def drOneEquiv : DR A B 1 ≃ₗ[B] Ω[B⁄A] :=
  (Submodule.Quotient.equiv (rel A B 1) (kerTotal A B) (drFreeOneEquiv B)
      (map_rel_one A B)).trans (quotKerTotalEquiv A B)

theorem drOneEquiv_mk_single (t : Fin 1 → B) (s : B) :
    drOneEquiv A B (Submodule.Quotient.mk (single t s)) = s • D A B (t 0) := by
  have h1 : (Submodule.Quotient.equiv (rel A B 1) (kerTotal A B) (drFreeOneEquiv B)
      (map_rel_one A B)) (Submodule.Quotient.mk (single t s)) =
      Submodule.Quotient.mk (single (t 0) s) := by
    show (rel A B 1).mapQ (kerTotal A B)
      (drFreeOneEquiv B : DRFree B 1 →ₗ[B] B →₀ B)
      (Submodule.map_le_iff_le_comap.mp (map_rel_one A B).le)
      (Submodule.Quotient.mk (single t s)) = _
    rw [Submodule.mapQ_apply, LinearEquiv.coe_coe, drFreeOneEquiv_single]
  have h2 : quotKerTotalEquiv A B (Submodule.Quotient.mk (single (t 0) s)) =
      s • D A B (t 0) := by
    show (Finsupp.linearCombination B (D A B)) (single (t 0) s) = s • D A B (t 0)
    simp
  rw [drOneEquiv, LinearEquiv.trans_apply, h1, h2]

/-- Under the degree-≤1 identifications, `d⁰` is the universal derivation. -/
theorem drOneEquiv_d (x : DR A B 0) :
    drOneEquiv A B (d A B 0 x) = D A B (drZeroEquiv A B x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single t s =>
      rw [d_mk_single, gen, drOneEquiv_mk_single, Fin.cons_zero, one_smul,
        drZeroEquiv_mk_single]

end DegreeLow

/-! ## Functoriality in the algebra -/

section Functoriality

variable {A B}
variable {B' B'' : Type v} [CommRing B'] [CommRing B''] [Algebra A B'] [Algebra A B'']
variable (φ : B →ₐ[A] B')

/-- Per-tuple assembly for the induced map on free modules. -/
def mapAux {n : ℕ} (t : Fin n → B) : B →ₗ[A] DRFree B' n :=
  (LinearMap.restrictScalars A
    (Finsupp.lsingle (φ ∘ t) : B' →ₗ[B'] DRFree B' n)).comp φ.toLinearMap

/-- The `A`-linear map on tuple modules induced by an `A`-algebra map:
`single t s ↦ single (φ ∘ t) (φ s)`. -/
def mapFree (n : ℕ) : DRFree B n →ₗ[A] DRFree B' n :=
  Finsupp.lsum ℕ (mapAux φ)

@[simp] theorem mapFree_single {n : ℕ} (t : Fin n → B) (s : B) :
    mapFree φ n (single t s) = single (φ ∘ t) (φ s) := by
  rw [mapFree, Finsupp.lsum_single]; rfl

/-- `mapFree` is `φ`-semilinear. -/
theorem mapFree_smul (n : ℕ) (b : B) (x : DRFree B n) :
    mapFree φ n (b • x) = φ b • mapFree φ n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, smul_add]
  | single t s => simp [Finsupp.smul_single, smul_eq_mul, map_mul]

theorem mapFree_mem_rel {n : ℕ} {w : DRFree B n} (hw : w ∈ relSet A B n) :
    mapFree φ n w ∈ rel A B' n := by
  simp only [relSet, Set.mem_setOf_eq] at hw
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simpa [map_add, map_sub, Function.comp_update] using
      mem_rel_add A B' (φ ∘ t) i (φ x) (φ y)
  · simpa [map_add, map_sub, Function.comp_update, Finsupp.smul_single'] using
      mem_rel_mul A B' (φ ∘ t) i (φ x) (φ y)
  · simpa [Function.comp_update] using mem_rel_algebraMap A B' (φ ∘ t) i a
  · simpa using mem_rel_alternate A B' (t := φ ∘ t) hij
      (show (φ ∘ t) i = (φ ∘ t) j from congrArg φ htij)

theorem mapFree_mem_rel_of_mem {n : ℕ} {x : DRFree B n} (hx : x ∈ rel A B n) :
    mapFree φ n x ∈ rel A B' n := by
  rw [rel] at hx
  induction hx using Submodule.span_induction with
  | mem w hw => exact mapFree_mem_rel φ hw
  | zero => simp
  | add u v _ _ hu' hv' => rw [map_add]; exact Submodule.add_mem _ hu' hv'
  | smul b u _ hu' => rw [mapFree_smul]; exact Submodule.smul_mem _ _ hu'

/-- The `A`-linear map on de Rham terms induced by an `A`-algebra map
`φ : B →ₐ[A] B'`; in degree 1 this is `KaehlerDifferential.map`-like
functoriality, in tuple coordinates. -/
def map (n : ℕ) : DR A B n →ₗ[A] DR A B' n :=
  (Submodule.liftQ ((rel A B n).restrictScalars A)
      (((rel A B' n).mkQ.restrictScalars A).comp (mapFree φ n))
      (fun x hx => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact mapFree_mem_rel_of_mem φ hx)).comp
    (Submodule.Quotient.restrictScalarsEquiv A (rel A B n)).symm.toLinearMap

@[simp] theorem map_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    map φ n (Submodule.Quotient.mk (single t s)) =
      Submodule.Quotient.mk (single (φ ∘ t) (φ s)) := by
  simp only [map, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.liftQ_apply,
    LinearMap.restrictScalars_apply, Submodule.mkQ_apply, mapFree_single]

/-- The induced maps commute with the differentials (chain-map property). -/
theorem d_comp_map (n : ℕ) :
    (d A B' n).comp (map φ n) = (map φ (n + 1)).comp (d A B n) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      simp only [LinearMap.comp_apply] at hf hg ⊢
      simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single t s =>
      simp only [LinearMap.comp_apply, map_mk_single, d_mk_single, gen,
        Fin.comp_cons, map_one]

theorem map_id (n : ℕ) : map (AlgHom.id A B) n = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single t s => simp [map_mk_single, AlgHom.coe_id]

theorem map_comp (φ : B →ₐ[A] B') (ψ : B' →ₐ[A] B'') (n : ℕ) :
    map (ψ.comp φ) n = (map ψ n).comp (map φ n) := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
      simp only [LinearMap.comp_apply] at hf hg ⊢
      simp only [Submodule.Quotient.mk_add, map_add, hf, hg]
  | single t s =>
      simp only [LinearMap.comp_apply, map_mk_single, AlgHom.coe_comp,
        Function.comp_apply, Function.comp_assoc]

end Functoriality

end DeRham

/-! ## The complex and its cohomology -/

section Complex

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

open DeRham

/-- **The algebraic de Rham complex** `Ω^•_{B/A}` of a commutative
`A`-algebra `B`, as a cochain complex of `A`-modules. -/
def deRhamComplex : CochainComplex (ModuleCat.{v} A) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of A (DR A B n))
    (fun n => ModuleCat.ofHom (d A B n))
    (fun n => by rw [← ModuleCat.ofHom_comp, d_comp_d, ModuleCat.ofHom_zero])

@[simp] theorem deRhamComplex_X (n : ℕ) :
    (deRhamComplex A B).X n = ModuleCat.of A (DR A B n) := rfl

@[simp] theorem deRhamComplex_d (n : ℕ) :
    (deRhamComplex A B).d n (n + 1) = ModuleCat.ofHom (d A B n) :=
  CochainComplex.of_d (fun n => ModuleCat.of A (DR A B n))
    (fun n => ModuleCat.ofHom (d A B n)) n

/-- **Algebraic de Rham cohomology** `H^n_dR(B/A)` of a commutative
`A`-algebra `B`. -/
def deRhamCohomology (n : ℕ) : ModuleCat.{v} A :=
  (deRhamComplex A B).homology n

section Functorial

variable {A B}
variable {B' B'' : Type v} [CommRing B'] [CommRing B''] [Algebra A B'] [Algebra A B'']

/-- The chain map of de Rham complexes induced by an `A`-algebra map
`φ : B →ₐ[A] B'`. -/
def deRhamMap (φ : B →ₐ[A] B') : deRhamComplex A B ⟶ deRhamComplex A B' where
  f n := ModuleCat.ofHom (DeRham.map φ n)
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst hj
    rw [deRhamComplex_d, deRhamComplex_d]
    refine ModuleCat.hom_ext ?_
    exact DeRham.d_comp_map φ i

@[simp] theorem deRhamMap_f (φ : B →ₐ[A] B') (n : ℕ) :
    (deRhamMap φ).f n = ModuleCat.ofHom (DeRham.map φ n) := rfl

theorem deRhamMap_id : deRhamMap (AlgHom.id A B) = 𝟙 (deRhamComplex A B) := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext ?_
  exact DeRham.map_id i

theorem deRhamMap_comp (φ : B →ₐ[A] B') (ψ : B' →ₐ[A] B'') :
    deRhamMap (ψ.comp φ) = deRhamMap φ ≫ deRhamMap ψ := by
  apply HomologicalComplex.hom_ext
  intro i
  refine ModuleCat.hom_ext ?_
  exact DeRham.map_comp φ ψ i

/-- The map on de Rham cohomology induced by an `A`-algebra map; together
with `deRhamCohomologyMap_id` and `deRhamCohomologyMap_comp` this makes
de Rham cohomology functorial in the algebra. -/
def deRhamCohomologyMap (φ : B →ₐ[A] B') (n : ℕ) :
    deRhamCohomology A B n ⟶ deRhamCohomology A B' n :=
  HomologicalComplex.homologyMap (deRhamMap φ) n

theorem deRhamCohomologyMap_id (n : ℕ) :
    deRhamCohomologyMap (AlgHom.id A B) n = 𝟙 (deRhamCohomology A B n) := by
  rw [deRhamCohomologyMap, deRhamMap_id, HomologicalComplex.homologyMap_id]; rfl

theorem deRhamCohomologyMap_comp (φ : B →ₐ[A] B') (ψ : B' →ₐ[A] B'') (n : ℕ) :
    deRhamCohomologyMap (ψ.comp φ) n =
      deRhamCohomologyMap φ n ≫ deRhamCohomologyMap ψ n := by
  rw [deRhamCohomologyMap, deRhamMap_comp, HomologicalComplex.homologyMap_comp]; rfl

end Functorial

end Complex

/-! ## `H⁰` is the kernel of the universal derivation -/

section H0

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

open DeRham

theorem deRhamComplex_sc'_f : ((deRhamComplex A B).sc' 0 0 1).f = 0 :=
  (deRhamComplex A B).shape 0 0 (by simp)

theorem deRhamComplex_sc'_g :
    ((deRhamComplex A B).sc' 0 0 1).g = ModuleCat.ofHom (DeRham.d A B 0) :=
  deRhamComplex_d A B 0

theorem h0_toCycles_range_eq_bot :
    LinearMap.range ((deRhamComplex A B).sc' 0 0 1).moduleCatToCycles = ⊥ := by
  rw [LinearMap.range_eq_bot]
  refine LinearMap.ext fun x => Subtype.ext ?_
  show ((deRhamComplex A B).sc' 0 0 1).f.hom x = 0
  rw [deRhamComplex_sc'_f, ModuleCat.hom_zero]
  rfl

/-- Under the degree-≤1 identifications, the kernel of `d⁰` maps onto the
kernel of the universal derivation. -/
theorem map_ker_drZero :
    (LinearMap.ker (DeRham.d A B 0)).map
        ((drZeroEquiv A B).restrictScalars A : DR A B 0 →ₗ[A] B) =
      LinearMap.ker (D A B).toLinearMap := by
  ext b
  rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
    ← (drOneEquiv A B).map_eq_zero_iff, drOneEquiv_d,
    show ((drZeroEquiv A B).restrictScalars A).symm b = (drZeroEquiv A B).symm b from rfl,
    LinearEquiv.apply_symm_apply]
  exact Iff.rfl

/-- The kernel of `d⁰` is the kernel of the universal derivation. -/
noncomputable def h0KernelEquiv :
    LinearMap.ker (DeRham.d A B 0) ≃ₗ[A] LinearMap.ker (D A B).toLinearMap :=
  (((drZeroEquiv A B).restrictScalars A).submoduleMap
      (LinearMap.ker (DeRham.d A B 0))).trans
    (LinearEquiv.ofEq _ _ (map_ker_drZero A B))

theorem h0_ker_g_eq :
    LinearMap.ker ((deRhamComplex A B).sc' 0 0 1).g.hom =
      LinearMap.ker (DeRham.d A B 0) := by
  rw [deRhamComplex_sc'_g]
  rfl

/-- **`H⁰_dR(B/A)` is the kernel of the universal derivation**
`D : B → Ω[B⁄A]` — the "closed 0-forms" — as an isomorphism of `A`-modules
in `ModuleCat A`. -/
noncomputable def deRhamH0Iso :
    deRhamCohomology A B 0 ≅ ModuleCat.of A (LinearMap.ker (D A B).toLinearMap) :=
  (deRhamComplex A B).homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
      ((ComplexShape.up ℕ).next_eq' rfl) ≪≫
    ShortComplex.moduleCatHomologyIso _ ≪≫
      ((Submodule.quotEquivOfEqBot _ (h0_toCycles_range_eq_bot A B)).trans
        ((LinearEquiv.ofEq _ _ (h0_ker_g_eq A B)).trans (h0KernelEquiv A B))).toModuleIso

end H0

/-! ## `H⁰` of a polynomial algebra -/

section PolynomialExample

universe u

open Polynomial DeRham

variable (A : Type u) [CommRing A] [IsAddTorsionFree A]

/-- Over an add-torsion-free commutative ring, the closed 0-forms of the
polynomial algebra `A[X]` are exactly the constants. -/
noncomputable def kerDPolynomialEquiv :
    LinearMap.ker (D A A[X]).toLinearMap ≃ₗ[A] A := by
  refine LinearEquiv.ofBijective
    ((lcoeff A 0).comp (LinearMap.ker (D A A[X]).toLinearMap).subtype) ⟨?_, ?_⟩
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ h
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, lcoeff_apply] at h
    have hp' : derivative p = 0 := by
      rw [← polynomialEquiv_D, show D A A[X] p = 0 from hp, map_zero]
    have hq' : derivative q = 0 := by
      rw [← polynomialEquiv_D, show D A A[X] q = 0 from hq, map_zero]
    have hpc : p = C (p.coeff 0) := eq_C_of_derivative_eq_zero hp'
    have hqc : q = C (q.coeff 0) := eq_C_of_derivative_eq_zero hq'
    apply Subtype.ext
    show p = q
    rw [hpc, h, ← hqc]
  · intro a
    refine ⟨⟨C a, ?_⟩, ?_⟩
    · show D A A[X] (C a) = 0
      rw [Polynomial.C_eq_algebraMap]
      exact Derivation.map_algebraMap _ a
    · simp only [LinearMap.comp_apply, Submodule.subtype_apply, lcoeff_apply,
        coeff_C_zero]

/-- **`H⁰_dR(A[X]/A) ≅ A`** for an add-torsion-free commutative ring `A`:
the only polynomials with vanishing exterior differential are the
constants. -/
noncomputable def deRhamH0PolynomialIso :
    deRhamCohomology A A[X] 0 ≅ ModuleCat.of A A :=
  deRhamH0Iso A A[X] ≪≫ (kerDPolynomialEquiv A).toModuleIso

end PolynomialExample

/-! ## Degree 2: identification with the second exterior power

The degree-2 de Rham term `DR A B 2` is `⋀[B]² Ω[B⁄A]` (`DeRham.drTwoEquiv`).
The wedge toolkit below follows the compiled probe of the design memo. -/

namespace DeRham

section DegreeTwo

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- Gotcha G1 of the design memo: the Clifford tower instance does not fire
through the `ExteriorAlgebra` abbreviation; re-register it per file. -/
instance : IsScalarTower A B (ExteriorAlgebra B (Ω[B⁄A])) :=
  CliffordAlgebra.instIsScalarTower _

theorem mem_two (ω η : Ω[B⁄A]) :
    ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η ∈ ⋀[B]^2 (Ω[B⁄A]) := by
  have h1 : ∀ ξ : Ω[B⁄A], ExteriorAlgebra.ι B ξ ∈ ⋀[B]^1 (Ω[B⁄A]) := fun ξ => by
    have : ExteriorAlgebra.ι B ξ ∈
        (LinearMap.range (ExteriorAlgebra.ι B (M := Ω[B⁄A]))) ^ 1 := by
      rw [pow_one]; exact LinearMap.mem_range_self _ _
    exact this
  exact SetLike.mul_mem_graded (h1 ω) (h1 η)

/-- The wedge `ω ∧ η` of two 1-forms, in the second exterior power. -/
def wedge (ω η : Ω[B⁄A]) : ⋀[B]^2 (Ω[B⁄A]) :=
  ⟨ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η, mem_two A B ω η⟩

theorem wedge_coe (ω η : Ω[B⁄A]) :
    (wedge A B ω η : ExteriorAlgebra B (Ω[B⁄A])) =
      ExteriorAlgebra.ι B ω * ExteriorAlgebra.ι B η := rfl

theorem wedge_add_left (ω ω' η : Ω[B⁄A]) :
    wedge A B (ω + ω') η = wedge A B ω η + wedge A B ω' η := by
  apply Subtype.ext; simp [wedge_coe, map_add, add_mul]

theorem wedge_smul_left (b : B) (ω η : Ω[B⁄A]) :
    wedge A B (b • ω) η = b • wedge A B ω η := by
  apply Subtype.ext; simp [wedge_coe, map_smul]

theorem wedge_add_right (ω η η' : Ω[B⁄A]) :
    wedge A B ω (η + η') = wedge A B ω η + wedge A B ω η' := by
  apply Subtype.ext; simp [wedge_coe, map_add, mul_add]

theorem wedge_smul_right (b : B) (ω η : Ω[B⁄A]) :
    wedge A B ω (b • η) = b • wedge A B ω η := by
  apply Subtype.ext; simp [wedge_coe, map_smul]

theorem wedge_add_swap (ω η : Ω[B⁄A]) :
    wedge A B ω η + wedge A B η ω = 0 := by
  apply Subtype.ext
  simp [wedge_coe]

theorem wedge_zero_left (η : Ω[B⁄A]) : wedge A B 0 η = 0 := by
  apply Subtype.ext; simp [wedge_coe]

theorem wedge_self (ω : Ω[B⁄A]) : wedge A B ω ω = 0 := by
  apply Subtype.ext; simp [wedge_coe]

/-- The wedge of the differentials of a `2`-tuple. -/
def tupleWedge (t : Fin 2 → B) : ⋀[B]^2 (Ω[B⁄A]) :=
  wedge A B (D A B (t 0)) (D A B (t 1))

theorem tupleWedge_update_add (t : Fin 2 → B) (i : Fin 2) (x y : B) :
    tupleWedge A B (update t i (x + y)) =
      tupleWedge A B (update t i x) + tupleWedge A B (update t i y) := by
  induction i using Fin.cases with
  | zero =>
      simp only [tupleWedge, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [map_add, wedge_add_left]
  | succ i' =>
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp only [tupleWedge, Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)).symm,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Function.update_self]
      rw [map_add, wedge_add_right]

theorem tupleWedge_update_mul (t : Fin 2 → B) (i : Fin 2) (x y : B) :
    tupleWedge A B (update t i (x * y)) =
      x • tupleWedge A B (update t i y) + y • tupleWedge A B (update t i x) := by
  induction i using Fin.cases with
  | zero =>
      simp only [tupleWedge, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [Derivation.leibniz, wedge_add_left, wedge_smul_left, wedge_smul_left]
  | succ i' =>
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp only [tupleWedge, Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)).symm,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Function.update_self]
      rw [Derivation.leibniz, wedge_add_right, wedge_smul_right, wedge_smul_right]

theorem tupleWedge_update_algebraMap (t : Fin 2 → B) (i : Fin 2) (a : A) :
    tupleWedge A B (update t i (algebraMap A B a)) = 0 := by
  induction i using Fin.cases with
  | zero =>
      simp only [tupleWedge, Function.update_self,
        Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      rw [Derivation.map_algebraMap, wedge_zero_left]
  | succ i' =>
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      simp only [tupleWedge, Function.update_of_ne (Fin.succ_ne_zero (0 : Fin 1)).symm,
        show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Function.update_self]
      rw [Derivation.map_algebraMap]
      apply Subtype.ext; simp [wedge_coe]

/-- Any function on `Fin 2` with two equal values at distinct points has
`t 0 = t 1`. -/
theorem apply_eq_of_fin_two {α : Type*} {t : Fin 2 → α} {i j : Fin 2}
    (hij : i ≠ j) (htij : t i = t j) : t 0 = t 1 := by
  induction i using Fin.cases with
  | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j' =>
          obtain rfl : j' = 0 := Subsingleton.elim _ _
          exact htij
  | succ i' =>
      obtain rfl : i' = 0 := Subsingleton.elim _ _
      induction j using Fin.cases with
      | zero => exact htij.symm
      | succ j' =>
          obtain rfl : j' = 0 := Subsingleton.elim _ _
          exact absurd rfl hij

theorem tupleWedge_eq_zero {t : Fin 2 → B} {i j : Fin 2} (hij : i ≠ j)
    (htij : t i = t j) : tupleWedge A B t = 0 := by
  rw [tupleWedge, apply_eq_of_fin_two hij htij, wedge_self]

/-- Per-tuple assembly of the comparison map to the exterior power. -/
def toExtAux (t : Fin 2 → B) : B →ₗ[B] ⋀[B]^2 (Ω[B⁄A]) :=
  LinearMap.toSpanSingleton B _ (tupleWedge A B t)

/-- The comparison map on the free module: `single t s ↦ s • (D t₀ ∧ D t₁)`. -/
def toExtFree : DRFree B 2 →ₗ[B] ⋀[B]^2 (Ω[B⁄A]) :=
  Finsupp.lsum ℕ (toExtAux A B)

@[simp] theorem toExtFree_single (t : Fin 2 → B) (s : B) :
    toExtFree A B (single t s) = s • tupleWedge A B t := by
  rw [toExtFree, Finsupp.lsum_single]; rfl

theorem rel_le_ker_toExtFree : rel A B 2 ≤ LinearMap.ker (toExtFree A B) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, toExtFree_single, one_smul]
    rw [tupleWedge_update_add]
    exact sub_self _
  · simp only [map_add, map_sub, toExtFree_single, one_smul]
    rw [tupleWedge_update_mul]
    exact sub_self _
  · simp only [toExtFree_single, one_smul]
    exact tupleWedge_update_algebraMap A B t i a
  · simp only [toExtFree_single, one_smul]
    exact tupleWedge_eq_zero A B hij htij

/-- The comparison map `DR A B 2 → ⋀[B]² Ω[B⁄A]`,
`s • dt₀∧dt₁ ↦ s • (D t₀ ∧ D t₁)`. -/
def toExt : DR A B 2 →ₗ[B] ⋀[B]^2 (Ω[B⁄A]) :=
  Submodule.liftQ (rel A B 2) (toExtFree A B) (rel_le_ker_toExtFree A B)

@[simp] theorem toExt_mk_single (t : Fin 2 → B) (s : B) :
    toExt A B (Submodule.Quotient.mk (single t s)) = s • tupleWedge A B t := by
  rw [toExt, Submodule.liftQ_apply, toExtFree_single]

end DegreeTwo

end DeRham

end HodgePilot
