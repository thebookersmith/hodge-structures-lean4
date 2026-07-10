import HodgePilot.DeRham
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # The de Rham terms are exterior powers of the Kähler differentials

`HodgePilot/DeRham.lean` constructs the algebraic de Rham complex with
degree-`n` term the *presented* `B`-module `DR A B n` — the free `B`-module
on `n`-tuples of elements of `B` modulo the slot-wise Kähler relations
(additivity, Leibniz, constants from `A`) and alternation — and identifies it
in degrees `≤ 1` with `B` and with Mathlib's `Ω[B⁄A]` (`drZeroEquiv`,
`drOneEquiv`, `drOneEquiv_d`).

This file supplies the identification in **every** degree `n`: a `B`-linear
equivalence

* `HodgePilot.DeRham.exteriorPowerEquiv A B n : DR A B n ≃ₗ[B] ⋀[B]^n Ω[B⁄A]`

sending the generator `dt₀ ∧ … ∧ dt_{n-1}` to
`exteriorPower.ιMulti B n (D t₀, …, D t_{n-1})`, with explicit inverse given
by a multilinear "expansion" map. Consequently the hand-rolled presentation
of `DeRham.lean` is not bespoke: in each degree it presents exactly the
exterior power `⋀[B]^n` of the module of Kähler differentials, the textbook
degree-`n` term of the algebraic de Rham complex (Hartshorne II.8, Matsumura
§25–26).

## Design

The forward map is a routine descent: the alternating map
`exteriorPower.ιMulti` composed slot-wise with the universal derivation kills
all four relation families of `rel A B n`.

The inverse is the genuinely non-formal direction (a `B`-multilinear
alternating map `Ω[B⁄A]^n → DR A B n` must be produced, while `DR A B n` is
only *presented*). We build it by recursion on slots: the single-slot
"prepend a differential" operator `consQ : Ω[B⁄A] →ₗ[B] (DR A B n →ₗ[B]
DR A B (n+1))` descends from `KaehlerDifferential.kerTotal` (its three
families are exactly the slot-0 relations of `DR`), and the expansion map is
`ω ↦ consQ ω₀ (consQ ω₁ (… (gen ![])))`. Alternation reduces, through the
anticommutation `consQ x ∘ consQ y = - consQ y ∘ consQ x` (proved by double
span-induction from the generator-level swap relation), to the square-zero
law `consQ x ∘ consQ x = 0` — no simultaneous multi-slot induction is ever
needed. The two round trips are checked on generators, using an
extensionality lemma for multilinear maps on `D`-tuples
(`multilinearMap_ext_D`, valid since the image of `D` spans `Ω[B⁄A]`).

## Main declarations

* `HodgePilot.DeRham.toExterior A B n : DR A B n →ₗ[B] ⋀[B]^n Ω[B⁄A]` and
  `HodgePilot.DeRham.ofExterior A B n` — the two comparison maps, with
  compute rules on generators (`toExterior_mk_single`, `ofExterior_ιMulti`);
* `HodgePilot.DeRham.exteriorPowerEquiv A B n :
  DR A B n ≃ₗ[B] ⋀[B]^n Ω[B⁄A]` — the identification, in every degree;
* `HodgePilot.DeRham.oneEquiv_exteriorPowerEquiv` — in degree `1` it agrees
  with `drOneEquiv` through Mathlib's `exteriorPower.oneEquiv`;
* `HodgePilot.DeRham.toExterior_d_mk_single` — the differential in `ιMulti`
  form: `d (s • dt₀∧…∧dt_{n-1}) = ds ∧ dt₀ ∧ … ∧ dt_{n-1}`;
* `HodgePilot.DeRham.multilinearMap_ext_D` — extensionality on `D`-tuples
  for multilinear maps out of Kähler slots (reusable).

## Claim discipline

This is an *internal, ring-level* identification between two presentations
of the same classical object — the exterior power `Λ^n Ω_{B/A}` — namely the
tuple presentation `DR A B n` of `DeRham.lean` on one side and Mathlib's
`⋀[B]^n Ω[B⁄A]` on the other. The equivalence is constructed here in every
degree `n` (degrees `≤ 1` were already identified in `DeRham.lean`). No
comparison with any analytic or topological theory is stated or implied, and
no Hodge-theoretic content is claimed; everything is affine (ring-level).

## Credits

The exterior-power side uses the `exteriorPower` API of Sophie Morel and
Joël Riou (`ιMulti`, `alternatingMapLinearEquiv`, `linearMap_ext`,
`oneEquiv`; the same file also provides `exteriorPower.presentation`, the
pin's own generators-and-relations description of `⋀[R]^n M`, of which the
universal property used here is the working form). The Kähler side uses the
`kerTotal` presentation of A. Cavalleri and A. Yang, as in `DeRham.lean`.
-/

noncomputable section

open Finsupp Function KaehlerDifferential

namespace HodgePilot

namespace DeRham

universe u v

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-! ## Extensionality for maps out of `DR` -/

/-- Two `B`-linear maps out of `DR A B n` that agree on all generators
`gen A B t` are equal. -/
theorem hom_ext {n : ℕ} {N : Type*} [AddCommGroup N] [Module B N]
    {f g : DR A B n →ₗ[B] N}
    (h : ∀ t : Fin n → B, f (gen A B t) = g (gen A B t)) : f = g := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext_ring ?_)
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
    gen] using h t

/-! ## The forward map: `DR A B n → ⋀[B]^n Ω[B⁄A]` -/

/-- The wedge of the differentials of an `n`-tuple:
`t ↦ D t₀ ∧ … ∧ D t_{n-1}` in `⋀[B]^n Ω[B⁄A]`. -/
def genWedge {n : ℕ} (t : Fin n → B) : ⋀[B]^n (Ω[B⁄A]) :=
  exteriorPower.ιMulti B n fun i => D A B (t i)

theorem genWedge_comp_update {n : ℕ} (t : Fin n → B) (i : Fin n) (z : B) :
    genWedge A B (update t i z) =
      exteriorPower.ιMulti B n (update (fun j => D A B (t j)) i (D A B z)) := by
  rw [genWedge]
  congr 1
  exact Function.comp_update (⇑(D A B)) t i z

theorem genWedge_update_add {n : ℕ} (t : Fin n → B) (i : Fin n) (x y : B) :
    genWedge A B (update t i (x + y)) =
      genWedge A B (update t i x) + genWedge A B (update t i y) := by
  rw [genWedge_comp_update, genWedge_comp_update, genWedge_comp_update, map_add,
    AlternatingMap.map_update_add]

theorem genWedge_update_mul {n : ℕ} (t : Fin n → B) (i : Fin n) (x y : B) :
    genWedge A B (update t i (x * y)) =
      x • genWedge A B (update t i y) + y • genWedge A B (update t i x) := by
  rw [genWedge_comp_update, genWedge_comp_update, genWedge_comp_update,
    Derivation.leibniz, AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, AlternatingMap.map_update_smul]

theorem genWedge_update_algebraMap {n : ℕ} (t : Fin n → B) (i : Fin n) (a : A) :
    genWedge A B (update t i (algebraMap A B a)) = 0 := by
  rw [genWedge_comp_update, Derivation.map_algebraMap,
    AlternatingMap.map_update_zero]

theorem genWedge_eq_zero {n : ℕ} {t : Fin n → B} {i j : Fin n} (hij : i ≠ j)
    (htij : t i = t j) : genWedge A B t = 0 :=
  (exteriorPower.ιMulti B n).map_eq_zero_of_eq _
    (show D A B (t i) = D A B (t j) from congrArg _ htij) hij

/-- The comparison map on the free module: `single t s ↦ s • (D t₀ ∧ … )`. -/
def toExteriorFree (n : ℕ) : DRFree B n →ₗ[B] ⋀[B]^n (Ω[B⁄A]) :=
  Finsupp.lsum ℕ fun t => LinearMap.toSpanSingleton B _ (genWedge A B t)

@[simp] theorem toExteriorFree_single {n : ℕ} (t : Fin n → B) (s : B) :
    toExteriorFree A B n (single t s) = s • genWedge A B t := by
  rw [toExteriorFree, Finsupp.lsum_single]; rfl

theorem rel_le_ker_toExteriorFree (n : ℕ) :
    rel A B n ≤ LinearMap.ker (toExteriorFree A B n) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, toExteriorFree_single, one_smul]
    rw [genWedge_update_add]
    exact sub_self _
  · simp only [map_add, map_sub, toExteriorFree_single, one_smul]
    rw [genWedge_update_mul]
    exact sub_self _
  · simp only [toExteriorFree_single, one_smul]
    exact genWedge_update_algebraMap A B t i a
  · simp only [toExteriorFree_single, one_smul]
    exact genWedge_eq_zero A B hij htij

/-- The comparison map `DR A B n → ⋀[B]^n Ω[B⁄A]`,
`s • dt₀∧…∧dt_{n-1} ↦ s • (D t₀ ∧ … ∧ D t_{n-1})`, in every degree. -/
def toExterior (n : ℕ) : DR A B n →ₗ[B] ⋀[B]^n (Ω[B⁄A]) :=
  Submodule.liftQ (rel A B n) (toExteriorFree A B n) (rel_le_ker_toExteriorFree A B n)

@[simp] theorem toExterior_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    toExterior A B n (Submodule.Quotient.mk (single t s)) = s • genWedge A B t := by
  rw [toExterior, Submodule.liftQ_apply, toExteriorFree_single]

theorem toExterior_gen {n : ℕ} (t : Fin n → B) :
    toExterior A B n (gen A B t) = genWedge A B t := by
  rw [gen, toExterior_mk_single, one_smul]

/-! ## Prepending a differential: the `cons` operators

The single-slot building block of the inverse map: for `x : B`, the
`B`-linear map `DR A B n → DR A B (n+1)` prepending `x` to every tuple; then
its descent to `Ω[B⁄A]` along Mathlib's `kerTotal` presentation. -/

/-- Prepending `x` on the free module: `single t s ↦ s • gen (x, t)`. -/
def consAux {n : ℕ} (x : B) : DRFree B n →ₗ[B] DR A B (n + 1) :=
  Finsupp.lsum ℕ fun t => LinearMap.toSpanSingleton B _ (gen A B (Fin.cons x t))

@[simp] theorem consAux_single {n : ℕ} (x : B) (t : Fin n → B) (s : B) :
    consAux A B x (single t s) = s • gen A B (Fin.cons x t) := by
  rw [consAux, Finsupp.lsum_single]; rfl

theorem rel_le_ker_consAux {n : ℕ} (x : B) :
    rel A B n ≤ LinearMap.ker (consAux A B (n := n) x) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, y, z, rfl⟩ | ⟨t, i, y, z, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, consAux_single, one_smul, Fin.cons_update]
    rw [gen_update_add]
    exact sub_self _
  · simp only [map_add, map_sub, consAux_single, one_smul, Fin.cons_update]
    rw [gen_update_mul]
    exact sub_self _
  · simp only [consAux_single, one_smul, Fin.cons_update]
    exact gen_update_algebraMap A B _ i.succ a
  · simp only [consAux_single, one_smul]
    exact gen_eq_zero A B (i := i.succ) (j := j.succ)
      (fun h => hij (Fin.succ_injective _ h)) (by simp [Fin.cons_succ, htij])

/-- Prepending `x : B` to every tuple, on the presented module. -/
def consMap {n : ℕ} (x : B) : DR A B n →ₗ[B] DR A B (n + 1) :=
  Submodule.liftQ (rel A B n) (consAux A B x) (rel_le_ker_consAux A B x)

@[simp] theorem consMap_mk_single {n : ℕ} (x : B) (t : Fin n → B) (s : B) :
    consMap A B x (Submodule.Quotient.mk (single t s)) =
      s • gen A B (Fin.cons x t) := by
  rw [consMap, Submodule.liftQ_apply, consAux_single]

theorem consMap_gen {n : ℕ} (x : B) (t : Fin n → B) :
    consMap A B x (gen A B t) = gen A B (Fin.cons x t) := by
  rw [gen, consMap_mk_single, one_smul]

/-- Assembly of the `consMap`s over the free module `B →₀ B` presenting
`Ω[B⁄A]`: `single x s ↦ s • consMap x`. -/
def consHom (n : ℕ) : (B →₀ B) →ₗ[B] (DR A B n →ₗ[B] DR A B (n + 1)) :=
  Finsupp.lsum ℕ fun x => LinearMap.toSpanSingleton B _ (consMap A B x)

@[simp] theorem consHom_single (n : ℕ) (x s : B) :
    consHom A B n (single x s) = s • consMap A B x := by
  rw [consHom, Finsupp.lsum_single]; rfl

theorem kerTotal_le_ker_consHom (n : ℕ) :
    kerTotal A B ≤ LinearMap.ker (consHom A B n) := by
  rw [kerTotal, Submodule.span_le]
  rintro w ((⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨a, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine hom_ext A B fun t => ?_
    simp only [map_add, map_sub, consHom_single, one_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, consMap_gen]
    rw [gen_cons_add]
    abel
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine hom_ext A B fun t => ?_
    simp only [map_add, map_sub, consHom_single, one_smul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.zero_apply, LinearMap.smul_apply, consMap_gen]
    rw [gen_cons_mul]
    abel
  · rw [SetLike.mem_coe, LinearMap.mem_ker]
    refine hom_ext A B fun t => ?_
    simp only [consHom_single, one_smul, LinearMap.zero_apply, consMap_gen]
    exact gen_cons_algebraMap A B a t

/-- **Prepending a Kähler differential**: the `B`-linear operator
`Ω[B⁄A] →ₗ[B] (DR A B n →ₗ[B] DR A B (n+1))` with `consQ (D x) = consMap x`,
obtained by descending `consHom` along the `kerTotal` presentation. -/
def consQ (n : ℕ) : Ω[B⁄A] →ₗ[B] (DR A B n →ₗ[B] DR A B (n + 1)) :=
  (Submodule.liftQ (kerTotal A B) (consHom A B n)
      (kerTotal_le_ker_consHom A B n)).comp
    (quotKerTotalEquiv A B).symm.toLinearMap

theorem consQ_D (n : ℕ) (x : B) : consQ A B n (D A B x) = consMap A B x := by
  have h : quotKerTotalEquiv A B (Submodule.Quotient.mk (single x 1)) = D A B x := by
    show (Finsupp.linearCombination B (D A B)) (single x 1) = D A B x
    simp
  have hsymm : (quotKerTotalEquiv A B).symm (D A B x) =
      Submodule.Quotient.mk (single x 1) :=
    (LinearEquiv.symm_apply_eq _).mpr h.symm
  rw [consQ, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
    Submodule.liftQ_apply, consHom_single, one_smul]

/-! ## The two-slot laws: anticommutation and square zero -/

/-- The bilinear "prepend two differentials" operator
`(x, y) ↦ (consQ x) ∘ (consQ y)`. -/
def consQ₂ (n : ℕ) :
    Ω[B⁄A] →ₗ[B] Ω[B⁄A] →ₗ[B] (DR A B n →ₗ[B] DR A B (n + 2)) :=
  LinearMap.mk₂ B (fun x y => (consQ A B (n + 1) x).comp (consQ A B n y))
    (fun x x' y => by
      ext w
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply])
    (fun b x y => by
      ext w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply])
    (fun x y y' => by
      ext w
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply])
    (fun b x y => by
      ext w
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply])

@[simp] theorem consQ₂_apply (n : ℕ) (x y : Ω[B⁄A]) (w : DR A B n) :
    consQ₂ A B n x y w = consQ A B (n + 1) x (consQ A B n y w) := rfl

/-- Anticommutation: prepending two differentials in the two orders gives
opposite signs (from the generator-level swap relation, by double span
induction along `span_range_derivation`). -/
theorem consQ₂_add_swap (n : ℕ) (x y : Ω[B⁄A]) :
    consQ₂ A B n x y + consQ₂ A B n y x = 0 := by
  have key : ∀ u v : B, consQ₂ A B n (D A B u) (D A B v) +
      consQ₂ A B n (D A B v) (D A B u) = 0 := by
    intro u v
    refine hom_ext A B fun t => ?_
    simp only [LinearMap.add_apply, consQ₂_apply, consQ_D, consMap_gen,
      LinearMap.zero_apply]
    simpa only [Fin.update_cons_zero] using
      gen_cons_cons_swap A B u v (Fin.cons v t) 0
  have hx : x ∈ Submodule.span B (Set.range ⇑(D A B)) := by
    rw [span_range_derivation]; exact Submodule.mem_top
  induction hx using Submodule.span_induction generalizing y with
  | mem x hxm =>
      obtain ⟨u, rfl⟩ := hxm
      have hy : y ∈ Submodule.span B (Set.range ⇑(D A B)) := by
        rw [span_range_derivation]; exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem y hym =>
          obtain ⟨v, rfl⟩ := hym
          exact key u v
      | zero => simp
      | add y z hy hz ihy ihz =>
          have hsplit : consQ₂ A B n (D A B u) (y + z) +
              consQ₂ A B n (y + z) (D A B u) =
              (consQ₂ A B n (D A B u) y + consQ₂ A B n y (D A B u)) +
                (consQ₂ A B n (D A B u) z + consQ₂ A B n z (D A B u)) := by
            simp only [map_add, LinearMap.add_apply]
            abel
          rw [hsplit, ihy, ihz, add_zero]
      | smul b y hy ihy =>
          simp only [map_smul, LinearMap.smul_apply, ← smul_add, ihy, smul_zero]
  | zero => simp
  | add x x' hx hx' ihx ihx' =>
      have hsplit : consQ₂ A B n (x + x') y + consQ₂ A B n y (x + x') =
          (consQ₂ A B n x y + consQ₂ A B n y x) +
            (consQ₂ A B n x' y + consQ₂ A B n y x') := by
        simp only [map_add, LinearMap.add_apply]
        abel
      rw [hsplit, ihx y, ihx' y, add_zero]
  | smul b x hx ihx =>
      simp only [map_smul, LinearMap.smul_apply, ← smul_add, ihx y, smul_zero]

/-- Square zero: prepending the same differential twice kills everything
(from alternation of the generators, by span induction; the mixed terms in
the addition step cancel by `consQ₂_add_swap`). -/
theorem consQ₂_self (n : ℕ) (x : Ω[B⁄A]) : consQ₂ A B n x x = 0 := by
  have hx : x ∈ Submodule.span B (Set.range ⇑(D A B)) := by
    rw [span_range_derivation]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hxm =>
      obtain ⟨u, rfl⟩ := hxm
      refine hom_ext A B fun t => ?_
      simp only [consQ₂_apply, consQ_D, consMap_gen, LinearMap.zero_apply]
      exact gen_eq_zero A B (i := (0 : Fin (n + 2))) (j := Fin.succ 0)
        (Fin.succ_ne_zero 0).symm (by simp [Fin.cons_zero])
  | zero => simp
  | add x y hx hy ihx ihy =>
      have hsplit : consQ₂ A B n (x + y) (x + y) =
          consQ₂ A B n x x + consQ₂ A B n y y +
            (consQ₂ A B n x y + consQ₂ A B n y x) := by
        simp only [map_add, LinearMap.add_apply]
        abel
      rw [hsplit, ihx, ihy, consQ₂_add_swap, add_zero, add_zero]
  | smul b x hx ihx =>
      simp only [map_smul, LinearMap.smul_apply, ihx, smul_zero]

/-! ## The expansion map and its alternation -/

/-- The multilinear expansion map `(ω₀, …, ω_{n-1}) ↦ ω₀ ∧ … ∧ ω_{n-1}` into
the presented module `DR A B n`, built by prepending one differential at a
time via `consQ`. -/
def alphaMulti : (n : ℕ) → MultilinearMap B (fun _ : Fin n => Ω[B⁄A]) (DR A B n)
  | 0 => MultilinearMap.constOfIsEmpty B _ (gen A B Fin.elim0)
  | (n + 1) =>
      MultilinearMap.mk' (fun u => consQ A B n (u 0) (alphaMulti n (Fin.tail u)))
        (fun u i x y => by
          induction i using Fin.cases with
          | zero =>
              simp only [Function.update_self, Fin.tail_update_zero, map_add,
                LinearMap.add_apply]
          | succ i' =>
              simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm,
                Fin.tail_update_succ, MultilinearMap.map_update_add, map_add])
        (fun u i b x => by
          induction i using Fin.cases with
          | zero =>
              simp only [Function.update_self, Fin.tail_update_zero, map_smul,
                LinearMap.smul_apply]
          | succ i' =>
              simp only [Function.update_of_ne (Fin.succ_ne_zero i').symm,
                Fin.tail_update_succ, MultilinearMap.map_update_smul, map_smul])

@[simp] theorem alphaMulti_zero_apply (u : Fin 0 → Ω[B⁄A]) :
    alphaMulti A B 0 u = gen A B Fin.elim0 := rfl

@[simp] theorem alphaMulti_succ_apply (n : ℕ) (u : Fin (n + 1) → Ω[B⁄A]) :
    alphaMulti A B (n + 1) u = consQ A B n (u 0) (alphaMulti A B n (Fin.tail u)) :=
  rfl

/-- Prepending any slot of `u` onto the expansion of `u` gives zero — the key
alternation mechanism, by induction on the slot using anticommutation and the
square-zero law. -/
theorem consQ_alphaMulti_eq_zero (n : ℕ) :
    ∀ (k : Fin n) (u : Fin n → Ω[B⁄A]),
      consQ A B n (u k) (alphaMulti A B n u) = 0 := by
  induction n with
  | zero => exact fun k => k.elim0
  | succ m IH =>
      intro k u
      induction k using Fin.cases with
      | zero =>
          rw [alphaMulti_succ_apply]
          simpa only [consQ₂_apply, LinearMap.zero_apply] using
            DFunLike.congr_fun (consQ₂_self A B m (u 0))
              (alphaMulti A B m (Fin.tail u))
      | succ j =>
          rw [alphaMulti_succ_apply]
          have h1 : consQ A B m (u j.succ) (alphaMulti A B m (Fin.tail u)) = 0 :=
            IH j (Fin.tail u)
          have h2 := DFunLike.congr_fun (consQ₂_add_swap A B m (u j.succ) (u 0))
            (alphaMulti A B m (Fin.tail u))
          simp only [LinearMap.add_apply, consQ₂_apply, LinearMap.zero_apply] at h2
          rw [h1, map_zero, add_zero] at h2
          exact h2

/-- The expansion map is alternating: it vanishes on tuples with a repeated
entry. -/
theorem alphaMulti_eq_zero_of_eq (n : ℕ) :
    ∀ (u : Fin n → Ω[B⁄A]) (i j : Fin n), u i = u j → i ≠ j →
      alphaMulti A B n u = 0 := by
  induction n with
  | zero => exact fun u i => i.elim0
  | succ m IH =>
      intro u i j
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero => exact fun _ hij => absurd rfl hij
          | succ j' =>
              intro hu _
              rw [alphaMulti_succ_apply, hu]
              exact consQ_alphaMulti_eq_zero A B m j' (Fin.tail u)
      | succ i' =>
          induction j using Fin.cases with
          | zero =>
              intro hu _
              rw [alphaMulti_succ_apply, ← hu]
              exact consQ_alphaMulti_eq_zero A B m i' (Fin.tail u)
          | succ j' =>
              intro hu hij
              rw [alphaMulti_succ_apply,
                IH (Fin.tail u) i' j' hu (fun h => hij (congrArg Fin.succ h)),
                map_zero]

/-- The expansion map as an `AlternatingMap`. -/
def alphaAlt (n : ℕ) : Ω[B⁄A] [⋀^Fin n]→ₗ[B] DR A B n :=
  { alphaMulti A B n with
    map_eq_zero_of_eq' := fun u i j hu hij =>
      alphaMulti_eq_zero_of_eq A B n u i j hu hij }

@[simp] theorem alphaAlt_coe (n : ℕ) : ⇑(alphaAlt A B n) = ⇑(alphaMulti A B n) :=
  rfl

/-- On tuples of differentials the expansion map returns the generator:
`alphaMulti (D t₀, …, D t_{n-1}) = dt₀ ∧ … ∧ dt_{n-1}`. -/
theorem alphaMulti_apply_D (n : ℕ) :
    ∀ t : Fin n → B, alphaMulti A B n (fun i => D A B (t i)) = gen A B t := by
  induction n with
  | zero =>
      intro t
      rw [alphaMulti_zero_apply]
      exact congrArg (gen A B) (funext fun i => i.elim0)
  | succ m IH =>
      intro t
      show consQ A B m (D A B (t 0))
          (alphaMulti A B m (fun i => D A B (Fin.tail t i))) = gen A B t
      rw [IH (Fin.tail t), consQ_D, consMap_gen, Fin.cons_self_tail]

/-! ## The inverse map -/

/-- The inverse comparison map `⋀[B]^n Ω[B⁄A] → DR A B n`, via the universal
property of the exterior power applied to the alternating expansion map. -/
def ofExterior (n : ℕ) : ⋀[B]^n (Ω[B⁄A]) →ₗ[B] DR A B n :=
  exteriorPower.alternatingMapLinearEquiv (alphaAlt A B n)

@[simp] theorem ofExterior_ιMulti (n : ℕ) (v : Fin n → Ω[B⁄A]) :
    ofExterior A B n (exteriorPower.ιMulti B n v) = alphaMulti A B n v := by
  rw [ofExterior, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

theorem ofExterior_comp_toExterior (n : ℕ) :
    (ofExterior A B n).comp (toExterior A B n) = LinearMap.id := by
  refine hom_ext A B fun t => ?_
  rw [LinearMap.comp_apply, toExterior_gen, genWedge, ofExterior_ιMulti,
    alphaMulti_apply_D, LinearMap.id_apply]

/-! ## Extensionality on `D`-tuples for multilinear maps -/

/-- **Extensionality on `D`-tuples**: two `B`-multilinear maps on Kähler
slots that agree on all tuples of differentials `(D t₀, …, D t_{n-1})` are
equal, since the image of the universal derivation spans `Ω[B⁄A]`. -/
theorem multilinearMap_ext_D {N : Type*} [AddCommGroup N] [Module B N] :
    ∀ {n : ℕ} {f g : MultilinearMap B (fun _ : Fin n => Ω[B⁄A]) N},
      (∀ t : Fin n → B, f (fun i => D A B (t i)) = g (fun i => D A B (t i))) →
        f = g := by
  intro n
  induction n with
  | zero =>
      intro f g h
      refine MultilinearMap.ext fun v => ?_
      have hv : v = fun i : Fin 0 => D A B (Fin.elim0 i) := funext fun i => i.elim0
      rw [hv]
      exact h Fin.elim0
  | succ m IH =>
      intro f g h
      have key : ∀ x, x ∈ Submodule.span B (Set.range ⇑(D A B)) →
          f.curryLeft x = g.curryLeft x := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hxm =>
            obtain ⟨t₀, rfl⟩ := hxm
            refine IH fun u => ?_
            have h' := h (Fin.cons t₀ u)
            have hc : (fun i => D A B (Fin.cons (α := fun _ => B) t₀ u i)) =
                Fin.cons (D A B t₀) fun i => D A B (u i) := by
              refine funext fun i => ?_
              induction i using Fin.cases with
              | zero => simp
              | succ i' => simp
            rw [hc] at h'
            exact h'
        | zero => rw [map_zero, map_zero]
        | add x y hx hy ihx ihy => rw [map_add, map_add, ihx, ihy]
        | smul b x hx ihx => rw [map_smul, map_smul, ihx]
      refine MultilinearMap.ext fun v => ?_
      have hv := key (v 0) (by rw [span_range_derivation]; exact Submodule.mem_top)
      have h1 : f v = f.curryLeft (v 0) (Fin.tail v) := by
        rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      have h2 : g v = g.curryLeft (v 0) (Fin.tail v) := by
        rw [MultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      rw [h1, h2, hv]

/-! ## The round trips and the equivalence -/

theorem toExterior_alphaMulti (n : ℕ) (v : Fin n → Ω[B⁄A]) :
    toExterior A B n (alphaMulti A B n v) = exteriorPower.ιMulti B n v := by
  have hkey : (toExterior A B n).compMultilinearMap (alphaMulti A B n) =
      (exteriorPower.ιMulti B n (M := Ω[B⁄A])).toMultilinearMap := by
    refine multilinearMap_ext_D A B fun t => ?_
    rw [LinearMap.compMultilinearMap_apply, alphaMulti_apply_D, toExterior_gen]
    rfl
  simpa only [LinearMap.compMultilinearMap_apply,
    AlternatingMap.coe_multilinearMap] using DFunLike.congr_fun hkey v

theorem toExterior_comp_ofExterior (n : ℕ) :
    (toExterior A B n).comp (ofExterior A B n) = LinearMap.id := by
  refine exteriorPower.linearMap_ext ?_
  refine AlternatingMap.ext fun v => ?_
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    ofExterior_ιMulti, LinearMap.id_apply]
  exact toExterior_alphaMulti A B n v

/-- **The identification of the presented de Rham terms with the exterior
powers of the Kähler differentials, in every degree**:
`DR A B n ≃ₗ[B] ⋀[B]^n Ω[B⁄A]`, sending `s • dt₀∧…∧dt_{n-1}` to
`s • (D t₀ ∧ … ∧ D t_{n-1})`. In particular the de Rham complex of
`HodgePilot/DeRham.lean` has the textbook degree-`n` terms. -/
def exteriorPowerEquiv (n : ℕ) : DR A B n ≃ₗ[B] ⋀[B]^n (Ω[B⁄A]) :=
  LinearEquiv.ofLinear (toExterior A B n) (ofExterior A B n)
    (toExterior_comp_ofExterior A B n) (ofExterior_comp_toExterior A B n)

@[simp] theorem exteriorPowerEquiv_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    exteriorPowerEquiv A B n (Submodule.Quotient.mk (single t s)) =
      s • genWedge A B t := by
  rw [exteriorPowerEquiv, LinearEquiv.ofLinear_apply, toExterior_mk_single]

theorem exteriorPowerEquiv_gen {n : ℕ} (t : Fin n → B) :
    exteriorPowerEquiv A B n (gen A B t) = genWedge A B t := by
  rw [exteriorPowerEquiv, LinearEquiv.ofLinear_apply, toExterior_gen]

@[simp] theorem exteriorPowerEquiv_symm_ιMulti (n : ℕ) (v : Fin n → Ω[B⁄A]) :
    (exteriorPowerEquiv A B n).symm (exteriorPower.ιMulti B n v) =
      alphaMulti A B n v := by
  rw [exteriorPowerEquiv, LinearEquiv.ofLinear_symm_apply, ofExterior_ιMulti]

/-! ## Compatibility in degree 1 and the differential in `ιMulti` form -/

/-- In degree `1` the general identification agrees with the `drOneEquiv` of
`DeRham.lean`, through Mathlib's `exteriorPower.oneEquiv`. -/
theorem oneEquiv_exteriorPowerEquiv (x : DR A B 1) :
    exteriorPower.oneEquiv B (Ω[B⁄A]) (exteriorPowerEquiv A B 1 x) =
      drOneEquiv A B x := by
  have h : (exteriorPower.oneEquiv B (Ω[B⁄A])).toLinearMap.comp
      (toExterior A B 1) = (drOneEquiv A B : DR A B 1 →ₗ[B] Ω[B⁄A]) := by
    refine hom_ext A B fun t => ?_
    rw [LinearMap.comp_apply, toExterior_gen, LinearEquiv.coe_coe, genWedge,
      exteriorPower.oneEquiv_ιMulti, LinearEquiv.coe_coe, gen,
      drOneEquiv_mk_single, one_smul]
  calc exteriorPower.oneEquiv B (Ω[B⁄A]) (exteriorPowerEquiv A B 1 x)
      = ((exteriorPower.oneEquiv B (Ω[B⁄A])).toLinearMap.comp
          (toExterior A B 1)) x := by
        rw [LinearMap.comp_apply, exteriorPowerEquiv, LinearEquiv.ofLinear_apply]
        rfl
    _ = drOneEquiv A B x := by rw [h]; rfl

/-- The exterior differential in wedge form:
`d (s • dt₀∧…∧dt_{n-1}) = ds ∧ dt₀ ∧ … ∧ dt_{n-1}` (the right side being
`genWedge (Fin.cons s t) = exteriorPower.ιMulti B (n+1) (D s, D t₀, …)`). -/
theorem toExterior_d_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    toExterior A B (n + 1) (d A B n (Submodule.Quotient.mk (single t s))) =
      genWedge A B (Fin.cons s t) := by
  rw [d_mk_single, toExterior_gen]

end DeRham

end HodgePilot
