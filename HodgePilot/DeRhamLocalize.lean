import HodgePilot.DeRham
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.LocalizedModule.Submodule

/-! # Localization of the algebraic de Rham complex

For a commutative `A`-algebra `B` and `f : B`, this file proves that the
degree-`n` term of the algebraic de Rham complex of `HodgePilot.DeRham`
localizes: the canonical `B`-linear map

`locMap A B f n : DR A B n →ₗ[B] DR A (Localization.Away f) n`

(sending `s • dt₀∧…∧dt_{n-1}` to its image tuple) satisfies

`IsLocalizedModule (Submonoid.powers f) (locMap A B f n)` **at every degree**,

with the explicit `B_f`-linear equivalence
`drLocEquiv : (DR A B n)_f ≃ₗ[B_f] DR A B_f n`.  This is the theorem that
makes the de Rham presheaf's affine sections computation possible: `DR^n` of
a localization away from `f` *is* the localization of `DR^n`.

## Design

The three `IsLocalizedModule` axioms are proved as follows.

* `map_units` is generic: powers of `f` act invertibly on any module over
  `B_f` (`isUnit_powers_end`).
* `surj` is a slot-clearing downward induction (`gen_mem_imageSpan_aux`): a
  generator whose slots of index `≥ m` come from `B` is in the `B_f`-span of
  image generators; the inductive step clears one slot via the Leibniz
  relation and unit cancellation.  Denominators are then cleared by a span
  induction (`exists_smul_eq_locMap`).
* `exists_of_eq` comes from a **representative-free retraction**
  `retract : DR A B_f n →ₗ[B_f] (DR A B n)_f` into the canonical localized
  module, built with no choices of fractions: the per-tuple value is the fold
  `retractVal (t₀,…,t_n) = dt₀ ∧ retractVal (t₁,…,t_n)` through the localized
  wedge `wedgeLocMixed`, obtained from the presented-level wedge
  `wedgeP : DR¹ →ₗ[B] DRⁿ →ₗ[B] DR^{n+1}` purely by localization plumbing
  (`IsLocalizedModule.mapExtendScalars` + `IsLocalizedModule.lift` +
  `LinearMap.extendScalarsOfIsLocalization`).  Well-definedness reduces to
  the relation lemmas of `HodgePilot.DeRham` (`gen_update_*`), and every
  localized identity (alternation, anticommutation) is proved by clearing
  denominators onto a presented-level identity and cancelling units — no
  quotient-rule computation on fractions appears anywhere.  The only
  analytic input is the pin's degree-1 Kähler localization
  `KaehlerDifferential.isLocalizedModule_map`, entering through the degree-1
  instance `locMap_one_isLocalizedModule`.

## Main results

* `HodgePilot.DeRham.locMap_isLocalizedModule` —
  `IsLocalizedModule (Submonoid.powers f) (locMap A B f n)` for all `n`;
* `HodgePilot.DeRham.drLocEquiv` — the `B_f`-linear equivalence
  `(DR A B n)_f ≃ₗ[B_f] DR A (Localization.Away f) n`;
* `HodgePilot.DeRham.locMap_eq_map`, `HodgePilot.DeRham.d_locMap` — `locMap`
  is the de Rham functoriality map of the algebra map `B → B_f` and commutes
  with the exterior differential.

## Claim discipline

Everything here is ring-level module theory over a fixed base `A`: the
localization of the presented de Rham terms.  No sheaf condition, no
cohomology statement, no Hodge-theoretic content, no comparison with any
other cohomology theory is formalized or claimed.

## Credits

The retraction design follows the compiled R1 probe of the comparison
campaign (2026-07-08).  The degree-1 input is
`KaehlerDifferential.isLocalizedModule_map` (Mathlib,
`RingTheory/Etale/Kaehler.lean`).
-/

noncomputable section

open Finsupp Function KaehlerDifferential

universe u v

namespace HodgePilot.DeRham

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B] (f : B)

/-! ## The localization map -/

/-- Free-level: `single t s ↦ [single (φ∘t) (φ s)]` into the localized de Rham term,
`B`-linearly (the target is a `B`-module through `B_f`). -/
def locMapFree (n : ℕ) : DRFree B n →ₗ[B] DR A (Localization.Away f) n where
  toFun x := Submodule.Quotient.mk
    (mapFree (IsScalarTower.toAlgHom A B (Localization.Away f)) n x)
  map_add' _ _ := by rw [map_add, Submodule.Quotient.mk_add]
  map_smul' _ _ := by
    rw [RingHom.id_apply, mapFree_smul, Submodule.Quotient.mk_smul,
      IsScalarTower.coe_toAlgHom', algebraMap_smul]

theorem locMapFree_mem_rel {n : ℕ} {x : DRFree B n} (hx : x ∈ rel A B n) :
    locMapFree A B f n x = 0 := by
  show Submodule.Quotient.mk _ = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact mapFree_mem_rel_of_mem _ hx

/-- **The de Rham localization map** in degree `n`, as a `B`-linear map. -/
def locMap (n : ℕ) : DR A B n →ₗ[B] DR A (Localization.Away f) n :=
  Submodule.liftQ (rel A B n) (locMapFree A B f n)
    (fun _ hx => LinearMap.mem_ker.mpr (locMapFree_mem_rel A B f hx))

@[simp] theorem locMap_mk_single {n : ℕ} (t : Fin n → B) (s : B) :
    locMap A B f n (Submodule.Quotient.mk (single t s)) =
      Submodule.Quotient.mk (single
        (fun i => algebraMap B (Localization.Away f) (t i))
        (algebraMap B (Localization.Away f) s)) := by
  rw [locMap, Submodule.liftQ_apply]
  show Submodule.Quotient.mk _ = _
  rw [mapFree_single]
  rfl

theorem locMap_gen {n : ℕ} (t : Fin n → B) :
    locMap A B f n (gen A B t) =
      gen A (Localization.Away f) (fun i => algebraMap B (Localization.Away f) (t i)) := by
  rw [gen, locMap_mk_single, map_one, gen]

/-- `locMap` is (pointwise) the de Rham functoriality map of the canonical
algebra map `B →ₐ[A] B_f`; this is the glue that identifies the presheaf
restriction maps of the de Rham presheaf with the maps carrying the
localization property. -/
theorem locMap_eq_map {n : ℕ} (x : DR A B n) :
    locMap A B f n x =
      map (IsScalarTower.toAlgHom A B (Localization.Away f)) n x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ => rw [Submodule.Quotient.mk_add, map_add, map_add, h₁, h₂]
  | single t s =>
      rw [locMap_mk_single, map_mk_single]
      simp only [IsScalarTower.coe_toAlgHom']
      rfl

/-- `locMap` commutes with the exterior differential (chain-map property). -/
theorem d_locMap (n : ℕ) (x : DR A B n) :
    d A (Localization.Away f) n (locMap A B f n x) =
      locMap A B f (n + 1) (d A B n x) := by
  rw [locMap_eq_map, locMap_eq_map]
  exact LinearMap.congr_fun
    (d_comp_map (IsScalarTower.toAlgHom A B (Localization.Away f)) n) x

/-- Powers of `f` act invertibly (as `B`-endomorphisms) on any module over the
localization `B_f`. -/
theorem isUnit_powers_end (M : Type*) [AddCommMonoid M] [Module B M]
    [Module (Localization.Away f) M] [IsScalarTower B (Localization.Away f) M]
    (s : Submonoid.powers f) :
    IsUnit (algebraMap B (Module.End B M) (s : B)) := by
  rw [Module.End.isUnit_iff]
  obtain ⟨u, hu⟩ : IsUnit (algebraMap B (Localization.Away f) (s : B)) :=
    IsLocalization.map_units _ s
  constructor
  · intro x y hxy
    simp only [Module.algebraMap_end_apply] at hxy
    have h2 : (u : Localization.Away f) • x = (u : Localization.Away f) • y := by
      rw [hu, algebraMap_smul, algebraMap_smul]
      exact hxy
    have h3 := congrArg (fun z => ((u⁻¹ : (Localization.Away f)ˣ) :
      Localization.Away f) • z) h2
    simpa only [smul_smul, Units.inv_mul, one_smul] using h3
  · intro y
    refine ⟨((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • y, ?_⟩
    rw [Module.algebraMap_end_apply, ← algebraMap_smul (Localization.Away f) (s : B), ← hu,
      smul_smul, Units.mul_inv, one_smul]

/-! ### Degree 1 via the pin's Kähler localization -/

/-- `drOneEquiv.symm` sends the universal differential to the 1-tuple generator. -/
theorem drOneEquiv_symm_D (x : B) :
    (drOneEquiv A B).symm (D A B x) = gen A B (fun _ => x) := by
  rw [LinearEquiv.symm_apply_eq, gen, drOneEquiv_mk_single, one_smul]

theorem fin_one_tuple_eq {α M : Type*} (g : α → M) (t : Fin 1 → α) :
    (fun i => g (t i)) = (fun _ : Fin 1 => g (t 0)) :=
  funext fun i => by rw [Subsingleton.elim i 0]

/-- In degree 1, `locMap` agrees with the pin's Kähler-differential localization map,
transported through `drOneEquiv` on both sides. -/
theorem locMap_one_eq :
    locMap A B f 1 =
      (((drOneEquiv A (Localization.Away f)).restrictScalars B).symm.toLinearMap.comp
        (KaehlerDifferential.map A A B (Localization.Away f))).comp
        ((drOneEquiv A B).restrictScalars B).toLinearMap := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext fun s => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
    LinearEquiv.coe_coe]
  have e1 : ((drOneEquiv A B).restrictScalars B) (Submodule.Quotient.mk (single t s)) =
      s • D A B (t 0) := drOneEquiv_mk_single A B t s
  have e2 : ((drOneEquiv A (Localization.Away f)).restrictScalars B).symm
      (s • D A (Localization.Away f) (algebraMap B (Localization.Away f) (t 0))) =
      s • gen A (Localization.Away f)
        (fun _ => algebraMap B (Localization.Away f) (t 0)) := by
    rw [map_smul]
    exact congrArg (s • ·) (drOneEquiv_symm_D A (Localization.Away f) _)
  rw [e1, map_smul, KaehlerDifferential.map_D, e2, locMap_mk_single,
    mk_single_eq_smul_gen, fin_one_tuple_eq (algebraMap B (Localization.Away f)) t,
    algebraMap_smul]

/-- **Degree-1 de Rham localization**, inherited from the pin's
`KaehlerDifferential.isLocalizedModule_map`. -/
instance locMap_one_isLocalizedModule :
    IsLocalizedModule (Submonoid.powers f) (locMap A B f 1) := by
  rw [locMap_one_eq]
  infer_instance

/-! ## Surjectivity at every degree (slot-clearing induction) -/

/-- The `B_f`-span of the images of the `B`-tuple generators of `DR A B_f n`. -/
def imageSpan (n : ℕ) : Submodule (Localization.Away f) (DR A (Localization.Away f) n) :=
  Submodule.span (Localization.Away f)
    (Set.range fun t : Fin n → B =>
      gen A (Localization.Away f) (fun i => algebraMap B (Localization.Away f) (t i)))

/-- Slot-clearing: a generator whose slots of index `≥ m` come from `B` lies in the
`B_f`-span of the image generators; downward induction on `m` clears one slot at a
time using the Leibniz relation `dt = s⁻¹·(d(st) - t·ds)`. -/
theorem gen_mem_imageSpan_aux (n m : ℕ) :
    ∀ t : Fin n → Localization.Away f,
      (∀ j : Fin n, m ≤ (j : ℕ) →
        t j ∈ Set.range (algebraMap B (Localization.Away f))) →
      gen A (Localization.Away f) t ∈ imageSpan A B f n := by
  induction m with
  | zero =>
      intro t ht
      choose t0 ht0 using fun j => ht j (Nat.zero_le _)
      have htt : t = fun i => algebraMap B (Localization.Away f) (t0 i) := by
        funext i
        rw [ht0 i]
      rw [htt]
      exact Submodule.subset_span ⟨t0, rfl⟩
  | succ m ih =>
      intro t ht
      by_cases hm : m < n
      · set i : Fin n := ⟨m, hm⟩ with hi
        obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj (Submonoid.powers f) (t i)
        have h1 : gen A (Localization.Away f)
            (update t i (algebraMap B (Localization.Away f) b)) ∈ imageSpan A B f n := by
          refine ih _ fun j hj => ?_
          rcases eq_or_ne j i with rfl | hne
          · rw [Function.update_self]
            exact ⟨b, rfl⟩
          · rw [Function.update_of_ne hne]
            refine ht j ?_
            have hne' : (j : ℕ) ≠ m := fun h => hne (Fin.ext h)
            omega
        have h2 : gen A (Localization.Away f)
            (update t i (algebraMap B (Localization.Away f) (s : B))) ∈
            imageSpan A B f n := by
          refine ih _ fun j hj => ?_
          rcases eq_or_ne j i with rfl | hne
          · rw [Function.update_self]
            exact ⟨(s : B), rfl⟩
          · rw [Function.update_of_ne hne]
            refine ht j ?_
            have hne' : (j : ℕ) ≠ m := fun h => hne (Fin.ext h)
            omega
        have key : algebraMap B (Localization.Away f) (s : B) •
            gen A (Localization.Away f) t =
            gen A (Localization.Away f)
              (update t i (algebraMap B (Localization.Away f) b)) -
            t i • gen A (Localization.Away f)
              (update t i (algebraMap B (Localization.Away f) (s : B))) := by
          have hmul := gen_update_mul A (Localization.Away f) t i
            (algebraMap B (Localization.Away f) (s : B)) (t i)
          rw [Function.update_eq_self] at hmul
          have harg : algebraMap B (Localization.Away f) (s : B) * t i =
              algebraMap B (Localization.Away f) b := by
            rw [mul_comm]
            exact hbs
          rw [harg] at hmul
          rw [hmul]
          abel
        have hin : algebraMap B (Localization.Away f) (s : B) •
            gen A (Localization.Away f) t ∈ imageSpan A B f n := by
          rw [key]
          exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
        obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away f) s
        have hfin := Submodule.smul_mem (imageSpan A B f n)
          ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) hin
        rwa [← hu, smul_smul, Units.inv_mul, one_smul] at hfin
      · exact ih t fun j hj => absurd hj (by have := j.isLt; omega)

/-- Every generator of `DR A B_f n` lies in the `B_f`-span of image generators. -/
theorem gen_mem_imageSpan {n : ℕ} (t : Fin n → Localization.Away f) :
    gen A (Localization.Away f) t ∈ imageSpan A B f n :=
  gen_mem_imageSpan_aux A B f n n t
    (fun j hj => absurd hj (by have := j.isLt; omega))

theorem imageSpan_eq_top (n : ℕ) : imageSpan A B f n = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero =>
      rw [Submodule.Quotient.mk_zero]
      exact Submodule.zero_mem _
  | add w₁ w₂ h₁ h₂ =>
      rw [Submodule.Quotient.mk_add]
      exact Submodule.add_mem _ h₁ h₂
  | single t s =>
      rw [mk_single_eq_smul_gen]
      exact Submodule.smul_mem _ s (gen_mem_imageSpan A B f t)

/-- Denominator clearing: every element of the image span is, up to a power of `f`,
in the image of `locMap`. -/
theorem exists_smul_eq_locMap {n : ℕ} (y : DR A (Localization.Away f) n)
    (hy : y ∈ imageSpan A B f n) :
    ∃ (z : DR A B n) (s : Submonoid.powers f), s • y = locMap A B f n z := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      exact ⟨gen A B t, 1, by rw [one_smul, locMap_gen]⟩
  | zero => exact ⟨0, 1, by rw [smul_zero, map_zero]⟩
  | add u v _ _ hu hv =>
      obtain ⟨zu, su, hu⟩ := hu
      obtain ⟨zv, sv, hv⟩ := hv
      rw [Submonoid.smul_def] at hu hv
      refine ⟨(sv : B) • zu + (su : B) • zv, su * sv, ?_⟩
      have key : (((su * sv : Submonoid.powers f) : B)) • (u + v) =
          (sv : B) • ((su : B) • u) + (su : B) • ((sv : B) • v) := by
        rw [Submonoid.coe_mul]
        module
      rw [Submonoid.smul_def, key, hu, hv, ← LinearMap.map_smul, ← LinearMap.map_smul,
        ← map_add]
  | smul c y _ hy =>
      obtain ⟨z, s, hs⟩ := hy
      rw [Submonoid.smul_def] at hs
      have hs2 : algebraMap B (Localization.Away f) (s : B) • y = locMap A B f n z := by
        rw [algebraMap_smul]
        exact hs
      obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.surj (Submonoid.powers f) c
      dsimp only at hbu
      refine ⟨b • z, u * s, ?_⟩
      rw [Submonoid.smul_def, ← algebraMap_smul (Localization.Away f)
        (((u * s : Submonoid.powers f) : B)) (c • y), Submonoid.coe_mul, map_mul,
        smul_smul]
      rw [show (algebraMap B (Localization.Away f) (u : B) *
            algebraMap B (Localization.Away f) (s : B)) * c =
          algebraMap B (Localization.Away f) b *
            algebraMap B (Localization.Away f) (s : B) by
        rw [mul_comm, ← mul_assoc, hbu]]
      rw [← smul_smul, hs2, algebraMap_smul, ← LinearMap.map_smul]

/-- **Surjectivity of the localization map at every degree** (the `surj` axiom of
`IsLocalizedModule`, all `n`). -/
theorem locMap_surj (n : ℕ) (y : DR A (Localization.Away f) n) :
    ∃ p : DR A B n × Submonoid.powers f, p.2 • y = locMap A B f n p.1 := by
  obtain ⟨z, s, h⟩ := exists_smul_eq_locMap A B f y
    (by rw [imageSpan_eq_top]; exact Submodule.mem_top)
  exact ⟨(z, s), h⟩

/-! ## The wedge `(1-form) ∧ (n-form)` at the presented level, uniform in `n` -/

section Wedge

variable (n : ℕ)

/-- Free-level inner wedge with fixed prepended entry `x`: `single t s ↦ s • [x, t]`. -/
def wedgeInnerFree (x : B) : DRFree B n →ₗ[B] DR A B (n + 1) :=
  Finsupp.lsum ℕ fun t => LinearMap.toSpanSingleton B _ (gen A B (Fin.cons x t))

@[simp] theorem wedgeInnerFree_single (x : B) (t : Fin n → B) (s : B) :
    wedgeInnerFree A B n x (single t s) = s • gen A B (Fin.cons x t) := by
  rw [wedgeInnerFree, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

theorem rel_le_ker_wedgeInnerFree (x : B) :
    rel A B n ≤ LinearMap.ker (wedgeInnerFree A B n x) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, x', y', rfl⟩ | ⟨t, i, x', y', rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, wedgeInnerFree_single, one_smul]
    rw [Fin.cons_update, Fin.cons_update, Fin.cons_update, gen_update_add]
    abel
  · simp only [map_add, map_sub, wedgeInnerFree_single, one_smul]
    rw [Fin.cons_update, Fin.cons_update, Fin.cons_update, gen_update_mul]
    abel
  · simp only [wedgeInnerFree_single, one_smul]
    rw [Fin.cons_update]
    exact gen_update_algebraMap A B _ i.succ a
  · simp only [wedgeInnerFree_single, one_smul]
    exact gen_eq_zero A B (i := i.succ) (j := j.succ)
      (fun h => hij (Fin.succ_injective _ h)) (by simp [Fin.cons_succ, htij])

/-- Inner wedge descended to the quotient: `ω ↦ dx ∧ ω`. -/
def wedgeInner (x : B) : DR A B n →ₗ[B] DR A B (n + 1) :=
  Submodule.liftQ (rel A B n) (wedgeInnerFree A B n x) (rel_le_ker_wedgeInnerFree A B n x)

@[simp] theorem wedgeInner_mk_single (x : B) (t : Fin n → B) (s : B) :
    wedgeInner A B n x (Submodule.Quotient.mk (single t s)) =
      s • gen A B (Fin.cons x t) := by
  rw [wedgeInner, Submodule.liftQ_apply, wedgeInnerFree_single]

theorem wedgeInner_add (x y : B) :
    wedgeInner A B n (x + y) = wedgeInner A B n x + wedgeInner A B n y := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext fun s => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    LinearMap.add_apply, wedgeInner_mk_single, gen_cons_add, smul_add]

theorem wedgeInner_mul (x y : B) :
    wedgeInner A B n (x * y) = x • wedgeInner A B n y + y • wedgeInner A B n x := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext fun s => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    LinearMap.add_apply, LinearMap.smul_apply, wedgeInner_mk_single, gen_cons_mul]
  module

theorem wedgeInner_algebraMap (a : A) :
    wedgeInner A B n (algebraMap A B a) = 0 := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext fun s => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    LinearMap.zero_apply, LinearMap.zero_comp, wedgeInner_mk_single,
    gen_cons_algebraMap, smul_zero]

/-- Free-level outer assembly: `single t₁ s ↦ s • wedgeInner (t₁ 0)`. -/
def wedgeFree : DRFree B 1 →ₗ[B] (DR A B n →ₗ[B] DR A B (n + 1)) :=
  Finsupp.lsum ℕ fun t1 => LinearMap.toSpanSingleton B _ (wedgeInner A B n (t1 0))

@[simp] theorem wedgeFree_single (t1 : Fin 1 → B) (s : B) :
    wedgeFree A B n (single t1 s) = s • wedgeInner A B n (t1 0) := by
  rw [wedgeFree, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

theorem rel_le_ker_wedgeFree :
    rel A B 1 ≤ LinearMap.ker (wedgeFree A B n) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, x', y', rfl⟩ | ⟨t, i, x', y', rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, wedgeFree_single, one_smul, update_fin_one_apply]
    rw [wedgeInner_add]
    abel
  · simp only [map_add, map_sub, wedgeFree_single, one_smul, update_fin_one_apply]
    rw [wedgeInner_mul]
    abel
  · simp only [wedgeFree_single, one_smul, update_fin_one_apply]
    exact wedgeInner_algebraMap A B n a
  · exact absurd (Subsingleton.elim i j) hij

/-- **The presented-level wedge** `DR¹ → DRⁿ → DR^{n+1}` (uniform in `n`):
`[x] ∧ [t] = [x, t]`. -/
def wedgeP : DR A B 1 →ₗ[B] DR A B n →ₗ[B] DR A B (n + 1) :=
  Submodule.liftQ (rel A B 1) (wedgeFree A B n) (rel_le_ker_wedgeFree A B n)

@[simp] theorem wedgeP_mk_single (t1 : Fin 1 → B) (s1 : B) (t : Fin n → B) (s : B) :
    wedgeP A B n (Submodule.Quotient.mk (single t1 s1))
      (Submodule.Quotient.mk (single t s)) =
      (s1 * s) • gen A B (Fin.cons (t1 0) t) := by
  rw [wedgeP, Submodule.liftQ_apply, wedgeFree_single, LinearMap.smul_apply,
    wedgeInner_mk_single, smul_smul]

theorem wedgeP_gen (x : B) (t : Fin n → B) :
    wedgeP A B n (gen A B (fun _ => x)) (gen A B t) = gen A B (Fin.cons x t) := by
  rw [gen, gen, wedgeP_mk_single, mul_one, one_smul]

end Wedge

/-! ### Antisymmetry and the diagonal (degree 1 ∧ degree 1) -/

section Alternating

theorem fin_one_update_eq {α : Type v} (t t' : Fin 1 → α) :
    update t 0 (t' 0) = t' := by
  funext j
  rw [update_fin_one_apply (B := α), Subsingleton.elim j 0]

theorem wedgeP_one_flip :
    (wedgeP A B 1).flip = - wedgeP A B 1 := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t2 => LinearMap.ext fun s2 => ?_)
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t1 => LinearMap.ext fun s1 => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.neg_comp, wedgeP_mk_single]
  have hswap := gen_cons_cons_swap A B (t1 0) (t2 0) t1 0
  rw [fin_one_update_eq t1 t2, fin_one_update_eq t1 t1] at hswap
  rw [eq_neg_of_add_eq_zero_left hswap]
  module

theorem wedgeP_one_swap (ω η : DR A B 1) :
    wedgeP A B 1 η ω = - wedgeP A B 1 ω η := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (wedgeP_one_flip A B) ω) η
  simpa only [LinearMap.flip_apply, LinearMap.neg_apply] using h

/-- The wedge of a 1-form with itself vanishes (polarization from generator
alternation). -/
theorem wedgeP_one_self (ω : DR A B 1) : wedgeP A B 1 ω ω = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ =>
      rw [Submodule.Quotient.mk_add, map_add, map_add, LinearMap.add_apply,
        LinearMap.add_apply, h₁, h₂,
        wedgeP_one_swap A B (Submodule.Quotient.mk w₁) (Submodule.Quotient.mk w₂)]
      abel
  | single t s =>
      rw [wedgeP_mk_single]
      have hz : gen A B (Fin.cons (t 0) t) = 0 :=
        gen_eq_zero A B (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)
          (by rw [Fin.cons_zero, show (1 : Fin 2) = Fin.succ 0 from rfl, Fin.cons_succ])
      rw [hz, smul_zero]

end Alternating

/-! ### Adjacent anticommutation and diagonal of the iterated wedge

These are the presented-level identities behind alternation of the general-degree
retraction: prepending two 1-forms to an `n`-form anticommutes, and prepending the
same 1-form twice kills the form. -/

section IteratedWedge

/-- Generator-level adjacent anticommutation: swapping the first two entries of a
tuple negates the generator (sum form). -/
theorem gen_cons_cons_add_eq_zero {m : ℕ} (x y : B) (s : Fin m → B) :
    gen A B (Fin.cons x (Fin.cons y s)) + gen A B (Fin.cons y (Fin.cons x s)) = 0 := by
  have h := gen_cons_cons_swap A B x y (Fin.cons y s) 0
  rwa [Fin.update_cons_zero, Fin.update_cons_zero] at h

/-- Generator-level adjacent diagonal: a tuple with equal first two entries dies. -/
theorem gen_cons_cons_self {m : ℕ} (x : B) (s : Fin m → B) :
    gen A B (Fin.cons x (Fin.cons x s)) = 0 := by
  refine gen_eq_zero A B (i := (0 : Fin (m + 2))) (j := (1 : Fin (m + 2)))
    (fun h => absurd (congrArg Fin.val h) (by simp)) ?_
  rw [Fin.cons_zero, ← Fin.succ_zero_eq_one, Fin.cons_succ, Fin.cons_zero]

/-- Adjacent anticommutation of the iterated presented wedge (sum form):
`ξ ∧ (η ∧ ω) + η ∧ (ξ ∧ ω) = 0` for 1-forms `ξ, η` and an `m`-form `ω`. -/
theorem wedgeP_wedgeP_add_eq_zero (m : ℕ) (ξ η : DR A B 1) (ω : DR A B m) :
    wedgeP A B (m + 1) ξ (wedgeP A B m η ω) +
      wedgeP A B (m + 1) η (wedgeP A B m ξ ω) = 0 := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w₁ w₂ h₁ h₂ =>
      simp only [Submodule.Quotient.mk_add, map_add]
      rw [add_add_add_comm, h₁, h₂, add_zero]
  | single t s =>
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
      induction u using Finsupp.induction_linear with
      | zero => simp
      | add u₁ u₂ h₁ h₂ =>
          simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
          rw [add_add_add_comm, h₁, h₂, add_zero]
      | single u su =>
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ η
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add v₁ v₂ h₁ h₂ =>
              simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
              rw [add_add_add_comm, h₁, h₂, add_zero]
          | single v sv =>
              simp only [wedgeP_mk_single, map_smul]
              rw [gen, gen]
              simp only [wedgeP_mk_single, mul_one]
              rw [eq_neg_of_add_eq_zero_left
                (gen_cons_cons_add_eq_zero A B (v 0) (u 0) t)]
              module

/-- Adjacent diagonal of the iterated presented wedge: `ξ ∧ (ξ ∧ ω) = 0`. -/
theorem wedgeP_wedgeP_self (m : ℕ) (ξ : DR A B 1) (ω : DR A B m) :
    wedgeP A B (m + 1) ξ (wedgeP A B m ξ ω) = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ =>
      simp only [Submodule.Quotient.mk_add, map_add, LinearMap.add_apply]
      rw [h₁, h₂, zero_add, add_zero]
      exact wedgeP_wedgeP_add_eq_zero A B m (Submodule.Quotient.mk u₂)
        (Submodule.Quotient.mk u₁) ω
  | single u su =>
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ ω
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add w₁ w₂ h₁ h₂ =>
          simp only [Submodule.Quotient.mk_add, map_add]
          rw [h₁, h₂, add_zero]
      | single t s =>
          simp only [wedgeP_mk_single, map_smul]
          rw [gen]
          simp only [wedgeP_mk_single, mul_one]
          rw [gen_cons_cons_self, smul_zero, smul_zero]

end IteratedWedge

/-! ## The localized wedge `DR¹(B_f) → (DRⁿ)_f → (DR^{n+1})_f` -/

section LocalizedWedge

/-- Scalars in `powers f` cancel on any module over the localization. -/
theorem smul_cancel_of_unit {M : Type*} [AddCommMonoid M]
    [Module (Localization.Away f) M] (s : Submonoid.powers f) {m : M}
    (h : algebraMap B (Localization.Away f) (s : B) • m = 0) : m = 0 := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Localization.Away f) s
  have h2 := congrArg
    (fun z => ((u⁻¹ : (Localization.Away f)ˣ) : Localization.Away f) • z) h
  simp only [← hu, smul_smul, Units.inv_mul, one_smul, smul_zero] at h2
  exact h2

/-- The 1-tuple generator of `DR A B_f 1` attached to `x : B_f` ("`dx`"). -/
abbrev gen1f (x : Localization.Away f) : DR A (Localization.Away f) 1 :=
  gen A (Localization.Away f) (fun _ => x)

theorem update_fin_one_const {α : Type v} (t : Fin 1 → α) (v : α) :
    update t 0 v = fun _ : Fin 1 => v := by
  funext j
  rw [update_fin_one_apply (B := α)]

theorem gen1f_add (x y : Localization.Away f) :
    gen1f A B f (x + y) = gen1f A B f x + gen1f A B f y := by
  have h := gen_update_add A (Localization.Away f) (fun _ : Fin 1 => x) 0 x y
  simp only [update_fin_one_const] at h
  exact h

theorem gen1f_mul (x y : Localization.Away f) :
    gen1f A B f (x * y) = x • gen1f A B f y + y • gen1f A B f x := by
  have h := gen_update_mul A (Localization.Away f) (fun _ : Fin 1 => x) 0 x y
  simp only [update_fin_one_const] at h
  exact h

theorem gen1f_algebraMap (a : A) :
    gen1f A B f (algebraMap A (Localization.Away f) a) = 0 := by
  have h := gen_update_algebraMap A (Localization.Away f)
    (fun _ : Fin 1 => (1 : Localization.Away f)) 0 a
  simp only [update_fin_one_const] at h
  exact h

theorem locMap_gen_one (x : B) :
    locMap A B f 1 (gen A B (fun _ => x)) =
      gen1f A B f (algebraMap B (Localization.Away f) x) := by
  rw [locMap_gen]

/-- Localization (along the canonical `mkLinearMap`s) of the Hom-side of the wedge
in degree `n`: a `B`-linear map `DRⁿ → DR^{n+1}` extends to a `B_f`-linear map
`(DRⁿ)_f → (DR^{n+1})_f`. -/
def wedgeLocMixedHom (n : ℕ) : (DR A B n →ₗ[B] DR A B (n + 1)) →ₗ[B]
    (LocalizedModule (Submonoid.powers f) (DR A B n) →ₗ[Localization.Away f]
      LocalizedModule (Submonoid.powers f) (DR A B (n + 1))) :=
  IsLocalizedModule.mapExtendScalars (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n))
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B (n + 1)))
    (Localization.Away f)

/-- The mixed localized wedge, `B`-linear preliminary form. -/
def wedgeLocMixed0 (n : ℕ) : DR A (Localization.Away f) 1 →ₗ[B]
    (LocalizedModule (Submonoid.powers f) (DR A B n) →ₗ[Localization.Away f]
      LocalizedModule (Submonoid.powers f) (DR A B (n + 1))) :=
  IsLocalizedModule.lift (Submonoid.powers f) (locMap A B f 1)
    (wedgeLocMixedHom A B f n ∘ₗ wedgeP A B n)
    (fun s => isUnit_powers_end B f
      (LocalizedModule (Submonoid.powers f) (DR A B n) →ₗ[Localization.Away f]
        LocalizedModule (Submonoid.powers f) (DR A B (n + 1))) s)

/-- **The mixed localized wedge** `DR¹(B_f) → (DRⁿ)_f → (DR^{n+1})_f`,
`B_f`-bilinear: the localization of `wedgeP` with the 1-form slot fed from the
localized algebra. -/
def wedgeLocMixed (n : ℕ) : DR A (Localization.Away f) 1 →ₗ[Localization.Away f]
    (LocalizedModule (Submonoid.powers f) (DR A B n) →ₗ[Localization.Away f]
      LocalizedModule (Submonoid.powers f) (DR A B (n + 1))) :=
  LinearMap.extendScalarsOfIsLocalization (Submonoid.powers f) (Localization.Away f)
    (wedgeLocMixed0 A B f n)

theorem wedgeLocMixed_locMap (n : ℕ) (w : DR A B 1) (z : DR A B n) :
    wedgeLocMixed A B f n (locMap A B f 1 w)
      (LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n) z) =
      LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B (n + 1))
        (wedgeP A B n w z) := by
  have h1 : wedgeLocMixed A B f n (locMap A B f 1 w) =
      wedgeLocMixedHom A B f n (wedgeP A B n w) := by
    show wedgeLocMixed0 A B f n (locMap A B f 1 w) = _
    rw [wedgeLocMixed0, IsLocalizedModule.lift_apply, LinearMap.comp_apply]
  rw [h1]
  simp only [wedgeLocMixedHom, IsLocalizedModule.mapExtendScalars_apply_apply,
    IsLocalizedModule.map_apply]

/-- Adjacent anticommutation of the mixed localized wedge, by clearing denominators
onto `wedgeP_wedgeP_add_eq_zero` and cancelling units. -/
theorem wedgeLocMixed_add_eq_zero (n : ℕ) (p q : DR A (Localization.Away f) 1)
    (z : LocalizedModule (Submonoid.powers f) (DR A B n)) :
    wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n q z) +
      wedgeLocMixed A B f (n + 1) q (wedgeLocMixed A B f n p z) = 0 := by
  obtain ⟨⟨wp, sp⟩, hp⟩ := locMap_surj A B f 1 p
  obtain ⟨⟨wq, sq⟩, hq⟩ := locMap_surj A B f 1 q
  obtain ⟨⟨zz, sz⟩, hz⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n)) z
  rw [Submonoid.smul_def] at hp hq hz
  have hp' : algebraMap B (Localization.Away f) (sp : B) • p = locMap A B f 1 wp := by
    rw [algebraMap_smul]; exact hp
  have hq' : algebraMap B (Localization.Away f) (sq : B) • q = locMap A B f 1 wq := by
    rw [algebraMap_smul]; exact hq
  have hz' : algebraMap B (Localization.Away f) (sz : B) • z =
      LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n) zz := by
    rw [algebraMap_smul]; exact hz
  have e1 : wedgeLocMixed A B f (n + 1) (algebraMap B (Localization.Away f) (sp : B) • p)
      (wedgeLocMixed A B f n (algebraMap B (Localization.Away f) (sq : B) • q)
        (algebraMap B (Localization.Away f) (sz : B) • z)) =
      algebraMap B (Localization.Away f) (sz : B) •
        (algebraMap B (Localization.Away f) (sq : B) •
          (algebraMap B (Localization.Away f) (sp : B) •
            wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n q z))) := by
    simp only [map_smul, LinearMap.smul_apply]
  have e2 : wedgeLocMixed A B f (n + 1) (algebraMap B (Localization.Away f) (sq : B) • q)
      (wedgeLocMixed A B f n (algebraMap B (Localization.Away f) (sp : B) • p)
        (algebraMap B (Localization.Away f) (sz : B) • z)) =
      algebraMap B (Localization.Away f) (sz : B) •
        (algebraMap B (Localization.Away f) (sp : B) •
          (algebraMap B (Localization.Away f) (sq : B) •
            wedgeLocMixed A B f (n + 1) q (wedgeLocMixed A B f n p z))) := by
    simp only [map_smul, LinearMap.smul_apply]
  have key : algebraMap B (Localization.Away f) (sz : B) •
      (algebraMap B (Localization.Away f) (sq : B) •
        (algebraMap B (Localization.Away f) (sp : B) •
          (wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n q z) +
            wedgeLocMixed A B f (n + 1) q (wedgeLocMixed A B f n p z)))) = 0 := by
    rw [smul_add, smul_add, smul_add,
      smul_comm (algebraMap B (Localization.Away f) (sq : B))
        (algebraMap B (Localization.Away f) (sp : B))
        (wedgeLocMixed A B f (n + 1) q (wedgeLocMixed A B f n p z)),
      ← e1, ← e2, hp', hq', hz']
    simp only [wedgeLocMixed_locMap]
    rw [← map_add, wedgeP_wedgeP_add_eq_zero, map_zero]
  exact smul_cancel_of_unit B f sp
    (smul_cancel_of_unit B f sq (smul_cancel_of_unit B f sz key))

/-- Adjacent diagonal of the mixed localized wedge, by clearing denominators onto
`wedgeP_wedgeP_self` and cancelling units. -/
theorem wedgeLocMixed_self (n : ℕ) (p : DR A (Localization.Away f) 1)
    (z : LocalizedModule (Submonoid.powers f) (DR A B n)) :
    wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n p z) = 0 := by
  obtain ⟨⟨wp, sp⟩, hp⟩ := locMap_surj A B f 1 p
  obtain ⟨⟨zz, sz⟩, hz⟩ := IsLocalizedModule.surj (Submonoid.powers f)
    (LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n)) z
  rw [Submonoid.smul_def] at hp hz
  have hp' : algebraMap B (Localization.Away f) (sp : B) • p = locMap A B f 1 wp := by
    rw [algebraMap_smul]; exact hp
  have hz' : algebraMap B (Localization.Away f) (sz : B) • z =
      LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n) zz := by
    rw [algebraMap_smul]; exact hz
  have e : wedgeLocMixed A B f (n + 1) (algebraMap B (Localization.Away f) (sp : B) • p)
      (wedgeLocMixed A B f n (algebraMap B (Localization.Away f) (sp : B) • p)
        (algebraMap B (Localization.Away f) (sz : B) • z)) =
      algebraMap B (Localization.Away f) (sz : B) •
        (algebraMap B (Localization.Away f) (sp : B) •
          (algebraMap B (Localization.Away f) (sp : B) •
            wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n p z))) := by
    simp only [map_smul, LinearMap.smul_apply]
  have key : algebraMap B (Localization.Away f) (sz : B) •
      (algebraMap B (Localization.Away f) (sp : B) •
        (algebraMap B (Localization.Away f) (sp : B) •
          wedgeLocMixed A B f (n + 1) p (wedgeLocMixed A B f n p z))) = 0 := by
    rw [← e, hp', hz', wedgeLocMixed_locMap, wedgeLocMixed_locMap,
      wedgeP_wedgeP_self, map_zero]
  exact smul_cancel_of_unit B f sp
    (smul_cancel_of_unit B f sp (smul_cancel_of_unit B f sz key))

end LocalizedWedge

/-! ## The general-degree retraction `DR A B_f n → (DR A B n)_f` -/

section Retraction

/-- Per-tuple retraction value at every degree, folding the mixed localized wedge:
`retractVal (t₀, …, t_n) = dt₀ ∧ retractVal (t₁, …, t_n)` in `(DR A B n)_f`, with
each `dtᵢ` a 1-form generator of `DR A B_f 1`.  No representative of any fraction
is ever chosen. -/
def retractVal : (n : ℕ) → (Fin n → Localization.Away f) →
    LocalizedModule (Submonoid.powers f) (DR A B n)
  | 0, _ => LocalizedModule.mk (gen A B Fin.elim0) 1
  | n + 1, t => wedgeLocMixed A B f n (gen1f A B f (t 0)) (retractVal n (Fin.tail t))

theorem retractVal_zero (t : Fin 0 → Localization.Away f) :
    retractVal A B f 0 t = LocalizedModule.mk (gen A B Fin.elim0) 1 := rfl

theorem retractVal_succ (n : ℕ) (t : Fin (n + 1) → Localization.Away f) :
    retractVal A B f (n + 1) t =
      wedgeLocMixed A B f n (gen1f A B f (t 0))
        (retractVal A B f n (Fin.tail t)) := rfl

/-- First carried invariant: slot-wise additivity of the retraction value. -/
theorem retractVal_update_add (n : ℕ) :
    ∀ (t : Fin n → Localization.Away f) (i : Fin n) (x y : Localization.Away f),
      retractVal A B f n (update t i (x + y)) =
        retractVal A B f n (update t i x) + retractVal A B f n (update t i y) := by
  induction n with
  | zero => exact fun t i => i.elim0
  | succ n ih =>
      intro t i x y
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [retractVal_succ, Function.update_self, Fin.tail_update_zero]
        rw [gen1f_add, map_add, LinearMap.add_apply]
      · simp only [retractVal_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero i').symm]
        rw [ih (Fin.tail t) i' x y, map_add]

/-- Second carried invariant: the slot-wise Leibniz rule. -/
theorem retractVal_update_mul (n : ℕ) :
    ∀ (t : Fin n → Localization.Away f) (i : Fin n) (x y : Localization.Away f),
      retractVal A B f n (update t i (x * y)) =
        x • retractVal A B f n (update t i y) +
          y • retractVal A B f n (update t i x) := by
  induction n with
  | zero => exact fun t i => i.elim0
  | succ n ih =>
      intro t i x y
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [retractVal_succ, Function.update_self, Fin.tail_update_zero]
        rw [gen1f_mul, map_add, map_smul, map_smul, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply]
      · simp only [retractVal_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero i').symm]
        rw [ih (Fin.tail t) i' x y, map_add, map_smul, map_smul]

/-- Third carried invariant: constants from `A` die slot-wise. -/
theorem retractVal_update_algebraMap (n : ℕ) :
    ∀ (t : Fin n → Localization.Away f) (i : Fin n) (a : A),
      retractVal A B f n (update t i (algebraMap A (Localization.Away f) a)) = 0 := by
  induction n with
  | zero => exact fun t i => i.elim0
  | succ n ih =>
      intro t i a
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · simp only [retractVal_succ, Function.update_self, Fin.tail_update_zero]
        rw [gen1f_algebraMap, map_zero, LinearMap.zero_apply]
      · simp only [retractVal_succ, Fin.tail_update_succ,
          Function.update_of_ne (Fin.succ_ne_zero i').symm]
        rw [ih (Fin.tail t) i' a, map_zero]

/-- Move-to-front cross lemma: wedging the retraction value of `s` with the 1-form
of any of its own entries kills it (induction on the entry's slot, moving it to the
front through adjacent anticommutation). -/
theorem retractVal_wedge_eq_zero (n : ℕ) :
    ∀ (s : Fin n → Localization.Away f) (j : Fin n),
      wedgeLocMixed A B f n (gen1f A B f (s j)) (retractVal A B f n s) = 0 := by
  induction n with
  | zero => exact fun s j => j.elim0
  | succ n ih =>
      intro s j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · rw [retractVal_succ]
        exact wedgeLocMixed_self A B f n (gen1f A B f (s 0))
          (retractVal A B f n (Fin.tail s))
      · rw [retractVal_succ]
        have hswap := wedgeLocMixed_add_eq_zero A B f n (gen1f A B f (s j'.succ))
          (gen1f A B f (s 0)) (retractVal A B f n (Fin.tail s))
        have hin : wedgeLocMixed A B f n (gen1f A B f (s j'.succ))
            (retractVal A B f n (Fin.tail s)) = 0 := ih (Fin.tail s) j'
        rw [hin, map_zero, add_zero] at hswap
        exact hswap

/-- Fourth carried invariant: alternation — a tuple with a repeated entry has
vanishing retraction value. -/
theorem retractVal_eq_zero (n : ℕ) :
    ∀ {t : Fin n → Localization.Away f} {i j : Fin n}, i ≠ j → t i = t j →
      retractVal A B f n t = 0 := by
  induction n with
  | zero => intro t i j hij htij; exact i.elim0
  | succ n ih =>
      intro t i j hij htij
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd rfl hij
        · rw [retractVal_succ, show t 0 = Fin.tail t j' from htij]
          exact retractVal_wedge_eq_zero A B f n (Fin.tail t) j'
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [retractVal_succ, show t 0 = Fin.tail t i' from htij.symm]
          exact retractVal_wedge_eq_zero A B f n (Fin.tail t) i'
        · rw [retractVal_succ,
            ih (fun h => hij (congrArg Fin.succ h))
              (show Fin.tail t i' = Fin.tail t j' from htij),
            map_zero]

/-- On tuples from `B`, the retraction value is the canonical image of the
generator: `retractVal (algebraMap ∘ t) = [gen t / 1]`. -/
theorem retractVal_algebraMap_tuple (n : ℕ) :
    ∀ t : Fin n → B,
      retractVal A B f n (fun i => algebraMap B (Localization.Away f) (t i)) =
        LocalizedModule.mk (gen A B t) 1 := by
  induction n with
  | zero =>
      intro t
      rw [retractVal_zero, Subsingleton.elim Fin.elim0 t]
  | succ n ih =>
      intro t
      simp only [retractVal_succ]
      have htail : Fin.tail (fun i => algebraMap B (Localization.Away f) (t i)) =
          fun i => algebraMap B (Localization.Away f) (Fin.tail t i) := rfl
      rw [htail, ih (Fin.tail t),
        show (LocalizedModule.mk (gen A B (Fin.tail t)) 1 :
            LocalizedModule (Submonoid.powers f) (DR A B n)) =
          LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n)
            (gen A B (Fin.tail t)) from rfl,
        ← locMap_gen_one, wedgeLocMixed_locMap, wedgeP_gen, Fin.cons_self_tail]
      rfl

/-- Free-level retraction: `single t s ↦ s • retractVal t`. -/
def retractFree (n : ℕ) : DRFree (Localization.Away f) n →ₗ[Localization.Away f]
    LocalizedModule (Submonoid.powers f) (DR A B n) :=
  Finsupp.lsum ℕ fun t =>
    LinearMap.toSpanSingleton (Localization.Away f) _ (retractVal A B f n t)

@[simp] theorem retractFree_single (n : ℕ) (t : Fin n → Localization.Away f)
    (s : Localization.Away f) :
    retractFree A B f n (single t s) = s • retractVal A B f n t := by
  rw [retractFree, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

theorem rel_le_ker_retractFree (n : ℕ) :
    rel A (Localization.Away f) n ≤ LinearMap.ker (retractFree A B f n) := by
  rw [rel, Submodule.span_le]
  rintro w hw
  simp only [relSet, Set.mem_setOf_eq] at hw
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  obtain ⟨t, i, x, y, rfl⟩ | ⟨t, i, x, y, rfl⟩ | ⟨t, i, a, rfl⟩ |
    ⟨t, i, j, hij, htij, rfl⟩ := hw
  · simp only [map_add, map_sub, retractFree_single, one_smul]
    rw [retractVal_update_add A B f n]
    abel
  · simp only [map_add, map_sub, retractFree_single, one_smul]
    rw [retractVal_update_mul A B f n]
    abel
  · simp only [retractFree_single, one_smul]
    exact retractVal_update_algebraMap A B f n t i a
  · simp only [retractFree_single, one_smul]
    exact retractVal_eq_zero A B f n hij htij

/-- **The retraction** `DR A B_f n → (DR A B n)_f` at every degree. -/
def retract (n : ℕ) : DR A (Localization.Away f) n →ₗ[Localization.Away f]
    LocalizedModule (Submonoid.powers f) (DR A B n) :=
  Submodule.liftQ (rel A (Localization.Away f) n) (retractFree A B f n)
    (rel_le_ker_retractFree A B f n)

@[simp] theorem retract_mk_single (n : ℕ) (t : Fin n → Localization.Away f)
    (s : Localization.Away f) :
    retract A B f n (Submodule.Quotient.mk (single t s)) =
      s • retractVal A B f n t := by
  rw [retract, Submodule.liftQ_apply, retractFree_single]

/-- The retraction splits the localization map: `retract ∘ locMap = mk`. -/
theorem retract_comp (n : ℕ) :
    (retract A B f n).restrictScalars B ∘ₗ locMap A B f n =
      LocalizedModule.mkLinearMap (Submonoid.powers f) (DR A B n) := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun t => LinearMap.ext fun s => ?_)
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Finsupp.lsingle_apply,
    LinearMap.coe_restrictScalars]
  rw [locMap_mk_single, retract_mk_single, retractVal_algebraMap_tuple A B f n t,
    mk_single_eq_smul_gen, map_smul, algebraMap_smul, LocalizedModule.mkLinearMap_apply]

/-- The `exists_of_eq` axiom at every degree, from the retraction. -/
theorem locMap_exists_of_eq {n : ℕ} {x₁ x₂ : DR A B n}
    (h : locMap A B f n x₁ = locMap A B f n x₂) :
    ∃ c : Submonoid.powers f, c • x₁ = c • x₂ := by
  have h2 := congrArg (retract A B f n) h
  have e₁ := LinearMap.congr_fun (retract_comp A B f n) x₁
  have e₂ := LinearMap.congr_fun (retract_comp A B f n) x₂
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars] at e₁ e₂
  rw [e₁, e₂, LocalizedModule.mkLinearMap_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.mk_eq] at h2
  obtain ⟨u, hu⟩ := h2
  exact ⟨u, by simpa only [one_smul] using hu⟩

/-- **The de Rham localization theorem at every degree**: `DR A B_f n` is the
localization of `DR A B n` away from `f`, witnessed by the canonical map. -/
instance locMap_isLocalizedModule (n : ℕ) :
    IsLocalizedModule (Submonoid.powers f) (locMap A B f n) where
  map_units := isUnit_powers_end B f _
  surj := locMap_surj A B f n
  exists_of_eq := locMap_exists_of_eq A B f

/-- The explicit `B_f`-linear equivalence `(DR A B n)_f ≃ DR A B_f n` at every
degree. -/
def drLocEquiv (n : ℕ) :
    LocalizedModule (Submonoid.powers f) (DR A B n) ≃ₗ[Localization.Away f]
      DR A (Localization.Away f) n :=
  (IsLocalizedModule.iso (Submonoid.powers f)
    (locMap A B f n)).extendScalarsOfIsLocalization (Submonoid.powers f)
    (Localization.Away f)

theorem drLocEquiv_mk_one (n : ℕ) (z : DR A B n) :
    drLocEquiv A B f n (LocalizedModule.mk z 1) = locMap A B f n z := by
  show IsLocalizedModule.iso (Submonoid.powers f) (locMap A B f n)
    (LocalizedModule.mk z 1) = _
  exact IsLocalizedModule.iso_mk_one (Submonoid.powers f) (locMap A B f n) z

end Retraction

end HodgePilot.DeRham
