import HodgePilot.Polarization
import HodgePilot.AbelianInstance

/-! # Semisimplicity from polarizations: the splitting theorem

For a polarized pure rational Hodge structure `(h, P)` of weight `n` on `V`:

* `SubHodge h` — a **sub-Hodge-structure**: a ℚ-submodule `N ≤ V` whose base
  change `N.baseChange ℂ ≤ ℂ ⊗[ℚ] V` is invariant under the Hodge projections
  of `h`;
* `h.sub N` — the induced Hodge structure on `↥N` (the kernel comap route of
  `Abelian.lean`, transferred verbatim);
* `P.restrict N` — the restricted polarization on `h.sub N`;
* **THE SPLITTING THEOREM** — the polarization-orthogonal complement
  `P.orthoComplement N` is again a sub-Hodge-structure
  (`Polarization.orthoComplement`), it is complementary
  (`Polarization.isCompl_orthogonal`), and the induced direct-sum
  decomposition is an isomorphism in the abelian category `HodgeStructCat n`
  (`Polarization.splitIso`).

The bridge between the complex-analytic positivity we possess (Hodge–Riemann,
on complex points of the pieces) and the rational nondegeneracy the splitting
needs is `Polarization.baseChange_separating`: a vector of `N_ℂ` pairing to
zero with all of `N_ℂ` is zero — proved per Hodge piece, with the two
collapse lemmas `apply_proj_right`/`apply_proj_left` (powered by Hodge–Riemann
orthogonality) and the conjugation compatibility `baseChangeℂ_sigmaQ_sigmaQ`.

Per the design memo (`semisimplicity_design_memo.md`), this splitting is the
honest semisimplicity content: Mathlib's own idiom for "semisimple"
(`IsSemisimpleModule`) is exactly "every subobject has a complement", and the
pinned Mathlib has no semisimple-category API to instantiate. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## Sub-Hodge-structures -/

section SubHodgeDef

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- A **sub-Hodge-structure** of `h`: a ℚ-submodule whose base change is
invariant under the Hodge projections of `h`. -/
structure SubHodge (h : QHodgeStructure n V) where
  /-- The underlying rational submodule. -/
  toSubmodule : Submodule ℚ V
  /-- The base change of the submodule is invariant under every Hodge
  projection of the ambient structure. -/
  proj_stable : ∀ pq : ℤ × ℤ, ∀ x ∈ toSubmodule.baseChange ℂ,
    ((h.isInternal.proj pq x : h.H pq) : ℂ ⊗[ℚ] V) ∈ toSubmodule.baseChange ℂ

variable {h : QHodgeStructure n V}

/-- `Submodule.baseChange` is definitionally the range of the base-changed
inclusion — the formulation all of `Abelian.lean` standardizes on. -/
theorem SubHodge.mem_baseChange_iff (N : SubHodge h) {x : ℂ ⊗[ℚ] V} :
    x ∈ N.toSubmodule.baseChange ℂ
      ↔ x ∈ LinearMap.range (N.toSubmodule.subtype.baseChange ℂ) := Iff.rfl

/-- **The induced Hodge structure on a sub-Hodge-structure**: the
`(p,q)`-pieces are the pullbacks of the ambient pieces along the base change
of the inclusion `N ↪ V`. -/
def QHodgeStructure.sub (h : QHodgeStructure n V) (N : SubHodge h) :
    QHodgeStructure n ↥N.toSubmodule where
  H pq := (h.H pq).comap (N.toSubmodule.subtype.baseChange ℂ)
  supported pq hpq := by
    rw [h.supported pq hpq, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact subtype_baseChange_injective _
  isInternal :=
    h.isInternal.comap_of_injective (subtype_baseChange_injective _)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep)
      N.proj_stable
  conj_symm p q := by
    rw [map_sigmaQ_comap_baseChange, h.conj_symm p q]

@[simp] theorem QHodgeStructure.sub_H (h : QHodgeStructure n V) (N : SubHodge h)
    (pq : ℤ × ℤ) :
    (h.sub N).H pq = (h.H pq).comap (N.toSubmodule.subtype.baseChange ℂ) := rfl

theorem SubHodge.mem_sub_H_iff (N : SubHodge h) {pq : ℤ × ℤ}
    {x : ℂ ⊗[ℚ] ↥N.toSubmodule} :
    x ∈ (h.sub N).H pq
      ↔ N.toSubmodule.subtype.baseChange ℂ x ∈ h.H pq := Iff.rfl

/-- The inclusion of a sub-Hodge-structure is a morphism of Hodge
structures. -/
def SubHodge.incl (N : SubHodge h) : HodgeHom (h.sub N) h where
  toLinearMap := N.toSubmodule.subtype
  maps_pieces _ := Submodule.map_comap_le _ _

@[simp] theorem SubHodge.incl_toLinearMap (N : SubHodge h) :
    N.incl.toLinearMap = N.toSubmodule.subtype := rfl

/-- The classical characterization: the base change of a sub-Hodge-structure
is the (internal) sum of its intersections with the Hodge pieces. -/
theorem SubHodge.baseChange_eq_biSup (N : SubHodge h) :
    N.toSubmodule.baseChange ℂ
      = ⨆ pq : ℤ × ℤ, (N.toSubmodule.baseChange ℂ ⊓ h.H pq) := by
  classical
  refine le_antisymm ?_ (iSup_le fun pq => inf_le_left)
  intro x hx
  have hfin : {pq : ℤ × ℤ | h.H pq ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hdecomp :
      (∑ pq ∈ hfin.toFinset, ((h.isInternal.proj pq x : h.H pq) : ℂ ⊗[ℚ] V))
        = x :=
    h.isInternal.sum_coe_proj x fun pq hpq => hfin.mem_toFinset.mpr hpq
  rw [← hdecomp]
  refine Submodule.sum_mem _ fun pq _ => ?_
  exact Submodule.mem_iSup_of_mem pq
    (Submodule.mem_inf.mpr ⟨N.proj_stable pq x hx, (h.isInternal.proj pq x).2⟩)

/-- Converse of `SubHodge.baseChange_eq_biSup`: a submodule whose base change
is the sum of its intersections with the Hodge pieces is projection-stable —
the classical piecewise definition of a sub-Hodge-structure is equivalent to
the projection one. -/
def SubHodge.ofBiSup (h : QHodgeStructure n V) (N : Submodule ℚ V)
    (hN : N.baseChange ℂ = ⨆ pq : ℤ × ℤ, (N.baseChange ℂ ⊓ h.H pq)) :
    SubHodge h where
  toSubmodule := N
  proj_stable pq x hx := by
    classical
    rw [hN] at hx
    have hle : (⨆ j : ℤ × ℤ, (N.baseChange ℂ ⊓ h.H j))
        ≤ (N.baseChange ℂ).comap
            ((h.H pq).subtype.comp (h.isInternal.proj pq)) := by
      refine iSup_le fun j y hy => ?_
      obtain ⟨hyN, hyH⟩ := Submodule.mem_inf.mp hy
      rw [Submodule.mem_comap, LinearMap.comp_apply]
      by_cases hj : j = pq
      · subst hj
        rw [h.isInternal.proj_of_mem hyH]
        exact hyN
      · rw [h.isInternal.proj_of_mem_ne hj hyH, map_zero]
        exact Submodule.zero_mem _
    have hmem := hle hx
    rw [Submodule.mem_comap, LinearMap.comp_apply] at hmem
    exact hmem

end SubHodgeDef

/-! ### Kernels and images as sub-Hodge-structures -/

section KernelImage

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {hV : QHodgeStructure n V} {hW : QHodgeStructure n W}

/-- The kernel of a Hodge morphism as a sub-Hodge-structure (re-packaging the
invariance lemmas of `Abelian.lean`). -/
def SubHodge.ofKernel (f : HodgeHom hV hW) : SubHodge hV where
  toSubmodule := LinearMap.ker f.toLinearMap
  proj_stable pq x hx := by
    have hx' : x ∈ LinearMap.ker (f.toLinearMap.baseChange ℂ) :=
      (ker_baseChange_eq_range f.toLinearMap).ge hx
    exact (ker_baseChange_eq_range f.toLinearMap).le
      (f.proj_mem_ker_baseChange pq hx')

/-- The image of a Hodge morphism as a sub-Hodge-structure (re-packaging the
invariance lemmas of `Abelian.lean`). -/
def SubHodge.ofImage (f : HodgeHom hV hW) : SubHodge hW where
  toSubmodule := LinearMap.range f.toLinearMap
  proj_stable pq x hx := by
    have hx' : x ∈ LinearMap.range (f.toLinearMap.baseChange ℂ) :=
      (range_subtype_baseChange f.toLinearMap).le hx
    exact (range_subtype_baseChange f.toLinearMap).ge
      (f.proj_mem_range_baseChange pq hx')

/-- The induced structure on `ofKernel f` agrees with `Abelian.lean`'s kernel
Hodge structure, definitionally. -/
example (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    (hV.sub (SubHodge.ofKernel f)).H pq = f.kernel.H pq := rfl

/-- The induced structure on `ofImage f` agrees with `Abelian.lean`'s image
Hodge structure, definitionally. -/
example (f : HodgeHom hV hW) (pq : ℤ × ℤ) :
    (hW.sub (SubHodge.ofImage f)).H pq = f.image.H pq := rfl

end KernelImage

/-! ## The bilinear toolkit -/

section BilinearToolkit

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

omit [Module.Finite ℚ V] in
/-- Base change commutes with restricting a bilinear form to a submodule:
the base-changed restriction is the base-changed form evaluated through the
base-changed inclusion. -/
theorem restrict_baseChangeℂ (B : LinearMap.BilinForm ℚ V) (p : Submodule ℚ V)
    (x y : ℂ ⊗[ℚ] ↥p) :
    baseChangeℂ (B.restrict p) x y
      = baseChangeℂ B (p.subtype.baseChange ℂ x) (p.subtype.baseChange ℂ y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul c v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | tmul d w =>
          simp only [LinearMap.baseChange_tmul, baseChangeℂ,
            LinearMap.BilinForm.baseChange_tmul]
          rfl

omit [Module.Finite ℚ V] in
/-- Conjugation compatibility of the base-changed form:
`B_ℂ(σ x, σ y) = conj (B_ℂ(x, y))`. -/
theorem baseChangeℂ_sigmaQ_sigmaQ (B : LinearMap.BilinForm ℚ V)
    (x y : ℂ ⊗[ℚ] V) :
    baseChangeℂ B (sigmaQ V x) (sigmaQ V y)
      = starRingEnd ℂ (baseChangeℂ B x y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul c v =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
      | tmul d w =>
          rw [sigmaQ_apply, sigmaQ_apply, sigmaQR_tmul, sigmaQR_tmul]
          simp only [baseChangeℂ, LinearMap.BilinForm.baseChange_tmul]
          calc (B v w) • (starRingEnd ℂ c * starRingEnd ℂ d)
              = (B v w) • starRingEnd ℂ (c * d) := by rw [map_mul]
            _ = starRingEnd ℂ ((B v w) • (c * d)) :=
                (conjQ.map_smul (B v w) (c * d)).symm

omit [Module.Finite ℚ V] in
/-- If a rational bilinear form pairs two submodules to zero, its base change
pairs their base changes to zero. -/
theorem baseChangeℂ_pairing_eq_zero (B : LinearMap.BilinForm ℚ V)
    {p r : Submodule ℚ V} (hpr : ∀ v ∈ p, ∀ w ∈ r, B v w = 0) :
    ∀ x ∈ p.baseChange ℂ, ∀ y ∈ r.baseChange ℂ, baseChangeℂ B x y = 0 := by
  intro x hx y hy
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
  obtain ⟨t, rfl⟩ := LinearMap.mem_range.mp hy
  clear hx hy
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul c v =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂, add_zero]
      | tmul d w =>
          simp only [LinearMap.baseChange_tmul, baseChangeℂ,
            LinearMap.BilinForm.baseChange_tmul]
          rw [show B (p.subtype v) (r.subtype w) = 0 from hpr v v.2 w w.2,
            zero_smul]

omit [Module.Finite ℚ V] in
/-- If `v` pairs to zero (on the right) with all of `p`, then `1 ⊗ v` pairs to
zero with all of `p.baseChange ℂ` — the `horth` feeder for the master
separating lemma. -/
theorem forall_baseChange_pairing_one_tmul (B : LinearMap.BilinForm ℚ V)
    {p : Submodule ℚ V} {v : V} (hB : ∀ w ∈ p, B w v = 0) :
    ∀ x ∈ p.baseChange ℂ, baseChangeℂ B x ((1 : ℂ) ⊗ₜ[ℚ] v) = 0 := by
  intro x hx
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
  clear hx
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, add_zero]
  | tmul c w =>
      simp only [LinearMap.baseChange_tmul, baseChangeℂ,
        LinearMap.BilinForm.baseChange_tmul]
      rw [show B (p.subtype w) v = 0 from hB w w.2, zero_smul]

/-- Base change commutes with `⊔` of submodules (generic; verified absent
from the pinned Mathlib — upstream candidate). -/
theorem _root_.Submodule.baseChange_sup {R A M : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
    (p r : Submodule R M) :
    (p ⊔ r).baseChange A = p.baseChange A ⊔ r.baseChange A := by
  refine le_antisymm ?_ (sup_le (Submodule.baseChange_mono A le_sup_left)
    (Submodule.baseChange_mono A le_sup_right))
  intro x hx
  obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hx
  clear hx
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u₁ u₂ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | tmul c z =>
      obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.mp z.2
      have hz : (p ⊔ r).subtype z = y + w := hyw.symm
      rw [LinearMap.baseChange_tmul, hz, TensorProduct.tmul_add]
      exact Submodule.add_mem _
        (Submodule.mem_sup_left (Submodule.tmul_mem_baseChange_of_mem c hy))
        (Submodule.mem_sup_right (Submodule.tmul_mem_baseChange_of_mem c hw))

/-- The base changes of two codisjoint submodules span everything. -/
theorem _root_.Submodule.baseChange_sup_of_codisjoint {R A M : Type*}
    [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid M] [Module R M]
    {p r : Submodule R M} (h : Codisjoint p r) :
    p.baseChange A ⊔ r.baseChange A = ⊤ := by
  rw [← Submodule.baseChange_sup, codisjoint_iff.mp h, Submodule.baseChange_top]

/-- A polarization form is reflexive: `(-1)^n`-symmetry (over ℚ, weight
generic) makes vanishing symmetric. -/
theorem Polarization.isRefl {h : QHodgeStructure n V} (P : Polarization h) :
    P.form.IsRefl := by
  intro x y hxy
  have hs := P.symm x y
  rw [hxy] at hs
  rcases mul_eq_zero.mp hs.symm with h1 | h1
  · exact absurd h1 (zpow_ne_zero n (by norm_num))
  · exact h1

end BilinearToolkit

/-! ## The collapse lemmas

CHIRALITY TABLE (memo §5.5). `P.orthogonal p q p' q' (hne : (p',q') ≠ (q,p))`
kills `B_ℂ(x, y)` for `x ∈ H^{p,q}`, `y ∈ H^{p',q'}`.
* `apply_proj_right`: the fixed `x ∈ H^{a,b}` is in the FIRST slot, so the
  surviving second index is `(b, a)`.
* `apply_proj_left`: the fixed `y ∈ H^{p,q}` is in the SECOND slot; a
  first-slot piece `H^{a',b'}` survives iff `(p,q) = (b',a')`, i.e.
  `(a',b') = (q,p)`. -/

section Collapse

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- Pairing against a pure-`(a,b)` vector only sees the `(b,a)`-component. -/
theorem Polarization.apply_proj_right (P : Polarization h) {a b : ℤ}
    {x : ℂ ⊗[ℚ] V} (hx : x ∈ h.H (a, b)) (y : ℂ ⊗[ℚ] V) :
    baseChangeℂ P.form x y
      = baseChangeℂ P.form x
          ((h.isInternal.proj (b, a) y : h.H (b, a)) : ℂ ⊗[ℚ] V) := by
  classical
  have hfin : {pq : ℤ × ℤ | h.H pq ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hdecomp :
      (∑ pq ∈ insert (b, a) hfin.toFinset,
          ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V)) = y :=
    h.isInternal.sum_coe_proj y fun pq hpq =>
      Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hpq)
  conv_lhs => rw [← hdecomp]
  rw [map_sum]
  refine Finset.sum_eq_single_of_mem (b, a) (Finset.mem_insert_self _ _) ?_
  intro pq _ hne
  obtain ⟨p', q'⟩ := pq
  exact P.orthogonal a b p' q' hne x hx _ (h.isInternal.proj (p', q') y).2

/-- Mirror image: pairing INTO a pure-`(p,q)` vector only sees the
`(q,p)`-component. -/
theorem Polarization.apply_proj_left (P : Polarization h) {p q : ℤ}
    {y : ℂ ⊗[ℚ] V} (hy : y ∈ h.H (p, q)) (x : ℂ ⊗[ℚ] V) :
    baseChangeℂ P.form x y
      = baseChangeℂ P.form
          ((h.isInternal.proj (q, p) x : h.H (q, p)) : ℂ ⊗[ℚ] V) y := by
  classical
  have hfin : {pq : ℤ × ℤ | h.H pq ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hdecomp :
      (∑ pq ∈ insert (q, p) hfin.toFinset,
          ((h.isInternal.proj pq x : h.H pq) : ℂ ⊗[ℚ] V)) = x :=
    h.isInternal.sum_coe_proj x fun pq hpq =>
      Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hpq)
  conv_lhs => rw [← hdecomp]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_single_of_mem (q, p) (Finset.mem_insert_self _ _) ?_
  intro pq _ hne
  obtain ⟨a', b'⟩ := pq
  refine P.orthogonal a' b' p q (fun hc => hne ?_) _
    (h.isInternal.proj (a', b') x).2 y hy
  exact Prod.ext (congrArg Prod.snd hc).symm (congrArg Prod.fst hc).symm

end Collapse

/-! ## The bridge: Hodge–Riemann positivity separates the complex points

This is the load-bearing lemma of the module (memo §5.3–5.4): the positivity
we possess lives on complex points of the pieces, the nondegeneracy the
ℚ-side theorem needs lives on rational points of the sub. The bridge crosses
`ℚ → ℂ ⊗ ℚ` forward, decomposes there, and comes back by contradiction. -/

section Bridge

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- **The master separating lemma.** A vector of `N_ℂ` that `B_ℂ`-pairs to
zero with all of `N_ℂ` (in the second slot, matching the chirality of
Mathlib's `BilinForm.orthogonal`) is zero. -/
theorem Polarization.baseChange_separating (P : Polarization h)
    (N : SubHodge h) {z : ℂ ⊗[ℚ] V} (hz : z ∈ N.toSubmodule.baseChange ℂ)
    (horth : ∀ x ∈ N.toSubmodule.baseChange ℂ, baseChangeℂ P.form x z = 0) :
    z = 0 := by
  classical
  have hfin : {pq : ℤ × ℤ | h.H pq ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hdecomp :
      (∑ pq ∈ hfin.toFinset, ((h.isInternal.proj pq z : h.H pq) : ℂ ⊗[ℚ] V))
        = z :=
    h.isInternal.sum_coe_proj z fun pq hpq => hfin.mem_toFinset.mpr hpq
  have hpiece : ∀ pq : ℤ × ℤ,
      ((h.isInternal.proj pq z : h.H pq) : ℂ ⊗[ℚ] V) = 0 := by
    intro pq
    obtain ⟨p, q⟩ := pq
    by_cases hn : p + q = n
    · by_contra hne
      have hmemH : ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
          ∈ h.H (p, q) := (h.isInternal.proj (p, q) z).2
      have hmemN : ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
          ∈ N.toSubmodule.baseChange ℂ := N.proj_stable (p, q) z hz
      have hσH : sigmaQ V ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
          ∈ h.H (q, p) := by
        rw [← h.conj_symm p q]
        exact Submodule.mem_map_of_mem hmemH
      have hσN : sigmaQ V ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
          ∈ N.toSubmodule.baseChange ℂ := by
        obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hmemN
        exact LinearMap.mem_range.mpr
          ⟨sigmaQ ↥N.toSubmodule u, by rw [← sigmaQ_baseChange, hu]⟩
      -- collapse on the second slot (no σ-vs-projection commutation needed):
      -- `B_ℂ(σ z_pq, z) = B_ℂ(σ z_pq, π_{(p,q)} z) = B_ℂ(σ z_pq, z_pq)`.
      have h0 : baseChangeℂ P.form
          (sigmaQ V ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V))
          ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V) = 0 :=
        (P.apply_proj_right hσH z).symm.trans (horth _ hσN)
      -- flip the pairing with conjugation compatibility.
      have hflip : baseChangeℂ P.form
          ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
          (sigmaQ V ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V))
          = 0 := by
        have hc := baseChangeℂ_sigmaQ_sigmaQ P.form
          (sigmaQ V ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V))
          ((h.isInternal.proj (p, q) z : h.H (p, q)) : ℂ ⊗[ℚ] V)
        rw [sigmaQ_sigmaQ] at hc
        rw [hc, h0, map_zero]
      -- contradiction with Hodge–Riemann positivity.
      have hpos := P.positive p q hn _ hmemH hne
      rw [hflip, mul_zero, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · exact (Submodule.eq_bot_iff _).mp (h.supported (p, q) hn) _
        (h.isInternal.proj (p, q) z).2
  rw [← hdecomp]
  exact Finset.sum_eq_zero fun pq _ => hpiece pq

/-- The restriction of a polarization form to a sub-Hodge-structure is
nondegenerate — the rational-side payoff of the master separating lemma. -/
theorem Polarization.restrict_nondegenerate (P : Polarization h)
    (N : SubHodge h) : (P.form.restrict N.toSubmodule).Nondegenerate := by
  have hrefl : (P.form.restrict N.toSubmodule).IsRefl :=
    fun x y hxy => P.isRefl _ _ hxy
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hrefl).mpr ?_
  intro v hv
  have hB : ∀ w ∈ N.toSubmodule, P.form w (v : V) = 0 := fun w hw =>
    P.isRefl _ _ (hv ⟨w, hw⟩)
  have h1 : (1 : ℂ) ⊗ₜ[ℚ] (v : V) = 0 :=
    P.baseChange_separating N
      (Submodule.tmul_mem_baseChange_of_mem 1 v.2)
      (forall_baseChange_pairing_one_tmul P.form hB)
  have h2 : (v : V) = 0 := by
    rwa [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at h1
  exact Subtype.ext h2

/-- **Complementarity**: a sub-Hodge-structure and its polarization-orthogonal
complement are complementary rational subspaces. -/
theorem Polarization.isCompl_orthogonal (P : Polarization h) (N : SubHodge h) :
    IsCompl N.toSubmodule (P.form.orthogonal N.toSubmodule) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    P.isRefl (P.restrict_nondegenerate N)

end Bridge

/-! ## Restriction of a polarization to a sub-Hodge-structure -/

section Restrict

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- **The restricted polarization**: a polarization of `h` restricts to a
polarization of the induced Hodge structure on any sub-Hodge-structure. -/
def Polarization.restrict (P : Polarization h) (N : SubHodge h) :
    Polarization (h.sub N) where
  form := P.form.restrict N.toSubmodule
  symm x y := P.symm (x : V) (y : V)
  orthogonal p q p' q' hne x hx y hy := by
    rw [restrict_baseChangeℂ]
    exact P.orthogonal p q p' q' hne _ hx _ hy
  hermitian_real p q hpq x hx := by
    rw [restrict_baseChangeℂ]
    have hσ : N.toSubmodule.subtype.baseChange ℂ (sigmaQ ↥N.toSubmodule x)
        = sigmaQ V (N.toSubmodule.subtype.baseChange ℂ x) :=
      (sigmaQ_baseChange N.toSubmodule.subtype x).symm
    rw [hσ]
    exact P.hermitian_real p q hpq _ hx
  positive p q hpq x hx hxne := by
    rw [restrict_baseChangeℂ]
    have hσ : N.toSubmodule.subtype.baseChange ℂ (sigmaQ ↥N.toSubmodule x)
        = sigmaQ V (N.toSubmodule.subtype.baseChange ℂ x) :=
      (sigmaQ_baseChange N.toSubmodule.subtype x).symm
    rw [hσ]
    refine P.positive p q hpq _ hx fun hz => hxne ?_
    exact subtype_baseChange_injective _
      (show N.toSubmodule.subtype.baseChange ℂ x
          = N.toSubmodule.subtype.baseChange ℂ 0 by rw [hz, map_zero])

end Restrict

/-! ## The orthogonal complement is a sub-Hodge-structure -/

section OrthoComplement

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- ℂ-descent of the orthogonal complement: the base change of the rational
orthogonal complement is the complex orthogonal complement of the base
change. No dimension counting: `⊆` is pairing-vanishing, `⊇` uses
codisjointness of the ℚ-side complement plus the master separating lemma. -/
theorem Polarization.baseChange_orthogonal (P : Polarization h)
    (N : SubHodge h) :
    (P.form.orthogonal N.toSubmodule).baseChange ℂ
      = (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ) := by
  refine le_antisymm ?_ ?_
  · intro y hy
    exact LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx =>
      baseChangeℂ_pairing_eq_zero P.form
        (p := N.toSubmodule) (r := P.form.orthogonal N.toSubmodule)
        (fun v hv w hw => hw v hv) x hx y hy
  · intro y hy
    have hymem : y ∈ N.toSubmodule.baseChange ℂ
        ⊔ (P.form.orthogonal N.toSubmodule).baseChange ℂ := by
      rw [Submodule.baseChange_sup_of_codisjoint
        (P.isCompl_orthogonal N).codisjoint]
      exact Submodule.mem_top
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hymem
    have hworth : ∀ x ∈ N.toSubmodule.baseChange ℂ,
        baseChangeℂ P.form x w = 0 := fun x hx =>
      baseChangeℂ_pairing_eq_zero P.form
        (p := N.toSubmodule) (r := P.form.orthogonal N.toSubmodule)
        (fun v hv w' hw' => hw' v hv) x hx w hw
    have hu0 : u = 0 := by
      refine P.baseChange_separating N hu fun x hx => ?_
      have h1 : baseChangeℂ P.form x (u + w) = 0 := by
        rw [huw]
        exact hy x hx
      rw [map_add, hworth x hx, add_zero] at h1
      exact h1
    rw [← huw, hu0, zero_add]
    exact hw

/-- The complex orthogonal complement of `N_ℂ` is invariant under the Hodge
projections — pure Hodge–Riemann orthogonality, no positivity. -/
theorem Polarization.proj_mem_orthogonal (P : Polarization h)
    (N : SubHodge h) (pq : ℤ × ℤ) {y : ℂ ⊗[ℚ] V}
    (hy : y ∈ (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ)) :
    ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V)
      ∈ (baseChangeℂ P.form).orthogonal (N.toSubmodule.baseChange ℂ) := by
  obtain ⟨p, q⟩ := pq
  refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun x hx => ?_
  have h1 : baseChangeℂ P.form x
      ((h.isInternal.proj (p, q) y : h.H (p, q)) : ℂ ⊗[ℚ] V)
      = baseChangeℂ P.form
          ((h.isInternal.proj (q, p) x : h.H (q, p)) : ℂ ⊗[ℚ] V)
          ((h.isInternal.proj (p, q) y : h.H (p, q)) : ℂ ⊗[ℚ] V) :=
    P.apply_proj_left (h.isInternal.proj (p, q) y).2 x
  have h2 : baseChangeℂ P.form
      ((h.isInternal.proj (q, p) x : h.H (q, p)) : ℂ ⊗[ℚ] V) y
      = baseChangeℂ P.form
          ((h.isInternal.proj (q, p) x : h.H (q, p)) : ℂ ⊗[ℚ] V)
          ((h.isInternal.proj (p, q) y : h.H (p, q)) : ℂ ⊗[ℚ] V) :=
    P.apply_proj_right (h.isInternal.proj (q, p) x).2 y
  show baseChangeℂ P.form x
      ((h.isInternal.proj (p, q) y : h.H (p, q)) : ℂ ⊗[ℚ] V) = 0
  rw [h1, ← h2]
  exact hy _ (N.proj_stable (q, p) x hx)

/-- **The orthogonal complement of a sub-Hodge-structure is a
sub-Hodge-structure.** (Named `orthoComplement`: `Polarization.orthogonal` is
already a field of the structure.) -/
def Polarization.orthoComplement (P : Polarization h) (N : SubHodge h) :
    SubHodge h where
  toSubmodule := P.form.orthogonal N.toSubmodule
  proj_stable pq x hx := by
    rw [P.baseChange_orthogonal N] at hx ⊢
    exact P.proj_mem_orthogonal N pq hx

@[simp] theorem Polarization.orthoComplement_toSubmodule (P : Polarization h)
    (N : SubHodge h) :
    (P.orthoComplement N).toSubmodule = P.form.orthogonal N.toSubmodule := rfl

/-- The orthogonal complement is itself polarized (by the restriction of
`P`) — the engine of any future decomposition-into-simples induction. -/
def Polarization.restrictOrtho (P : Polarization h) (N : SubHodge h) :
    Polarization (h.sub (P.orthoComplement N)) :=
  P.restrict (P.orthoComplement N)

end OrthoComplement

/-! ## The splitting theorem, packaged -/

section Splitting

universe u

variable {n : ℤ} {V : Type u} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- The sum map `(h.sub N) ⊕ (h.sub N^⊥) ⟶ h`, `(x, y) ↦ x + y`, as a
morphism of Hodge structures. -/
def Polarization.sumHom (P : Polarization h) (N : SubHodge h) :
    HodgeHom ((h.sub N).prod (h.sub (P.orthoComplement N))) h :=
  (N.incl.comp ((h.sub N).fstHom (h.sub (P.orthoComplement N))))
    + ((P.orthoComplement N).incl.comp
        ((h.sub N).sndHom (h.sub (P.orthoComplement N))))

/-- The sum map is bijective: complementarity transported through
`Submodule.prodEquivOfIsCompl`. -/
theorem Polarization.sumHom_bijective (P : Polarization h) (N : SubHodge h) :
    Function.Bijective (P.sumHom N).toLinearMap := by
  have hcompl := P.isCompl_orthogonal N
  have heq : ⇑(P.sumHom N).toLinearMap
      = ⇑(Submodule.prodEquivOfIsCompl _ _ hcompl) := by
    funext z
    rw [Submodule.coe_prodEquivOfIsCompl']
    rfl
  rw [heq]
  exact (Submodule.prodEquivOfIsCompl _ _ hcompl).bijective

/-- **THE SPLITTING THEOREM.** For a polarized pure rational Hodge structure
`(h, P)` and a sub-Hodge-structure `N`, the direct sum of the induced
structures on `N` and on its polarization-orthogonal complement is
isomorphic to `h` in the abelian category `HodgeStructCat n`. -/
def Polarization.splitIso (P : Polarization h) (N : SubHodge h) :
    HodgeStructCat.of
        (↥N.toSubmodule × ↥(P.orthoComplement N).toSubmodule)
        ((h.sub N).prod (h.sub (P.orthoComplement N)))
      ≅ HodgeStructCat.of V h :=
  HodgeStructCat.isoOfBijective (P.sumHom N) (P.sumHom_bijective N)

end Splitting

/-! ## Direct sums of polarizations

Polarizable Hodge structures are closed under binary direct sums — together
with the splitting theorem, the arithmetic core of "polarizable objects form
a semisimple piece of the category". -/

section ProdPolarization

variable {n : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- The Hermitian value of a polarization is nonnegative on every complex
point of a piece (zero included). -/
theorem Polarization.hermitian_re_nonneg {h : QHodgeStructure n V}
    (P : Polarization h) (p q : ℤ) (hpq : p + q = n) {x : ℂ ⊗[ℚ] V}
    (hx : x ∈ h.H (p, q)) :
    0 ≤ (Iexp (p - q) * baseChangeℂ P.form x (sigmaQ V x)).re := by
  by_cases hx0 : x = 0
  · subst hx0
    simp only [map_zero, mul_zero, Complex.zero_re, le_refl]
  · exact le_of_lt (P.positive p q hpq x hx hx0)

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
/-- The direct sum of two rational bilinear forms on `V × W`. -/
def prodBilinForm (B : LinearMap.BilinForm ℚ V) (C : LinearMap.BilinForm ℚ W) :
    LinearMap.BilinForm ℚ (V × W) :=
  LinearMap.mk₂ ℚ (fun x y => B x.1 y.1 + C x.2 y.2)
    (fun x₁ x₂ y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
      ring)
    (fun x y₁ y₂ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring)
    (fun c x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
@[simp] theorem prodBilinForm_apply (B : LinearMap.BilinForm ℚ V)
    (C : LinearMap.BilinForm ℚ W) (x y : V × W) :
    prodBilinForm B C x y = B x.1 y.1 + C x.2 y.2 := rfl

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
/-- The base change of the direct-sum form evaluates componentwise through
the base changes of the two projections. -/
theorem prodBilinForm_baseChangeℂ (B : LinearMap.BilinForm ℚ V)
    (C : LinearMap.BilinForm ℚ W) (z w : ℂ ⊗[ℚ] (V × W)) :
    baseChangeℂ (prodBilinForm B C) z w
      = baseChangeℂ B ((LinearMap.fst ℚ V W).baseChange ℂ z)
            ((LinearMap.fst ℚ V W).baseChange ℂ w)
        + baseChangeℂ C ((LinearMap.snd ℚ V W).baseChange ℂ z)
            ((LinearMap.snd ℚ V W).baseChange ℂ w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, add_zero]
  | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, LinearMap.add_apply, hz₁, hz₂]
      ring
  | tmul c v =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, add_zero]
      | add w₁ w₂ hw₁ hw₂ =>
          simp only [map_add, hw₁, hw₂]
          ring
      | tmul d w =>
          simp only [LinearMap.baseChange_tmul, baseChangeℂ,
            LinearMap.BilinForm.baseChange_tmul, LinearMap.fst_apply,
            LinearMap.snd_apply]
          rw [show prodBilinForm B C v w = B v.1 w.1 + C v.2 w.2 from rfl,
            add_smul]

/-- **The direct sum of two polarizations** polarizes the direct sum of the
underlying Hodge structures. -/
def Polarization.prod {hM : QHodgeStructure n V} {hK : QHodgeStructure n W}
    (P : Polarization hM) (Q : Polarization hK) :
    Polarization (hM.prod hK) where
  form := prodBilinForm P.form Q.form
  symm x y := by
    show P.form x.1 y.1 + Q.form x.2 y.2
        = (-1) ^ n * (P.form y.1 x.1 + Q.form y.2 x.2)
    rw [P.symm x.1 y.1, Q.symm x.2 y.2, mul_add]
  orthogonal p q p' q' hne x hx y hy := by
    have hx1 : (LinearMap.fst ℚ V W).baseChange ℂ x ∈ hM.H (p, q) :=
      (hM.fstHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hx2 : (LinearMap.snd ℚ V W).baseChange ℂ x ∈ hK.H (p, q) :=
      (hM.sndHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hy1 : (LinearMap.fst ℚ V W).baseChange ℂ y ∈ hM.H (p', q') :=
      (hM.fstHom hK).maps_pieces (p', q') (Submodule.mem_map_of_mem hy)
    have hy2 : (LinearMap.snd ℚ V W).baseChange ℂ y ∈ hK.H (p', q') :=
      (hM.sndHom hK).maps_pieces (p', q') (Submodule.mem_map_of_mem hy)
    rw [prodBilinForm_baseChangeℂ, P.orthogonal p q p' q' hne _ hx1 _ hy1,
      Q.orthogonal p q p' q' hne _ hx2 _ hy2, add_zero]
  hermitian_real p q hpq x hx := by
    have hx1 : (LinearMap.fst ℚ V W).baseChange ℂ x ∈ hM.H (p, q) :=
      (hM.fstHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hx2 : (LinearMap.snd ℚ V W).baseChange ℂ x ∈ hK.H (p, q) :=
      (hM.sndHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hσ1 : (LinearMap.fst ℚ V W).baseChange ℂ (sigmaQ (V × W) x)
        = sigmaQ V ((LinearMap.fst ℚ V W).baseChange ℂ x) :=
      (sigmaQ_baseChange (LinearMap.fst ℚ V W) x).symm
    have hσ2 : (LinearMap.snd ℚ V W).baseChange ℂ (sigmaQ (V × W) x)
        = sigmaQ W ((LinearMap.snd ℚ V W).baseChange ℂ x) :=
      (sigmaQ_baseChange (LinearMap.snd ℚ V W) x).symm
    rw [prodBilinForm_baseChangeℂ, hσ1, hσ2, mul_add, Complex.add_im,
      P.hermitian_real p q hpq _ hx1, Q.hermitian_real p q hpq _ hx2,
      add_zero]
  positive p q hpq x hx hxne := by
    have hx1 : (LinearMap.fst ℚ V W).baseChange ℂ x ∈ hM.H (p, q) :=
      (hM.fstHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hx2 : (LinearMap.snd ℚ V W).baseChange ℂ x ∈ hK.H (p, q) :=
      (hM.sndHom hK).maps_pieces (p, q) (Submodule.mem_map_of_mem hx)
    have hσ1 : (LinearMap.fst ℚ V W).baseChange ℂ (sigmaQ (V × W) x)
        = sigmaQ V ((LinearMap.fst ℚ V W).baseChange ℂ x) :=
      (sigmaQ_baseChange (LinearMap.fst ℚ V W) x).symm
    have hσ2 : (LinearMap.snd ℚ V W).baseChange ℂ (sigmaQ (V × W) x)
        = sigmaQ W ((LinearMap.snd ℚ V W).baseChange ℂ x) :=
      (sigmaQ_baseChange (LinearMap.snd ℚ V W) x).symm
    rw [prodBilinForm_baseChangeℂ, hσ1, hσ2, mul_add, Complex.add_re]
    by_cases h1 : (LinearMap.fst ℚ V W).baseChange ℂ x = 0
    · have h2 : (LinearMap.snd ℚ V W).baseChange ℂ x ≠ 0 := by
        intro h2
        apply hxne
        have hpair : prodBaseChange V W x = 0 := by
          have hf := baseChange_fst (V := V) (W := W) x
          have hs := baseChange_snd (V := V) (W := W) x
          rw [h1] at hf
          rw [h2] at hs
          exact Prod.ext hf.symm hs.symm
        exact (prodBaseChange V W).injective
          (show prodBaseChange V W x = prodBaseChange V W 0 by
            rw [map_zero]
            exact hpair)
      have t1 := P.hermitian_re_nonneg p q hpq hx1
      have t2 := Q.positive p q hpq _ hx2 h2
      linarith
    · have t1 := P.positive p q hpq _ hx1 h1
      have t2 := Q.hermitian_re_nonneg p q hpq hx2
      linarith

end ProdPolarization

/-! ## Smoke tests -/

section Smoke

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

-- the orthogonal complement of the zero submodule is everything
example (P : Polarization h) :
    P.form.orthogonal (⊥ : Submodule ℚ V) = ⊤ :=
  LinearMap.BilinForm.orthogonal_bot

-- both worked polarizations of `Polarization.lean` feed the theorem
example (N : SubHodge (tate 0)) :
    IsCompl N.toSubmodule ((tatePolarization 0).form.orthogonal N.toSubmodule) :=
  (tatePolarization 0).isCompl_orthogonal N

example (N : SubHodge weightOne) :
    IsCompl N.toSubmodule (weightOnePolarization.form.orthogonal N.toSubmodule) :=
  weightOnePolarization.isCompl_orthogonal N

-- the direct sum of two polarized elliptic-curve structures is polarized
example : Polarization (weightOne.prod weightOne) :=
  weightOnePolarization.prod weightOnePolarization

end Smoke

end HodgePilot
