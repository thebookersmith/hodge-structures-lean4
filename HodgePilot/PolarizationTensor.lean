import HodgePilot.GeneratedSub
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Tensor and dual stability of polarizations (B8.5)

For polarized pure rational Hodge structures, tensor products and duals are
again polarized, and consequently every tensor word of a polarizable weight-0
structure is polarizable:

* `Polarization.tensor` — for polarizations `P` of `h` (weight `n` on `V`) and
  `Q` of `k` (weight `m` on `W`), the tensor form `B_P ⊗ B_Q` polarizes
  `h.tensor k`: Hodge–Riemann orthogonality holds across the convolution
  summands (`slotModule_orthogonal`), and positivity on each `(p,q)`-piece is
  proved per summand `H^{a,b}(V) ⊗ H^{c,d}(W)` by orthonormalizing the first
  factor with respect to its Hermitian form — an `InnerProductSpace.Core` on
  the piece and `stdOrthonormalBasis`, packaged in
  `exists_orthonormal_family` — which reduces the Hermitian value to a sum of
  Hermitian values of the second factor (`slotModule_hermitian`);
* `Polarization.dual` — the form `B^∨(φ, ψ) = B(β φ, β ψ)` (with
  `β = (B.toDual _).symm` for the nondegenerate polarization form) polarizes
  `h.dual`; Hodge–Riemann data transports along the piece-detection lemma
  `mem_H_of_forall_otherPieces` (a functional annihilating all pieces but one
  comes, under `B`, from the conjugate-mirror piece);
* closure of `HodgeStructCat.Polarizable` (per-object, weight 0): the unit
  (`polarizable_unit`), binary tensor products (`Polarizable.tensorObj`),
  duals (`Polarizable.dualObj`), iterated tensor powers
  (`Polarizable.tensorPow`), and all **tensor words**
  (`Polarizable.word` : `(word V (a, b)).Polarizable` for polarizable `V`) —
  discharging the per-word polarizability hypothesis of
  `ToComodFullAtPolarizableWords` (`GeneratedSub.lean`; gap B8.5 of the
  reconstruction design memo §4(c));
* `word_isSemisimpleObject` — every tensor word of a polarizable weight-0 `V`
  is a semisimple object of `HodgeStructCat 0`, via
  `HodgeStructCat.isSemisimpleObject_of_polarizable`.

## Claim discipline (standing ceilings)

Every statement here is **per-object**: polarizability and
semisimple-objectness are proved for exactly the objects quantified in each
theorem, and *no category-level semisimplicity is asserted anywhere*. No
Tannaka reconstruction, no equivalence of categories, and no fullness theorem
is proven or claimed: the staged fullness statement of `GeneratedSub.lean`
remains a named, unproven, never-used `Prop`; this module only discharges its
per-word polarizability *hypothesis*. The polarization predicates are shapes
on Hodge-structure data; **nothing here makes the Hodge conjecture
statable**. The "Mumford–Tate" definitional caveat of `MumfordTate.lean`
applies verbatim wherever that licensed name occurs in the import chain. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## The `Iexp` calculus, continued

Additivity, conjugation, and the sign-transport identity of the mod-4
coefficient `i^k`. Everything reduces through `Iexp_eq_zpow` to generic
`zpow` arithmetic in `ℂ` (never a `Complex.I`-specific `zpow` periodicity
lemma, which the pinned Mathlib does not have). -/

section IexpCalculus

theorem Iexp_add (a b : ℤ) : Iexp (a + b) = Iexp a * Iexp b := by
  rw [Iexp_eq_zpow, Iexp_eq_zpow, Iexp_eq_zpow, zpow_add₀ Complex.I_ne_zero]

theorem Iexp_conj (k : ℤ) : (starRingEnd ℂ) (Iexp k) = Iexp (-k) := by
  rw [Iexp_eq_zpow, Iexp_eq_zpow, map_zpow₀, Complex.conj_I, ← Complex.inv_I,
    inv_zpow, ← zpow_neg]

/-- The sign-transport identity behind Hermitian symmetry: for `a + b = n`,
`i^{b-a} · (-1)^n = i^{a-b}`. -/
theorem Iexp_mul_neg_one_zpow {a b n : ℤ} (h : a + b = n) :
    Iexp (b - a) * (-1 : ℂ) ^ n = Iexp (a - b) := by
  have h4 : (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by
    rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_pow_four]
  have hI2 : (-1 : ℂ) = Complex.I ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]
  rw [Iexp_eq_zpow, Iexp_eq_zpow, hI2, ← zpow_mul, ← zpow_add₀ Complex.I_ne_zero,
    show b - a + 2 * n = a - b + 4 * b by omega,
    zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, mul_one]

end IexpCalculus

/-! ## Symmetry and conjugation of complexified polarization forms -/

section SymmConj

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

omit [Module.Finite ℚ V] in
/-- The base change of a `(-1)^n`-symmetric rational bilinear form is
`(-1)^n`-symmetric. -/
theorem baseChangeℂ_comm {n : ℤ} (B : LinearMap.BilinForm ℚ V)
    (hsymm : ∀ x y, B x y = (-1 : ℚ) ^ n * B y x) (u w : ℂ ⊗[ℚ] V) :
    baseChangeℂ B u w = (-1 : ℂ) ^ n * baseChangeℂ B w u := by
  induction u using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | add u₁ u₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | tmul c v =>
      induction w using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
      | add w₁ w₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
      | tmul d y =>
          simp only [baseChangeℂ, LinearMap.BilinForm.baseChange_tmul]
          rw [hsymm v y, Rat.smul_def, Rat.smul_def]
          push_cast
          ring

/-- `(-1)^n`-symmetry of the complexified polarization form. -/
theorem Polarization.baseChange_comm {n : ℤ} {h : QHodgeStructure n V}
    (P : Polarization h) (u w : ℂ ⊗[ℚ] V) :
    baseChangeℂ P.form u w = (-1 : ℂ) ^ n * baseChangeℂ P.form w u :=
  baseChangeℂ_comm P.form P.symm u w

/-- **Hermitian symmetry of the Hermitian pairing** `i^{a-b}·B_ℂ(·, σ·)` at
any bidegree `(a, b)` on the weight antidiagonal: conjugation swaps the two
arguments. Stated for arbitrary vectors of `ℂ ⊗ V` (membership in a piece is
not needed — only the exponent bookkeeping `a + b = n` is). -/
theorem Polarization.hermitian_conj {n : ℤ} {h : QHodgeStructure n V}
    (P : Polarization h) {a b : ℤ} (hab : a + b = n) (u w : ℂ ⊗[ℚ] V) :
    (starRingEnd ℂ) (Iexp (a - b) * baseChangeℂ P.form u (sigmaQ V w))
      = Iexp (a - b) * baseChangeℂ P.form w (sigmaQ V u) := by
  have h1 : (starRingEnd ℂ) (baseChangeℂ P.form u (sigmaQ V w))
      = baseChangeℂ P.form (sigmaQ V u) w := by
    rw [← baseChangeℂ_sigmaQ_sigmaQ, sigmaQ_sigmaQ]
  rw [map_mul, Iexp_conj, neg_sub, h1, P.baseChange_comm (sigmaQ V u) w,
    ← mul_assoc, Iexp_mul_neg_one_zpow hab]

end SymmConj

/-! ## The orthonormalization device

A positive-definite Hermitian pairing on a finite-dimensional complex vector
space admits an orthonormal spanning family. This is the only place the
analytic library enters: the pairing is packaged as an
`InnerProductSpace.Core` (in Mathlib's first-slot-conjugate-linear
convention), `stdOrthonormalBasis` produces the basis, and only the plain
algebraic data — a family, its spanning property, and its Gram values —
leaves the proof. -/

section Orthonormalize

private theorem exists_orthonormal_family {F : Type*} [AddCommGroup F]
    [Module ℂ F] [Module.Finite ℂ F] (Φ : F → F → ℂ)
    (hconj : ∀ x y, (starRingEnd ℂ) (Φ y x) = Φ x y)
    (hadd : ∀ x y z, Φ (x + y) z = Φ x z + Φ y z)
    (hsmul : ∀ (x y : F) (r : ℂ), Φ (r • x) y = (starRingEnd ℂ) r * Φ x y)
    (hnonneg : ∀ x, 0 ≤ (Φ x x).re)
    (hdef : ∀ x, Φ x x = 0 → x = 0) :
    ∃ (d : ℕ) (e : Fin d → F),
      (∀ y : F, ∃ c : Fin d → ℂ, (∑ i, c i • e i) = y) ∧
        ∀ i j, Φ (e i) (e j) = if i = j then 1 else 0 := by
  classical
  letI core : InnerProductSpace.Core ℂ F :=
    { inner := Φ
      conj_inner_symm := hconj
      re_inner_nonneg := hnonneg
      add_left := hadd
      smul_left := hsmul
      definite := hdef }
  letI : NormedAddCommGroup F :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ F _ _ _ core
  letI : InnerProductSpace ℂ F := InnerProductSpace.ofCore core.toCore
  haveI : FiniteDimensional ℂ F := ‹Module.Finite ℂ F›
  let b := stdOrthonormalBasis ℂ F
  refine ⟨Module.finrank ℂ F, ⇑b, fun y => ?_, fun i j => ?_⟩
  · refine ⟨fun i => b.toBasis.repr y i, ?_⟩
    have hy := b.toBasis.sum_repr y
    simpa only [OrthonormalBasis.coe_toBasis] using hy
  · exact orthonormal_iff_ite.mp b.orthonormal i j

end Orthonormalize

/-! ## The tensor form and its base change through `tensorEquiv` -/

section TensorForm

variable {n m : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
/-- The tensor product of two rational bilinear forms, on `V ⊗[ℚ] W`
(Mathlib's `LinearMap.BilinForm.tmul`, re-exported at the house spelling). -/
noncomputable def tensorBilinForm (B : LinearMap.BilinForm ℚ V)
    (C : LinearMap.BilinForm ℚ W) : LinearMap.BilinForm ℚ (V ⊗[ℚ] W) :=
  LinearMap.BilinForm.tmul B C

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
@[simp] theorem tensorBilinForm_tmul (B : LinearMap.BilinForm ℚ V)
    (C : LinearMap.BilinForm ℚ W) (v v' : V) (w w' : W) :
    tensorBilinForm B C (v ⊗ₜ[ℚ] w) (v' ⊗ₜ[ℚ] w') = B v v' * C w w' := by
  show LinearMap.BilinForm.tensorDistrib ℚ ℚ (B ⊗ₜ[ℚ] C) (v ⊗ₜ[ℚ] w)
      (v' ⊗ₜ[ℚ] w') = B v v' * C w w'
  rw [LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

omit [Module.Finite ℚ V] [Module.Finite ℚ W] in
/-- **The product formula**: the base change of the tensor form, evaluated
through `tensorEquiv` on elementary `ℂ`-tensors, is the product of the two
base-changed factor forms. -/
theorem baseChangeℂ_tensorBilinForm_tensorEquiv (B : LinearMap.BilinForm ℚ V)
    (C : LinearMap.BilinForm ℚ W) (u u' : ℂ ⊗[ℚ] V) (v v' : ℂ ⊗[ℚ] W) :
    baseChangeℂ (tensorBilinForm B C) (tensorEquiv V W (u ⊗ₜ[ℂ] v))
        (tensorEquiv V W (u' ⊗ₜ[ℂ] v'))
      = baseChangeℂ B u u' * baseChangeℂ C v v' := by
  induction u using TensorProduct.induction_on with
  | zero =>
      simp only [TensorProduct.zero_tmul, map_zero, LinearMap.zero_apply,
        zero_mul]
  | add u₁ u₂ h₁ h₂ =>
      simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, h₁, h₂,
        add_mul]
  | tmul c x =>
      induction v using TensorProduct.induction_on with
      | zero =>
          simp only [TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply,
            mul_zero]
      | add v₁ v₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h₁,
            h₂, mul_add]
      | tmul d y =>
          induction u' using TensorProduct.induction_on with
          | zero =>
              simp only [TensorProduct.zero_tmul, map_zero, zero_mul]
          | add u₁' u₂' h₁ h₂ =>
              simp only [TensorProduct.add_tmul, map_add, h₁, h₂, add_mul]
          | tmul c' x' =>
              induction v' using TensorProduct.induction_on with
              | zero =>
                  simp only [TensorProduct.tmul_zero, map_zero, mul_zero]
              | add v₁' v₂' h₁ h₂ =>
                  simp only [TensorProduct.tmul_add, map_add, h₁, h₂, mul_add]
              | tmul d' y' =>
                  rw [tensorEquiv_tmul, tensorEquiv_tmul]
                  simp only [baseChangeℂ, LinearMap.BilinForm.baseChange_tmul,
                    tensorBilinForm_tmul]
                  rw [Rat.smul_def, Rat.smul_def, Rat.smul_def]
                  push_cast
                  ring

/-- `(-1)^{n+m}`-symmetry of the tensor form of two polarization forms. -/
theorem tensorBilinForm_comm {h : QHodgeStructure n V} {k : QHodgeStructure m W}
    (P : Polarization h) (Q : Polarization k) (x y : V ⊗[ℚ] W) :
    tensorBilinForm P.form Q.form x y
      = (-1 : ℚ) ^ (n + m) * tensorBilinForm P.form Q.form y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
  | tmul v w =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
      | add y₁ y₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, h₁, h₂, mul_add]
      | tmul v' w' =>
          rw [tensorBilinForm_tmul, tensorBilinForm_tmul, P.symm v v',
            Q.symm w w', zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)]
          ring

end TensorForm

/-! ## The convolution summands of the tensor piece

`tensorPiece h k pq` is, definitionally, the sup over all splittings
`s.1 + s.2 = pq` of the summands `slotModule h k s` — the images of
`H^{s.1}(V) ⊗ H^{s.2}(W)` under the base-change equivalence. All
Hodge–Riemann data of the tensor polarization is proved summand by
summand. -/

section Slot

variable {n m : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- One summand of the convolution defining `tensorPiece`. -/
private def slotModule (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (s : (ℤ × ℤ) × (ℤ × ℤ)) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  (LinearMap.range (TensorProduct.mapIncl (h.H s.1) (k.H s.2))).map
    (tensorEquiv V W : _ →ₗ[ℂ] _)

private theorem tensorPiece_eq_iSup (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (pq : ℤ × ℤ) :
    tensorPiece h k pq
      = ⨆ (s : (ℤ × ℤ) × (ℤ × ℤ)) (_ : s.1 + s.2 = pq), slotModule h k s :=
  rfl

/-- The bidegree swap on splitting indices, matching `map_sigma_summand`. -/
private def slotSwap (s : (ℤ × ℤ) × (ℤ × ℤ)) : (ℤ × ℤ) × (ℤ × ℤ) :=
  ((s.1.2, s.1.1), (s.2.2, s.2.1))

private theorem slotSwap_slotSwap (s : (ℤ × ℤ) × (ℤ × ℤ)) :
    slotSwap (slotSwap s) = s := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := s
  rfl

private theorem slotSwap_injective {s t : (ℤ × ℤ) × (ℤ × ℤ)}
    (hst : slotSwap s = slotSwap t) : s = t := by
  rw [← slotSwap_slotSwap s, hst, slotSwap_slotSwap]

/-- Conjugation maps a summand to its swapped summand (membership form of
`map_sigma_summand`). -/
private theorem sigmaQ_mem_slotSwap {h : QHodgeStructure n V}
    {k : QHodgeStructure m W} {s : (ℤ × ℤ) × (ℤ × ℤ)}
    {x : ℂ ⊗[ℚ] (V ⊗[ℚ] W)} (hx : x ∈ slotModule h k s) :
    sigmaQ (V ⊗[ℚ] W) x ∈ slotModule h k (slotSwap s) := by
  have h1 : (slotModule h k s).map (sigmaQ (V ⊗[ℚ] W))
      = slotModule h k (slotSwap s) := map_sigma_summand h k s
  rw [← h1]
  exact Submodule.mem_map_of_mem hx

set_option maxHeartbeats 400000 in
/-- **Cross-summand orthogonality**: the base-changed tensor form kills any
pair of summands whose indices are not conjugate-mirror to each other. -/
private theorem slotModule_orthogonal {h : QHodgeStructure n V}
    {k : QHodgeStructure m W} (P : Polarization h) (Q : Polarization k)
    {s t : (ℤ × ℤ) × (ℤ × ℤ)} (hst : t ≠ slotSwap s)
    {x y : ℂ ⊗[ℚ] (V ⊗[ℚ] W)} (hx : x ∈ slotModule h k s)
    (hy : y ∈ slotModule h k t) :
    baseChangeℂ (tensorBilinForm P.form Q.form) x y = 0 := by
  obtain ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ := s
  obtain ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ := t
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hy
  clear hx hy
  rw [TensorProduct.range_mapIncl, Submodule.map₂_eq_span_image2] at hu hu'
  induction hu using Submodule.span_induction with
  | mem z hz =>
      induction hu' using Submodule.span_induction with
      | mem z' hz' =>
          obtain ⟨a, ha, b, hb, rfl⟩ := hz
          obtain ⟨a', ha', b', hb', rfl⟩ := hz'
          simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe]
          rw [baseChangeℂ_tensorBilinForm_tensorEquiv]
          by_cases h1 : ((a₂ : ℤ), (b₂ : ℤ)) = ((b₁ : ℤ), (a₁ : ℤ))
          · -- first factors ARE mirror; second factors cannot be
            have h2 : ((c₂ : ℤ), (d₂ : ℤ)) ≠ ((d₁ : ℤ), (c₁ : ℤ)) := by
              intro h2
              exact hst (Prod.ext h1 h2)
            rw [Q.orthogonal c₁ d₁ c₂ d₂ h2 b hb b' hb', mul_zero]
          · rw [P.orthogonal a₁ b₁ a₂ b₂ h1 a ha a' ha', zero_mul]
      | zero => simp only [map_zero]
      | add z₁' z₂' _ _ ih₁ ih₂ =>
          simp only [map_add, ih₁, ih₂, add_zero]
      | smul r z' _ ih =>
          simp only [map_smul, ih, smul_zero]
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z₁ z₂ _ _ ih₁ ih₂ =>
      simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  | smul r z _ ih =>
      simp only [map_smul, LinearMap.smul_apply, ih, smul_zero]

/-- **Summand representation**: given a spanning family `e` of the first
factor piece, every element of the summand `range (mapIncl …)` is a finite
sum `∑ i, e i ⊗ w i` with all `w i` in the second factor piece. -/
private theorem slotModule_repr {h : QHodgeStructure n V}
    {k : QHodgeStructure m W} {ab cd : ℤ × ℤ} {D : ℕ}
    (e : Fin D → ↥(h.H ab))
    (hspan : ∀ y : ↥(h.H ab), ∃ c : Fin D → ℂ, (∑ i, c i • e i) = y)
    {u : (ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)}
    (hu : u ∈ LinearMap.range (TensorProduct.mapIncl (h.H ab) (k.H cd))) :
    ∃ w : Fin D → ℂ ⊗[ℚ] W, (∀ i, w i ∈ k.H cd)
      ∧ u = ∑ i, ((e i : ℂ ⊗[ℚ] V) ⊗ₜ[ℂ] w i) := by
  rw [TensorProduct.range_mapIncl, Submodule.map₂_eq_span_image2] at hu
  induction hu using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hz
      obtain ⟨c, hc⟩ := hspan ⟨a, ha⟩
      refine ⟨fun i => c i • b, fun i => Submodule.smul_mem _ _ hb, ?_⟩
      have ha' : (∑ i, c i • (e i : ℂ ⊗[ℚ] V)) = a := by
        have := congrArg Subtype.val hc
        simpa using this
      calc TensorProduct.mk ℂ (ℂ ⊗[ℚ] V) (ℂ ⊗[ℚ] W) a b
          = (∑ i, c i • (e i : ℂ ⊗[ℚ] V)) ⊗ₜ[ℂ] b := by rw [ha']; rfl
        _ = ∑ i, (c i • (e i : ℂ ⊗[ℚ] V)) ⊗ₜ[ℂ] b :=
            TensorProduct.sum_tmul _ _ _
        _ = ∑ i, ((e i : ℂ ⊗[ℚ] V) ⊗ₜ[ℂ] (c i • b)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [TensorProduct.smul_tmul]
  | zero =>
      refine ⟨0, fun i => Submodule.zero_mem _, ?_⟩
      simp only [Pi.zero_apply, TensorProduct.tmul_zero, Finset.sum_const_zero]
  | add x y hx hy ihx ihy =>
      obtain ⟨w₁, hw₁, rfl⟩ := ihx
      obtain ⟨w₂, hw₂, rfl⟩ := ihy
      refine ⟨fun i => w₁ i + w₂ i,
        fun i => Submodule.add_mem _ (hw₁ i) (hw₂ i), ?_⟩
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_add]
  | smul r z hz ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      refine ⟨fun i => r • w i, fun i => Submodule.smul_mem _ _ (hw i), ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul]

/-- **Per-summand Hermitian positivity.** On each summand of the `(p,q)`
convolution, the Hermitian value of the tensor form is real, nonnegative,
and zero only at zero: orthonormalize the first factor piece with respect to
its Hermitian pairing, expand, and reduce to Hodge–Riemann positivity of the
second factor. -/
private theorem slotModule_hermitian {h : QHodgeStructure n V}
    {k : QHodgeStructure m W} (P : Polarization h) (Q : Polarization k)
    {s : (ℤ × ℤ) × (ℤ × ℤ)} {pq : ℤ × ℤ} (hs : s.1 + s.2 = pq)
    {x : ℂ ⊗[ℚ] (V ⊗[ℚ] W)} (hx : x ∈ slotModule h k s) :
    (Iexp (pq.1 - pq.2) * baseChangeℂ (tensorBilinForm P.form Q.form) x
        (sigmaQ (V ⊗[ℚ] W) x)).im = 0
      ∧ 0 ≤ (Iexp (pq.1 - pq.2)
          * baseChangeℂ (tensorBilinForm P.form Q.form) x
              (sigmaQ (V ⊗[ℚ] W) x)).re
      ∧ ((Iexp (pq.1 - pq.2)
          * baseChangeℂ (tensorBilinForm P.form Q.form) x
              (sigmaQ (V ⊗[ℚ] W) x)).re = 0 → x = 0) := by
  classical
  obtain ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ := s
  obtain ⟨p, q⟩ := pq
  -- degenerate summands: an unsupported factor collapses the summand to ⊥
  by_cases hn₁ : a₁ + b₁ = n
  swap
  · have hxz : x = 0 := by
      have hb : slotModule h k ((a₁, b₁), (c₁, d₁)) = ⊥ := by
        unfold slotModule
        rw [show h.H ((a₁, b₁), (c₁, d₁)).1 = ⊥ from h.supported _ hn₁,
          TensorProduct.range_mapIncl, Submodule.map₂_bot_left,
          Submodule.map_bot]
      rw [hb] at hx
      exact (Submodule.mem_bot ℂ).mp hx
    subst hxz
    refine ⟨?_, ?_, fun _ => rfl⟩ <;>
      simp only [map_zero, mul_zero, Complex.zero_im, Complex.zero_re,
        le_refl]
  by_cases hn₂ : c₁ + d₁ = m
  swap
  · have hxz : x = 0 := by
      have hb : slotModule h k ((a₁, b₁), (c₁, d₁)) = ⊥ := by
        unfold slotModule
        rw [show k.H ((a₁, b₁), (c₁, d₁)).2 = ⊥ from k.supported _ hn₂,
          TensorProduct.range_mapIncl, Submodule.map₂_bot_right,
          Submodule.map_bot]
      rw [hb] at hx
      exact (Submodule.mem_bot ℂ).mp hx
    subst hxz
    refine ⟨?_, ?_, fun _ => rfl⟩ <;>
      simp only [map_zero, mul_zero, Complex.zero_im, Complex.zero_re,
        le_refl]
  -- the exponent bookkeeping
  have hp : a₁ + c₁ = p := by
    have := congrArg Prod.fst hs
    simpa [Prod.fst_add] using this
  have hq : b₁ + d₁ = q := by
    have := congrArg Prod.snd hs
    simpa [Prod.snd_add] using this
  have hsplit : p - q = (a₁ - b₁) + (c₁ - d₁) := by omega
  -- the orthonormal family of the first factor piece
  obtain ⟨D, e, hspan, horth⟩ := exists_orthonormal_family
    (Φ := fun x y : ↥(h.H (a₁, b₁)) =>
      Iexp (a₁ - b₁) * baseChangeℂ P.form (y : ℂ ⊗[ℚ] V)
        (sigmaQ V (x : ℂ ⊗[ℚ] V)))
    (fun x y => P.hermitian_conj hn₁ (x : ℂ ⊗[ℚ] V) (y : ℂ ⊗[ℚ] V))
    (fun x y z => by
      simp only [Submodule.coe_add, map_add, mul_add])
    (fun x y r => by
      simp only [SetLike.val_smul, map_smulₛₗ (sigmaQ V), map_smul,
        smul_eq_mul]
      ring)
    (fun x => P.hermitian_re_nonneg a₁ b₁ hn₁ x.2)
    (fun x hxx => by
      have hxx' : Iexp (a₁ - b₁) * baseChangeℂ P.form (x : ℂ ⊗[ℚ] V)
          (sigmaQ V (x : ℂ ⊗[ℚ] V)) = 0 := hxx
      by_contra hne
      have hpos := P.positive a₁ b₁ hn₁ (x : ℂ ⊗[ℚ] V) x.2
        (fun hz => hne (Subtype.ext hz))
      rw [hxx', Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos)
  -- representation of x as ∑ eᵢ ⊗ wᵢ
  have hx' : x ∈ (LinearMap.range
      (TensorProduct.mapIncl (h.H (a₁, b₁)) (k.H (c₁, d₁)))).map
      (tensorEquiv V W : _ →ₗ[ℂ] _) := hx
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx'
  obtain ⟨w, hw, hu_eq⟩ := slotModule_repr e hspan hu
  -- σ through the base-change equivalence, in `sigmaQ` spelling
  have hσT : ∀ (uu : ℂ ⊗[ℚ] V) (ww : ℂ ⊗[ℚ] W),
      sigmaQ (V ⊗[ℚ] W) ((tensorEquiv V W : _ →ₗ[ℂ] _) (uu ⊗ₜ[ℂ] ww))
        = (tensorEquiv V W : _ →ₗ[ℂ] _)
            ((sigmaQ V uu) ⊗ₜ[ℂ] (sigmaQ W ww)) := fun uu ww =>
    sigmaQR_tensorEquiv V W uu ww
  -- the diagonal reduction of the Hermitian value
  have hval : Iexp (p - q)
      * baseChangeℂ (tensorBilinForm P.form Q.form)
          ((tensorEquiv V W : _ →ₗ[ℂ] _) u)
          (sigmaQ (V ⊗[ℚ] W) ((tensorEquiv V W : _ →ₗ[ℂ] _) u))
      = ∑ i, Iexp (c₁ - d₁) * baseChangeℂ Q.form (w i)
          (sigmaQ W (w i)) := by
    rw [hu_eq, map_sum, map_sum (sigmaQ (V ⊗[ℚ] W))]
    simp only [hσT]
    rw [map_sum (baseChangeℂ (tensorBilinForm P.form Q.form)),
      LinearMap.sum_apply]
    simp only [map_sum]
    simp only [LinearEquiv.coe_coe]
    simp only [baseChangeℂ_tensorBilinForm_tensorEquiv]
    rw [Finset.mul_sum]
    calc ∑ i, Iexp (p - q) * ∑ j,
          baseChangeℂ P.form (e i : ℂ ⊗[ℚ] V) (sigmaQ V (e j : ℂ ⊗[ℚ] V))
            * baseChangeℂ Q.form (w i) (sigmaQ W (w j))
        = ∑ i, ∑ j, (if j = i then (1 : ℂ) else 0)
            * (Iexp (c₁ - d₁) * baseChangeℂ Q.form (w i)
                (sigmaQ W (w j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← horth j i, hsplit, Iexp_add]
          ring
      _ = ∑ i, Iexp (c₁ - d₁) * baseChangeℂ Q.form (w i)
            (sigmaQ W (w i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ite_mul, one_mul, zero_mul]
          rw [Finset.sum_ite_eq' Finset.univ i]
          simp only [Finset.mem_univ, if_true]
  -- assemble the triple
  refine ⟨?_, ?_, ?_⟩
  · rw [hval, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ =>
      Q.hermitian_real c₁ d₁ hn₂ (w i) (hw i)
  · rw [hval, Complex.re_sum]
    exact Finset.sum_nonneg fun i _ =>
      Q.hermitian_re_nonneg c₁ d₁ hn₂ (hw i)
  · intro hre
    rw [hval, Complex.re_sum] at hre
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Q.hermitian_re_nonneg c₁ d₁ hn₂ (hw i))).mp hre
    have hwz : ∀ i, w i = 0 := by
      intro i
      by_contra hne
      have hpos := Q.positive c₁ d₁ hn₂ (w i) (hw i) hne
      rw [hz i (Finset.mem_univ i)] at hpos
      exact lt_irrefl 0 hpos
    have hu0 : u = 0 := by
      rw [hu_eq]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hwz i, TensorProduct.tmul_zero]
    rw [hu0, map_zero]

end Slot

/-! ## The master Hermitian lemma on a tensor piece, and the tensor
polarization -/

section TensorPolarization

variable {n m : ℤ} {V W : Type*}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  {h : QHodgeStructure n V} {k : QHodgeStructure m W}

/-- **The master Hermitian lemma**: on the whole `(p,q)`-piece of the tensor
structure, the Hermitian value of the tensor form is real, nonnegative, and
zero only at zero. Decompose along the convolution summands
(`mem_iSup_iff_exists_finsupp`); cross terms die by
`slotModule_orthogonal`, the diagonal is `slotModule_hermitian`. -/
private theorem tensorPiece_hermitian (P : Polarization h) (Q : Polarization k)
    (p q : ℤ) {x : ℂ ⊗[ℚ] (V ⊗[ℚ] W)} (hx : x ∈ tensorPiece h k (p, q)) :
    (Iexp (p - q) * baseChangeℂ (tensorBilinForm P.form Q.form) x
        (sigmaQ (V ⊗[ℚ] W) x)).im = 0
      ∧ 0 ≤ (Iexp (p - q)
          * baseChangeℂ (tensorBilinForm P.form Q.form) x
              (sigmaQ (V ⊗[ℚ] W) x)).re
      ∧ ((Iexp (p - q)
          * baseChangeℂ (tensorBilinForm P.form Q.form) x
              (sigmaQ (V ⊗[ℚ] W) x)).re = 0 → x = 0) := by
  classical
  have hx' : x ∈ ⨆ (s : (ℤ × ℤ) × (ℤ × ℤ)) (_ : s.1 + s.2 = (p, q)),
      slotModule h k s := hx
  obtain ⟨f, hf, hsum⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp _ x).mp hx'
  have hsum' : (∑ s ∈ f.support, f s) = x := hsum
  have hfs : ∀ s : (ℤ × ℤ) × (ℤ × ℤ), s.1 + s.2 = (p, q) →
      f s ∈ slotModule h k s := by
    intro s hc
    have := hf s
    rwa [iSup_pos hc] at this
  have hfz : ∀ s : (ℤ × ℤ) × (ℤ × ℤ), s.1 + s.2 ≠ (p, q) → f s = 0 := by
    intro s hc
    have := hf s
    rw [iSup_neg hc] at this
    exact (Submodule.mem_bot ℂ).mp this
  -- diagonal reduction of the pairing (two deterministic expansions)
  have key : ∀ y, baseChangeℂ (tensorBilinForm P.form Q.form) x y
      = ∑ t ∈ f.support,
          baseChangeℂ (tensorBilinForm P.form Q.form) (f t) y := by
    intro y
    conv_lhs => rw [← hsum']
    rw [map_sum, LinearMap.sum_apply]
  have hσx : sigmaQ (V ⊗[ℚ] W) x
      = ∑ s ∈ f.support, sigmaQ (V ⊗[ℚ] W) (f s) := by
    conv_lhs => rw [← hsum']
    rw [map_sum]
  have hBval : baseChangeℂ (tensorBilinForm P.form Q.form) x
      (sigmaQ (V ⊗[ℚ] W) x)
      = ∑ t ∈ f.support, baseChangeℂ (tensorBilinForm P.form Q.form) (f t)
          (sigmaQ (V ⊗[ℚ] W) (f t)) := by
    rw [key]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hσx, map_sum]
    refine Finset.sum_eq_single_of_mem t ht fun u hu hut => ?_
    by_cases hcu : u.1 + u.2 = (p, q)
    · by_cases hct : t.1 + t.2 = (p, q)
      · refine slotModule_orthogonal P Q ?_ (hfs t hct)
          (sigmaQ_mem_slotSwap (hfs u hcu))
        intro heq
        exact hut (slotSwap_injective heq)
      · rw [hfz t hct, map_zero, LinearMap.zero_apply]
    · rw [hfz u hcu, map_zero, map_zero]
  have hVAL : Iexp (p - q) * baseChangeℂ (tensorBilinForm P.form Q.form) x
      (sigmaQ (V ⊗[ℚ] W) x)
      = ∑ s ∈ f.support, Iexp (p - q)
          * baseChangeℂ (tensorBilinForm P.form Q.form) (f s)
              (sigmaQ (V ⊗[ℚ] W) (f s)) := by
    rw [hBval, Finset.mul_sum]
  have hterm : ∀ s ∈ f.support,
      (Iexp (p - q) * baseChangeℂ (tensorBilinForm P.form Q.form) (f s)
          (sigmaQ (V ⊗[ℚ] W) (f s))).im = 0
        ∧ 0 ≤ (Iexp (p - q)
            * baseChangeℂ (tensorBilinForm P.form Q.form) (f s)
                (sigmaQ (V ⊗[ℚ] W) (f s))).re
        ∧ ((Iexp (p - q)
            * baseChangeℂ (tensorBilinForm P.form Q.form) (f s)
                (sigmaQ (V ⊗[ℚ] W) (f s))).re = 0 → f s = 0) := by
    intro s _
    by_cases hcs : s.1 + s.2 = (p, q)
    · exact slotModule_hermitian P Q hcs (hfs s hcs)
    · rw [hfz s hcs]
      refine ⟨?_, ?_, fun _ => rfl⟩ <;>
        simp only [map_zero, mul_zero, Complex.zero_im, Complex.zero_re,
          le_refl]
  refine ⟨?_, ?_, ?_⟩
  · rw [hVAL, Complex.im_sum]
    exact Finset.sum_eq_zero fun s hs => (hterm s hs).1
  · rw [hVAL, Complex.re_sum]
    exact Finset.sum_nonneg fun s hs => (hterm s hs).2.1
  · intro hre
    rw [hVAL, Complex.re_sum] at hre
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s hs => (hterm s hs).2.1)).mp hre
    rw [← hsum']
    exact Finset.sum_eq_zero fun s hs => (hterm s hs).2.2 (hz s hs)

/-- **Tensor stability of polarizations** (unit B8.5, T1): the tensor form
`B_P ⊗ B_Q` of two polarizations polarizes the tensor product Hodge
structure. Orthogonality across the convolution summands is
`slotModule_orthogonal`; positivity is the master Hermitian lemma. -/
noncomputable def Polarization.tensor (P : Polarization h) (Q : Polarization k) :
    Polarization (h.tensor k) where
  form := tensorBilinForm P.form Q.form
  symm := tensorBilinForm_comm P Q
  orthogonal := by
    intro p q p' q' hne x hx y hy
    have hx' : x ∈ ⨆ (s : (ℤ × ℤ) × (ℤ × ℤ)) (_ : s.1 + s.2 = (p, q)),
        slotModule h k s := hx
    have hy' : y ∈ ⨆ (t : (ℤ × ℤ) × (ℤ × ℤ)) (_ : t.1 + t.2 = (p', q')),
        slotModule h k t := hy
    clear hx hy
    refine Submodule.iSup_induction _
      (motive := fun z =>
        baseChangeℂ (tensorBilinForm P.form Q.form) z y = 0)
      hx' ?_ ?_ ?_
    · intro s x₀ hx₀
      by_cases hcs : s.1 + s.2 = (p, q)
      · rw [iSup_pos hcs] at hx₀
        refine Submodule.iSup_induction _
          (motive := fun z =>
            baseChangeℂ (tensorBilinForm P.form Q.form) x₀ z = 0)
          hy' ?_ ?_ ?_
        · intro t y₀ hy₀
          by_cases hct : t.1 + t.2 = (p', q')
          · rw [iSup_pos hct] at hy₀
            refine slotModule_orthogonal P Q ?_ hx₀ hy₀
            intro heq
            apply hne
            have hsw : (slotSwap s).1 + (slotSwap s).2 = (q, p) := by
              obtain ⟨⟨sa, sb⟩, ⟨sc, sd⟩⟩ := s
              have h1 : sa + sc = p := by
                have := congrArg Prod.fst hcs
                simpa [Prod.fst_add] using this
              have h2 : sb + sd = q := by
                have := congrArg Prod.snd hcs
                simpa [Prod.snd_add] using this
              simp only [slotSwap, Prod.mk_add_mk, Prod.mk.injEq]
              omega
            rw [← hct, heq, hsw]
          · rw [iSup_neg hct] at hy₀
            rw [(Submodule.mem_bot ℂ).mp hy₀, map_zero]
        · rw [map_zero]
        · intro y₁ y₂ ih₁ ih₂
          rw [map_add, ih₁, ih₂, add_zero]
      · rw [iSup_neg hcs] at hx₀
        rw [(Submodule.mem_bot ℂ).mp hx₀, map_zero, LinearMap.zero_apply]
    · rw [map_zero, LinearMap.zero_apply]
    · intro x₁ x₂ ih₁ ih₂
      rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
  hermitian_real := fun p q _ x hx => (tensorPiece_hermitian P Q p q hx).1
  positive := by
    intro p q _ x hx hne
    obtain ⟨-, hre, hdef⟩ := tensorPiece_hermitian P Q p q hx
    exact hre.lt_of_ne fun heq => hne (hdef heq.symm)

end TensorPolarization

/-! ## Dual stability

The polarization form is nondegenerate (`Polarization.nondegenerate`, via the
master separating lemma at the full sub-Hodge-structure), so it induces
`β = (B.toDual _).symm : V^* ≃ V`. The dual form `B^∨(φ, ψ) = B(β φ, β ψ)`
polarizes `h.dual`: through the base-change identities
`dualForm_baseChangeℂ` and `dualEquiv_toDualEquiv`, every Hodge–Riemann
datum transports along the piece-detection lemma
`mem_H_of_forall_otherPieces`. -/

section DualPolarization

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {h : QHodgeStructure n V}

/-- **The polarization form is nondegenerate**: Hodge–Riemann positivity
separates rational points (the `⊤` instance of the master separating
lemma). -/
theorem Polarization.nondegenerate (P : Polarization h) :
    P.form.Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft P.isRefl).mpr ?_
  intro v hv
  have hflip : ∀ w ∈ (⊤ : Submodule ℚ V), P.form w v = 0 := fun w _ =>
    P.isRefl v w (hv w)
  have h1 : (1 : ℂ) ⊗ₜ[ℚ] v = 0 := by
    refine P.baseChange_separating (SubHodge.top h) ?_
      (forall_baseChange_pairing_one_tmul P.form hflip)
    rw [SubHodge.top_toSubmodule, Submodule.baseChange_top]
    exact Submodule.mem_top
  rwa [Module.FaithfullyFlat.one_tmul_eq_zero_iff] at h1

/-- The isomorphism `B̃ : V ≃ V^*` induced by the (nondegenerate)
polarization form. -/
noncomputable def Polarization.toDualEquiv (P : Polarization h) :
    V ≃ₗ[ℚ] Module.Dual ℚ V :=
  LinearMap.BilinForm.toDual P.form P.nondegenerate

/-- The inverse `β = B̃⁻¹ : V^* → V`, as a linear map (base-change-ready). -/
noncomputable def Polarization.fromDual (P : Polarization h) :
    Module.Dual ℚ V →ₗ[ℚ] V :=
  (P.toDualEquiv.symm : Module.Dual ℚ V →ₗ[ℚ] V)

/-- **The dual polarization form** `B^∨(φ, ψ) = B(β φ, β ψ)` on `V^*`. -/
noncomputable def Polarization.dualForm (P : Polarization h) :
    LinearMap.BilinForm ℚ (Module.Dual ℚ V) :=
  LinearMap.mk₂ ℚ (fun φ ψ => P.form (P.fromDual φ) (P.fromDual ψ))
    (fun φ₁ φ₂ ψ => by simp only [map_add, LinearMap.add_apply])
    (fun c φ ψ => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
    (fun φ ψ₁ ψ₂ => by simp only [map_add])
    (fun c φ ψ => by simp only [map_smul, smul_eq_mul])

@[simp] theorem Polarization.dualForm_apply (P : Polarization h)
    (φ ψ : Module.Dual ℚ V) :
    P.dualForm φ ψ = P.form (P.fromDual φ) (P.fromDual ψ) := rfl

/-- Base change of the dual form: evaluation through the base change of
`β`. -/
theorem Polarization.dualForm_baseChangeℂ (P : Polarization h)
    (Φ Ψ : ℂ ⊗[ℚ] Module.Dual ℚ V) :
    baseChangeℂ P.dualForm Φ Ψ
      = baseChangeℂ P.form (P.fromDual.baseChange ℂ Φ)
          (P.fromDual.baseChange ℂ Ψ) := by
  induction Φ using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add Φ₁ Φ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c f =>
      induction Ψ using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add Ψ₁ Ψ₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul d g =>
          simp only [LinearMap.baseChange_tmul, baseChangeℂ,
            LinearMap.BilinForm.baseChange_tmul, dualForm_apply]

/-- The base-change bridge `dualEquiv` evaluates as the polarization pairing
against `β`: `(dualEquiv Ψ) z = B_ℂ(β_ℂ Ψ, z)`. -/
theorem Polarization.dualEquiv_toDualEquiv (P : Polarization h)
    (Ψ : ℂ ⊗[ℚ] Module.Dual ℚ V) (z : ℂ ⊗[ℚ] V) :
    dualEquiv V Ψ z
      = baseChangeℂ P.form (P.fromDual.baseChange ℂ Ψ) z := by
  induction Ψ using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add Ψ₁ Ψ₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul c f =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul d v =>
          rw [dualEquiv_tmul, LinearMap.baseChange_tmul]
          simp only [baseChangeℂ, LinearMap.BilinForm.baseChange_tmul]
          have hfv : P.form (P.fromDual f) v = f v := by
            have h1 : P.toDualEquiv (P.toDualEquiv.symm f) = f :=
              P.toDualEquiv.apply_symm_apply f
            calc P.form (P.fromDual f) v
                = (P.toDualEquiv (P.toDualEquiv.symm f)) v := rfl
              _ = f v := by rw [h1]
          rw [hfv, Rat.smul_def]
          ring

/-- **Piece detection**: a vector pairing to zero with all of
`otherPieces (a, b)` lies in the single piece `H^{b,a}` (the conjugate-mirror
of the omitted index). This is the σ-collapse-positivity argument of the
master separating lemma, run against one omitted piece. -/
theorem Polarization.mem_H_of_forall_otherPieces (P : Polarization h)
    {a b : ℤ} {y : ℂ ⊗[ℚ] V}
    (hy : ∀ z ∈ otherPieces h (a, b), baseChangeℂ P.form y z = 0) :
    y ∈ h.H (b, a) := by
  classical
  have hfin : {pq : ℤ × ℤ | h.H pq ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep h.isInternal.submodule_iSupIndep
  have hdecomp :
      (∑ pq ∈ hfin.toFinset, ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V))
        = y :=
    h.isInternal.sum_coe_proj y fun pq hpq => hfin.mem_toFinset.mpr hpq
  have hpiece : ∀ pq : ℤ × ℤ, pq ≠ (b, a) →
      ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V) = 0 := by
    intro pq hne
    obtain ⟨p', q'⟩ := pq
    by_cases hn' : p' + q' = n
    · by_contra hne0
      have hmemH : ((h.isInternal.proj (p', q') y : h.H (p', q')) : ℂ ⊗[ℚ] V)
          ∈ h.H (p', q') := (h.isInternal.proj (p', q') y).2
      have hσ : sigmaQ V
          ((h.isInternal.proj (p', q') y : h.H (p', q')) : ℂ ⊗[ℚ] V)
          ∈ h.H (q', p') := by
        rw [← h.conj_symm p' q']
        exact Submodule.mem_map_of_mem hmemH
      have hswne : ((q' : ℤ), (p' : ℤ)) ≠ (a, b) := by
        intro heq
        rw [Prod.mk.injEq] at heq
        exact hne (Prod.ext heq.2 heq.1)
      have h0 : baseChangeℂ P.form y (sigmaQ V
          ((h.isInternal.proj (p', q') y : h.H (p', q')) : ℂ ⊗[ℚ] V)) = 0 :=
        hy _ (H_le_otherPieces h hswne hσ)
      have h1 := P.apply_proj_left hσ y
      have h2 : baseChangeℂ P.form
          ((h.isInternal.proj (p', q') y : h.H (p', q')) : ℂ ⊗[ℚ] V)
          (sigmaQ V
            ((h.isInternal.proj (p', q') y : h.H (p', q')) : ℂ ⊗[ℚ] V))
          = 0 := by
        rw [← h1]
        exact h0
      have hpos := P.positive p' q' hn' _ hmemH hne0
      rw [h2, mul_zero, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · exact (Submodule.eq_bot_iff _).mp (h.supported (p', q') hn') _
        (h.isInternal.proj (p', q') y).2
  have hsingle :
      (∑ pq ∈ hfin.toFinset, ((h.isInternal.proj pq y : h.H pq) : ℂ ⊗[ℚ] V))
        = ((h.isInternal.proj (b, a) y : h.H (b, a)) : ℂ ⊗[ℚ] V) := by
    refine Finset.sum_eq_single (b, a) (fun pq _ hne => hpiece pq hne)
      fun hnm => ?_
    have hbot : h.H (b, a) = ⊥ :=
      of_not_not fun hne => hnm (hfin.mem_toFinset.mpr hne)
    exact (Submodule.eq_bot_iff _).mp hbot _ (h.isInternal.proj (b, a) y).2
  have hy_eq : y = ((h.isInternal.proj (b, a) y : h.H (b, a)) : ℂ ⊗[ℚ] V) :=
    hdecomp.symm.trans hsingle
  rw [hy_eq]
  exact (h.isInternal.proj (b, a) y).2

/-- Membership transport for the dual pieces: `β_ℂ` carries the dual
`(r,s)`-piece into `H^{-s,-r}(V)`. -/
theorem Polarization.dualPiece_baseChange_mem (P : Polarization h) {r s : ℤ}
    {Ψ : ℂ ⊗[ℚ] Module.Dual ℚ V} (hΨ : Ψ ∈ dualPiece h (r, s)) :
    P.fromDual.baseChange ℂ Ψ ∈ h.H (-s, -r) := by
  rw [dualPiece_def] at hΨ
  obtain ⟨Φ₀, hΦ₀, rfl⟩ := Submodule.mem_map.mp hΨ
  refine P.mem_H_of_forall_otherPieces ?_
  intro z hz
  rw [← P.dualEquiv_toDualEquiv]
  have hΦ : dualEquiv V (((dualEquiv V).symm : _ →ₗ[ℂ] _) Φ₀) = Φ₀ := by
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hΦ]
  have hΦ₀' : Φ₀ ∈ (otherPieces h (-r, -s)).dualAnnihilator := hΦ₀
  exact (Submodule.mem_dualAnnihilator Φ₀).mp hΦ₀' z hz

/-- `B̃_ℂ` is a left inverse of `β_ℂ`. -/
private theorem toDual_baseChange_fromDual (P : Polarization h)
    (Ψ : ℂ ⊗[ℚ] Module.Dual ℚ V) :
    (P.toDualEquiv : V →ₗ[ℚ] Module.Dual ℚ V).baseChange ℂ
        (P.fromDual.baseChange ℂ Ψ) = Ψ := by
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have hcomp : (P.toDualEquiv : V →ₗ[ℚ] Module.Dual ℚ V) ∘ₗ P.fromDual
      = LinearMap.id := by
    refine LinearMap.ext fun φ => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    exact P.toDualEquiv.apply_symm_apply φ
  rw [hcomp, LinearMap.baseChange_id, LinearMap.id_apply]

/-- **Dual stability of polarizations** (unit B8.5, T2): the form
`B^∨(φ, ψ) = B(β φ, β ψ)` polarizes the dual Hodge structure. -/
noncomputable def Polarization.dual (P : Polarization h) :
    Polarization h.dual where
  form := P.dualForm
  symm := by
    intro φ ψ
    rw [dualForm_apply, dualForm_apply, P.symm]
    congr 1
    rw [zpow_neg]
    have h1 : ((-1 : ℚ) ^ n) * ((-1 : ℚ) ^ n) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
        show n + n = 2 * n by ring, zpow_mul,
        show ((-1 : ℚ)) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    exact (inv_eq_of_mul_eq_one_right h1).symm
  orthogonal := by
    intro r s r' s' hne Φ hΦ Ψ hΨ
    have h1 := P.dualPiece_baseChange_mem hΦ
    have h2 := P.dualPiece_baseChange_mem hΨ
    rw [P.dualForm_baseChangeℂ]
    refine P.orthogonal (-s) (-r) (-s') (-r') ?_ _ h1 _ h2
    intro heq
    rw [Prod.mk.injEq] at heq
    apply hne
    rw [Prod.mk.injEq]
    exact ⟨by omega, by omega⟩
  hermitian_real := by
    intro r s hrs Φ hΦ
    have h1 := P.dualPiece_baseChange_mem hΦ
    rw [P.dualForm_baseChangeℂ, ← sigmaQ_baseChange,
      show r - s = -s - -r by ring]
    exact P.hermitian_real (-s) (-r) (by omega) _ h1
  positive := by
    intro r s hrs Φ hΦ hne
    have h1 := P.dualPiece_baseChange_mem hΦ
    rw [P.dualForm_baseChangeℂ, ← sigmaQ_baseChange,
      show r - s = -s - -r by ring]
    refine P.positive (-s) (-r) (by omega) _ h1 ?_
    intro h0
    apply hne
    calc Φ = (P.toDualEquiv : V →ₗ[ℚ] Module.Dual ℚ V).baseChange ℂ
          (P.fromDual.baseChange ℂ Φ) := (toDual_baseChange_fromDual P Φ).symm
      _ = 0 := by rw [h0, map_zero]

end DualPolarization

/-! ## Word closure at weight 0 (the B8.5 payoff)

Per-object polarizability closure for the weight-0 category: unit, binary
tensor products, duals, iterated tensor powers, and all tensor words. The
final statements discharge — for any polarizable `V` — exactly the per-word
hypothesis `∀ p : ℕ × ℕ, (word V p).Polarizable` of the staged fullness
`Prop` of `GeneratedSub.lean` (which remains unproven and unclaimed), and
give per-word semisimple-objectness. No category-level statement is made. -/

section WordPolarizable

open CategoryTheory MonoidalCategory

/-- Transport of a polarization along an equality of weights (the data is
unchanged; `weightCast` only re-indexes the `supported` proof). -/
def Polarization.weightCast {n n' : ℤ} {V : Type*} [AddCommGroup V]
    [Module ℚ V] [Module.Finite ℚ V] {h : QHodgeStructure n V}
    (P : Polarization h) (e : n = n') : Polarization (h.weightCast e) := by
  subst e
  exact P

/-- The unit object of the weight-0 category is polarizable (by the Tate
polarization of `ℚ(0)`). -/
theorem HodgeStructCat.polarizable_unit :
    (𝟙_ (HodgeStructCat.{0} 0)).Polarizable :=
  ⟨(tatePolarization 0).weightCast (by norm_num)⟩

/-- Polarizability is closed under the weight-0 tensor product. -/
theorem HodgeStructCat.Polarizable.tensorObj {X Y : HodgeStructCat.{0} 0}
    (hX : X.Polarizable) (hY : Y.Polarizable) : (X ⊗ Y).Polarizable := by
  obtain ⟨P⟩ := hX
  obtain ⟨Q⟩ := hY
  exact ⟨(P.tensor Q).weightCast (zero_add 0)⟩

/-- Polarizability is closed under the weight-0 dual. -/
theorem HodgeStructCat.Polarizable.dualObj {X : HodgeStructCat.{0} 0}
    (hX : X.Polarizable) : (HodgeStructCat.dualObj X).Polarizable := by
  obtain ⟨P⟩ := hX
  exact ⟨P.dual.weightCast neg_zero⟩

/-- Polarizability is closed under iterated tensor powers. -/
theorem HodgeStructCat.Polarizable.tensorPow {X : HodgeStructCat.{0} 0}
    (hX : X.Polarizable) (a : ℕ) : (tensorPow X a).Polarizable := by
  induction a with
  | zero => exact HodgeStructCat.polarizable_unit
  | succ a ih => exact ih.tensorObj hX

/-- **Every tensor word of a polarizable weight-0 Hodge structure is
polarizable** — tensor and dual stability of polarizations, applied to
`word V (a, b) = V^{⊗a} ⊗ (V^∨)^{⊗b}`. -/
theorem HodgeStructCat.Polarizable.word {V : HodgeStructCat.{0} 0}
    (hV : V.Polarizable) (p : ℕ × ℕ) : (word V p).Polarizable :=
  (hV.tensorPow p.1).tensorObj ((hV.dualObj).tensorPow p.2)

/-- The per-word polarizability hypothesis of the staged fullness `Prop`
`ToComodFullAtPolarizableWords` of `GeneratedSub.lean`, discharged for every
polarizable `V`. (The fullness `Prop` itself remains unproven and is not
claimed.) -/
theorem forall_word_polarizable (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) : ∀ p : ℕ × ℕ, (word V p).Polarizable :=
  fun p => hV.word p

/-- **Every tensor word of a polarizable weight-0 Hodge structure is a
semisimple object** of `HodgeStructCat 0` (per-object statement; no
category-level semisimplicity is asserted). -/
theorem word_isSemisimpleObject (V : HodgeStructCat.{0} 0)
    (hV : V.Polarizable) (p : ℕ × ℕ) : IsSemisimpleObject (word V p) :=
  HodgeStructCat.isSemisimpleObject_of_polarizable (hV.word p)

/-! ### Smoke tests -/

-- the unit object generates polarizable (hence semisimple) words
example (p : ℕ × ℕ) : (word (𝟙_ (HodgeStructCat.{0} 0)) p).Polarizable :=
  HodgeStructCat.polarizable_unit.word p

example (p : ℕ × ℕ) :
    IsSemisimpleObject (word (𝟙_ (HodgeStructCat.{0} 0)) p) :=
  word_isSemisimpleObject _ HodgeStructCat.polarizable_unit p

-- the two worked polarizations of `Polarization.lean` feed the machine:
-- tensor and dual of the weight-one elliptic-curve polarization
example : Polarization (weightOne.tensor weightOne) :=
  weightOnePolarization.tensor weightOnePolarization

example : Polarization weightOne.dual := weightOnePolarization.dual

end WordPolarizable

end HodgePilot
