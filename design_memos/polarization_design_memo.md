# Design Memo: Polarizations of Pure Rational Hodge Structures in Lean 4

Target library: `C:/Users/Booker/Desktop/hodge/hodge_pilot` (HodgePilot).
Mathlib: `leanprover/lean4:v4.31.0`, package under `.lake/packages/mathlib`.
All API names below were verified by Grep/Read against that source tree; file paths are given.

---

## 1. Decision summary

Represent a polarization as a **rational bilinear form** `B : LinearMap.BilinForm ℚ V`
(i.e. `V →ₗ[ℚ] V →ₗ[ℚ] ℚ`) together with three fields:
(i) a **`(-1)^n`-symmetry** stated on `ℚ` directly (no complexification needed);
(ii) **Hodge–Riemann orthogonality**, stated as `B_ℂ` vanishing on `H^{p,q} × H^{p',q'}`
whenever `(p',q') ≠ (q,p)`; and
(iii) **positivity**, stated as a strict inequality on the **real part** of the complex number
`i^{p-q} · B_ℂ(x, σ x)` for `0 ≠ x ∈ H^{p,q}`, packaged through a proof that this number is real.
The complexification `B_ℂ` is obtained by the *already-existing* `LinearMap.BilinForm.baseChange ℂ B`,
which has exactly the target type `(ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ`. We do **not** build a
bespoke sesquilinear/Hermitian `PosDef` class: Mathlib has no positive-definite sesquilinear-form
abstraction, and the associated Hermitian form `h(x,y) = i^{p-q} B_ℂ(x, σ y)` is not a
Mathlib-native `sesquilinear` object either, so wrapping it buys nothing and costs a semilinearity
bookkeeping layer. Positivity as `0 < Complex.re (...)` with a `Complex.im (...) = 0` companion is the
lightest correct statement and reuses `ratCast_re`/`ratCast_im` (both `rfl`) on the worked examples.

The one genuinely load-bearing choice is **how to write `i^{p-q}`**: Mathlib has *no* `zpow` lemmas
for `Complex.I` (only `ℕ`-power lemmas: `I_sq`, `I_pow_four`, `I_pow_eq_pow_mod`). The memo
recommends storing the exponent as a hypothesis-driven `ℕ` via `(p - q).toNat` **or** folding the
`i^{p-q}` factor into the Hermitian-form field so it never appears as a standalone `zpow`. See §3.

---

## 2. Verified API inventory

### 2.1 Bilinear forms (namespace is `LinearMap`, not the old top-level `BilinForm`)

- `LinearMap.BilinMap R M Nₗ := M →ₗ[R] M →ₗ[R] Nₗ`
  — `Mathlib/LinearAlgebra/BilinearMap.lean:525`.
- `LinearMap.BilinForm R M := LinearMap.BilinMap R M R`  (so `= M →ₗ[R] M →ₗ[R] R`)
  — `Mathlib/LinearAlgebra/BilinearMap.lean:529`.
- `export LinearMap (BilinForm)` and `open LinearMap (BilinForm)` at
  `Mathlib/LinearAlgebra/BilinearForm/Basic.lean:49-51`, so the bare name `BilinForm` resolves once
  that file (transitively) is imported. Prefer the qualified `LinearMap.BilinForm` in declarations.

### 2.2 Base change (the complexification) — VERIFIED, exact target type

`Mathlib/LinearAlgebra/BilinearForm/TensorProduct.lean`:

- `LinearMap.BilinForm.baseChange (A) (B : BilinForm R M₂) : BilinForm A (A ⊗[R] M₂)`  — line 136.
  With `R := ℚ`, `A := ℂ`, `M₂ := V`, this is precisely
  `B.baseChange ℂ : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ`. **This is the complexification asked for.**
- `LinearMap.BilinForm.baseChange_tmul` — line 139:
  `B₂.baseChange A (a ⊗ₜ m₂) (a' ⊗ₜ m₂') = (B₂ m₂ m₂') • (a * a')`.
  Here `(B₂ m₂ m₂' : R) • (a*a' : A)` — a **restriction-of-scalars smul** of a ring element of `A`.
- `LinearMap.BilinForm.IsSymm.baseChange (A) (hB₂ : B₂.IsSymm) : (B₂.baseChange A).IsSymm` — line 153.
- Also present at the `BilinMap` level: `BilinMap.baseChange` (line 87), `baseChange_tmul` (line 91),
  `baseChange_isSymm` (line 96).

Instance note: `baseChange` needs `[CommSemiring R] [CommSemiring A] [Algebra R A]` plus scalar-tower
instances, all automatic for `ℚ → ℂ`. `V` needs only `[AddCommGroup V] [Module ℚ V]` — **no finiteness
or freeness** for `baseChange` itself (the `tensorDistribEquiv` at line 174 needs `Module.Free/Finite`,
but we do not use the equiv). Good: matches the `QHodgeStructure` hypotheses.

### 2.3 Symmetry predicates

- `LinearMap.BilinForm.IsSymm` (structure, field `.eq : ∀ x y, B x y = B y x` up to `I`) —
  `Mathlib/LinearAlgebra/BilinearForm/Properties.lean:88`.
- Sesquilinear `LinearMap.IsSymm` for `M →ₛₗ[I] M →ₗ[R] R` with field
  `eq : ∀ x y, I (B x y) = B y x` — `Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean:193`;
  `isSymm_def` at 196, `isSymm_iff_eq_flip` at 226. This is the **Hermitian-symmetry** notion, but it
  is a bare `Prop` with **no positivity companion**. There is `IsRefl` (line 144) and no `PosDef` for
  sesquilinear forms anywhere under `LinearAlgebra/SesquilinearForm/`.
- For `(-1)^n`-symmetry we will **not** use a Mathlib predicate; we state it inline as
  `∀ x y, B x y = (-1)^n * B y x` on `ℚ` (see skeleton). `(-1 : ℚ)^n` with `n : ℤ` is `zpow`, which on
  `ℚˣ`/`ℚ` is fine and has `Even`/`Odd` and `neg_one_zpow` support.

### 2.4 Complex-number lemmas (positivity plumbing) — all in `Mathlib/Data/Complex/Basic.lean`

- `Complex.I_sq : I ^ 2 = -1` (627); `I_mul_I : I * I = -1` (251); `I_pow_four` (633);
  `I_pow_eq_pow_mod (n : ℕ) : I ^ n = I ^ (n % 4)` (635); `I_ne_zero` (257); `conj_I : conj I = -I` (479).
- `Complex.ratCast_re (q : ℚ) : (q : ℂ).re = q := rfl` (362);
  `ratCast_im (q : ℚ) : (q : ℂ).im = 0 := rfl` (363). **These are `rfl`** and make the value-is-real
  proof on ℚ-valued entries immediate.
- `conj_eq_iff_re` (493), `conj_eq_iff_im : conj z = z ↔ z.im = 0` (496), `re_add_im` (263),
  `mul_conj : z * conj z = normSq z` (586), `normSq_eq_conj_mul_self` (545), `normSq_pos`-style via
  `normSq_eq_zero` (558).
- **There is NO `Complex.I_zpow`** and no `zpow`-periodicity lemma for `I`. Confirmed by exhaustive grep.

### 2.5 Tensor-product basis (reused from Tier8)

- `Algebra.TensorProduct.basis (A) (b : Basis ι R M) : Basis ι A (A ⊗[R] M)` —
  `Mathlib/RingTheory/TensorProduct/Free.lean:67`; `basis_apply i : basis A b i = 1 ⊗ₜ b i` (line 80);
  `basis_repr_symm_apply'` (line 82). Tier8 already uses this as `bc` on `Pi.basisFun ℚ (Fin 2)`.
- Bilinear-form constructors: `LinearMap.mk₂ ℚ f H1 H2 H3 H4` — `LinearAlgebra/BilinearMap.lean:317`;
  `Matrix.toBilin'` — `LinearAlgebra/Matrix/BilinearForm.lean` (needs `Fintype`/`DecidableEq`, heavier).

---

## 3. `i^{p-q}` — recommended handling

Because no `zpow` lemma for `Complex.I` exists, do **not** put `Complex.I ^ (p - q)` (with `p q : ℤ`,
hence `zpow`) into any statement you must later `simp`/`norm_num` through.

**SETTLED DECISION (main session, 2026-07-03 night): define a total coefficient
function via `emod 4` and use it everywhere.**

```lean
/-- `i^k` for an integer exponent, via the 4-periodicity of `I`.
`Int.emod` is nonnegative for positive modulus, so `.toNat` is safe. -/
def Iexp (k : ℤ) : ℂ := Complex.I ^ (k.emod 4).toNat
```

- Total in `k`, no branching, no guard. Correct for ALL integers because `i` has
  order 4: `Iexp 0 = 1`, `Iexp 1 = I`, `Iexp 2 = -1` (via `I_sq`),
  `Iexp (-1) = I^3 = -I` (which IS `i^{-1}`), `Iexp (-2) = I^2 = -1`.
- Only ℕ-power lemmas are ever needed: `pow_zero`, `pow_one`, `I_sq`,
  `pow_succ`. Add `@[simp]` computation lemmas for the five values above
  (each by `norm_num [Iexp]` or `decide`-style evaluation of the `emod`).
- Pin it to the standard meaning ONCE with a validation lemma (proved with
  `zpow` arithmetic, then never used in computations):
  `theorem Iexp_eq_zpow (k : ℤ) : Iexp k = Complex.I ^ k` — proof sketch:
  `k = 4 * (k / 4) + k % 4` (`Int.ediv_add_emod`), `zpow_add₀ Complex.I_ne_zero`,
  `(I : ℂ)^(4 : ℤ) = 1` (from `I_pow_four` cast through `zpow_natCast`),
  `one_zpow`, and `zpow_natCast` + the `.toNat` roundtrip
  (`Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))`).
- Positivity/reality fields in the `Polarization` structure then read:
  `0 < (Iexp (p - q) * B_ℂ x (sigmaQ V x)).re` and `(... ).im = 0`.

The superseded options (branching on `p ≥ q` with `.toNat`, or folding into a
per-example Hermitian value) are recorded in the git history of this memo; the
`.toNat`-without-branch version that appeared in the original skeleton was WRONG
for `p - q < 0` (e.g. the `H^{0,1}` piece) and must not be used.

Practical rule for the example proofs: substitute the concrete `p - q ∈ {0, 1, -1}`,
evaluate `Iexp` by its simp lemmas, then `I_mul_I`/`I_sq` for the final sign.

---

## 4. Two worked examples (explicit formulas + sign computations)

### 4.1 Tate structure `ℚ(m)` (weight `n = -2m`, one piece `H^{-m,-m}`)

`ℚ(1)` is `ℚ` with the whole complexification in bidegree `(-1,-1)`, weight `-2`; `ℚ(m)` is the
`m`-th tensor power, weight `-2m`, single piece `H^{-m,-m} = ℂ ⊗[ℚ] ℚ`. On a 1-diml space the
polarization form is `B(x, y) = c · x * y` for a rational constant `c` of the correct sign.

- **Symmetry:** `n = -2m` is even, so `(-1)^n = 1`; `B` is **symmetric**: `B x y = B y x`. ✓ (any `c`).
- **Complexification:** with `V = ℚ`, basis `{1}`, `bc 0 = 1 ⊗ₜ 1`,
  `B_ℂ(bc0, bc0) = (B 1 1) • (1*1) = (c : ℚ) • (1 : ℂ) = ((c:ℚ):ℂ)`. So `re = c`, `im = 0`
  by `ratCast_re/ratCast_im`.
- **Positivity:** the single piece has `p = q = -m`, so `p - q = 0` and `i^{p-q} = i^0 = 1`. `σ` fixes
  the real subspace, and for `x = a • bc0` with `a ∈ ℂ`, `x ∈ H^{-m,-m} = ⊤`, `σ x = conj(a) • bc0`.
  Then `i^{p-q} B_ℂ(x, σx) = 1 · a·conj(a)·((c:ℚ):ℂ) = normSq(a) · c` (using `mul_conj`). Its real part
  is `normSq(a) · c`, which is `> 0` for `a ≠ 0` **iff `c > 0`**. **Choose `c = 1`** (or any positive
  rational). So the polarization on `ℚ(m)` is `B(x,y) = x*y` (up to a positive scalar); the only side
  condition is `c > 0`, discharged by `one_pos` / `Rat.cast_pos`.
- Sign subtlety: for **odd** Tate twists there is none — `ℚ(m)` always has even weight `-2m`, so the
  form is always symmetric and the `i^{p-q}` factor is always `1`. Tate is the *easy* example.

### 4.2 Weight-1 elliptic-curve structure on `V = ℚ²` (Tier8's `weightOne`)

Pieces: `H^{1,0} = ℂ ∙ w1`, `H^{0,1} = ℂ ∙ w2`, with `w1 = bc0 + I•bc1`, `w2 = bc0 - I•bc1 = σ w1`
(Tier8 `sigmaQ_w1`). The polarization is the **standard symplectic form**
`B(x, y) = x0·y1 - x1·y0` on `ℚ²`, i.e. the matrix `[[0, 1], [-1, 0]]`.

Rational values on the standard basis `e0, e1`:
`B e0 e1 = 1`, `B e1 e0 = -1`, `B e0 e0 = B e1 e1 = 0`.

- **Symmetry:** `n = 1` odd, `(-1)^1 = -1`; `B` is **antisymmetric**: `B x y = -(B y x)`. ✓
  (`B e0 e1 = 1 = -(-1) = -(B e1 e0)`.)
- **Complexification on `bc`:** `B_ℂ(bc_i, bc_j) = (B e_i e_j) • (1:ℂ)`, giving
  `B_ℂ(bc0,bc1) = 1`, `B_ℂ(bc1,bc0) = -1`, `B_ℂ(bc0,bc0)=B_ℂ(bc1,bc1)=0` (all as complex numbers).
- **Hodge–Riemann orthogonality:** need `B_ℂ` to vanish on `H^{1,0}×H^{1,0}` and `H^{0,1}×H^{0,1}`.
  `B_ℂ(w1, w1) = B_ℂ(bc0+I bc1, bc0+I bc1)`. Expand ℂ-bilinearly:
  `= B_ℂ(bc0,bc0) + I·B_ℂ(bc0,bc1) + I·B_ℂ(bc1,bc0) + I²·B_ℂ(bc1,bc1)`
  `= 0 + I·1 + I·(-1) + (-1)·0 = 0`. ✓ Likewise `B_ℂ(w2,w2)=0`. The only surviving pairing is
  `H^{1,0}×H^{0,1}` (= `(q,p)` of `(1,0)`), as required.
- **Positivity (the sign-critical computation).** Take `0 ≠ x ∈ H^{1,0}`, so `x = a • w1`, `a ≠ 0`,
  `p = 1, q = 0`, `p - q = 1`, `i^{p-q} = i^1 = I`. `σ x = conj(a) • σ w1 = conj(a) • w2`. Then

  `B_ℂ(x, σx) = a · conj(a) · B_ℂ(w1, w2)`.

  Compute `B_ℂ(w1, w2) = B_ℂ(bc0 + I bc1, bc0 - I bc1)`:
  `= B_ℂ(bc0,bc0) - I·B_ℂ(bc0,bc1) + I·B_ℂ(bc1,bc0) - I²·B_ℂ(bc1,bc1)`
  `= 0 - I·(1) + I·(-1) - (-1)·0 = -I - I = -2I`.

  Therefore `i^{p-q} · B_ℂ(x, σx) = I · (a·conj(a)·(-2I)) = -2 I² · normSq(a) = -2·(-1)·normSq(a)`
  `= 2 · normSq(a)`. Its real part is `2·normSq(a) > 0` for `a ≠ 0` (`normSq_pos`). ✓✓

  **Sign convention is correct as written** with `B(x,y) = x0 y1 - x1 y0` and coefficient `i^{p-q}`.
  Had we used `B(x,y) = x1 y0 - x0 y1` (opposite sign), we would get `-2 normSq(a) < 0` and the
  structure would be **anti**-polarized — the Lean session must keep `B e0 e1 = +1`.

  On the conjugate piece `H^{0,1}` (`p=0,q=1`, `p-q=-1`, `i^{p-q}=i^{-1}=-I`): for `x = a•w2`,
  `σ x = conj(a)•w1`, `B_ℂ(w2,w1) = +2I` (antisymmetry), so
  `i^{p-q} B_ℂ(x,σx) = (-I)(a conj a)(2I) = -2 I² normSq(a) = 2 normSq(a) > 0`. ✓ Consistent — the
  positivity holds on **both** pieces, as it must.

---

## 5. Risk table (LOC and top-5 failure points)

| Item | Est. LOC | Risk | Notes |
|---|---|---|---|
| `Polarization` structure def | 25–40 | Med | field types; `baseChange` elaboration |
| Polarized `ℚ(m)` (or `ℚ(1)`) | 40–70 | Low | 1-diml; `mul_conj`, `c=1` |
| Polarized weight-1 (`weightOne`) | 90–150 | High | span-membership + sign chase |
| Helper lemmas (real-part, `bc` values) | 30–50 | Med | reusable |
| **Total** | **~185–310** | | one file `Polarization.lean` |

**Five likeliest compile-failure points + mitigations:**

1. **`i^{p-q}` as `zpow`.** No `Complex.I` zpow lemmas exist. *Mitigation:* never let `zpow` survive in
   example proofs — substitute concrete `p-q ∈ {0,1,-1}`, use `pow_zero`/`pow_one`/`I_sq`; in the
   abstract field guard the coefficient with `.toNat` or fold into a Hermitian-value definition (§3).
2. **`smul` vs `algebraMap` mismatch after `baseChange_tmul`.** The result is `(q:ℚ) • (a*a':ℂ)`, a
   restriction-of-scalars smul, not `((q:ℚ):ℂ) * (a*a')`. *Mitigation:* rewrite with
   `Algebra.smul_def`/`Rat.smul_one_eq_cast` (or `smul_eq_mul` after `algebraMap_eq_smul_one`) to reach
   `ratCast`; then `ratCast_re`/`ratCast_im` (both `rfl`) finish "value is real".
3. **ℂ-bilinearity expansion of `B_ℂ(w1, w2)`.** `w1, w2` are `bc0 ± I•bc1`; expanding needs
   `map_add`, `map_smul` (both slots ℂ-linear), and `LinearMap.BilinForm.baseChange` applied to the
   `Algebra.TensorProduct.basis` elements. *Mitigation:* prove a `@[simp]` helper
   `bc_baseChange (i j) : B.baseChange ℂ (bc i) (bc j) = ((B e_i e_j : ℚ) : ℂ)` once, mirroring Tier8's
   `sigmaQR_bc`; then the expansion is `simp` + `ring`.
4. **`σ` semilinearity in the positivity field.** `σ (a • x) = conj(a) • σ x` (Tier5 `sigmaQ` is
   `starRingEnd ℂ`-semilinear). Forgetting the `conj` on the scalar breaks the `a·conj(a)` product.
   *Mitigation:* use `map_smulₛₗ`/Tier5 `sigmaQR_smul`, exactly as Tier8's `sigmaQ_w1` proof does.
5. **`(-1)^n` symmetry field with `n : ℤ` (`zpow`).** `(-1:ℚ)^(n:ℤ)` needs `Even/Odd n` casing.
   *Mitigation:* state via `Int.negOnePow`/`neg_one_zpow` or supply `Even n`/`Odd n` per example
   (`n=-2m` even, `n=1` odd) rather than reasoning about a general `zpow`.

---

## 6. Suggested file skeleton (`HodgePilot/Polarization.lean`) — statements only, no proofs

```lean
import HodgePilot.Tier8
import HodgePilot.Filtration      -- for σ / filtration reuse if needed

open scoped TensorProduct
noncomputable section
namespace HodgePilot

variable {n : ℤ} {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]

/-- The complexified form `B_ℂ : (ℂ ⊗ V) →ₗ[ℂ] (ℂ ⊗ V) →ₗ[ℂ] ℂ`. -/
abbrev baseChangeℂ (B : LinearMap.BilinForm ℚ V) :
    LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] V) := B.baseChange ℂ

/-- A polarization of a weight-`n` pure rational Hodge structure. -/
structure Polarization (h : QHodgeStructure n V) where
  form        : LinearMap.BilinForm ℚ V
  symm        : ∀ x y, form x y = (-1) ^ n * form y x
  orthogonal  : ∀ p q p' q' : ℤ, (p', q') ≠ (q, p) →
                  ∀ x ∈ h.H (p, q), ∀ y ∈ h.H (p', q'),
                    baseChangeℂ form x y = 0
  hermitian_real : ∀ (p q : ℤ), p + q = n → ∀ x ∈ h.H (p, q),
                     (Iexp (p - q) * baseChangeℂ form x (sigmaQ V x)).im = 0
  positive    : ∀ (p q : ℤ), p + q = n → ∀ x ∈ h.H (p, q), x ≠ 0 →
                  0 < (Iexp (p - q) * baseChangeℂ form x (sigmaQ V x)).re
  -- Iexp is the settled emod-4 coefficient of §3 (total, correct for all
  -- integer exponents; validated against zpow by Iexp_eq_zpow).

/-- Helper: base change on the tensor basis is the rational entry, cast to ℂ. -/
theorem baseChange_bc (B : LinearMap.BilinForm ℚ V) (b : Module.Basis ι ℚ V) (i j : ι) :
    B.baseChange ℂ (Algebra.TensorProduct.basis ℂ b i)
        (Algebra.TensorProduct.basis ℂ b j) = ((B (b i) (b j) : ℚ) : ℂ) := by
  sorry

/-! ### Example 1: the Tate structure ℚ(m) (single piece, form `x*y`) -/

/-- The standard symplectic form `[[0,1],[-1,0]]` on `V2 = Fin 2 → ℚ`. -/
def symplectic2 : LinearMap.BilinForm ℚ V2 := sorry   -- via LinearMap.mk₂ or Matrix.toBilin'

@[simp] theorem symplectic2_apply (x y : V2) :
    symplectic2 x y = x 0 * y 1 - x 1 * y 0 := sorry

/-! ### Example 2: polarization of the weight-1 elliptic structure -/

def weightOnePolarization : Polarization weightOne where
  form           := symplectic2
  symm           := sorry     -- (-1)^1 = -1, antisymmetry of symplectic2
  orthogonal     := sorry     -- B_ℂ(w1,w1)=B_ℂ(w2,w2)=0
  hermitian_real := sorry     -- values are 2·normSq(a), real
  positive       := sorry     -- i·B_ℂ(w1,w2) = 2·normSq(a) > 0

end HodgePilot
```

**Design reminders for the implementer.** (1) Keep `B e0 e1 = +1` — the opposite sign anti-polarizes.
(2) In `weightOnePolarization`, substitute `p=1,q=0` (`Iexp 1 = I`) and `p=0,q=1`
(`Iexp (-1) = -I`); the sign computations in §4 were checked with exactly these values
(`I·(−2I)·|a|² = +2|a|²` and `(−I)·(+2I)·|a|² = +2|a|²`). The exponent question is SETTLED
(§3, `Iexp` via `emod 4`) — no structural decisions remain before coding. (3) Reuse Tier8's
`sigmaQ_w1`, `sigmaQR_bc`, and the `coeffs_zero` linear-independence helper verbatim.
