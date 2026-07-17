import Mathlib

/-! # Challenge: headline claims, stated in pure Mathlib

This file imports **only Mathlib**. It restates the headline results of
<https://github.com/thebookersmith/pure-hodge-structures-lean4> using nothing
but Mathlib declarations (plus the self-contained conjugation operator built
below from Mathlib primitives), with `sorry` placeholders. `Solution.lean`
states the identical theorems with real proofs obtained from the project, so
that building `Solution` — or running `leanprover/comparator` against
`comparator.json` — certifies that the project proves what it claims.

Challenge set: the initial tranche (Challenges 1–4: Deligne 1.2.5 forward
direction, opposedness, the supporting lattice lemma, tensor products), the
second tranche (Challenges 5–8: the splitting theorem from a
polarization, Osgood's lemma, the one-variable holomorphic Poincaré lemma,
and the standard-smooth manifold flag on ℂ-points), and the Čech–Goursat
coboundary theorem (Challenge 9: a ℚ-valued Čech 1-cocycle on an open convex
cover of ℂ is a coboundary — the wall-closing chain-calculus core).

Headline flags that admit **no** pure-Mathlib restatement are covered by the
extension pair `ChallengeExt.lean`/`SolutionExt.lean` instead; the comment
block at the end of this file records which flags those are and exactly why.
-/

open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace Challenge

/-- Complex conjugation as a `ℚ`-linear map. -/
def conjQ : ℂ →ₗ[ℚ] ℂ :=
  Complex.conjAe.toLinearMap.restrictScalars ℚ

@[simp] theorem conjQ_apply (z : ℂ) : conjQ z = (starRingEnd ℂ) z := rfl

instance : RingHomSurjective (starRingEnd ℂ) :=
  ⟨fun c => ⟨(starRingEnd ℂ) c, Complex.conj_conj c⟩⟩

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Conjugation `conj ⊗ id` on `ℂ ⊗[ℚ] V`, as a `ℚ`-linear map. -/
def sigmaR : ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  TensorProduct.map conjQ LinearMap.id

@[simp] theorem sigmaR_tmul (c : ℂ) (v : V) :
    sigmaR V (c ⊗ₜ[ℚ] v) = (starRingEnd ℂ) c ⊗ₜ[ℚ] v := by
  simp [sigmaR, TensorProduct.map_tmul]

theorem sigmaR_smul (c : ℂ) (x : ℂ ⊗[ℚ] V) :
    sigmaR V (c • x) = (starRingEnd ℂ) c • sigmaR V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c' v =>
      rw [TensorProduct.smul_tmul', sigmaR_tmul, sigmaR_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy =>
      rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Conjugation on `ℂ ⊗[ℚ] V` as a `starRingEnd ℂ`-semilinear map. -/
def σ : (ℂ ⊗[ℚ] V) →ₛₗ[starRingEnd ℂ] (ℂ ⊗[ℚ] V) where
  toFun := sigmaR V
  map_add' := map_add (sigmaR V)
  map_smul' := sigmaR_smul V

variable {V}

/-- The Hodge filtration induced by a bigrading. -/
def filtrationOf (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (p : ℤ) :
    Submodule ℂ (ℂ ⊗[ℚ] V) :=
  ⨆ (ab : ℤ × ℤ) (_ : p ≤ ab.1), H ab

/-- **Challenge 1** (Deligne, Hodge II, 1.2.5; decomposition ⇒ filtration).
For an internal, weight-`n`-supported, conjugation-symmetric bigrading of
`ℂ ⊗[ℚ] V`, every piece is recovered from the induced filtration:
`H^{p,q} = F^p ⊓ σ(F^q)` whenever `p + q = n`. -/
theorem piece_eq_filtration_inf_conj
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsupp : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hint : DirectSum.IsInternal H)
    (hconj : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    {p q : ℤ} (hpq : p + q = n) :
    H (p, q) = filtrationOf H p ⊓ (filtrationOf H q).map (σ V) := sorry

/-- **Challenge 2** (Deligne n-opposedness). Under the same hypotheses, the
filtration and its conjugate are complementary one step past the weight:
`F^p` and `σ(F^q)` are complements whenever `p + q = n + 1`. -/
theorem filtration_opposed
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsupp : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hint : DirectSum.IsInternal H)
    (hconj : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    {p q : ℤ} (hpq : p + q = n + 1) :
    IsCompl (filtrationOf H p) ((filtrationOf H q).map (σ V)) := sorry

/-- **Challenge 3** (the supporting lattice lemma; new to Mathlib). For an
independent family of submodules, the spans of two subfamilies intersect in
the span of the common subfamily. -/
theorem biSup_inf_biSup_le
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {ι : Type*} {A : ι → Submodule R M} (hA : iSupIndep A) (P Q : ι → Prop) :
    (⨆ (i) (_ : P i), A i) ⊓ (⨆ (i) (_ : Q i), A i) ≤
      ⨆ (i) (_ : P i ∧ Q i), A i := sorry

/-- The base-change equivalence
`(ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W)`. -/
def tensorE (V W : Type*) [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] :
    ((ℂ ⊗[ℚ] V) ⊗[ℂ] (ℂ ⊗[ℚ] W)) ≃ₗ[ℂ] ℂ ⊗[ℚ] (V ⊗[ℚ] W) :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange ℚ ℂ ℂ (ℂ ⊗[ℚ] V) W) ≪≫ₗ
    (TensorProduct.AlgebraTensorModule.assoc ℚ ℚ ℂ ℂ V W)

/-- The bigraded pieces of a tensor product of bigradings. -/
def tensorPieces {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (pq : ℤ × ℤ) : Submodule ℂ (ℂ ⊗[ℚ] (V ⊗[ℚ] W)) :=
  ⨆ (x : (ℤ × ℤ) × (ℤ × ℤ)) (_ : x.1 + x.2 = pq),
    (LinearMap.range (TensorProduct.mapIncl (H x.1) (K x.2))).map
      (tensorE V W : _ →ₗ[ℂ] _)

/-- **Challenge 4** (tensor product). The tensor pieces of two internal,
supported, conjugation-symmetric bigradings of weights `n` and `m` again form
such a bigrading, of weight `n + m`. -/
theorem tensor_bigrading
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W] {n m : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)) (K : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] W))
    (hsuppH : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hintH : DirectSum.IsInternal H)
    (hconjH : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    (hsuppK : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ m → K pq = ⊥)
    (hintK : DirectSum.IsInternal K)
    (hconjK : ∀ p q : ℤ, (K (p, q)).map (σ W) = K (q, p)) :
    DirectSum.IsInternal (tensorPieces H K) ∧
      (∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n + m → tensorPieces H K pq = ⊥) ∧
      (∀ p q : ℤ, (tensorPieces H K (p, q)).map (σ (V ⊗[ℚ] W)) =
        tensorPieces H K (q, p)) := sorry

/-! ## The second tranche -/

/-- `i^k` for an integer exponent `k`, through the 4-periodicity of
`Complex.I`: `Int.emod` is nonnegative for a positive modulus, so `.toNat`
is faithful, and the value agrees with `Complex.I ^ k` for every `k : ℤ`. -/
def Iexp (k : ℤ) : ℂ := Complex.I ^ (k.emod 4).toNat

/-- **Challenge 5** (the splitting theorem — the semisimplicity engine).
Let `H` be an internal, weight-`n`-supported, conjugation-symmetric bigrading
of `ℂ ⊗[ℚ] V`, and let `B` be a rational bilinear form on `V` that
*polarizes* it: `(-1)^n`-symmetric, with complexification
`B_ℂ = B.baseChange ℂ` pairing `H^{p,q}` trivially against every piece other
than `H^{q,p}`, and with the Hermitian value `i^{p-q} · B_ℂ(x, σx)` real and
positive for every nonzero `x ∈ H^{p,q}` (the Hodge–Riemann bilinear
relations). Then every rational submodule `N ≤ V` compatible with the
bigrading — classically: `N_ℂ` is the sum of its intersections with the
pieces — is complemented by its `B`-orthogonal complement. -/
theorem sub_isCompl_orthogonal
    {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] {n : ℤ}
    (H : ℤ × ℤ → Submodule ℂ (ℂ ⊗[ℚ] V))
    (hsupp : ∀ pq : ℤ × ℤ, pq.1 + pq.2 ≠ n → H pq = ⊥)
    (hint : DirectSum.IsInternal H)
    (hconj : ∀ p q : ℤ, (H (p, q)).map (σ V) = H (q, p))
    (B : LinearMap.BilinForm ℚ V)
    (hsymm : ∀ x y, B x y = (-1) ^ n * B y x)
    (horth : ∀ p q p' q' : ℤ, (p', q') ≠ (q, p) →
      ∀ x ∈ H (p, q), ∀ y ∈ H (p', q'), B.baseChange ℂ x y = 0)
    (hherm : ∀ p q : ℤ, p + q = n → ∀ x ∈ H (p, q),
      (Iexp (p - q) * B.baseChange ℂ x (σ V x)).im = 0)
    (hpos : ∀ p q : ℤ, p + q = n → ∀ x ∈ H (p, q), x ≠ 0 →
      0 < (Iexp (p - q) * B.baseChange ℂ x (σ V x)).re)
    (N : Submodule ℚ V)
    (hN : N.baseChange ℂ = ⨆ pq : ℤ × ℤ, (N.baseChange ℂ ⊓ H pq)) :
    IsCompl N (B.orthogonal N) := sorry

/-- **Challenge 6** (Osgood's lemma, several complex variables; new to
Mathlib). A function on an open set in `ℂⁿ` that is continuous and
separately complex-differentiable (in each variable, the others held fixed)
is jointly analytic. -/
theorem osgood {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : (Fin m → ℂ) → E} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hcont : ContinuousOn f U)
    (hsep : ∀ (i : Fin m), ∀ w ∈ U,
      DifferentiableAt ℂ (fun t => f (Function.update w i t)) (w i)) :
    AnalyticOnNhd ℂ f U := sorry

/-- **Challenge 7** (the holomorphic Poincaré lemma on a disc, one variable,
degree one). Every analytic 1-form on a disc in `ℂ` is the exterior
derivative of a holomorphic 0-form. -/
theorem exists_primitive_form {c : ℂ} {r : ℝ} (α : ℂ → (ℂ [⋀^Fin 1]→L[ℂ] ℂ))
    (hα : AnalyticOnNhd ℂ α (Metric.ball c r)) :
    ∃ G : ℂ → ℂ, ∀ z ∈ Metric.ball c r,
      extDeriv (fun x => ContinuousAlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) (G x)) z
        = α z := sorry

/-- The ℂ-points of `Spec S` for a commutative ℂ-algebra `S`: the ℂ-algebra
homomorphisms `S →ₐ[ℂ] ℂ`. -/
abbrev CPts (S : Type*) [CommRing S] [Algebra ℂ S] := S →ₐ[ℂ] ℂ

/-- The analytic (euclidean) topology on the ℂ-points: the topology induced
by evaluation at every element of `S`, i.e. the subspace topology of
`CPts S ⊆ (S → ℂ)` with the product topology. No presentation of `S` is
chosen. -/
instance instTopCPts (S : Type*) [CommRing S] [Algebra ℂ S] :
    TopologicalSpace (CPts S) :=
  TopologicalSpace.induced (fun φ a => φ a) Pi.topologicalSpace

/-- **Challenge 8** (the manifold flag at standard-smooth scope). Let `S` be
a commutative ℂ-algebra with a submersive presentation `Q`
(`Algebra.SubmersivePresentation`, Mathlib's Lean form of a *standard
smooth* affine presentation: finitely many variables, finitely many
relations, unit Jacobian). Then the space of ℂ-points `CPts S`, in its
evaluation topology, carries an atlas making it a ℂ-analytic (`ω`) manifold
modeled on `ℂᵈ`, where `d = Q.dimension` is the **relative dimension** of
the presentation (`#variables − #relations`, the rank of the Kähler module
`Ω¹` for a submersive presentation). No Krull-dimension statement is made
or claimed. -/
theorem cpoints_isManifold
    {S : Type*} [CommRing S] [Algebra ℂ S] {ι : Type*} {ρ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
    (Q : Algebra.SubmersivePresentation ℂ S ι ρ) :
    ∃ cs : @ChartedSpace (Fin Q.dimension → ℂ) _ (CPts S) (instTopCPts S),
      @IsManifold ℂ _ (Fin Q.dimension → ℂ) _ _ (Fin Q.dimension → ℂ) _
        𝓘(ℂ, Fin Q.dimension → ℂ) ω (CPts S) (instTopCPts S) cs := sorry

/-! ## The Čech–Goursat coboundary theorem -/

/-- **Challenge 9** (the ℚ-valued Čech–Goursat coboundary theorem on open
convex covers of `ℂ`; new to Mathlib). For an open cover `U` of `ℂ` by
convex sets and a ℚ-valued Čech 1-cocycle `q` on it — `q i j + q j k = q i k`
on every nonempty triple overlap — there is a 0-cochain `b : ι → ℚ` with
`q i j = b j - b i` on every nonempty pairwise overlap: the cocycle is a
coboundary. This is the abstract chain-calculus core that closes the analytic
wall; it is proved from first principles (segment-chain integral,
uniform-subdivision refinement, Goursat bisection to a limit point), with no
sheaf, no cohomology group, and no integration theory. -/
theorem exists_coboundary {ι : Type} (U : ι → Set ℂ) (q : ι → ι → ℚ)
    (hop : ∀ i, IsOpen (U i)) (hconv : ∀ i, Convex ℝ (U i))
    (hcov : ⋃ i, U i = Set.univ)
    (hcoc : ∀ i j k : ι, (U i ∩ U j ∩ U k).Nonempty → q i j + q j k = q i k) :
    ∃ b : ι → ℚ, ∀ i j, (U i ∩ U j).Nonempty → q i j = b j - b i := sorry

/-! ## Headline flags with no pure-Mathlib spelling

The remaining headline flags of the project are statements **about objects
the project constructs**, and Mathlib contains no carrier for them:

* the abelian instance, the ℚ-linear/rigid/symmetric-monoidal instances, the
  neutral-Tannakian ingredient list at weight `0`, the categorical splitting
  isomorphism, and the fullness of the comparison functor at polarizable
  words are all statements about the category `HodgeStructCat n` of pure
  rational Hodge structures — a category the project defines; Mathlib has no
  category of Hodge structures in any form;
* the Chow-group flags (`Scheme.ChowGroup`, the vanishing of divisor
  classes) are about the project's cycle/rational-equivalence tower on
  Mathlib schemes; Mathlib has no cycles, no rational equivalence and no
  Chow groups;
* the algebraic de Rham flags (`deRhamCohomology`, the `H⁰` computations)
  are about the project's algebraic de Rham complex; the pinned Mathlib has
  no algebraic de Rham complex or cohomology in any form;
* the geometry flags already covered by the extension pair (the c₁ map, the
  two manifold theorems on the project's charted atlases, the one-variable
  resolution, the junction shapes, the certified smooth-affine flag) are
  about the project's sites, hypercohomology carriers and atlases.

A pure-Mathlib restatement of any of these would require upstreaming the
carrier first — the statement itself is the new-to-the-ecosystem content.
For all of them the maximal honest device shape is "the shipped declaration
inhabits this stated type", which is exactly what the extension pair
`ChallengeExt.lean` / `SolutionExt.lean` (paired by `comparator_ext.json`)
provides; see the device-faithfulness note at the head of
`ChallengeExt.lean`. -/

end Challenge
