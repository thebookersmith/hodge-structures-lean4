import HodgePilot.HodgePredicate

/-! # The ℚ-module structure on the sheaf-Betti carrier

The statement file `HodgePilot.HodgePredicate` states its conjecture shapes
with the **denominator-cleared** span clause
`∃ m : ℤ, ∃ z, m ≠ 0 ∧ m • c = cyc z`, because at that rung the sheaf-Betti
carrier `Betti.bettiQ` has only additive structure (its docstring records
the integral trap: the naive `∃ z, c = cyc z` spelling would render the
*integral* analogue of the classical statement, which is classically false —
Atiyah–Hirzebruch; Kollár).  This file is the priced hardening stage SA.H1
of the statement-assembly plan:

1. **the ℚ-module structure** on `bettiQ X n`, for any topological space
   `X`: the scalar action of `q : ℚ` is `Sheaf.H.map` of multiplication by
   `q` on the constant sheaf, and the module axioms are exactly the
   functoriality laws of `Sheaf.H.map` (`map_id`, `map_comp`, `map_add`) —
   bookkeeping, not new mathematics;
2. **the span-form equivalence lemma**: on any ℚ-module the
   denominator-cleared `m`-form agrees with membership in the ℚ-span of the
   image (`exists_zsmul_eq_iff_mem_span`), and consequently the conjecture
   shapes of `HodgePilot.HodgePredicate` are equivalent to their clean
   ℚ-span forms (`hodgeShapeOfInputs_iff_span`,
   `hodgeShapeOfInputsProper_iff_span`) — stated against the shipped
   definitions, which are not modified.

## Main definitions and results

* `BettiQModule.qCoeffHom q` — multiplication by `q` on the coefficient
  object `ULift ℚ`, with its one/mul/add laws;
* `BettiQModule.qSheafHom X q` — its image on the constant sheaf
  `Betti.bettiSheafQ X`;
* `BettiQModule.instSMulRatBettiQ` / `BettiQModule.instModuleRatBettiQ` —
  the `Module ℚ (bettiQ X n)` instance (`Module.ofMinimalAxioms` over the
  functoriality laws);
* `BettiQModule.exists_zsmul_eq_iff_mem_span` — on a ℚ-module,
  `(∃ m ≠ 0, ∃ z, m • c = cyc z) ↔ c ∈ Submodule.span ℚ (Set.range cyc)`;
* `BettiQModule.hodgeShapeOfInputs_iff_span` /
  `hodgeShapeOfInputsProper_iff_span` — the conjecture shapes in their
  equivalent ℚ-span forms.

## Quantifier discipline

Per the docstring of `HodgePilot.HodgePredicate`: the `m`-form spelling in
the shipped definitions is kept, and must never be "simplified" to
`∃ z, c = cyc z`; this file adds the *proven-equivalent* ℚ-span reading, it
does not replace the shipped spelling.  The ℤ-scalar `m • c` of the shipped
definitions agrees with the ℚ-scalar `((m : ℚ)) • c` of the new structure
automatically (`Int.cast_smul_eq_zsmul`; a ℚ-module structure on an additive
group is unique), so the equivalence is between the shipped statement and
its span reading with respect to *the* ℚ-structure.

## Claim discipline

Everything here is scalar bookkeeping on the constructed sheaf-Betti
carrier.  As everywhere in this project, *Betti* is only a gloss for *sheaf
cohomology of a constant sheaf*, never a claim about singular cohomology
(their agreement is the named plan-`Prop` P4, untouched here).  The
conjecture shapes remain parameterized over a cycle-class input `cyc` whose
existence is nowhere asserted; none of the equivalences below is, or
implies, any instance of any conjecture; no comparison with any other
cohomology theory is stated or implied.  Nothing here makes the Hodge
conjecture statable.

## Credits

Sheaf cohomology and its functoriality (`Sheaf.H`, `Sheaf.H.map` with its
`map_add`/`map_comp`/`map_id` laws) are Joël Riou's; the constant-sheaf
additivity is Mathlib's; the carrier and the `AddEquiv.ulift` sandwich idiom
are `HodgePilot.Betti`; the shapes are `HodgePilot.HodgePredicate`.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section

open CategoryTheory HodgePilot.Betti

universe u

namespace HodgePilot

namespace BettiQModule

/-! ## 1. The ℚ-action on the coefficient object -/

/-- Multiplication by `q : ℚ` on the coefficient object `ULift ℚ`, as an
endomorphism in `AddCommGrpCat` (the `AddEquiv.ulift` sandwich idiom of
`HodgePilot.Betti.coeffHom`). -/
def qCoeffHom (q : ℚ) :
    AddCommGrpCat.of (ULift.{u} ℚ) ⟶ AddCommGrpCat.of (ULift.{u} ℚ) :=
  AddCommGrpCat.ofHom
    (AddEquiv.ulift.symm.toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft q).comp AddEquiv.ulift.toAddMonoidHom))

lemma qCoeffHom_one : qCoeffHom.{u} 1 = 𝟙 _ := by
  ext x
  simp [qCoeffHom]

lemma qCoeffHom_mul (q₁ q₂ : ℚ) :
    qCoeffHom.{u} (q₁ * q₂) = qCoeffHom.{u} q₂ ≫ qCoeffHom.{u} q₁ := by
  ext x
  simp [qCoeffHom, mul_assoc]

lemma qCoeffHom_add (q₁ q₂ : ℚ) :
    qCoeffHom.{u} (q₁ + q₂) = qCoeffHom.{u} q₁ + qCoeffHom.{u} q₂ := by
  ext x
  simp [qCoeffHom, add_mul]

/-! ## 2. The induced endomorphism of the constant sheaf -/

section Sheaf

variable (X : TopCat.{u})

/-- Multiplication by `q : ℚ` on the constant sheaf `ℚ` of a topological
space (the image of `qCoeffHom q` under the constant-sheaf functor). -/
def qSheafHom (q : ℚ) : bettiSheafQ X ⟶ bettiSheafQ X :=
  (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map
    (qCoeffHom.{u} q)

lemma qSheafHom_one : qSheafHom X 1 = 𝟙 (bettiSheafQ X) :=
  (congrArg (constantSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).map qCoeffHom_one).trans
    (CategoryTheory.Functor.map_id _ _)

lemma qSheafHom_mul (q₁ q₂ : ℚ) :
    qSheafHom X (q₁ * q₂) = qSheafHom X q₂ ≫ qSheafHom X q₁ :=
  (congrArg (constantSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).map (qCoeffHom_mul q₁ q₂)).trans
    (CategoryTheory.Functor.map_comp _ _ _)

lemma qSheafHom_add (q₁ q₂ : ℚ) :
    qSheafHom X (q₁ + q₂) = qSheafHom X q₁ + qSheafHom X q₂ :=
  (congrArg (constantSheaf (Opens.grothendieckTopology X)
      AddCommGrpCat.{u}).map (qCoeffHom_add q₁ q₂)).trans
    (CategoryTheory.Functor.map_add _)

/-! ## 3. The ℚ-module structure on the Betti carrier -/

/-- The ℚ-scalar action on the sheaf-Betti carrier: `q • x` is `Sheaf.H.map`
of multiplication by `q` on the constant sheaf. -/
instance instSMulRatBettiQ (n : ℕ) : SMul ℚ (bettiQ X n) :=
  ⟨fun q x => Sheaf.H.map (qSheafHom X q) n x⟩

lemma smul_def (q : ℚ) (n : ℕ) (x : bettiQ X n) :
    q • x = Sheaf.H.map (qSheafHom X q) n x :=
  rfl

/-- **The ℚ-module structure on the sheaf-Betti carrier** `bettiQ X n`: the
module axioms are the functoriality laws of `Sheaf.H.map` (identity,
composition, additivity in the morphism and in the class) applied to the
`qSheafHom` laws.  Bookkeeping, not new mathematics; the ℤ-action it induces
agrees with the pre-existing one (`Int.cast_smul_eq_zsmul`). -/
instance instModuleRatBettiQ (n : ℕ) : Module ℚ (bettiQ X n) :=
  Module.ofMinimalAxioms
    (fun q x y => by rw [smul_def, smul_def, smul_def, map_add])
    (fun q₁ q₂ x => by
      rw [smul_def, smul_def, smul_def, qSheafHom_add, Sheaf.H.map_add_apply])
    (fun q₁ q₂ x => by
      rw [smul_def, smul_def, smul_def, qSheafHom_mul, Sheaf.H.map_comp_apply])
    (fun x => by rw [smul_def, qSheafHom_one, Sheaf.H.map_id_apply])

end Sheaf

/-! ## 4. The span-form equivalence -/

/-- **The denominator-cleared `m`-form is the ℚ-span membership**: on any
ℚ-module, a class `c` satisfies `∃ m ≠ 0, ∃ z, m • c = cyc z` (the shipped
quantifier structure of the conjecture shapes) if and only if `c` lies in
the ℚ-span of the image of `cyc`.  The forward direction divides by `m`;
the backward direction clears denominators through
`Submodule.span_induction` (the `smul` case multiplies by the denominator of
the scalar). -/
theorem exists_zsmul_eq_iff_mem_span {M : Type*} [AddCommGroup M] [Module ℚ M]
    {N : Type*} [AddCommGroup N] (cyc : N →+ M) (c : M) :
    (∃ (m : ℤ) (z : N), m ≠ 0 ∧ m • c = cyc z) ↔
      c ∈ Submodule.span ℚ (Set.range cyc) := by
  constructor
  · rintro ⟨m, z, hm, hmc⟩
    have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hc : c = (m : ℚ)⁻¹ • ((m : ℚ) • c) := (inv_smul_smul₀ hmQ c).symm
    rw [hc, Int.cast_smul_eq_zsmul, hmc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self z))
  · intro hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact ⟨1, z, one_ne_zero, one_smul ℤ _⟩
    | zero => exact ⟨1, 0, one_ne_zero, by simp⟩
    | add x y _ _ hx hy =>
        obtain ⟨m₁, z₁, hm₁, h₁⟩ := hx
        obtain ⟨m₂, z₂, hm₂, h₂⟩ := hy
        refine ⟨m₁ * m₂, m₂ • z₁ + m₁ • z₂, mul_ne_zero hm₁ hm₂, ?_⟩
        rw [map_add, map_zsmul, map_zsmul, ← h₁, ← h₂, smul_add]
        rw [smul_smul, smul_smul, mul_comm m₂ m₁]
    | smul q x _ hx =>
        obtain ⟨m, z, hm, h⟩ := hx
        have hkey : ((q.den : ℤ) : ℚ) * q = (q.num : ℚ) := by
          push_cast
          rw [mul_comm]
          nth_rewrite 1 [← Rat.num_div_den q]
          rw [div_mul_cancel₀]
          exact_mod_cast q.den_ne_zero
        refine ⟨m * (q.den : ℤ), q.num • z,
          mul_ne_zero hm (by exact_mod_cast q.den_ne_zero), ?_⟩
        calc (m * (q.den : ℤ)) • (q • x)
            = ((m * (q.den : ℤ) : ℤ) : ℚ) • (q • x) :=
              (Int.cast_smul_eq_zsmul ℚ _ _).symm
          _ = (((m : ℚ) * ((q.den : ℤ) : ℚ)) * q) • x := by
              rw [smul_smul]; push_cast; ring_nf
          _ = ((m : ℚ) * (q.num : ℚ)) • x := by rw [mul_assoc, hkey]
          _ = ((m * q.num : ℤ) : ℚ) • x := by push_cast; ring_nf
          _ = (m * q.num) • x := Int.cast_smul_eq_zsmul ℚ _ _
          _ = (q.num * m) • x := by rw [mul_comm]
          _ = q.num • (m • x) := mul_smul _ _ _
          _ = q.num • cyc z := by rw [h]
          _ = cyc (q.num • z) := (map_zsmul cyc _ _).symm

/-! ## 5. The conjecture shapes in ℚ-span form

Stated against the shipped quantifier structure of
`HodgePilot.HodgePredicate` (which is not modified).  These are equivalences
of `Prop`-valued *shapes parameterized over a cycle-class input*; neither
side is the Hodge conjecture, and no instantiation of either is claimed to
exist. -/

section Shape

open AlgebraicGeometry HodgePilot.Analytic HodgePilot.DeRhamPresheaf
open HodgePilot.Junction HodgePilot.Hyper

/-- **The affine conjecture shape in ℚ-span form**: the shipped
denominator-cleared `m`-form of `HodgePredicate.hodgeShapeOfInputs` is
equivalent to requiring every accepted class to lie in the ℚ-span of the
image of the cycle-class input.  The shipped `m`-form spelling remains the
definition; this is its proven-equivalent reading. -/
theorem hodgeShapeOfInputs_iff_span
    (A : Type) [CommRing A] [Algebra ℂ A]
    [AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of A))]
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology (anTop A))
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN
        (cRingHom (structMor A))) ⟶
      ((pushforwardAb (analyticToZariskiHom A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology (anTop A)) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC (anTop A)) ⟶ K)
    (p : ℕ)
    (cyc : Scheme.ChowGroup (Spec (CommRingCat.of A)) (p : ℕ∞) →+
      bettiQ (anTop A) (2 * p)) :
    HodgePredicate.hodgeShapeOfInputs A K u e p cyc ↔
      ∀ c : bettiQ (anTop A) (2 * p),
        HodgePredicate.IsHodgeClassOfInputs A K u e p c →
          c ∈ Submodule.span ℚ (Set.range cyc) :=
  forall_congr' fun c => imp_congr_right fun _ =>
    exists_zsmul_eq_iff_mem_span cyc c

/-- **The proper conjecture SHAPE in ℚ-span form**: same equivalence for
`HodgePredicate.hodgeShapeOfInputsProper` (whose entire analytic side is
hypothesized, exactly as there). -/
theorem hodgeShapeOfInputsProper_iff_span
    {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X]
    (g : X ⟶ Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.IsProper g]
    {T : TopCat.{0}} (π : T ⟶ (X : TopCat))
    (K : CochainComplex (Sheaf (Opens.grothendieckTopology T)
      AddCommGrpCat.{0}) ℤ)
    (u : Hyper.reindexZ (DeRhamSheaf.deRhamSheafComplexSpaceN (cRingHom g)) ⟶
      ((pushforwardAb π).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (e : (CochainComplex.singleFunctor
        (Sheaf (Opens.grothendieckTopology T) AddCommGrpCat.{0}) 0).obj
          (bettiSheafC T) ⟶ K)
    (p : ℕ)
    (cyc : Scheme.ChowGroup X (p : ℕ∞) →+ bettiQ T (2 * p)) :
    HodgePredicate.hodgeShapeOfInputsProper g π K u e p cyc ↔
      ∀ c : bettiQ T (2 * p),
        HodgePredicate.IsHodgeClassOfInputsProper g π K u e p c →
          c ∈ Submodule.span ℚ (Set.range cyc) :=
  forall_congr' fun c => imp_congr_right fun _ =>
    exists_zsmul_eq_iff_mem_span cyc c

end Shape

end BettiQModule

end HodgePilot

end
