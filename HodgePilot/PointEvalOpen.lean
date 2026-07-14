import HodgePilot.HodgeFlagAffine

/-! # Evaluation of sections over arbitrary opens at analytic points

Rung R1 of the proper-scope campaign (rungs labelled R1–R4 to avoid
collision with the classical named `Prop`s P1–P6 of
`HodgePilot.HodgePredicate`): the evaluation-at-opens layer.
`HodgePilot.HodgeFlagAffine.sPointEval` evaluates GLOBAL sections at a
scheme-theoretic ℂ-point; this file extends the evaluation to sections
over an arbitrary Zariski open `U` containing the underlying point.  The
engine is the one-point space `Spec ℂ`: the preimage of `U` along the
point is all of `Spec ℂ` (`preimage_eq_top`, the single named
⊤-identification of this file), so `pt.1.app U` followed by the
⊤-transport (spelled once and for all through `Scheme.Hom.appLE`) is
already a ℂ-algebra character on the section ring of `U`.

Every map below is a constructed evaluation of sections at points —
constructed ring-theoretic data at exactly the stated scope, and nothing
stronger.  **No claim is made anywhere that any map in this file is (or
induces) an isomorphism or a quasi-isomorphism**; no comparison theorem
is stated, implied, or approached.  Nothing in this file mentions, uses,
or needs properness, differential forms, or cohomology.

## Main definitions

* `preimage_eq_top pt hU` — the ⊤-identification `pt.1 ⁻¹ᵁ U = ⊤` for an
  open `U` containing the underlying Zariski point of `pt` (stated once;
  every transport below runs through this lemma and nothing else);
* `sPointEvalOpen pt hU` — **the evaluation of sections over `U` at an
  analytic point**: a ℂ-algebra character `Sec (cRingHom sX) U →ₐ[ℂ] ℂ`,
  extending `sPointEval` from global sections to sections over `U`;
* `sPointEvalOpen_res` / `sPointEvalOpen_res_le` / `sPointEvalOpen_top` —
  the restriction compatibilities: agreement with `sPointEval` on
  restrictions of global sections, compatibility along `U ≤ V`, and the
  identification at `U = ⊤`;
* `toSpace_mem_basicOpen_iff_open` — **the non-vanishing bridge at
  opens**: the underlying Zariski point of a ℂ-point lies in the basic
  open of a section `f` over `U` exactly when the evaluation of `f` over
  `U` does not vanish (mirror of
  `HodgeFlagAffine.toSpace_mem_basicOpen_iff`, with
  `Scheme.preimage_basicOpen` at `U` in place of the global
  `preimage_basicOpen_top`).

## Credits

The intrinsic evaluation pattern at global sections is
`HodgePilot.HodgeFlagAffine` §1; the section-ring interface (`Sec`,
`res`, `cRingHom`) is `HodgePilot.DeRhamPresheaf`; the analytic
point-space is `HodgePilot.AnalyticGlue`; `Scheme.Hom.appLE` and the
basic-open calculus are Mathlib's.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

noncomputable section

namespace HodgePilot.PointEvalOpen

open HodgePilot HodgePilot.Analytic HodgePilot.DeRhamPresheaf
open HodgePilot.HodgeFlagAffine

variable {X : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)}

/-! ## 1. The ⊤-identification -/

/-- **The ⊤-identification** (stated once; every transport in this file
goes through this lemma and nothing else): on the one-point space
`Spec ℂ`, the preimage of any open containing the underlying Zariski
point of `pt` is everything. -/
theorem preimage_eq_top (pt : SPoints sX) {U : X.Opens} (hU : toSpace sX pt ∈ U) :
    pt.1 ⁻¹ᵁ U = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = IsLocalRing.closedPoint ℂ :=
    Subsingleton.elim (α := PrimeSpectrum ℂ) x _
  rw [hx]
  exact hU

/-! ## 2. The evaluation at opens -/

/-- Transport of `appLE`-evaluations along restriction of sections: the
raw (section-level) form of the restriction compatibility. -/
theorem appLE_res (pt : SPoints sX) {U V : X.Opens} (hUV : U ≤ V)
    (hU : toSpace sX pt ∈ U) (hV : toSpace sX pt ∈ V) (b : Sec (cRingHom sX) V) :
    pt.1.appLE U ⊤ (preimage_eq_top pt hU).ge (res (cRingHom sX) hUV b) =
      pt.1.appLE V ⊤ (preimage_eq_top pt hV).ge b :=
  congrArg (fun g : Γ(X, V) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) => g b)
    (Scheme.Hom.map_appLE pt.1 (preimage_eq_top pt hU).ge (homOfLE hUV).op)

/-- At `U = ⊤` the `appLE`-evaluation is the global `appTop` (the
⊤-transport collapses on the one-point space). -/
theorem appLE_top (pt : SPoints sX)
    (e : (⊤ : (Spec (CommRingCat.of ℂ)).Opens) ≤ pt.1 ⁻¹ᵁ (⊤ : X.Opens))
    (b : Sec (cRingHom sX) ⊤) :
    pt.1.appLE ⊤ ⊤ e b = pt.1.appTop b := by
  show (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE e).op (pt.1.app ⊤ b) =
    pt.1.appTop b
  have h1 : (Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE e).op =
      𝟙 Γ(Spec (CommRingCat.of ℂ), ⊤) :=
    (congrArg (Spec (CommRingCat.of ℂ)).presheaf.map
      (show (homOfLE e).op = 𝟙 (op (⊤ : (Spec (CommRingCat.of ℂ)).Opens)) from rfl)).trans
      ((Spec (CommRingCat.of ℂ)).presheaf.map_id _)
  exact congrArg
    (fun g : Γ(Spec (CommRingCat.of ℂ), ⊤) ⟶ Γ(Spec (CommRingCat.of ℂ), ⊤) =>
      g (pt.1.app ⊤ b)) h1

/-- **The evaluation of sections over `U` at a scheme-theoretic
ℂ-point**: pull the section back along the point `Spec ℂ ⟶ X` — through
the ⊤-identification `preimage_eq_top` of the one-point space — and read
the result through the global-sections identification of `Spec ℂ`.  A
ℂ-algebra character on the section ring of `U` (the ℂ-algebra structure
is the one induced by the structure morphism, `DeRhamPresheaf.Sec`).
Extends `HodgeFlagAffine.sPointEval` (the case `U = ⊤`,
`sPointEvalOpen_top`). -/
def sPointEvalOpen (pt : SPoints sX) {U : X.Opens} (hU : toSpace sX pt ∈ U) :
    Sec (cRingHom sX) U →ₐ[ℂ] ℂ :=
  { ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp
      (pt.1.appLE U ⊤ (preimage_eq_top pt hU).ge).hom :
      Sec (cRingHom sX) U →+* ℂ) with
    commutes' := fun z => by
      show (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (pt.1.appLE U ⊤ (preimage_eq_top pt hU).ge
          (algebraMap ℂ (Sec (cRingHom sX) U) z)) = algebraMap ℂ ℂ z
      rw [show algebraMap ℂ (Sec (cRingHom sX) U) z =
          res (cRingHom sX) (le_top : U ≤ ⊤) (algebraMap ℂ (Sec (cRingHom sX) ⊤) z) from
          ((res (cRingHom sX) (le_top : U ≤ ⊤)).commutes z).symm,
        appLE_res pt (le_top : U ≤ ⊤) hU trivial, appLE_top pt]
      exact (sPointEval pt).commutes z }

theorem sPointEvalOpen_apply (pt : SPoints sX) {U : X.Opens} (hU : toSpace sX pt ∈ U)
    (b : Sec (cRingHom sX) U) :
    sPointEvalOpen pt hU b =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (pt.1.appLE U ⊤ (preimage_eq_top pt hU).ge b) := rfl

/-- **Restriction compatibility along `U ≤ V`**: evaluating the
restriction of a section is evaluating the section. -/
theorem sPointEvalOpen_res_le (pt : SPoints sX) {U V : X.Opens} (hUV : U ≤ V)
    (hU : toSpace sX pt ∈ U) (hV : toSpace sX pt ∈ V) (b : Sec (cRingHom sX) V) :
    sPointEvalOpen pt hU (res (cRingHom sX) hUV b) = sPointEvalOpen pt hV b :=
  congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom t)
    (appLE_res pt hUV hU hV b)

/-- At `U = ⊤` the evaluation at opens is the intrinsic global
evaluation `sPointEval`. -/
theorem sPointEvalOpen_top (pt : SPoints sX) (hT : toSpace sX pt ∈ (⊤ : X.Opens))
    (b : Sec (cRingHom sX) ⊤) :
    sPointEvalOpen pt hT b = sPointEval pt b :=
  congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom t)
    (appLE_top pt (preimage_eq_top pt hT).ge b)

/-- **Agreement with the global evaluation on restrictions of global
sections**. -/
theorem sPointEvalOpen_res (pt : SPoints sX) {U : X.Opens} (hU : toSpace sX pt ∈ U)
    (b : Sec (cRingHom sX) ⊤) :
    sPointEvalOpen pt hU (res (cRingHom sX) (le_top : U ≤ ⊤) b) = sPointEval pt b :=
  (sPointEvalOpen_res_le pt (le_top : U ≤ ⊤) hU trivial b).trans
    (sPointEvalOpen_top pt trivial b)

/-! ## 3. The non-vanishing bridge at opens -/

/-- **The preimage bridge at opens**: the underlying Zariski point of a
ℂ-point lies in the basic open of a section over `U` exactly when the
evaluation over `U` does not vanish. -/
theorem toSpace_mem_basicOpen_iff_open (pt : SPoints sX) {U : X.Opens}
    (hU : toSpace sX pt ∈ U) (f : Sec (cRingHom sX) U) :
    toSpace sX pt ∈ X.basicOpen f ↔ sPointEvalOpen pt hU f ≠ 0 := by
  have h2 : pt.1 ⁻¹ᵁ X.basicOpen f =
      PrimeSpectrum.basicOpen (sPointEvalOpen pt hU f) :=
    calc pt.1 ⁻¹ᵁ X.basicOpen f
        = (Spec (CommRingCat.of ℂ)).basicOpen (pt.1.app U f) :=
          Scheme.preimage_basicOpen pt.1 f
      _ = ⊤ ⊓ (Spec (CommRingCat.of ℂ)).basicOpen (pt.1.app U f) := (top_inf_eq _).symm
      _ = (Spec (CommRingCat.of ℂ)).basicOpen
            ((Spec (CommRingCat.of ℂ)).presheaf.map
              (homOfLE (preimage_eq_top pt hU).ge).op (pt.1.app U f)) :=
          (Scheme.basicOpen_res (Spec (CommRingCat.of ℂ)) (pt.1.app U f)
            (homOfLE (preimage_eq_top pt hU).ge).op).symm
      _ = PrimeSpectrum.basicOpen (sPointEvalOpen pt hU f) :=
          basicOpen_eq_of_affine' _
  have h3 : IsLocalRing.closedPoint ℂ ∈
      PrimeSpectrum.basicOpen (sPointEvalOpen pt hU f) ↔
      sPointEvalOpen pt hU f ≠ 0 := by
    rw [PrimeSpectrum.mem_basicOpen,
      show (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ from IsLocalRing.maximalIdeal_eq_bot]
    exact not_congr (Ideal.mem_bot)
  have h0 : toSpace sX pt ∈ X.basicOpen f ↔
      IsLocalRing.closedPoint ℂ ∈ pt.1 ⁻¹ᵁ X.basicOpen f := Iff.rfl
  have h6 : (IsLocalRing.closedPoint ℂ ∈ pt.1 ⁻¹ᵁ X.basicOpen f) =
      (IsLocalRing.closedPoint ℂ ∈
        PrimeSpectrum.basicOpen (sPointEvalOpen pt hU f)) :=
    congrArg (fun V : (Spec (CommRingCat.of ℂ)).Opens =>
      IsLocalRing.closedPoint ℂ ∈ V) h2
  exact (h0.trans (Iff.of_eq h6)).trans h3

end HodgePilot.PointEvalOpen
