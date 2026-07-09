import HodgePilot.DeRham
import HodgePilot.DeRhamPresheaf
import HodgePilot.Hyper

/-! # The logarithmic differential (dlog): ring level, units sheaf, and the
presheaf-level dlog chain map

This module is stage 1 of the p = 1 cycle-class (first-Chern-class) campaign.
It provides, at the pinned Mathlib:

**Ring level** (for a commutative `A`-algebra `B`):

* `HodgePilot.DLog.dlog u = u⁻¹ • du ∈ DR A B 1` — the logarithmic
  differential of a unit `u : Bˣ`, on the presented algebraic de Rham complex
  of `HodgePilot.DeRham`;
* `dlog_mul`, `dlog_one`, `dlog_inv`, and the packaging
  `dlogHom : Additive Bˣ →+ DR A B 1` — `dlog` is a homomorphism from the
  unit group to the additive group of 1-forms;
* `d_dlog : d (dlog u) = 0` — closedness (no fractions ever appear: the proof
  is alternation + the Leibniz rule + unit cancellation);
* `map_dlog` — functoriality along `A`-algebra maps.

**The sheaf of units of a scheme** `X`:

* `unitsAb X` — `O_X^*` as a sheaf of (additively written) abelian groups on
  the small Zariski site of `X`, with sections over `U` *definitionally*
  `Additive Γ(X, U)ˣ` (`unitsAb_sections`) and restriction maps definitionally
  `Units.map` of the restriction of the structure sheaf (`unitsAb_restrict`);
* `unitsH X n = Sheaf.H (unitsAb X) n` — its sheaf cohomology, an
  `AddCommGroup`; `unitsH1 X = H^1(X, O_X^*)`;
* `unitsAffine X` — the same sheaf transported to the small *affine* Zariski
  site `X.AffineZariskiSite` along Mathlib's comparison-lemma equivalence,
  with the same definitional sections (`unitsAffine_sections`).

**The presheaf-level dlog chain map** (for `φ : R →+* Γ(X, ⊤)`, the setting
of `HodgePilot.DeRhamPresheaf`):

* `dlogOpens φ : (unitsAb X).obj ⟶ drAbOpens φ 1` — the morphism of presheaves
  of abelian groups with components `dlogHom` and naturality `map_dlog`
  (target: the degree-1 de Rham presheaf, coefficients forgotten to abelian
  groups);
* `dlogOpens_comp_dAbOpens : dlogOpens φ ≫ dAbOpens φ 1 = 0` — presheaf-level
  closedness;
* `dlogSingle φ : (single at degree 1).obj (unitsAb X).obj ⟶
  brutalTruncGE (reindexZ (drComplexAbOpens φ)) 1` — the dlog **chain map**
  from the single complex of the units presheaf into the brutally truncated
  (σ≥1) reindexed de Rham complex of presheaves, in the vocabulary of
  `HodgePilot.Hyper`; `dlogSingleFull φ` is the composite into the
  untruncated complex, and `dlogSingle_ι` is the factoring
  `dlogSingle ≫ ι(σ≥1) = dlogSingleFull` (this factoring is what will make
  membership of the eventual `c₁` in `F^1` definitional);
* site-level restrictions of all of the above along
  `Scheme.AffineZariskiSite.toOpensFunctor` (`dlogSite`, `dlogSingleSite`, …);
* `chernShape`, `singleShiftedHom` — the generic degree-1 bridge
  `Ext Z M 1 →+ ℍ^2(Z, L)` induced by any chain map `(single 1).obj M ⟶ L`
  (via `SingleFunctors.shiftIso`), at abelian-category generality.

## Interface contract toward `c₁` (for the scheme-level assembly stage)

This module deliberately stops at the presheaf level: the de Rham SHEAF on
the affine Zariski site and the scheme-level hypercohomology assembly are a
separate concurrent stage, and nothing here imports or anticipates its file.
The assembly stage obtains `c₁` from this module's exports as follows:

1. its sheaf-level de Rham complex receives `dlogSingleSite`/`dlogSingle`
   through `presheafToSheaf` (sheafification of a presheaf morphism) or
   through its sheaf-condition proof directly, giving a chain map
   `u : (single 1).obj (units) ⟶ σ≥1 K_dR` **of sheaves**;
2. `chernShape Z M L u` at `Z :=` the constant sheaf `zConstSheaf`,
   `M := unitsAffine X` (or `unitsAb X` after transport) then IS
   `c₁ : Sheaf.H (units) 1 →+ ℍ²(Z, σ≥1 K_dR)` — the source needs no
   identification because `Sheaf.H` is *definitionally* an `Ext` group;
3. postcomposing `hyperHMap _ (ιBrutalTruncGE K_dR 1) 2` lands the image in
   `hodgeFiltration … 1 2 = F¹ℍ²` by definition (it is the range of exactly
   that map), with the factoring lemma shaped like `dlogSingle_ι`.

## Claim discipline

The objects constructed here entitle exactly: "the logarithmic differential
`dlog : Bˣ → Ω¹_{B/A}` of a commutative algebra — a group homomorphism into
the additive group of 1-forms, with `d (dlog u) = 0` and functoriality — on
the presented algebraic de Rham complex; the sheaf of units `O_X^*` of a
scheme as an abelian sheaf on the (small and small affine) Zariski site, and
its sheaf cohomology `H^n(X, O_X^*)`; and the dlog chain map at presheaf
level." `H^1(X, O_X^*)` is *classically* the Picard group; **no Picard group
is constructed here and no such identification is claimed** (the pin has no
scheme-level `Pic`). No cycle class map, no first Chern class map, no `CH^1`,
no line bundles, no Čech comparison, no Hodge-theoretic statement of any kind
is constructed or claimed. The name `c₁` above refers to a map that does
**not** exist in this module; only its presheaf-level ingredients do.

## Credits

The de Rham layer is `HodgePilot/DeRham.lean` (Kähler-differential
presentation after A. Cavalleri and A. Yang); the presheaf layer is
`HodgePilot/DeRhamPresheaf.lean` on Andrew Yang's small affine Zariski site;
the hypercohomology vocabulary is `HodgePilot/Hyper.lean` on J. Riou's
derived-category and `Ext` framework, and `Sheaf.H` is Riou's sheaf
cohomology.
-/

noncomputable section

open CategoryTheory

namespace HodgePilot

namespace DLog

/-! ## Ring level: `dlog` on the presented de Rham complex -/

section RingLevel

open Finsupp Function HodgePilot.DeRham

universe u v

section Konst

variable (B : Type v)

/-- The constant 1-tuple at `x`. -/
def konst (x : B) : Fin 1 → B := fun _ => x

theorem update_konst (x y : B) (i : Fin 1) : update (konst B x) i y = konst B y :=
  funext fun j => update_fin_one_apply B (konst B x) i y j

end Konst

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]

/-- Slot additivity for 1-tuple generators, constant-tuple form. -/
theorem gen_konst_add (x y : B) :
    gen A B (konst B (x + y)) = gen A B (konst B x) + gen A B (konst B y) := by
  have h := gen_update_add A B (konst B 1) 0 x y
  rwa [update_konst, update_konst, update_konst] at h

/-- The Leibniz rule for 1-tuple generators, constant-tuple form. -/
theorem gen_konst_mul (x y : B) :
    gen A B (konst B (x * y)) = x • gen A B (konst B y) + y • gen A B (konst B x) := by
  have h := gen_update_mul A B (konst B 1) 0 x y
  rwa [update_konst, update_konst, update_konst] at h

/-- Constants from `A` die, constant-tuple form. -/
theorem gen_konst_algebraMap (a : A) : gen A B (konst B (algebraMap A B a)) = 0 := by
  have h := gen_update_algebraMap A B (konst B 1) 0 a
  rwa [update_konst] at h

theorem gen_konst_one : gen A B (konst B 1) = 0 := by
  have h := gen_konst_algebraMap A B 1
  rwa [map_one] at h

/-- **dlog of a unit**: `dlog u = u⁻¹ • du ∈ Ω¹_{B/A}` (the degree-1 term of
the presented de Rham complex). -/
def dlog (u : Bˣ) : DR A B 1 :=
  ((u⁻¹ : Bˣ) : B) • gen A B (konst B (u : B))

/-- `dlog` is a homomorphism from the unit group:
`dlog (u * v) = dlog u + dlog v`. -/
theorem dlog_mul (u v : Bˣ) : dlog A B (u * v) = dlog A B u + dlog A B v := by
  have h1 : ((((u * v)⁻¹ : Bˣ) : B)) * (u : B) = ((v⁻¹ : Bˣ) : B) := by
    rw [← Units.val_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have h2 : ((((u * v)⁻¹ : Bˣ) : B)) * (v : B) = ((u⁻¹ : Bˣ) : B) := by
    rw [← Units.val_mul, mul_inv_rev, mul_comm (v⁻¹) (u⁻¹), mul_assoc,
      inv_mul_cancel, mul_one]
  rw [dlog, Units.val_mul, gen_konst_mul, smul_add, smul_smul, smul_smul, h1, h2,
    add_comm]
  rfl

theorem dlog_one : dlog A B 1 = 0 := by
  rw [dlog]
  have h : ((1 : Bˣ) : B) = (1 : B) := rfl
  rw [h, gen_konst_one A B, smul_zero]

/-- `dlog` packaged as an additive homomorphism on `Additive Bˣ`. -/
def dlogHom : Additive Bˣ →+ DR A B 1 :=
  AddMonoidHom.mk' (fun u => dlog A B u.toMul) (fun _ _ => dlog_mul A B _ _)

@[simp] theorem dlogHom_apply (u : Additive Bˣ) :
    dlogHom A B u = dlog A B u.toMul := rfl

theorem dlog_inv (u : Bˣ) : dlog A B u⁻¹ = - dlog A B u := by
  have h : dlog A B u⁻¹ + dlog A B u = 0 := by
    rw [← dlog_mul, inv_mul_cancel, dlog_one]
  exact eq_neg_of_add_eq_zero_left h

/-- **Closedness**: `d (dlog u) = 0` — the 1-form `du/u` is closed.  The
proof is pure alternation + Leibniz + unit cancellation; no fractions. -/
theorem d_dlog (u : Bˣ) : d A B 1 (dlog A B u) = 0 := by
  have hmk : dlog A B u =
      Submodule.Quotient.mk (single (konst B (u : B)) ((u⁻¹ : Bˣ) : B)) := by
    rw [mk_single_eq_smul_gen, dlog]
  rw [hmk, d_mk_single]
  -- goal: `gen A B (Fin.cons ↑u⁻¹ (konst B ↑u)) = 0`
  have hswap : gen A B (Fin.cons ((u : B)) (konst B (u : B))) = 0 :=
    gen_eq_zero A B (i := 0) (j := 1) (by decide)
      (by rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, Fin.cons_succ, Fin.cons_zero]; rfl)
  have hkey := gen_cons_mul A B (u : B) ((u⁻¹ : Bˣ) : B) (konst B (u : B))
  rw [Units.mul_inv, gen_cons_one, hswap, smul_zero, add_zero] at hkey
  have hsmul := congrArg (fun z => ((u⁻¹ : Bˣ) : B) • z) hkey.symm
  simpa [smul_smul, Units.inv_mul] using hsmul

/-- **Functoriality**: `dlog` commutes with the de Rham map of an `A`-algebra
homomorphism. -/
theorem map_dlog {B' : Type v} [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (u : Bˣ) :
    DeRham.map φ 1 (dlog A B u) =
      dlog A B' (Units.map (φ : B →* B') u) := by
  have hmk : dlog A B u =
      Submodule.Quotient.mk (single (konst B (u : B)) ((u⁻¹ : Bˣ) : B)) := by
    rw [mk_single_eq_smul_gen, dlog]
  rw [hmk, map_mk_single]
  have hc : φ ∘ konst B (u : B) = konst B' ((Units.map (φ : B →* B') u : B'ˣ) : B') := by
    funext j
    simp [konst, Units.coe_map]
  have hs : φ (((u⁻¹ : Bˣ) : B)) = (((Units.map (φ : B →* B') u)⁻¹ : B'ˣ) : B') := by
    rw [Units.coe_map_inv]
    rfl
  rw [hc, hs, mk_single_eq_smul_gen]
  rfl

end RingLevel

/-! ## Generic vocabulary: from a closed degree-1 map to a chain map into `σ≥1`

For a cochain complex `K` indexed by `ℕ` in a category with zero morphisms and
a zero object, a map `f : M ⟶ K.X 1` with `f ≫ K.d 1 2 = 0` induces chain maps
from the single complex of `M` in degree `1` into the reindexed complex
`reindexZ K` and into its brutal truncation `σ≥1 (reindexZ K)`, compatibly with
the inclusion of the truncation.  This is the degree-1 device that turns the
(pre)sheaf-level `dlog` into a chain map; it is stated generically so that the
scheme-level assembly stage can instantiate it for sheaves as well. -/

section SingleToTrunc

open HodgePilot.Hyper HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C] [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]

/-- The differential of the brutal truncation `σ≥p K` in a pair of degrees
`≥ p`, in terms of the differential of `K` (degreewise form of
`HodgePilot.Hyper.stupidTrunc_d_eq`). -/
theorem brutalTruncGE_d_eq (K : CochainComplex C ℤ) (p n m : ℤ) (hn : p ≤ n) (hm : p ≤ m) :
    (brutalTruncGE K p).d n m =
      (brutalTruncGEXIso K p n hn).hom ≫ K.d n m ≫ (brutalTruncGEXIso K p m hm).inv :=
  stupidTrunc_d_eq K (ComplexShape.embeddingUpIntGE p)
    (i := (n - p).toNat) (j := (m - p).toNat)
    (by rw [embeddingUpIntGE_f]; lia) (by rw [embeddingUpIntGE_f]; lia)

/-- The degreewise form of the inclusion of the brutal truncation, in degrees
`≥ p`: it is the canonical isomorphism `(σ≥p K).X n ≅ K.X n`. -/
theorem ιBrutalTruncGE_f (K : CochainComplex C ℤ) (p n : ℤ) (hn : p ≤ n) :
    (ιBrutalTruncGE K p).f n = (brutalTruncGEXIso K p n hn).hom :=
  ιStupidTrunc_f K (ComplexShape.embeddingUpIntGE p)
    (i := (n - p).toNat) (by rw [embeddingUpIntGE_f]; lia)

variable {M : C} {K : CochainComplex C ℕ}

/-- The differential of `reindexZ K` out of degree `1` kills `f`. -/
theorem comp_reindexZ_d_of_comp_d_eq_zero (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    (f ≫ (reindexZXIso K 1).inv) ≫ (reindexZ K).d 1 2 = 0 := by
  have hd : (reindexZ K).d (1 : ℤ) (2 : ℤ) =
      (reindexZXIso K 1).hom ≫ K.d 1 2 ≫ (reindexZXIso K 2).inv :=
    reindexZ_d_eq K 1 2
  rw [Category.assoc, hd, Iso.inv_hom_id_assoc, ← Category.assoc, hf,
    Limits.zero_comp]

/-- A map `f : M ⟶ K.X 1` with `f ≫ d = 0` as a chain map from the single
complex in degree `1` to the reindexed complex `reindexZ K`. -/
def singleToReindexZ (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    (single C (ComplexShape.up ℤ) 1).obj M ⟶ reindexZ K :=
  mkHomFromSingle (f ≫ (reindexZXIso K 1).inv) (fun k hk => by
    obtain rfl : k = 2 := by
      have h2 : (1 : ℤ) + 1 = k := hk
      lia
    exact comp_reindexZ_d_of_comp_d_eq_zero f hf)

/-- A map `f : M ⟶ K.X 1` with `f ≫ d = 0` as a chain map from the single
complex in degree `1` to the **brutal truncation** `σ≥1 (reindexZ K)`. -/
def singleToBrutalTruncGE (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    (single C (ComplexShape.up ℤ) 1).obj M ⟶ brutalTruncGE (reindexZ K) 1 :=
  mkHomFromSingle
    (f ≫ (reindexZXIso K 1).inv ≫ (brutalTruncGEXIso (reindexZ K) 1 1 le_rfl).inv)
    (fun k hk => by
      obtain rfl : k = 2 := by
        have h2 : (1 : ℤ) + 1 = k := hk
        lia
      rw [brutalTruncGE_d_eq (reindexZ K) 1 1 2 le_rfl (by lia)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, ← Category.assoc,
        comp_reindexZ_d_of_comp_d_eq_zero f hf, Limits.zero_comp])

@[simp] theorem singleToReindexZ_f_one (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    (singleToReindexZ f hf).f 1 =
      (singleObjXSelf (ComplexShape.up ℤ) 1 M).hom ≫ f ≫ (reindexZXIso K 1).inv :=
  mkHomFromSingle_f _ _

@[simp] theorem singleToBrutalTruncGE_f_one (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    (singleToBrutalTruncGE f hf).f 1 =
      (singleObjXSelf (ComplexShape.up ℤ) 1 M).hom ≫ f ≫ (reindexZXIso K 1).inv ≫
        (brutalTruncGEXIso (reindexZ K) 1 1 le_rfl).inv :=
  mkHomFromSingle_f _ _

/-- The chain map into the truncation, followed by the inclusion of the
truncation, is the chain map into the full complex: the factoring through
`σ≥1` that makes `F^1`-membership definitional downstream. -/
theorem singleToBrutalTruncGE_ι (f : M ⟶ K.X 1) (hf : f ≫ K.d 1 2 = 0) :
    singleToBrutalTruncGE f hf ≫ ιBrutalTruncGE (reindexZ K) 1 =
      singleToReindexZ f hf := by
  apply from_single_hom_ext
  rw [HomologicalComplex.comp_f, singleToBrutalTruncGE_f_one f hf,
    singleToReindexZ_f_one f hf, ιBrutalTruncGE_f (reindexZ K) 1 1 le_rfl]
  simp

end SingleToTrunc

/-! ## Generic vocabulary: the degree-1 `Ext`-to-`ℍ²` bridge -/

section ChernShape

open HodgePilot.Hyper

universe w' w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The canonical class in `ℍ^1(M, M[at degree 1])`: the identity of `M`, seen
through the identification of the single complex in degree 1 with the shift of
the single complex in degree 0.  Composition with this class converts
`Ext^n(Z, M)` classes into `ℍ^{n+1}(Z, K)` classes along any chain map out of
the single complex of `M` in degree 1. -/
def singleShiftedHom (M : C) :
    hyperH M ((CochainComplex.singleFunctor C 1).obj M) (1 : ℤ) :=
  ((DerivedCategory.singleFunctors C).shiftIso 1 0 1 (by lia)).symm.hom.app M

variable [HasExt.{w'} C]

/-- The composite shape of the degree-1 cycle-class-type maps:
`Ext Z M 1 →+ ℍ²(Z, L)` induced by a chain map `u` from the single complex of
`M` in degree 1 into `L` — composition with the image of `singleShiftedHom`
under `hyperHMap u`.  (For `Z` a constant sheaf, the source is *definitionally*
Mathlib's sheaf cohomology `Sheaf.H M 1`.) -/
def chernShape (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 1).obj M ⟶ L) :
    Abelian.Ext Z M 1 →+ hyperH Z L 2 :=
  AddMonoidHom.mk'
    (fun x => x.hom.comp (hyperHMap M u 1 (singleShiftedHom M)) (by lia))
    (fun x y => by
      rw [Abelian.Ext.add_hom]
      exact ShiftedHom.add_comp _ _ _ _)

theorem chernShape_apply (Z M : C) (L : CochainComplex C ℤ)
    (u : (CochainComplex.singleFunctor C 1).obj M ⟶ L) (x : Abelian.Ext Z M 1) :
    chernShape Z M L u x = x.hom.comp (hyperHMap M u 1 (singleShiftedHom M)) (by lia) :=
  rfl

omit [HasDerivedCategory.{w} C] [HasExt.{w'} C] in
/-- The single complex spelled through `CochainComplex.singleFunctor` (the
spelling `chernShape` consumes) is definitionally the one the `SingleToTrunc`
constructors produce, so `singleToBrutalTruncGE`-type chain maps can be fed to
`chernShape` directly. -/
theorem singleFunctor_obj_eq (M : C) :
    (CochainComplex.singleFunctor C 1).obj M =
      ((HomologicalComplex.single C (ComplexShape.up ℤ) 1).obj M : CochainComplex C ℤ) :=
  rfl

end ChernShape

/-! ## The sheaf of units of a scheme -/

section UnitsSheaf

open AlgebraicGeometry TopologicalSpace Opposite

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

universe u

/-- Pin gap (gotcha W2-G1): `CommGrpCat.toAddCommGrp` (one half of
`commGroupAddCommGroupEquivalence`) has no `IsEquivalence` instance registered
at this Mathlib; supply it by definitional unfolding. -/
instance instToAddCommGrpIsEquivalence : CommGrpCat.toAddCommGrp.{u}.IsEquivalence :=
  inferInstanceAs commGroupAddCommGroupEquivalence.functor.IsEquivalence

/-- The composite functor taking a commutative ring to the additively-written
abelian group of its units. -/
def ringUnitsAb : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat.{u} CommMonCat.{u} ⋙ CommMonCat.units.{u} ⋙
    CommGrpCat.toAddCommGrp

instance instRingUnitsAbPreservesLimits :
    Limits.PreservesLimitsOfSize.{u, u} ringUnitsAb.{u} := by
  unfold ringUnitsAb
  infer_instance

/-- **The sheaf of units** `O_X^*` of a scheme, as a sheaf of (additively
written) abelian groups on the small Zariski site. -/
def unitsAb (X : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (sheafCompose _ ringUnitsAb.{u}).obj X.sheaf

/-- Sections of the units sheaf over `U` are *definitionally* the (additively
written) units of `Γ(X, U)`. -/
theorem unitsAb_sections (X : Scheme.{u}) (U : X.Opens) :
    (unitsAb X).obj.obj (op U) = AddCommGrpCat.of (Additive (Γ(X, U))ˣ) :=
  rfl

/-- The restriction maps of the units sheaf are *definitionally* `Units.map`
of the restriction maps of the structure sheaf. -/
theorem unitsAb_restrict (X : Scheme.{u}) {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) :
    (unitsAb X).obj.map i =
      AddCommGrpCat.ofHom (MonoidHom.toAdditive
        (Units.map ((X.presheaf.map i).hom : Γ(X, U.unop) →* Γ(X, V.unop)))) :=
  rfl

/-- The sheaf cohomology `H^n(X, O_X^*)` of the units sheaf, on the small
Zariski site (all instances synthesize on this small site, in universe `u` —
gotcha W2-G3: do not ascribe `Type (u+1)`).  `H^1(X, O_X^*)` is *classically*
the Picard group; **no Picard group is constructed and no such identification
is claimed**. -/
abbrev unitsH (X : Scheme.{u}) (n : ℕ) : Type u :=
  Sheaf.H (unitsAb X) n

instance instAddCommGroupUnitsH (X : Scheme.{u}) (n : ℕ) :
    AddCommGroup (unitsH X n) := by
  unfold unitsH
  infer_instance

/-- `H^1(X, O_X^*)`, the source of the eventual `c₁`. -/
abbrev unitsH1 (X : Scheme.{u}) : Type u := unitsH X 1

/-- The units sheaf transported to the small **affine** Zariski site along the
comparison-lemma equivalence of Mathlib's `Scheme.AffineZariskiSite`. -/
def unitsAffine (X : Scheme.{u}) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u} :=
  (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).inverse.obj
    (unitsAb X)

/-- The underlying presheaf of the affine-site units sheaf is *definitionally*
the restriction of the units presheaf along the inclusion of the site. -/
theorem unitsAffine_presheaf (X : Scheme.{u}) :
    (unitsAffine X).obj =
      (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ (unitsAb X).obj :=
  rfl

/-- Sections of the affine-site units sheaf over an affine open `U` are
*definitionally* the (additively written) units of `Γ(X, U)`. -/
theorem unitsAffine_sections (X : Scheme.{u}) (U : X.AffineZariskiSite) :
    (unitsAffine X).obj.obj (op U) =
      AddCommGrpCat.of (Additive (Γ(X, U.toOpens))ˣ) :=
  rfl

/-- Sheaf cohomology of the units sheaf on the small affine Zariski site.
Its identification with `unitsH` along the site equivalence is *not* provided
here; a `c₁` stated with this group as source honestly says "`H^1` of the
small affine Zariski site". -/
abbrev unitsAffineH (X : Scheme.{u}) (n : ℕ) : Type u :=
  Sheaf.H (unitsAffine X) n

instance instAddCommGroupUnitsAffineH (X : Scheme.{u}) (n : ℕ) :
    AddCommGroup (unitsAffineH X n) := by
  unfold unitsAffineH
  infer_instance

end UnitsSheaf

/-! ## The presheaf-level dlog chain map -/

section PresheafDLog

open AlgebraicGeometry Opposite HodgePilot.DeRhamPresheaf HodgePilot.Hyper
  HomologicalComplex

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

universe v u

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

/-- The degree-`p` de Rham presheaf on the opens of `X`, with coefficients
forgotten from `R`-modules to abelian groups. -/
def drAbOpens (p : ℕ) : (X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  presheafOpens φ p ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}

@[simp] theorem drAbOpens_obj (p : ℕ) (U : (X.Opens)ᵒᵖ) :
    (drAbOpens φ p).obj U = AddCommGrpCat.of (DeRham.DR R (Sec φ U.unop) p) :=
  rfl

theorem drAbOpens_map (p : ℕ) {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V) :
    (drAbOpens φ p).map i =
      AddCommGrpCat.ofHom (DeRham.map (res φ i.unop.le) p).toAddMonoidHom :=
  rfl

/-- The exterior differential on the abelian-group-valued de Rham
presheaves. -/
def dAbOpens (p : ℕ) : drAbOpens φ p ⟶ drAbOpens φ (p + 1) :=
  Functor.whiskerRight (dOpens φ p) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

@[simp] theorem dAbOpens_app (p : ℕ) (U : (X.Opens)ᵒᵖ) :
    (dAbOpens φ p).app U =
      AddCommGrpCat.ofHom (DeRham.d R (Sec φ U.unop) p).toAddMonoidHom :=
  rfl

theorem dAbOpens_comp_dAbOpens (p : ℕ) : dAbOpens φ p ≫ dAbOpens φ (p + 1) = 0 := by
  ext U x
  exact DFunLike.congr_fun (DeRham.d_comp_d R (Sec φ U.unop) p) x

/-- The de Rham complex of abelian-group-valued presheaves on the opens
of `X`. -/
def drComplexAbOpens : CochainComplex ((X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun p => drAbOpens φ p) (fun p => dAbOpens φ p)
    (fun p => dAbOpens_comp_dAbOpens φ p)

@[simp] theorem drComplexAbOpens_X (p : ℕ) :
    (drComplexAbOpens φ).X p = drAbOpens φ p := rfl

@[simp] theorem drComplexAbOpens_d (p : ℕ) :
    (drComplexAbOpens φ).d p (p + 1) = dAbOpens φ p :=
  CochainComplex.of_d (fun q => drAbOpens φ q) (fun q => dAbOpens φ q) p

/-- **The dlog morphism of presheaves**: from the units presheaf of `X` (the
underlying presheaf of the units sheaf) to the degree-1 de Rham presheaf,
with components `dlogHom` and naturality `map_dlog`. -/
def dlogOpens : (unitsAb X).obj ⟶ drAbOpens φ 1 where
  app U := AddCommGrpCat.ofHom (dlogHom R (Sec φ U.unop))
  naturality {U V} i := by
    ext u
    exact (map_dlog R (Sec φ U.unop) (res φ i.unop.le) u.toMul).symm

@[simp] theorem dlogOpens_app (U : (X.Opens)ᵒᵖ) :
    (dlogOpens φ).app U = AddCommGrpCat.ofHom (dlogHom R (Sec φ U.unop)) :=
  rfl

/-- Presheaf-level closedness of dlog. -/
theorem dlogOpens_comp_dAbOpens : dlogOpens φ ≫ dAbOpens φ 1 = 0 := by
  ext U u
  exact d_dlog R (Sec φ U.unop) u.toMul

theorem dlogOpens_comp_d : dlogOpens φ ≫ (drComplexAbOpens φ).d 1 2 = 0 := by
  have h : (drComplexAbOpens φ).d 1 2 = dAbOpens φ 1 := drComplexAbOpens_d φ 1
  rw [h]
  exact dlogOpens_comp_dAbOpens φ

/-- **The presheaf-level dlog chain map** into the brutally truncated (σ≥1)
reindexed de Rham complex of presheaves on the opens of `X`. -/
def dlogSingle :
    (single ((X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.up ℤ) 1).obj
        (unitsAb X).obj ⟶
      brutalTruncGE (reindexZ (drComplexAbOpens φ)) 1 :=
  singleToBrutalTruncGE (K := drComplexAbOpens φ) (dlogOpens φ) (dlogOpens_comp_d φ)

/-- The dlog chain map into the full (untruncated) reindexed de Rham complex
of presheaves. -/
def dlogSingleFull :
    (single ((X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.up ℤ) 1).obj
        (unitsAb X).obj ⟶
      reindexZ (drComplexAbOpens φ) :=
  singleToReindexZ (K := drComplexAbOpens φ) (dlogOpens φ) (dlogOpens_comp_d φ)

/-- The factoring of the dlog chain map through the brutal truncation `σ≥1`. -/
theorem dlogSingle_ι :
    dlogSingle φ ≫ ιBrutalTruncGE (reindexZ (drComplexAbOpens φ)) 1 =
      dlogSingleFull φ :=
  singleToBrutalTruncGE_ι _ _

/-! ### Site level: restriction to the small affine Zariski site -/

/-- Restriction of abelian-group-valued presheaves from the opens of `X` to
the small affine Zariski site. -/
def siteRestrict (X : Scheme.{u}) :
    ((X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤
      ((X.AffineZariskiSite)ᵒᵖ ⥤ AddCommGrpCat.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineZariskiSite.toOpensFunctor X).op

instance instSiteRestrictAdditive (X : Scheme.{u}) : (siteRestrict X).Additive := by
  unfold siteRestrict
  infer_instance

/-- The degree-`p` de Rham presheaf on the affine site, with abelian-group
values; definitionally `presheafSite φ p ⋙ forget₂ _ _`
(`drAbSite_eq_presheafSite`). -/
def drAbSite (p : ℕ) : (X.AffineZariskiSite)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (siteRestrict X).obj (drAbOpens φ p)

theorem drAbSite_eq_presheafSite (p : ℕ) :
    drAbSite φ p = presheafSite φ p ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} :=
  rfl

/-- The site-level de Rham complex of abelian-group-valued presheaves. -/
def drComplexAbSite :
    CochainComplex ((X.AffineZariskiSite)ᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ :=
  ((siteRestrict X).mapHomologicalComplex (ComplexShape.up ℕ)).obj (drComplexAbOpens φ)

@[simp] theorem drComplexAbSite_X (p : ℕ) :
    (drComplexAbSite φ).X p = drAbSite φ p := rfl

theorem drComplexAbSite_d (p : ℕ) :
    (drComplexAbSite φ).d p (p + 1) =
      Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op
        (dAbOpens φ p) := by
  show (siteRestrict X).map ((drComplexAbOpens φ).d p (p + 1)) = _
  rw [drComplexAbOpens_d]
  rfl

/-- The site-level dlog morphism, with source the underlying presheaf of the
affine-site units sheaf `unitsAffine X`. -/
def dlogSite : (unitsAffine X).obj ⟶ drAbSite φ 1 :=
  Functor.whiskerLeft (Scheme.AffineZariskiSite.toOpensFunctor X).op (dlogOpens φ)

@[simp] theorem dlogSite_app (U : (X.AffineZariskiSite)ᵒᵖ) :
    (dlogSite φ).app U = AddCommGrpCat.ofHom (dlogHom R (Sec φ U.unop.toOpens)) :=
  rfl

theorem dlogSite_comp_d : dlogSite φ ≫ (drComplexAbSite φ).d 1 2 = 0 := by
  show (siteRestrict X).map (dlogOpens φ) ≫
      (siteRestrict X).map ((drComplexAbOpens φ).d 1 2) = 0
  rw [← Functor.map_comp, dlogOpens_comp_d φ, Functor.map_zero]

/-- **The site-level dlog chain map** into the brutally truncated (σ≥1)
reindexed de Rham complex of presheaves on the small affine Zariski site. -/
def dlogSingleSite :
    (single ((X.AffineZariskiSite)ᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.up ℤ) 1).obj
        (unitsAffine X).obj ⟶
      brutalTruncGE (reindexZ (drComplexAbSite φ)) 1 :=
  singleToBrutalTruncGE (K := drComplexAbSite φ) (dlogSite φ) (dlogSite_comp_d φ)

/-- The site-level dlog chain map into the full (untruncated) complex. -/
def dlogSingleSiteFull :
    (single ((X.AffineZariskiSite)ᵒᵖ ⥤ AddCommGrpCat.{u}) (ComplexShape.up ℤ) 1).obj
        (unitsAffine X).obj ⟶
      reindexZ (drComplexAbSite φ) :=
  singleToReindexZ (K := drComplexAbSite φ) (dlogSite φ) (dlogSite_comp_d φ)

/-- The factoring of the site-level dlog chain map through `σ≥1`. -/
theorem dlogSingleSite_ι :
    dlogSingleSite φ ≫ ιBrutalTruncGE (reindexZ (drComplexAbSite φ)) 1 =
      dlogSingleSiteFull φ :=
  singleToBrutalTruncGE_ι _ _

end PresheafDLog

end DLog

end HodgePilot
