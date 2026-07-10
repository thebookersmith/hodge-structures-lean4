import HodgePilot.DeRhamPresheaf
import HodgePilot.DeRhamLocalize
import HodgePilot.Hyper
import HodgePilot.Betti

/-! # The de Rham sheaf and the de Rham hypercohomology of a scheme

For a scheme `X` with a ring hom `φ : R →+* Γ(X, ⊤)`, this file proves that the
degree-`p` de Rham presheaf on the small affine Zariski site
(`HodgePilot.DeRhamPresheaf.presheafSite`) satisfies the **sheaf condition**
for the span-⊤ topology, with no sheafification: the proof combines the
localization theorem for the presented de Rham terms
(`HodgePilot.DeRhamLocalize`) with the classical two-step gluing argument for
modules over a cover by basic opens.  It then assembles the resulting sheaves
into the de Rham complex of abelian sheaves on the site, transports the
objects to the sheaves on the underlying space along the dense-subsite
equivalence, and defines the **algebraic de Rham hypercohomology** of `X`
with its filtration by brutal truncation, using the hypercohomology
machinery of `HodgePilot.Hyper`.

## Main results

* `HodgePilot.DeRhamSheaf.isSheaf_presheafSite` — the degree-`p` de Rham
  presheaf on `X.AffineZariskiSite` is a sheaf (`ModuleCat R`-valued), and
  `isSheaf_presheafSiteAb` for the `AddCommGrpCat`-valued version;
* `HodgePilot.DeRhamSheaf.deRhamSheaf` / `deRhamSheafAb` — the bundled
  degree-`p` de Rham sheaves (no sheafification appears anywhere);
* `HodgePilot.DeRhamSheaf.deRhamSheafComplexN` / `deRhamSheafComplex` — the
  de Rham complex of abelian sheaves on the site (ℕ-indexed, and reindexed
  over ℤ);
* `HodgePilot.DeRhamSheaf.hyperHdR` — the de Rham hypercohomology
  `ℍ^n_dR(X) := ℍ^n(Z, Ω^•)` of the scheme, with
  `HodgePilot.DeRhamSheaf.hodgeFiltrationDR` the **naive (brutal-truncation)
  filtration** `F^p ℍ^n_dR(X)`;
* `HodgePilot.DeRhamSheaf.deRhamSheafSpace` / `deRhamSheafComplexSpaceN` —
  the transport of the de Rham sheaves and of their complex to the sheaves
  on the underlying topological space of `X`, along the dense-subsite
  equivalence `sheafEquiv` (object-level transport; the additivity of
  `sheafEquiv.functor` is proved here);
* named documentation `Prop`s (stated here, **never used**):
  `HyperHdRSpaceAgreement` (agreement of site-level and space-level
  hypercohomology) — now proved one module over, in
  `HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`, and still used
  nowhere — and `BettiDeRhamComparison` (the Betti–de Rham comparison for
  a smooth affine ℂ-algebra) — unproved and used nowhere.

## The sheaf condition

For an affine open `U` with section ring `B` and a set `s ⊆ B` with
`Ideal.span s = ⊤`, the sheaf axiom for the cover `{D(f) → U | f ∈ s}` is
exactly: `DR^p(B) → ∏ DR^p(B_f) ⇉ ∏ DR^p(B_{fg})` is an equalizer.  Both
halves are proved from `IsLocalizedModule (locMap) — HodgePilot.DeRhamLocalize`:

* *separatedness* (`eq_of_res_map_eq_of_span`): an element with vanishing
  difference in every `DR^p(B_f)` is killed by a power `f^K` for each `f`
  in a finite subcover, and `span {f^K} = ⊤`;
* *gluing* (`exists_glue`): local sections are written as `m_f / f^{N₁}`
  with a uniform denominator, compatibility on double overlaps produces the
  classical relation `g^N • M_f = f^N • M_g` after one more uniform power,
  and a partition of unity `1 = ∑ c_f f^N` assembles the global section.

The localization input enters through a transfer layer (`locToC`, `cToLoc`,
…) that moves `IsLocalizedModule` statements from the abstract carrier
`Localization.Away f` to the section rings `Γ(X, D(f))` of the scheme, using
`IsLocalization.Away` for affine opens (`isLocalization_away_site`).

## Claim discipline

The name `hodgeFiltrationDR` refers to the **naive** ("bête", brutal)
filtration by stupid truncation, as in `HodgePilot.Hyper`; **no**
Hodge-theoretic statement is made: no degeneration, no `H^{p,q}`
decomposition, and **no comparison theorem** with any other cohomology
theory is formalized, claimed, or implied.  The two documentation `Prop`s at
the end of this file are *names for open ends*: they are stated so that the
missing comparison arrows have precise types, they are never proved, never
assumed, and never used.  In particular nothing here makes the Hodge
conjecture statable.  On affine `X = Spec B` the hypercohomology of the
brutal filtration relates to `HodgePilot.deRhamCohomology` degreewise at the
complex level (affine "degeneracy" in the trivial, Stage-2 sense of
`HodgePilot.DeRham`); no scheme-level degeneracy statement is made anywhere.

## Credits

The small affine Zariski site, its topology (`span s = ⊤` covers), the
`sheafEquiv` with the space, and the `isLocalization_basicOpen` interface
are by Andrew Yang (`Mathlib/AlgebraicGeometry/Sites/SmallAffineZariski.lean`);
the module-gluing argument follows the classical proof (Hartshorne II.1.22 /
Stacks 01AC) implemented on the presented de Rham terms of
`HodgePilot.DeRham`; hypercohomology and the brutal truncation are
`HodgePilot.Hyper` on Joël Riou's derived-category and `Ext` infrastructure.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Finsupp

namespace HodgePilot

namespace DeRhamSheaf

/-! ## Transfer: the localization theorem on arbitrary localization carriers

`HodgePilot.DeRhamLocalize` proves `IsLocalizedModule (Submonoid.powers f)
(locMap A B f n)` with target the abstract localization
`DR A (Localization.Away f) n`.  The section rings of a scheme are
localizations in the `IsLocalization.Away` sense, not literally
`Localization.Away`, so we transfer the three consequences we need
(surjectivity up to a power, `exists_of_eq`, and cancellation of powers)
along the canonical algebra isomorphism. -/

section Transfer

universe w₁ w₂

open DeRham

variable (A : Type w₁) [CommRing A]

/-- Semilinearity of `DeRham.map` over source-ring scalars: the de Rham
functoriality map of `ψ : B' →ₐ[A] C'` is `ψ`-semilinear. -/
theorem map_smul_alg {B' C' : Type w₂} [CommRing B'] [CommRing C'] [Algebra A B']
    [Algebra A C'] (ψ : B' →ₐ[A] C') (n : ℕ) (b : B') (x : DR A B' n) :
    DeRham.map ψ n (b • x) = ψ b • DeRham.map ψ n x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  induction w using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, smul_zero, map_zero, smul_zero]
  | add w₁ w₂ h₁ h₂ =>
      rw [Submodule.Quotient.mk_add, smul_add, map_add, h₁, h₂, map_add, smul_add]
  | single t s =>
      have h1 : b • (Submodule.Quotient.mk (single t s) : DR A B' n) =
          Submodule.Quotient.mk (single t (b * s)) := by
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single']
      have h2 : ψ b • (Submodule.Quotient.mk (single (ψ ∘ t) (ψ s)) : DR A C' n) =
          Submodule.Quotient.mk (single (ψ ∘ t) (ψ b * ψ s)) := by
        rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single']
      rw [h1, map_mk_single, map_mk_single, h2, map_mul]

variable (B : Type w₂) [CommRing B] [Algebra A B] (f : B)
variable (C : Type w₂) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [IsLocalization.Away f C]

/-- The canonical `B`-algebra iso from the abstract localization to a
localization carrier `C`. -/
def locAlgEquiv : Localization.Away f ≃ₐ[B] C :=
  Localization.algEquiv (Submonoid.powers f) C

/-- The canonical map `Localization.Away f → C`, as an `A`-algebra hom. -/
def locToC : Localization.Away f →ₐ[A] C :=
  (locAlgEquiv B f C).toAlgHom.restrictScalars A

/-- The canonical map `C → Localization.Away f`, as an `A`-algebra hom. -/
def cToLoc : C →ₐ[A] Localization.Away f :=
  (locAlgEquiv B f C).symm.toAlgHom.restrictScalars A

theorem locToC_algebraMap (b : B) :
    locToC A B f C (algebraMap B (Localization.Away f) b) = algebraMap B C b :=
  (locAlgEquiv B f C).commutes b

theorem cToLoc_algebraMap (b : B) :
    cToLoc A B f C (algebraMap B C b) = algebraMap B (Localization.Away f) b :=
  (locAlgEquiv B f C).symm.commutes b

theorem locToC_comp_toAlgHom :
    (locToC A B f C).comp (IsScalarTower.toAlgHom A B (Localization.Away f)) =
      IsScalarTower.toAlgHom A B C := by
  ext b
  exact locToC_algebraMap A B f C b

theorem cToLoc_comp_toAlgHom :
    (cToLoc A B f C).comp (IsScalarTower.toAlgHom A B C) =
      IsScalarTower.toAlgHom A B (Localization.Away f) := by
  ext b
  exact cToLoc_algebraMap A B f C b

theorem drMap_locToC_locMap (n : ℕ) (x : DR A B n) :
    DeRham.map (locToC A B f C) n (locMap A B f n x) =
      DeRham.map (IsScalarTower.toAlgHom A B C) n x := by
  rw [locMap_eq_map, ← LinearMap.comp_apply, ← DeRham.map_comp, locToC_comp_toAlgHom]

theorem drMap_cToLoc_map (n : ℕ) (x : DR A B n) :
    DeRham.map (cToLoc A B f C) n (DeRham.map (IsScalarTower.toAlgHom A B C) n x) =
      locMap A B f n x := by
  rw [← LinearMap.comp_apply, ← DeRham.map_comp, cToLoc_comp_toAlgHom, locMap_eq_map]

theorem drMap_locToC_cToLoc (n : ℕ) (y : DR A C n) :
    DeRham.map (locToC A B f C) n (DeRham.map (cToLoc A B f C) n y) = y := by
  rw [← LinearMap.comp_apply, ← DeRham.map_comp]
  have h : (locToC A B f C).comp (cToLoc A B f C) = AlgHom.id A C := by
    ext c
    exact (locAlgEquiv B f C).apply_symm_apply c
  rw [h, DeRham.map_id, LinearMap.id_apply]

/-- Surjectivity of the de Rham restriction up to a power of `f`, on an
arbitrary localization carrier. -/
theorem exists_map_eq_pow_smul (n : ℕ) (y : DR A C n) :
    ∃ (z : DR A B n) (k : ℕ),
      algebraMap B C (f ^ k) • y = DeRham.map (IsScalarTower.toAlgHom A B C) n z := by
  obtain ⟨⟨z, s⟩, hs⟩ := locMap_surj A B f n (DeRham.map (cToLoc A B f C) n y)
  obtain ⟨k, hk⟩ := s.2
  have hk' : f ^ k = (s : B) := hk
  refine ⟨z, k, ?_⟩
  have h1 : algebraMap B (Localization.Away f) (f ^ k) •
      DeRham.map (cToLoc A B f C) n y = locMap A B f n z := by
    rw [algebraMap_smul, hk', ← Submonoid.smul_def]
    exact hs
  have h2 := congrArg (DeRham.map (locToC A B f C) n) h1
  rw [map_smul_alg, drMap_locToC_locMap, drMap_locToC_cToLoc, locToC_algebraMap] at h2
  exact h2

/-- The `exists_of_eq` axiom of the localization, on an arbitrary
localization carrier. -/
theorem exists_pow_smul_eq_of_map_eq (n : ℕ) {x₁ x₂ : DR A B n}
    (h : DeRham.map (IsScalarTower.toAlgHom A B C) n x₁ =
      DeRham.map (IsScalarTower.toAlgHom A B C) n x₂) :
    ∃ k : ℕ, f ^ k • x₁ = f ^ k • x₂ := by
  have h2 := congrArg (DeRham.map (cToLoc A B f C) n) h
  rw [drMap_cToLoc_map, drMap_cToLoc_map] at h2
  obtain ⟨c, hc⟩ := locMap_exists_of_eq A B f h2
  obtain ⟨k, hk⟩ := c.2
  have hk' : f ^ k = (c : B) := hk
  refine ⟨k, ?_⟩
  rw [hk', ← Submonoid.smul_def, ← Submonoid.smul_def]
  exact hc

/-- Powers of `f` act injectively on the de Rham terms of a localization
carrier. -/
theorem eq_zero_of_pow_smul_eq_zero (n : ℕ) {y : DR A C n} (k : ℕ)
    (h : algebraMap B C (f ^ k) • y = 0) : y = 0 := by
  have h2 := congrArg (DeRham.map (cToLoc A B f C) n) h
  rw [map_smul_alg, cToLoc_algebraMap, map_zero] at h2
  have h3 := DeRham.smul_cancel_of_unit B f ⟨f ^ k, k, rfl⟩ h2
  have h4 := congrArg (DeRham.map (locToC A B f C) n) h3
  rw [map_zero] at h4
  rwa [drMap_locToC_cToLoc] at h4

end Transfer

/-! ## Additivity of the dense-subsite pushforward

Needed to move complexes of sheaves along `sheafEquiv` and to state
`Ext`-level transport; not provided by the pinned Mathlib. -/

section Additivity

variable {C₀ : Type*} [Category C₀] {D₀ : Type*} [Category D₀]
  (G : C₀ ⥤ D₀) (A : Type*) [Category A] [Preadditive A]
  (J : GrothendieckTopology C₀) (K : GrothendieckTopology D₀)

instance sheafToPresheaf_additive : (sheafToPresheaf J A).Additive := ⟨rfl⟩

instance whiskeringLeft_obj_additive :
    ((Functor.whiskeringLeft C₀ᵒᵖ D₀ᵒᵖ A).obj G.op).Additive := ⟨by intros; ext; rfl⟩

instance sheafPushforwardContinuous_additive [G.IsContinuous J K] :
    (G.sheafPushforwardContinuous A J K).Additive := by
  haveI : (G.sheafPushforwardContinuous A J K ⋙ sheafToPresheaf J A).Additive :=
    Functor.additive_of_iso (G.sheafPushforwardContinuousCompSheafToPresheafIso A J K).symm
  exact Functor.additive_of_comp_faithful _ (sheafToPresheaf J A)

end Additivity

universe v u

variable {R : Type v} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))

open DeRhamPresheaf Scheme.AffineZariskiSite

/-! ## Localization consequences for the section rings of the scheme -/

section SiteLocalization

/-- The scalar tower `R → Γ(X, V) → Γ(X, U)` for the restriction algebra. -/
theorem isScalarTower_res {U V : X.Opens} (h : U ≤ V) :
    @IsScalarTower R (Sec φ V) (Sec φ U) Algebra.toSMul (resAlgebra φ h).toSMul
      Algebra.toSMul := by
  letI := resAlgebra φ h
  exact IsScalarTower.of_algebraMap_eq fun r => ((res φ h).commutes r).symm

variable (U : X.AffineZariskiSite)

/-- On an affine `U`, every de Rham section over `D(f)` is a section over `U`
divided by a power of `f`. -/
theorem exists_res_map_eq_pow_smul (f : Sec φ U.toOpens) (p : ℕ)
    (y : DeRham.DR R (Sec φ (X.basicOpen f)) p) :
    ∃ (z : DeRham.DR R (Sec φ U.toOpens) p) (k : ℕ),
      res φ (X.basicOpen_le f) (f ^ k) • y =
        DeRham.map (res φ (X.basicOpen_le f)) p z := by
  letI := resAlgebra φ (X.basicOpen_le f)
  haveI := isScalarTower_res φ (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec φ (X.basicOpen f)) := isLocalization_away_site φ U f
  obtain ⟨z, k, hzk⟩ :=
    exists_map_eq_pow_smul R (Sec φ U.toOpens) f (Sec φ (X.basicOpen f)) p y
  rw [show IsScalarTower.toAlgHom R (Sec φ U.toOpens) (Sec φ (X.basicOpen f)) =
    res φ (X.basicOpen_le f) from AlgHom.ext fun _ => rfl] at hzk
  exact ⟨z, k, hzk⟩

/-- On an affine `U`, two de Rham sections over `U` that agree on `D(f)`
agree up to a power of `f`. -/
theorem exists_pow_smul_eq_of_res_map_eq (f : Sec φ U.toOpens) (p : ℕ)
    {z₁ z₂ : DeRham.DR R (Sec φ U.toOpens) p}
    (h : DeRham.map (res φ (X.basicOpen_le f)) p z₁ =
      DeRham.map (res φ (X.basicOpen_le f)) p z₂) :
    ∃ k : ℕ, f ^ k • z₁ = f ^ k • z₂ := by
  letI := resAlgebra φ (X.basicOpen_le f)
  haveI := isScalarTower_res φ (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec φ (X.basicOpen f)) := isLocalization_away_site φ U f
  refine exists_pow_smul_eq_of_map_eq R (Sec φ U.toOpens) f (Sec φ (X.basicOpen f)) p ?_
  rw [show IsScalarTower.toAlgHom R (Sec φ U.toOpens) (Sec φ (X.basicOpen f)) =
    res φ (X.basicOpen_le f) from AlgHom.ext fun _ => rfl]
  exact h

/-- On an affine `U`, restrictions of powers of `f` act injectively on the de
Rham sections over `D(f)`. -/
theorem eq_zero_of_res_pow_smul_eq_zero (f : Sec φ U.toOpens) (p : ℕ)
    {y : DeRham.DR R (Sec φ (X.basicOpen f)) p} (k : ℕ)
    (h : res φ (X.basicOpen_le f) (f ^ k) • y = 0) : y = 0 := by
  letI := resAlgebra φ (X.basicOpen_le f)
  haveI := isScalarTower_res φ (X.basicOpen_le f)
  haveI : IsLocalization.Away f (Sec φ (X.basicOpen f)) := isLocalization_away_site φ U f
  exact eq_zero_of_pow_smul_eq_zero R (Sec φ U.toOpens) f (Sec φ (X.basicOpen f)) p k h

end SiteLocalization

/-! ## Helper lemmas for iterated restriction -/

section ResHelpers

/-- `D(f * g) ≤ D(f)`, stated with the product formed in the section ring
`Sec φ V` (so that all indices of scalar actions in this file agree
syntactically). -/
theorem basicOpen_mul_le_left {V : X.Opens} (f g : Sec φ V) :
    X.basicOpen (f * g) ≤ X.basicOpen f :=
  (X.basicOpen_mul f g).le.trans inf_le_left

/-- `D(f * g) ≤ D(g)`, stated with the product formed in `Sec φ V`. -/
theorem basicOpen_mul_le_right {V : X.Opens} (f g : Sec φ V) :
    X.basicOpen (f * g) ≤ X.basicOpen g :=
  (X.basicOpen_mul f g).le.trans inf_le_right

theorem res_res {U' V' W' : X.Opens} (h₁ : U' ≤ V') (h₂ : V' ≤ W') (b : Sec φ W') :
    res φ h₁ (res φ h₂ b) = res φ (h₁.trans h₂) b :=
  AlgHom.congr_fun (res_comp φ h₁ h₂ (h₁.trans h₂)) b

theorem map_res_map_res {U' V' W' : X.Opens} (h₁ : U' ≤ V') (h₂ : V' ≤ W') (p : ℕ)
    (z : DeRham.DR R (Sec φ W') p) :
    DeRham.map (res φ h₁) p (DeRham.map (res φ h₂) p z) =
      DeRham.map (res φ (h₁.trans h₂)) p z := by
  rw [← LinearMap.comp_apply, ← DeRham.map_comp, res_comp φ h₁ h₂ (h₁.trans h₂)]

end ResHelpers

/-! ## Separatedness over a spanning family -/

section Separated

variable (U : X.AffineZariskiSite)

/-- **Separatedness**: two de Rham sections over an affine `U` agreeing on all
basic opens of a spanning family are equal. -/
theorem eq_of_res_map_eq_of_span {s : Set (Sec φ U.toOpens)}
    (hs : Ideal.span s = ⊤) (p : ℕ) {z₁ z₂ : DeRham.DR R (Sec φ U.toOpens) p}
    (h : ∀ f ∈ s, DeRham.map (res φ (X.basicOpen_le f)) p z₁ =
      DeRham.map (res φ (X.basicOpen_le f)) p z₂) : z₁ = z₂ := by
  classical
  obtain ⟨s₀, hsub, hs₀⟩ := (Ideal.span_eq_top_iff_finite s).mp hs
  have hk : ∀ x : (↑s₀ : Set (Sec φ U.toOpens)), ∃ k : ℕ,
      x.1 ^ k • z₁ = x.1 ^ k • z₂ :=
    fun x => exists_pow_smul_eq_of_res_map_eq φ U x.1 p (h x.1 (hsub x.2))
  choose k hk using hk
  set K := Finset.univ.sup k with hK
  have hkK : ∀ x : (↑s₀ : Set (Sec φ U.toOpens)), x.1 ^ K • z₁ = x.1 ^ K • z₂ := by
    intro x
    rw [← pow_sub_mul_pow x.1 (Finset.le_sup (Finset.mem_univ x) : k x ≤ K),
      mul_smul, mul_smul, hk x]
  have h1 : (1 : Sec φ U.toOpens) ∈
      Ideal.span (Set.range fun x : (↑s₀ : Set (Sec φ U.toOpens)) => x.1 ^ K) := by
    refine Ideal.span_mono ?_ (le_of_eq (Ideal.span_pow_eq_top (↑s₀) hs₀ K).symm
      Submodule.mem_top)
    rintro b ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  calc z₁ = (1 : Sec φ U.toOpens) • z₁ := (one_smul _ _).symm
    _ = (∑ x : (↑s₀ : Set (Sec φ U.toOpens)), c x * x.1 ^ K) • z₁ := by rw [hc]
    _ = ∑ x : (↑s₀ : Set (Sec φ U.toOpens)), c x • (x.1 ^ K • z₁) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun x _ => mul_smul _ _ _
    _ = ∑ x : (↑s₀ : Set (Sec φ U.toOpens)), c x • (x.1 ^ K • z₂) := by
        exact Finset.sum_congr rfl fun x _ => by rw [hkK x]
    _ = (∑ x : (↑s₀ : Set (Sec φ U.toOpens)), c x * x.1 ^ K) • z₂ := by
        rw [Finset.sum_smul]
        exact (Finset.sum_congr rfl fun x _ => (mul_smul _ _ _).symm)
    _ = (1 : Sec φ U.toOpens) • z₂ := by rw [hc]
    _ = z₂ := one_smul _ _

end Separated

/-! ## Gluing over a finite spanning family -/

section Glue

variable (U : X.AffineZariskiSite)

/-- **Gluing**: a family of de Rham sections over the basic opens of a finite
spanning family, compatible on double overlaps `D(f * g)`, glues to a section
over the affine `U`.  This is the classical partition-of-unity argument
(Hartshorne II.1.22), run on the presented de Rham terms. -/
theorem exists_glue (p : ℕ) (s₀ : Finset (Sec φ U.toOpens))
    (hs₀ : Ideal.span (s₀ : Set (Sec φ U.toOpens)) = ⊤)
    (y : ∀ f : Sec φ U.toOpens, f ∈ s₀ → DeRham.DR R (Sec φ (X.basicOpen f)) p)
    (hy : ∀ (f g : Sec φ U.toOpens) (hf : f ∈ s₀) (hg : g ∈ s₀),
      DeRham.map (res φ (basicOpen_mul_le_left φ f g)) p (y f hf) =
        DeRham.map (res φ (basicOpen_mul_le_right φ f g)) p (y g hg)) :
    ∃ z : DeRham.DR R (Sec φ U.toOpens) p,
      ∀ (f : Sec φ U.toOpens) (hf : f ∈ s₀),
        DeRham.map (res φ (X.basicOpen_le f)) p z = y f hf := by
  classical
  set ι := (↑s₀ : Set (Sec φ U.toOpens))
  -- Step A: uniform denominators
  have hA : ∀ x : ι, ∃ (m : DeRham.DR R (Sec φ U.toOpens) p) (k : ℕ),
      res φ (X.basicOpen_le x.1) (x.1 ^ k) • y x.1 x.2 =
        DeRham.map (res φ (X.basicOpen_le x.1)) p m :=
    fun x => exists_res_map_eq_pow_smul φ U x.1 p (y x.1 x.2)
  choose m k hmk using hA
  set N₁ := Finset.univ.sup k with hN₁
  set m' : ι → DeRham.DR R (Sec φ U.toOpens) p :=
    fun x => x.1 ^ (N₁ - k x) • m x with hm'
  have hA' : ∀ x : ι,
      res φ (X.basicOpen_le x.1) (x.1 ^ N₁) • y x.1 x.2 =
        DeRham.map (res φ (X.basicOpen_le x.1)) p (m' x) := by
    intro x
    have e1 : DeRham.map (res φ (X.basicOpen_le x.1)) p (m' x) =
        res φ (X.basicOpen_le x.1) (x.1 ^ (N₁ - k x)) •
          DeRham.map (res φ (X.basicOpen_le x.1)) p (m x) :=
      map_smul_alg R _ p _ _
    rw [e1, ← hmk x, smul_smul, ← map_mul,
      pow_sub_mul_pow x.1 (Finset.le_sup (Finset.mem_univ x) : k x ≤ N₁)]
  -- Step B: the pair relation, at a uniform exponent
  have hB : ∀ x x' : ι, ∃ k₂ : ℕ,
      (x.1 * x'.1) ^ k₂ • (x'.1 ^ N₁ • m' x) =
        (x.1 * x'.1) ^ k₂ • (x.1 ^ N₁ • m' x') := by
    intro x x'
    -- restrict the two step-A equations to `D(f * g)`, rebased onto `D(f*g) ≤ U`
    have b1' : res φ (X.basicOpen_le (x.1 * x'.1)) (x.1 ^ N₁) •
        DeRham.map (res φ (basicOpen_mul_le_left φ x.1 x'.1)) p
          (y x.1 x.2) =
          DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (m' x) := by
      have h := congrArg
        (DeRham.map (res φ (basicOpen_mul_le_left φ x.1 x'.1)) p) (hA' x)
      rw [map_smul_alg, res_res, map_res_map_res] at h
      exact h
    have b2' : res φ (X.basicOpen_le (x.1 * x'.1)) (x'.1 ^ N₁) •
        DeRham.map (res φ (basicOpen_mul_le_right φ x.1 x'.1)) p
          (y x'.1 x'.2) =
          DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (m' x') := by
      have h := congrArg
        (DeRham.map (res φ (basicOpen_mul_le_right φ x.1 x'.1)) p) (hA' x')
      rw [map_smul_alg, res_res, map_res_map_res] at h
      exact h
    -- multiply crosswise and use the double-overlap compatibility
    apply exists_pow_smul_eq_of_res_map_eq φ U (x.1 * x'.1) p
    calc DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (x'.1 ^ N₁ • m' x)
        = res φ (X.basicOpen_le (x.1 * x'.1)) (x'.1 ^ N₁) •
            DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (m' x) :=
          map_smul_alg R _ p _ _
      _ = res φ (X.basicOpen_le (x.1 * x'.1)) (x'.1 ^ N₁) •
            (res φ (X.basicOpen_le (x.1 * x'.1)) (x.1 ^ N₁) •
              DeRham.map (res φ (basicOpen_mul_le_left φ x.1 x'.1)) p
                (y x.1 x.2)) := by rw [b1']
      _ = res φ (X.basicOpen_le (x.1 * x'.1)) (x.1 ^ N₁) •
            (res φ (X.basicOpen_le (x.1 * x'.1)) (x'.1 ^ N₁) •
              DeRham.map (res φ (basicOpen_mul_le_right φ x.1 x'.1)) p
                (y x'.1 x'.2)) := by
          rw [hy x.1 x'.1 x.2 x'.2, smul_smul, smul_smul,
            mul_comm (res φ (X.basicOpen_le (x.1 * x'.1)) (x'.1 ^ N₁))
              (res φ (X.basicOpen_le (x.1 * x'.1)) (x.1 ^ N₁))]
      _ = res φ (X.basicOpen_le (x.1 * x'.1)) (x.1 ^ N₁) •
            DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (m' x') := by rw [b2']
      _ = DeRham.map (res φ (X.basicOpen_le (x.1 * x'.1))) p (x.1 ^ N₁ • m' x') :=
          (map_smul_alg R _ p _ _).symm
  choose k₂ hk₂ using hB
  set K := Finset.univ.sup (fun q : ι × ι => k₂ q.1 q.2) with hKdef
  have hk₂K : ∀ x x' : ι,
      (x.1 * x'.1) ^ K • (x'.1 ^ N₁ • m' x) =
        (x.1 * x'.1) ^ K • (x.1 ^ N₁ • m' x') := by
    intro x x'
    have hle : k₂ x x' ≤ K := by
      rw [hKdef]
      exact Finset.le_sup (f := fun q : ι × ι => k₂ q.1 q.2) (Finset.mem_univ (x, x'))
    rw [← pow_sub_mul_pow (x.1 * x'.1) hle, mul_smul, mul_smul, hk₂ x x']
  set N := N₁ + K with hNdef
  -- the classical relation `g^N • (f^K • m'_f) = f^N • (g^K • m'_g)`
  have hMN : ∀ x x' : ι,
      x'.1 ^ N • (x.1 ^ K • m' x) = x.1 ^ N • (x'.1 ^ K • m' x') := by
    intro x x'
    have hsc1 : x'.1 ^ N * x.1 ^ K = (x.1 * x'.1) ^ K * x'.1 ^ N₁ := by
      rw [hNdef]; ring
    have hsc2 : (x.1 * x'.1) ^ K * x.1 ^ N₁ = x.1 ^ N * x'.1 ^ K := by
      rw [hNdef]; ring
    calc x'.1 ^ N • (x.1 ^ K • m' x)
        = (x'.1 ^ N * x.1 ^ K) • m' x := smul_smul _ _ _
      _ = ((x.1 * x'.1) ^ K * x'.1 ^ N₁) • m' x := by rw [hsc1]
      _ = (x.1 * x'.1) ^ K • (x'.1 ^ N₁ • m' x) := (smul_smul _ _ _).symm
      _ = (x.1 * x'.1) ^ K • (x.1 ^ N₁ • m' x') := hk₂K x x'
      _ = ((x.1 * x'.1) ^ K * x.1 ^ N₁) • m' x' := smul_smul _ _ _
      _ = (x.1 ^ N * x'.1 ^ K) • m' x' := by rw [hsc2]
      _ = x.1 ^ N • (x'.1 ^ K • m' x') := (smul_smul _ _ _).symm
  -- the bumped numerators still clear the (bumped) denominators
  have hMy : ∀ x : ι,
      res φ (X.basicOpen_le x.1) (x.1 ^ N) • y x.1 x.2 =
        DeRham.map (res φ (X.basicOpen_le x.1)) p (x.1 ^ K • m' x) := by
    intro x
    have e1 : DeRham.map (res φ (X.basicOpen_le x.1)) p (x.1 ^ K • m' x) =
        res φ (X.basicOpen_le x.1) (x.1 ^ K) •
          DeRham.map (res φ (X.basicOpen_le x.1)) p (m' x) :=
      map_smul_alg R _ p _ _
    have hsc : x.1 ^ K * x.1 ^ N₁ = x.1 ^ N := by rw [hNdef]; ring
    calc res φ (X.basicOpen_le x.1) (x.1 ^ N) • y x.1 x.2
        = res φ (X.basicOpen_le x.1) (x.1 ^ K * x.1 ^ N₁) • y x.1 x.2 := by rw [hsc]
      _ = (res φ (X.basicOpen_le x.1) (x.1 ^ K) *
            res φ (X.basicOpen_le x.1) (x.1 ^ N₁)) • y x.1 x.2 := by rw [map_mul]
      _ = res φ (X.basicOpen_le x.1) (x.1 ^ K) •
            (res φ (X.basicOpen_le x.1) (x.1 ^ N₁) • y x.1 x.2) :=
          (smul_smul _ _ _).symm
      _ = res φ (X.basicOpen_le x.1) (x.1 ^ K) •
            DeRham.map (res φ (X.basicOpen_le x.1)) p (m' x) := by rw [hA' x]
      _ = DeRham.map (res φ (X.basicOpen_le x.1)) p (x.1 ^ K • m' x) := e1.symm
  -- partition of unity and assembly
  have h1 : (1 : Sec φ U.toOpens) ∈
      Ideal.span (Set.range fun x : ι => x.1 ^ N) := by
    refine Ideal.span_mono ?_ (le_of_eq (Ideal.span_pow_eq_top (↑s₀) hs₀ N).symm
      Submodule.mem_top)
    rintro b ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  refine ⟨∑ x : ι, c x • (x.1 ^ K • m' x), ?_⟩
  intro f hf
  -- specialize the two key facts to `f`, in the `f`-spelling
  have hMNf : ∀ x : ι, f ^ N • (x.1 ^ K • m' x) =
      x.1 ^ N • (f ^ K • m' ⟨f, hf⟩) := fun x => hMN x ⟨f, hf⟩
  have hMyf : res φ (X.basicOpen_le f) (f ^ N) • y f hf =
      DeRham.map (res φ (X.basicOpen_le f)) p (f ^ K • m' ⟨f, hf⟩) := hMy ⟨f, hf⟩
  -- `f^N • z = f^K • m'_f`
  have hz : f ^ N • ∑ x : ι, c x • (x.1 ^ K • m' x) = f ^ K • m' ⟨f, hf⟩ := by
    rw [Finset.smul_sum]
    have e1 : ∀ x : ι, f ^ N • (c x • (x.1 ^ K • m' x)) =
        c x • (x.1 ^ N • (f ^ K • m' ⟨f, hf⟩)) := by
      intro x
      calc f ^ N • (c x • (x.1 ^ K • m' x))
          = (f ^ N * c x) • (x.1 ^ K • m' x) := smul_smul _ _ _
        _ = (c x * f ^ N) • (x.1 ^ K • m' x) := by rw [mul_comm (f ^ N) (c x)]
        _ = c x • (f ^ N • (x.1 ^ K • m' x)) := (smul_smul _ _ _).symm
        _ = c x • (x.1 ^ N • (f ^ K • m' ⟨f, hf⟩)) := by rw [hMNf x]
    rw [Finset.sum_congr rfl fun x _ => e1 x]
    have e2 : ∀ x : ι, c x • (x.1 ^ N • (f ^ K • m' ⟨f, hf⟩)) =
        (c x * x.1 ^ N) • (f ^ K • m' ⟨f, hf⟩) := fun x => smul_smul _ _ _
    rw [Finset.sum_congr rfl fun x _ => e2 x, ← Finset.sum_smul, hc, one_smul]
  -- conclude by cancelling the power on `D(f)`
  have hres := congrArg (DeRham.map (res φ (X.basicOpen_le f)) p) hz
  rw [map_smul_alg, ← hMyf] at hres
  have hzero : res φ (X.basicOpen_le f) (f ^ N) •
      (DeRham.map (res φ (X.basicOpen_le f)) p (∑ x : ι, c x • (x.1 ^ K • m' x)) -
        y f hf) = 0 := by
    rw [smul_sub, hres]
    exact sub_self _
  have hfin := eq_zero_of_res_pow_smul_eq_zero φ U f p N hzero
  exact sub_eq_zero.mp hfin

end Glue

/-! ## The sheaf condition -/

section SheafCondition

/-- The site arrow `D(f * g) ⟶ D(f)` over an affine `U` (the double overlap
is a basic open of each factor). -/
theorem basicOpen_mul_site_le_left (U : X.AffineZariskiSite) (f g : Sec φ U.toOpens) :
    U.basicOpen (f * g) ≤ U.basicOpen f := by
  refine ⟨res φ (X.basicOpen_le f) g, ?_⟩
  show X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le f)).op g) = _
  rw [Scheme.basicOpen_res]
  exact (X.basicOpen_mul f g).symm

/-- The site arrow `D(f * g) ⟶ D(g)` over an affine `U`. -/
theorem basicOpen_mul_site_le_right (U : X.AffineZariskiSite) (f g : Sec φ U.toOpens) :
    U.basicOpen (f * g) ≤ U.basicOpen g := by
  refine ⟨res φ (X.basicOpen_le g) f, ?_⟩
  show X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le g)).op f) = _
  rw [Scheme.basicOpen_res, inf_comm]
  exact (X.basicOpen_mul f g).symm

/-- For a site arrow `g : V ⟶ U` and `f : Γ(X, U)`, the basic open of the
restriction of `f` to `V` maps into `D(f)`:
`D_V(f|_V) = V ∩ D(f) ⟶ D(f)`. -/
theorem basicOpen_res_le (U : X.AffineZariskiSite) {V : X.AffineZariskiSite}
    (g : V ⟶ U) (f : Sec φ U.toOpens) :
    V.basicOpen (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le) f) ≤
      U.basicOpen f := by
  obtain ⟨h₀, hh₀⟩ := g.le
  refine ⟨res φ (X.basicOpen_le f) h₀, ?_⟩
  show X.basicOpen (X.presheaf.map (homOfLE (X.basicOpen_le f)).op h₀) = _
  rw [Scheme.basicOpen_res, hh₀]
  show X.basicOpen f ⊓ V.toOpens =
    X.basicOpen (X.presheaf.map
      (homOfLE (Scheme.AffineZariskiSite.toOpens_mono g.le)).op f)
  rw [Scheme.basicOpen_res, inf_comm]

/-- **The sheaf condition for the de Rham presheaf**, Type-valued form: the
degree-`p` de Rham presheaf on the small affine Zariski site is a sheaf for
the span-⊤ topology. -/
theorem isSheaf_forget (p : ℕ) :
    Presieve.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (presheafSite φ p ⋙ forget (ModuleCat.{u} R)) := by
  intro U S hS x hx
  have hspan : @Ideal.span (Sec φ U.toOpens) _ (sectionsOfPresieve S.1) = ⊤ :=
    mem_grothendieckTopology_iff_sectionsOfPresieve.mp hS
  obtain ⟨s₀, hsub, hs₀⟩ := (Ideal.span_eq_top_iff_finite _).mp hspan
  -- the double-overlap compatibility of the family, from `Compatible`
  have hcompat : ∀ (f g : Sec φ U.toOpens) (hf : f ∈ s₀) (hg : g ∈ s₀),
      DeRham.map (res φ (basicOpen_mul_le_left φ f g)) p
        (x (homOfLE (U.basicOpen_le f)) (hsub hf)) =
      DeRham.map (res φ (basicOpen_mul_le_right φ f g)) p
        (x (homOfLE (U.basicOpen_le g)) (hsub hg)) := by
    intro f g hf hg
    have hf' : S.arrows (homOfLE (U.basicOpen_le f)) := hsub hf
    have hg' : S.arrows (homOfLE (U.basicOpen_le g)) := hsub hg
    exact hx (homOfLE (basicOpen_mul_site_le_left φ U f g))
      (homOfLE (basicOpen_mul_site_le_right φ U f g)) hf' hg'
      (Subsingleton.elim _ _)
  -- glue
  obtain ⟨z, hz⟩ := exists_glue φ U p s₀ hs₀
    (fun f hf => x (homOfLE (U.basicOpen_le f)) (hsub hf)) hcompat
  -- `z` amalgamates the whole family, by separatedness on each `V`
  have hamalg : x.IsAmalgamation z := by
    intro V g hg
    have hVspan : Ideal.span
        ((res φ (Scheme.AffineZariskiSite.toOpens_mono g.le)) ''
          (↑s₀ : Set (Sec φ U.toOpens))) = ⊤ := by
      have hms := Ideal.map_span (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le))
        (↑s₀ : Set (Sec φ U.toOpens))
      rw [← hms, hs₀, Ideal.map_top]
    apply eq_of_res_map_eq_of_span φ V hVspan p
    rintro f' ⟨f, hf, rfl⟩
    have hf' : S.arrows (homOfLE (U.basicOpen_le f)) := hsub hf
    -- compatibility across `W := V ∩ D(f)`, in de Rham language
    have hR : DeRham.map (res φ (X.basicOpen_le
        (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le) f))) p (x g hg) =
        DeRham.map (res φ (Scheme.AffineZariskiSite.toOpens_mono
          (basicOpen_res_le φ U g f))) p (x (homOfLE (U.basicOpen_le f)) hf') :=
      hx (homOfLE (V.basicOpen_le
        (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le) f)))
        (homOfLE (basicOpen_res_le φ U g f)) hg hf' (Subsingleton.elim _ _)
    have hy0 : DeRham.map (res φ (X.basicOpen_le f)) p z =
        x (homOfLE (U.basicOpen_le f)) hf' := hz f hf
    show DeRham.map (res φ (X.basicOpen_le
        (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le) f))) p
        (DeRham.map (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le)) p z) =
      DeRham.map (res φ (X.basicOpen_le
        (res φ (Scheme.AffineZariskiSite.toOpens_mono g.le) f))) p (x g hg)
    rw [hR, ← hy0]
    exact (map_res_map_res φ _ _ p z).trans (map_res_map_res φ _ _ p z).symm
  -- amalgamation is unique, by separatedness on `U`
  refine ⟨z, hamalg, fun t' ht' => ?_⟩
  apply eq_of_res_map_eq_of_span φ U hspan p
  intro f hf
  have h1 : DeRham.map (res φ (X.basicOpen_le f)) p t' =
      x (homOfLE (U.basicOpen_le f)) hf := ht' _ hf
  have h2 : DeRham.map (res φ (X.basicOpen_le f)) p z =
      x (homOfLE (U.basicOpen_le f)) hf := hamalg _ hf
  rw [h1, h2]

end SheafCondition

/-! ## The de Rham sheaves (no sheafification) -/

section Sheaves

/-- **The sheaf condition, `ModuleCat R`-valued**: the degree-`p` de Rham
presheaf on the small affine Zariski site is a sheaf. -/
theorem isSheaf_presheafSite (p : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (presheafSite φ p) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget (ModuleCat.{u} R)),
    isSheaf_iff_isSheaf_of_type]
  exact isSheaf_forget φ p

/-- **The degree-`p` de Rham sheaf** on the small affine Zariski site of `X`,
valued in `R`-modules.  Its sections over an affine open `U` are literally
`DR R Γ(X, U) p`; no sheafification is involved. -/
def deRhamSheaf (p : ℕ) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) (ModuleCat.{u} R) :=
  ⟨presheafSite φ p, isSheaf_presheafSite φ p⟩

/-- The sheaf condition for the abelian-group-valued de Rham presheaf. -/
theorem isSheaf_presheafSiteAb (p : ℕ) :
    Presheaf.IsSheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      (presheafSite φ p ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{u}),
    isSheaf_iff_isSheaf_of_type]
  show Presieve.IsSheaf _ (presheafSite φ p ⋙
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u}))
  rw [HasForget₂.forget_comp]
  exact isSheaf_forget φ p

/-- The degree-`p` de Rham sheaf as a sheaf of abelian groups (the carrier
for hypercohomology). -/
def deRhamSheafAb (p : ℕ) :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨presheafSite φ p ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u},
    isSheaf_presheafSiteAb φ p⟩

/-- The exterior differential as a morphism of de Rham sheaves of abelian
groups. -/
def dSheafAb (p : ℕ) : deRhamSheafAb φ p ⟶ deRhamSheafAb φ (p + 1) :=
  ⟨Functor.whiskerRight (dSite φ p) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})⟩

theorem dSheafAb_comp_dSheafAb (p : ℕ) : dSheafAb φ p ≫ dSheafAb φ (p + 1) = 0 := by
  apply Sheaf.hom_ext
  show Functor.whiskerRight (dSite φ p) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) ≫
      Functor.whiskerRight (dSite φ (p + 1)) (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) =
    (0 : presheafSite φ p ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} ⟶
      presheafSite φ (p + 1 + 1) ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})
  rw [← Functor.whiskerRight_comp, dSite_comp_dSite, Functor.whiskerRight_zero]

/-- **The de Rham complex of abelian sheaves** on the small affine Zariski
site of `X` (ℕ-indexed). -/
def deRhamSheafComplexN :
    CochainComplex (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun p => deRhamSheafAb φ p) (fun p => dSheafAb φ p)
    (fun p => dSheafAb_comp_dSheafAb φ p)

@[simp] theorem deRhamSheafComplexN_X (p : ℕ) :
    (deRhamSheafComplexN φ).X p = deRhamSheafAb φ p := rfl

theorem deRhamSheafComplexN_d (p : ℕ) :
    (deRhamSheafComplexN φ).d p (p + 1) = dSheafAb φ p :=
  CochainComplex.of_d (fun q => deRhamSheafAb φ q) (fun q => dSheafAb φ q) p

/-- The de Rham complex of abelian sheaves, reindexed over `ℤ` (zero in
negative degrees), ready for hypercohomology. -/
def deRhamSheafComplex :
    CochainComplex (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      AddCommGrpCat.{u}) ℤ :=
  Hyper.reindexZ (deRhamSheafComplexN φ)

end Sheaves

/-! ## The de Rham hypercohomology of the scheme, with its naive filtration -/

section Hypercohomology

/-- **The algebraic de Rham hypercohomology of the scheme** `X` (over the
base given by `φ : R →+* Γ(X, ⊤)`): the hypercohomology of the sheaf-level
de Rham complex on the small affine Zariski site, with respect to the
constant sheaf at `ULift ℤ` (so that it extends Mathlib's sheaf cohomology,
per `HodgePilot.Hyper.sheafHyperHSingleEquiv`). -/
noncomputable abbrev hyperHdR (n : ℤ) : Type _ :=
  Hyper.sheafHyperH (Scheme.AffineZariskiSite.grothendieckTopology X)
    (Hyper.zConstSheaf _) (deRhamSheafComplex φ) n

/-- **The naive (brutal-truncation) filtration** `F^p ℍ^n_dR(X)` of the de
Rham hypercohomology: the image of the hypercohomology of `σ≥p Ω^•`.  This
is the filtration underlying the classical Hodge filtration; **no**
degeneration or Hodge-theoretic statement is made or implied. -/
noncomputable abbrev hodgeFiltrationDR (p n : ℤ) : AddSubgroup (hyperHdR φ n) :=
  Hyper.sheafHodgeFiltration (Scheme.AffineZariskiSite.grothendieckTopology X)
    (Hyper.zConstSheaf _) (deRhamSheafComplex φ) p n

theorem mem_hodgeFiltrationDR_iff (p n : ℤ) (x : hyperHdR φ n) :
    x ∈ hodgeFiltrationDR φ p n ↔
      ∃ y, Hyper.sheafHyperHMap (Scheme.AffineZariskiSite.grothendieckTopology X)
        (Hyper.zConstSheaf _)
        (Hyper.ιBrutalTruncGE (deRhamSheafComplex φ) p) n y = x :=
  AddMonoidHom.mem_range

end Hypercohomology

/-! ## Transport of the objects to the sheaves on the space

The dense-subsite equivalence `sheafEquiv` moves the de Rham sheaves and
their complex to the category of sheaves on the underlying topological space
of `X`.  This is object-level transport; the induced comparison of
hypercohomology groups is the `HyperHdRSpaceAgreement` `Prop` below, now
proved one module over in
`HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement` and still used
nowhere. -/

section Space

noncomputable instance sheafEquiv_functor_additive :
    (Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{u})).functor.Additive :=
  haveI : (Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{u})).inverse.Additive :=
    inferInstanceAs ((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
      AddCommGrpCat.{u} _ _).Additive
  (Scheme.AffineZariskiSite.sheafEquiv (X := X)
    (A := AddCommGrpCat.{u})).toAdjunction.left_adjoint_additive

/-- The degree-`p` de Rham sheaf of abelian groups on the underlying space of
`X`, transported along the dense-subsite equivalence. -/
noncomputable def deRhamSheafSpace (p : ℕ) :=
  (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).functor.obj
    (deRhamSheafAb φ p)

/-- The de Rham complex of abelian sheaves on the underlying space of `X`
(ℕ-indexed), transported along the dense-subsite equivalence. -/
noncomputable def deRhamSheafComplexSpaceN :=
  ((Scheme.AffineZariskiSite.sheafEquiv (X := X)
    (A := AddCommGrpCat.{u})).functor.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (deRhamSheafComplexN φ)

/-- The de Rham hypercohomology computed on the space side, from the
transported complex. -/
noncomputable abbrev hyperHdRSpace (n : ℤ) : Type _ :=
  Hyper.sheafHyperH _ (Hyper.zConstSheaf _)
    (Hyper.reindexZ (deRhamSheafComplexSpaceN φ)) n

/-- **Named documentation `Prop` (stated here, proved one module over,
never used)**: the site-level and space-level de Rham hypercohomologies
agree.  This is the expected compatibility along the dense-subsite
equivalence (R4 of the comparison design); the `Ext`-level transport
`Functor.mapExtAddHom` along `sheafEquiv.functor` is available at this
Mathlib, and the full hypercohomology-level agreement now carries a proof
term in `HodgePilot.DeRhamSpaceAgree.hyperHdRSpaceAgreement`.  Nothing in
this development assumes or uses this `Prop`. -/
def HyperHdRSpaceAgreement : Prop :=
  ∀ n : ℤ, Nonempty (hyperHdR φ n ≃+ hyperHdRSpace φ n)

end Space

/-! ## Complex coefficients -/

section ComplexCoeffs

/-- The de Rham hypercohomology of a scheme over `Spec ℂ`, with the `ℂ`-algebra
structure on sections induced by the structure morphism. -/
noncomputable abbrev hyperHdRC {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℂ))
    (n : ℤ) : Type _ :=
  hyperHdR (cRingHom g) n

/-- The naive (brutal-truncation) filtration of the de Rham hypercohomology
of a scheme over `Spec ℂ`. -/
noncomputable abbrev hodgeFiltrationDRC {Y : Scheme.{0}} (g : Y ⟶ Spec (CommRingCat.of ℂ))
    (p n : ℤ) : AddSubgroup (hyperHdRC g n) :=
  hodgeFiltrationDR (cRingHom g) p n

end ComplexCoeffs

/-! ## The named comparison `Prop` -/

section BettiComparison

/-- **Named documentation `Prop` — the Betti–de Rham comparison, stated and
never used.**  For a smooth affine ℂ-algebra `A`, the sheaf cohomology of the
constant sheaf `ℂ` on the analytic space of ℂ-points of `Spec A`
(`HodgePilot.Betti`) agrees with the algebraic de Rham hypercohomology of
`Spec A` (this file).  Classically this is Grothendieck's algebraic de Rham
theorem.  In this development the `Prop` is a *name for the fog*: it records
the precise Lean type of the missing comparison, it is **not** proved, **not**
assumed, and **never used**; no comparison theorem is claimed.  (The full
classical statement is moreover a *natural ℂ-linear* isomorphism compatible
with coefficient change; the additive-equivalence form recorded here is a
deliberate simplification of the documentation target, weaker than the
classical theorem.) -/
def BettiDeRhamComparison (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.Smooth ℂ A] : Prop :=
  ∀ n : ℕ, Nonempty (Betti.bettiC (Betti.anTop A) n ≃+
    hyperHdRC (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) (n : ℤ))

end BettiComparison

end DeRhamSheaf

end HodgePilot
