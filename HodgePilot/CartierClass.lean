import HodgePilot.CycleClassOne
import HodgePilot.RatEquiv

/-! # Cartier divisors and the divisor-level cycle class map at `p = 1`

Stage 3 of the `p = 1` cycle-class campaign (Wall 2): extend the source of the
first Chern class map `c₁` of `HodgePilot.CycleClassOne` from `H^1(X, O_X^*)`
to a genuine divisor-level source.  For an **integral** scheme `X`:

**The Cartier short exact sequence** (small Zariski site):

* `KUnitsAb X` — the sheaf `K^*` of units of the function field: the
  skyscraper sheaf at the generic point with value `Additive κ(X)ˣ` (sections
  over every nonempty open are `κ(X)ˣ`, `KUnitsAb_obj_of_mem`);
* `unitsToK X : unitsAb X ⟶ KUnitsAb X` — the inclusion `O_X^* ⟶ K^*`,
  componentwise `Units.map` of the germ map to the function field; a
  monomorphism (componentwise injective by `germ_injective_of_isIntegral`);
* `divisorsAb X = K^*/O_X^*` — its cokernel, with quotient map `divisorsπ`;
* `cartierSC X` / `cartierSC_shortExact` — the short exact sequence
  `1 → O_X^* → K^* → K^*/O_X^* → 1` of abelian sheaves.

**The Cartier divisor group and its class map**:

* `CDiv X := H^0(X, K^*/O_X^*)` — the Cartier divisor group; concretely the
  group of global sections `Γ(X, K^*/O_X^*)` (`cdivSectionsEquiv`, via
  `Sheaf.H.equiv₀` at the terminal open);
* `cdivClass : CDiv X →+ H^1(X, O_X^*)` — the connecting homomorphism of the
  long exact cohomology sequence (composition with the `Ext`-class
  `cartierδ` of the sequence);
* `divOf : κ(X)ˣ →+ CDiv X` — the divisor of a rational function (its global
  section of `K^*`, pushed to the quotient);
* `cdivClass_divOf : cdivClass (divOf f) = 0` — **the class of a principal
  divisor is zero**, by the formal `Ext`-lemma
  `ShortComplex.ShortExact.comp_extClass`: rational equivalence at `p = 1`
  dies in cohomology for free;
* `cdivClass_eq_zero_iff` — exactness: a Cartier divisor class is trivial in
  `H^1(X, O_X^*)` **iff** it is the divisor of a rational function.

**The divisor-level cycle class map** (small affine Zariski site, where the
first Chern class map of `HodgePilot.CycleClassOne` lives): the sequence is
transported along the inverse of the dense-subsite equivalence (an equivalence
of abelian categories, hence exact); the transported first object is
*definitionally* the units sheaf `DLog.unitsAffine` (`cartierSCAffine_X₁`).

* `CDivAffine X := H^0` of the transported `K^*/O_X^*`, and
  `cdivClassAffine : CDivAffine X →+ H^1(X, O_X^*)` (affine-site `H^1`);
* `cdivCycleClass φ : CDivAffine X →+ F^1 ℍ^2_dR(X)` — **a cycle class map at
  `p = 1`**: from the group `H^0(X, K^*/O_X^*)` of Cartier divisors of an
  integral scheme into the first step of the naive (brutal-truncation)
  filtration of the algebraic de Rham hypercohomology, annihilating principal
  divisor classes (`cdivCycleClass_principal`);
* `cdivCycleClassC` — the specialization to an integral scheme over `Spec ℂ`.

## Claim discipline

The constructed objects entitle exactly: "a cycle class map at `p = 1`: from
the group `H^0(X, K^*/O_X^*)` of Cartier divisors of an integral scheme into
`F^1 ℍ^2_dR(X)`, annihilating the divisors of rational functions — the
divisor-class analogue, at `p = 1`, of the cycle class map the Hodge
conjecture needs."  Calibrations, each of them load-bearing:

* the identification of Cartier divisor classes with the Chow group `CH^1`
  (constructed separately in this project at Weil-divisor level,
  `HodgePilot.RatEquiv`) is classical for regular schemes and is **not**
  formalized; it is recorded as the named statements `CartierWeilComparison`
  and `WeilCartierOnRegular` (stated, never proved, never used).  In
  particular this is **not** a cycle class map on a Chow group, and nothing
  here makes the Hodge conjecture statable;
* `H^1(X, O_X^*)` is *classically* the Picard group; **no Picard group is
  constructed and no such identification is claimed** (the pinned Mathlib has
  no scheme-level `Pic`); no line bundles appear anywhere;
* the composite `cdivCycleClass` is stated on the small **affine** Zariski
  site (the home of `chernOneF`); its source `CDivAffine` is not identified
  with the small-site `CDiv` (deferred `Ext`-transport, recorded as
  `CDivSiteAgreement`).  The concrete `Γ(X, K^*/O_X^*)`-description and the
  `κ(X)ˣ`-level principal-divisor statements live on the small site; the
  affine-site principal-divisor statement is at the level of `H^0(K^*)`;
* the target filtration is the **naive** (brutal-truncation) filtration; no
  degeneration, no Hodge decomposition, and no comparison theorem with any
  other cohomology theory is formalized, claimed, or implied.

## Credits

The units sheaf, ring-level dlog and the generic `chernShape` bridge are
`HodgePilot/DLog.lean`; the de Rham sheaves, `ℍ^n_dR` and its filtration are
`HodgePilot/DeRhamSheaf.lean` on `HodgePilot/Hyper.lean`; the first Chern
class map is `HodgePilot/CycleClassOne.lean`.  Skyscraper sheaves are Jujian
Zhang and Junyan Xu's Mathlib file; function fields are Andrew Yang's; `Ext`,
its long exact sequences, `extClass` and `Sheaf.H` are Joël Riou's Mathlib
infrastructure; the small affine Zariski site is Andrew Yang's.  The
Weil-divisor vocabulary referenced by the named `Prop`s is this project's
`HodgePilot/Cycle.lean` (after Raphael Douglas Giles) and
`HodgePilot/RatEquiv.lean`.  The `K^*/O^*`-presentation of Cartier divisors
and the connecting-map construction of the divisor class map are classical
(Hartshorne II.6, EGA IV.21).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace HodgePilot

namespace CartierClass

open HodgePilot.DLog

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

universe v u

variable (X : Scheme.{u})

/-- One fixed (classical) decidability instance for membership of the generic
point in an open, so that every skyscraper-sheaf term in this development is
built from the *same* instance (instance-uniformity discipline; cf. gotcha
G-RA5J1). -/
instance instDecidableMemGenericPoint [IrreducibleSpace X] :
    ∀ U : X.Opens, Decidable (genericPoint X ∈ U) := fun _ => Classical.dec _

/-! ## The skyscraper sheaf `K^*` of units of the function field -/

section KUnits

variable [IsIntegral X]

/-- The (additively written) unit group of the function field of an integral
scheme, as an object of `AddCommGrpCat`. -/
def functionFieldUnitsAb : AddCommGrpCat.{u} :=
  AddCommGrpCat.of (Additive (X.functionField)ˣ)

/-- **The sheaf `K^*` of units of the function field** of an integral scheme:
the skyscraper sheaf at the generic point with value the unit group of the
function field.  Its sections over any nonempty open are `κ(X)ˣ` (the generic
point of an irreducible space lies in every nonempty open), and over `∅` a
terminal object. -/
def KUnitsAb : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨skyscraperPresheaf (genericPoint X) (functionFieldUnitsAb X),
    skyscraperPresheaf_isSheaf _ _⟩

theorem KUnitsAb_obj (U : (X.Opens)ᵒᵖ) :
    (KUnitsAb X).obj.obj U =
      if genericPoint X ∈ U.unop then functionFieldUnitsAb X
      else terminal AddCommGrpCat.{u} :=
  rfl

/-- Sections of `K^*` over an open containing the generic point (equivalently,
any nonempty open) are the units of the function field. -/
theorem KUnitsAb_obj_of_mem {U : X.Opens} (h : genericPoint X ∈ U) :
    (KUnitsAb X).obj.obj (op U) = functionFieldUnitsAb X :=
  if_pos h

/-- The restriction maps of `K^*` between opens containing the generic point
are the canonical identifications. -/
theorem KUnitsAb_map_of_mem {U V : (X.Opens)ᵒᵖ} (i : U ⟶ V)
    (hV : genericPoint X ∈ V.unop) :
    (KUnitsAb X).obj.map i =
      eqToHom ((KUnitsAb_obj_of_mem X (leOfHom i.unop hV)).trans
        (KUnitsAb_obj_of_mem X hV).symm) :=
  dif_pos hV

/-! ## The inclusion `O_X^* ⟶ K^*` -/

/-- The component of the inclusion `O_X^* ⟶ K^*` over an open containing the
generic point: the units functor `DLog.ringUnitsAb` applied to the germ map to
the function field (i.e. `Units.map` of the germ, written additively —
`germUnitsHom_eq`). -/
def germUnitsHom {U : X.Opens} (h : genericPoint X ∈ U) :
    (unitsAb X).obj.obj (op U) ⟶ functionFieldUnitsAb X :=
  ringUnitsAb.{u}.map (X.presheaf.germ U (genericPoint X) h)

/-- `germUnitsHom` is (definitionally) `Units.map` of the germ map, written
additively. -/
theorem germUnitsHom_eq {U : X.Opens} (h : genericPoint X ∈ U) :
    germUnitsHom X h = AddCommGrpCat.ofHom (MonoidHom.toAdditive
      (Units.map ((X.presheaf.germ U (genericPoint X) h).hom :
        Γ(X, U) →* X.functionField))) :=
  rfl

/-- Naturality of the germ components: restricting and then taking the germ is
taking the germ. -/
theorem germUnitsHom_naturality {U V : X.Opens} (i : op U ⟶ op V)
    (hV : genericPoint X ∈ V) :
    (unitsAb X).obj.map i ≫ germUnitsHom X hV =
      germUnitsHom X (leOfHom i.unop hV) := by
  show ringUnitsAb.{u}.map (X.presheaf.map i) ≫
      ringUnitsAb.{u}.map (X.presheaf.germ V (genericPoint X) hV) =
    ringUnitsAb.{u}.map (X.presheaf.germ U (genericPoint X) (leOfHom i.unop hV))
  rw [← Functor.map_comp, X.presheaf.germ_res' i (genericPoint X) hV]

/-- The underlying morphism of presheaves of the inclusion `O_X^* ⟶ K^*`:
over an open containing the generic point it is the germ map on units, over
the empty open the unique map to the terminal object. -/
def unitsToKNat : (unitsAb X).obj ⟶ (KUnitsAb X).obj where
  app U :=
    if h : genericPoint X ∈ U.unop then
      germUnitsHom X h ≫ eqToHom (KUnitsAb_obj_of_mem X h).symm
    else ((if_neg h).symm.ndrec terminalIsTerminal).from _
  naturality U V i := by
    dsimp
    by_cases hV : genericPoint X ∈ V.unop
    · have hU : genericPoint X ∈ U.unop := leOfHom i.unop hV
      split_ifs
      rw [KUnitsAb_map_of_mem X i hV, ← Category.assoc,
        germUnitsHom_naturality X i hV, Category.assoc, eqToHom_trans]
    · split_ifs
      exact ((if_neg hV).symm.ndrec terminalIsTerminal).hom_ext _ _

/-- **The inclusion `O_X^* ⟶ K^*`** of the units of the structure sheaf into
the skyscraper sheaf of units of the function field. -/
def unitsToK : unitsAb X ⟶ KUnitsAb X :=
  ⟨unitsToKNat X⟩

theorem unitsToK_hom : (unitsToK X).hom = unitsToKNat X := rfl

/-- The component of `unitsToK` over an open containing the generic point. -/
theorem unitsToK_app_of_mem {U : (X.Opens)ᵒᵖ} (h : genericPoint X ∈ U.unop) :
    (unitsToK X).hom.app U =
      germUnitsHom X h ≫ eqToHom (KUnitsAb_obj_of_mem X h).symm :=
  dif_pos h

/-- An injective monoid homomorphism is injective when written additively. -/
private theorem toAdditive_injective {M N : Type u} [MulOneClass M] [MulOneClass N]
    {f : M →* N} (hf : Function.Injective f) :
    Function.Injective (MonoidHom.toAdditive f) :=
  fun _ _ hab => Additive.toMul.injective (hf (Additive.ofMul.injective hab))

/-- The germ components are injective (`germ_injective_of_isIntegral` +
`Units.map_injective`). -/
theorem germUnitsHom_injective {U : X.Opens} (h : genericPoint X ∈ U) :
    Function.Injective (germUnitsHom X h) := by
  have hg : Function.Injective (X.presheaf.germ U (genericPoint X) h) :=
    germ_injective_of_isIntegral X (genericPoint X) h
  have hu : Function.Injective
      (Units.map ((X.presheaf.germ U (genericPoint X) h).hom :
        Γ(X, U) →* X.functionField)) :=
    Units.map_injective hg
  exact toAdditive_injective hu

/-- Sections of `O_X^*` over an open *not* containing the generic point are
trivial: such an open is empty, and the units of `Γ(X, ∅)` form a subsingleton. -/
theorem subsingleton_unitsAb_obj_of_notMem {U : X.Opens}
    (h : genericPoint X ∉ U) :
    Subsingleton ((unitsAb X).obj.obj (op U)) := by
  obtain rfl : U = ⊥ := by
    refine Opens.ext (Set.not_nonempty_iff_eq_empty.mp fun hne => h ?_)
    refine ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ?_
    simpa using hne
  haveI : Subsingleton (Γ(X, (⊥ : X.Opens)))ˣ :=
    ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
  haveI hs : Subsingleton (Additive (Γ(X, (⊥ : X.Opens)))ˣ) :=
    ⟨fun a b => Additive.toMul.injective (Subsingleton.elim _ _)⟩
  exact ⟨fun a b => @Subsingleton.elim _ hs a b⟩

/-- The inclusion `O_X^* ⟶ K^*` is a monomorphism of sheaves (componentwise
injective; over empty opens the source is a subsingleton). -/
instance instMonoUnitsToK : Mono (unitsToK X) := by
  apply Sheaf.mono_of_injective
  intro U
  by_cases h : genericPoint X ∈ U.unop
  · rw [unitsToK_app_of_mem X h]
    intro a b hab
    refine germUnitsHom_injective X h ?_
    have hinj : Function.Injective (eqToHom (KUnitsAb_obj_of_mem X h).symm) :=
      (ConcreteCategory.bijective_of_isIso _).injective
    refine hinj ?_
    rwa [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at hab
  · haveI := subsingleton_unitsAb_obj_of_notMem X h
    exact Function.injective_of_subsingleton _

/-! ## The short exact sequence `1 → O^* → K^* → K^*/O^* → 1` -/

/-- **The sheaf of Cartier divisor data** `K^*/O_X^*`: the cokernel of the
inclusion of the units of the structure sheaf into the units of the function
field, in the abelian category of abelian sheaves on the small Zariski site. -/
def divisorsAb : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  cokernel (unitsToK X)

/-- The quotient map `K^* ⟶ K^*/O_X^*`. -/
def divisorsπ : KUnitsAb X ⟶ divisorsAb X :=
  cokernel.π (unitsToK X)

instance instEpiDivisorsπ : Epi (divisorsπ X) :=
  inferInstanceAs (Epi (cokernel.π (unitsToK X)))

/-- **The Cartier short complex** `O_X^* ⟶ K^* ⟶ K^*/O_X^*`. -/
def cartierSC : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  ShortComplex.mk (unitsToK X) (divisorsπ X) (cokernel.condition _)

@[simp] theorem cartierSC_f : (cartierSC X).f = unitsToK X := rfl

@[simp] theorem cartierSC_g : (cartierSC X).g = divisorsπ X := rfl

@[simp] theorem cartierSC_X₁ : (cartierSC X).X₁ = unitsAb X := rfl

@[simp] theorem cartierSC_X₂ : (cartierSC X).X₂ = KUnitsAb X := rfl

@[simp] theorem cartierSC_X₃ : (cartierSC X).X₃ = divisorsAb X := rfl

/-- The Cartier short complex is short exact:
`1 → O_X^* → K^* → K^*/O_X^* → 1`. -/
theorem cartierSC_shortExact : (cartierSC X).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (unitsToK X)))
    (inferInstanceAs (Mono (unitsToK X)))
    (inferInstanceAs (Epi (divisorsπ X)))

/-! ## The Cartier divisor group and its class map to `H^1(X, O_X^*)` -/

/-- **The Cartier divisor group** of an integral scheme:
`CDiv X := H^0(X, K^*/O_X^*)`, the degree-zero sheaf cohomology of the
quotient sheaf `K^*/O_X^*` on the small Zariski site.  Concretely this is the
group of global sections of `K^*/O_X^*` (`cdivSectionsEquiv`). -/
abbrev CDiv : Type u := Sheaf.H (divisorsAb X) 0

instance instAddCommGroupCDiv : AddCommGroup (CDiv X) := by
  unfold CDiv
  infer_instance

/-- The top open `⊤ : X.Opens` is a terminal object of the small Zariski site
(the `opensTopTerminal` idiom of `HodgePilot.Betti`). -/
def opensTopIsTerminal : IsTerminal (⊤ : X.Opens) :=
  IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)

/-- Concreteness of the Cartier divisor group: `CDiv X` is the group of global
sections `Γ(X, K^*/O_X^*)`, via `Sheaf.H.equiv₀` at the terminal open. -/
def cdivSectionsEquiv :
    CDiv X ≃+ (divisorsAb X).obj.obj (op (⊤ : X.Opens)) :=
  Sheaf.H.equiv₀ (divisorsAb X) (opensTopIsTerminal X)

/-- The `Ext`-class of the Cartier short exact sequence (the connecting class
of `1 → O_X^* → K^* → K^*/O_X^* → 1`), typed at the named objects. -/
def cartierδ : Abelian.Ext (divisorsAb X) (unitsAb X) 1 :=
  (cartierSC_shortExact X).extClass

/-- `comp_extClass` in the named spelling: the quotient map followed by the
connecting class vanishes. -/
theorem divisorsπ_comp_cartierδ :
    (Abelian.Ext.mk₀ (divisorsπ X)).comp (cartierδ X) (zero_add 1) = 0 :=
  (cartierSC_shortExact X).comp_extClass

/-- **The class map from Cartier divisors to `H^1(X, O_X^*)`**: the connecting
homomorphism of the long exact cohomology sequence of
`1 → O_X^* → K^* → K^*/O_X^* → 1`, i.e. composition with the `Ext`-class of
the short exact sequence.

`H^1(X, O_X^*)` is *classically* the Picard group; no Picard group is
constructed and no such identification is claimed. -/
def cdivClass : CDiv X →+ unitsH1 X :=
  (cartierδ X).postcomp _ (zero_add 1)

theorem cdivClass_apply (x : CDiv X) :
    cdivClass X x = x.comp (cartierδ X) (zero_add 1) :=
  rfl

/-! ## Principal divisors -/

/-- The sections of `K^*` over `⊤` are the units of the function field. -/
def kSectionsTopEquiv :
    ((KUnitsAb X).obj.obj (op (⊤ : X.Opens)) : Type u) ≃+ Additive (X.functionField)ˣ :=
  (eqToIso (KUnitsAb_obj_of_mem X
    (Opens.mem_top (genericPoint X)))).addCommGroupIsoToAddEquiv

/-- `H^0(X, K^*)` is the (additively written) unit group of the function
field: `Sheaf.H.equiv₀` at the terminal open followed by the skyscraper
sections identification. -/
def kUnitsH0Equiv : Sheaf.H (KUnitsAb X) 0 ≃+ Additive (X.functionField)ˣ :=
  (Sheaf.H.equiv₀ (KUnitsAb X) (opensTopIsTerminal X)).trans (kSectionsTopEquiv X)

/-- **The principal-divisor homomorphism** `κ(X)ˣ →+ CDiv X`: a rational
function (a unit of the function field, written additively) maps to the class
of its global section of `K^*` in `K^*/O_X^*`. -/
def divOf : Additive (X.functionField)ˣ →+ CDiv X :=
  (Sheaf.H.map (divisorsπ X) 0).comp (kUnitsH0Equiv X).symm.toAddMonoidHom

theorem divOf_apply (f : Additive (X.functionField)ˣ) :
    divOf X f = Sheaf.H.map (divisorsπ X) 0 ((kUnitsH0Equiv X).symm f) :=
  rfl

/-- **The class of a principal divisor is zero**: the composite
`κ(X)ˣ → CDiv X → H^1(X, O_X^*)` vanishes.  This is the formal
`ShortComplex.ShortExact.comp_extClass` — rational equivalence at `p = 1` dies
in cohomology for free. -/
theorem cdivClass_divOf (f : Additive (X.functionField)ˣ) :
    cdivClass X (divOf X f) = 0 := by
  calc cdivClass X (divOf X f)
      = (((kUnitsH0Equiv X).symm f).comp (Abelian.Ext.mk₀ (divisorsπ X))
          (add_zero 0)).comp (cartierδ X) (zero_add 1) := rfl
    _ = ((kUnitsH0Equiv X).symm f).comp
          ((Abelian.Ext.mk₀ (divisorsπ X)).comp (cartierδ X) (zero_add 1))
          (zero_add 1) :=
        Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _
    _ = 0 := by
        rw [divisorsπ_comp_cartierδ, Abelian.Ext.comp_zero]
        rfl

/-- **Exactness: a Cartier divisor class maps to zero in `H^1(X, O_X^*)` if
and only if it is principal.**  The forward direction is the exactness of the
covariant `Ext`-sequence (`covariant_sequence_exact₃`); the backward direction
is `cdivClass_divOf`. -/
theorem cdivClass_eq_zero_iff (x : CDiv X) :
    cdivClass X x = 0 ↔ ∃ f : Additive (X.functionField)ˣ, divOf X f = x := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := Abelian.Ext.covariant_sequence_exact₃ _
      (cartierSC_shortExact X) x (zero_add 1) hx
    refine ⟨kUnitsH0Equiv X y, ?_⟩
    rw [divOf_apply, AddEquiv.symm_apply_apply, Sheaf.H.map_apply]
    exact hy
  · rintro ⟨f, rfl⟩
    exact cdivClass_divOf X f

end KUnits

/-! ## Transport to the small affine Zariski site

The first Chern class map `chernOneF` of `HodgePilot.CycleClassOne` has source
`H^1` of the units sheaf on the small **affine** Zariski site
(`DLog.unitsAffine`, the transport of `unitsAb` along the dense-subsite
equivalence).  To compose with it, the whole Cartier short exact sequence is
transported along the *inverse* of `Scheme.AffineZariskiSite.sheafEquiv` — an
equivalence of abelian categories, hence exact.  The affine-site Cartier
divisor group `CDivAffine` is *not* identified with `CDiv` (that identification
is the deferred `Ext`-transport along the site equivalence, named
`CDivSiteAgreement` below — compare `DeRhamSheaf.HyperHdRSpaceAgreement`). -/

section Affine

variable [IsIntegral X]

noncomputable instance sheafEquiv_inverse_additive :
    (Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{u})).inverse.Additive :=
  inferInstanceAs ((Scheme.AffineZariskiSite.toOpensFunctor X).sheafPushforwardContinuous
    AddCommGrpCat.{u} _ _).Additive

/-- The sheaf `K^*` transported to the small affine Zariski site. -/
def KUnitsAffine :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u} :=
  (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).inverse.obj
    (KUnitsAb X)

/-- The sheaf `K^*/O_X^*` transported to the small affine Zariski site. -/
def divisorsAffine :
    Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X) AddCommGrpCat.{u} :=
  (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).inverse.obj
    (divisorsAb X)

/-- The quotient map `K^* ⟶ K^*/O_X^*` on the small affine Zariski site. -/
def divisorsπAffine : KUnitsAffine X ⟶ divisorsAffine X :=
  (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).inverse.map
    (divisorsπ X)

/-- The Cartier short complex transported to the small affine Zariski site.
Its first object is *definitionally* the affine-site units sheaf
`DLog.unitsAffine` — the source of the first Chern class map
(`cartierSCAffine_X₁`). -/
def cartierSCAffine :
    ShortComplex (Sheaf (Scheme.AffineZariskiSite.grothendieckTopology X)
      AddCommGrpCat.{u}) :=
  (cartierSC X).map
    (Scheme.AffineZariskiSite.sheafEquiv (X := X) (A := AddCommGrpCat.{u})).inverse

@[simp] theorem cartierSCAffine_X₁ : (cartierSCAffine X).X₁ = unitsAffine X := rfl

@[simp] theorem cartierSCAffine_X₂ : (cartierSCAffine X).X₂ = KUnitsAffine X := rfl

@[simp] theorem cartierSCAffine_X₃ : (cartierSCAffine X).X₃ = divisorsAffine X := rfl

@[simp] theorem cartierSCAffine_g : (cartierSCAffine X).g = divisorsπAffine X := rfl

/-- The transported Cartier short complex is short exact (the inverse of the
dense-subsite equivalence is an equivalence of abelian categories, hence
exact). -/
theorem cartierSCAffine_shortExact : (cartierSCAffine X).ShortExact := by
  haveI : PreservesFiniteLimits (Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{u})).inverse :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  haveI : PreservesFiniteColimits (Scheme.AffineZariskiSite.sheafEquiv (X := X)
      (A := AddCommGrpCat.{u})).inverse :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  exact (cartierSC_shortExact X).map_of_exact _

/-- The connecting `Ext`-class of the affine-site Cartier sequence, typed at
the named objects (in particular at the units sheaf `DLog.unitsAffine`). -/
def cartierδAffine : Abelian.Ext (divisorsAffine X) (unitsAffine X) 1 :=
  (cartierSCAffine_shortExact X).extClass

/-- `comp_extClass` on the affine site: the quotient map followed by the
connecting class vanishes. -/
theorem divisorsπAffine_comp_cartierδAffine :
    (Abelian.Ext.mk₀ (divisorsπAffine X)).comp (cartierδAffine X) (zero_add 1) = 0 :=
  (cartierSCAffine_shortExact X).comp_extClass

/-- **The Cartier divisor group on the small affine Zariski site**:
`H^0` of the transported quotient sheaf `K^*/O_X^*`.  Its identification with
`CDiv X` along the site equivalence is *not* provided (`CDivSiteAgreement`). -/
abbrev CDivAffine : Type u := Sheaf.H (divisorsAffine X) 0

instance instAddCommGroupCDivAffine : AddCommGroup (CDivAffine X) := by
  unfold CDivAffine
  infer_instance

/-- **The class map from affine-site Cartier divisors to `H^1(X, O_X^*)`**
(the `H^1` of the units sheaf on the small affine Zariski site — the source of
the first Chern class map `chernOneF`): the connecting homomorphism of the
transported Cartier sequence. -/
def cdivClassAffine : CDivAffine X →+ unitsAffineH X 1 :=
  (cartierδAffine X).postcomp _ (zero_add 1)

theorem cdivClassAffine_apply (x : CDivAffine X) :
    cdivClassAffine X x = x.comp (cartierδAffine X) (zero_add 1) :=
  rfl

/-- **Principal divisor classes die on the affine site**: any class in the
image of `H^0(K^*)` is annihilated by the connecting homomorphism. -/
theorem cdivClassAffine_principal (y : Sheaf.H (KUnitsAffine X) 0) :
    cdivClassAffine X (Sheaf.H.map (divisorsπAffine X) 0 y) = 0 := by
  calc cdivClassAffine X (Sheaf.H.map (divisorsπAffine X) 0 y)
      = (y.comp (Abelian.Ext.mk₀ (divisorsπAffine X)) (add_zero 0)).comp
          (cartierδAffine X) (zero_add 1) := rfl
    _ = y.comp ((Abelian.Ext.mk₀ (divisorsπAffine X)).comp (cartierδAffine X)
          (zero_add 1)) (zero_add 1) :=
        Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ _
    _ = 0 := by
        rw [divisorsπAffine_comp_cartierδAffine, Abelian.Ext.comp_zero]
        rfl

end Affine

/-! ## The divisor-level cycle class map at `p = 1` -/

section CycleClass

open HodgePilot.DeRhamSheaf HodgePilot.DeRhamPresheaf HodgePilot.CycleClassOne

variable [IsIntegral X] {R : Type v} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- **The divisor-level cycle class map at `p = 1`**: from the Cartier divisor
group `H^0(X, K^*/O_X^*)` (on the small affine Zariski site) into
`F^1 ℍ^2_dR(X)`, the first step of the naive (brutal-truncation) filtration of
the algebraic de Rham hypercohomology — the composite of the connecting
homomorphism `cdivClassAffine` with the first Chern class map
`CycleClassOne.chernOneF`.  Principal divisor classes die
(`cdivCycleClass_principal`).

This is a cycle class map on the **Cartier divisor** group; it is *not* a
cycle class map on a Chow group (no `CH^1` source is constructed: the
identification of Cartier divisor classes with Weil-divisor classes is NOT
formalized — see `CartierWeilComparison` / `WeilCartierOnRegular` below), and
no comparison theorem with any other cohomology theory is claimed. -/
def cdivCycleClass : CDivAffine X →+ hodgeFiltrationDR φ 1 2 :=
  (chernOneF φ).comp (cdivClassAffine X)

theorem cdivCycleClass_apply (x : CDivAffine X) :
    cdivCycleClass X φ x = chernOneF φ (cdivClassAffine X x) :=
  rfl

/-- The underlying `ℍ^2_dR(X)`-class of the divisor-level cycle class is the
first Chern class of the connecting image. -/
theorem cdivCycleClass_coe (x : CDivAffine X) :
    (cdivCycleClass X φ x : hyperHdR φ 2) = chernOne φ (cdivClassAffine X x) :=
  rfl

/-- The values of the divisor-level cycle class map lie in
`F^1 ℍ^2_dR(X)` (by construction: the codomain is the filtration step). -/
theorem cdivCycleClass_mem (x : CDivAffine X) :
    (cdivCycleClass X φ x : hyperHdR φ 2) ∈ hodgeFiltrationDR φ 1 2 :=
  (cdivCycleClass X φ x).2

/-- **Principal divisors die in `F^1 ℍ^2_dR(X)`**: the divisor-level cycle
class map annihilates the classes coming from `H^0(K^*)` — rational
equivalence at `p = 1` is genuinely quotiented out. -/
theorem cdivCycleClass_principal (y : Sheaf.H (KUnitsAffine X) 0) :
    cdivCycleClass X φ (Sheaf.H.map (divisorsπAffine X) 0 y) = 0 := by
  rw [cdivCycleClass_apply, cdivClassAffine_principal, map_zero]

/-! ### Complex coefficients -/

/-- The divisor-level cycle class map of an integral scheme over `Spec ℂ`:
`CDivAffine Y →+ F^1 ℍ^2_dR(Y)` with the `ℂ`-algebra structure induced by the
structure morphism. -/
noncomputable abbrev cdivCycleClassC {Y : Scheme.{0}} [IsIntegral Y]
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) :
    CDivAffine Y →+ hodgeFiltrationDRC g 1 2 :=
  cdivCycleClass Y (cRingHom g)

theorem cdivCycleClassC_principal {Y : Scheme.{0}} [IsIntegral Y]
    (g : Y ⟶ Spec (CommRingCat.of ℂ)) (y : Sheaf.H (KUnitsAffine Y) 0) :
    cdivCycleClassC g (Sheaf.H.map (divisorsπAffine Y) 0 y) = 0 :=
  cdivCycleClass_principal Y (cRingHom g) y

end CycleClass

/-! ## Named documentation `Prop`s (stated, never proved, never used)

Fulton-1.4-style records of the precise remaining fog at `p = 1`.  None of
these is proved, assumed, or used anywhere in this development; they exist to
give the missing comparisons exact Lean types. -/

section NamedProps

variable [IsIntegral X]

/-- The unit group of the function field mapped to the unit group of the
residue field at the generic point (the vocabulary bridge between this module's
`K^*` and the Weil-divisor layer `HodgePilot.RatEquiv`, which works with
residue fields). -/
def residueUnits : Additive (X.functionField)ˣ →+
    Additive ((X.residueField (genericPoint X)) : Type u)ˣ :=
  MonoidHom.toAdditive (Units.map ((X.residue (genericPoint X)).hom :
    X.functionField →* X.residueField (genericPoint X)))

/-- **Named documentation `Prop` — Cartier → Weil (stated, never proved, never
used)**: there is a homomorphism from the Cartier divisor group `CDiv X` to
the Weil-divisor cycle group `Z(X)` of `HodgePilot.Cycle`, matching the
divisor-of-a-rational-function homomorphism `HodgePilot.RatEquiv.divHom` on
principal divisors.  Classically this holds for any integral Noetherian
scheme (local lifts of a Cartier divisor have well-defined orders); it is
**not** formalized here, and nothing below depends on it. -/
def CartierWeilComparison [IsNoetherian X] : Prop :=
  ∃ T : CDiv X →+ Scheme.Cycle X ℤ,
    T.comp (divOf X) = (Scheme.divHom (genericPoint X)).comp (residueUnits X)

/-- **Named documentation `Prop` — Weil → Cartier on regular schemes (stated,
never proved, never used)**: if all stalks are regular local rings, the
Cartier → Weil map exists and every codimension-one cycle is in its range.
Classically this rests on Auslander–Buchsbaum ("regular local rings are
UFDs", absent from the pinned Mathlib, which has only the *definition* of a
regular local ring), through which every Weil divisor on such a scheme is
locally principal; none of this is formalized here, and nothing depends on
it.  This `Prop` is the precise reason
the map `cdivCycleClass` is a cycle class map on *Cartier* divisor classes and
not on a Chow group. -/
def WeilCartierOnRegular [IsNoetherian X] : Prop :=
  (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∃ T : CDiv X →+ Scheme.Cycle X ℤ,
      T.comp (divOf X) = (Scheme.divHom (genericPoint X)).comp (residueUnits X) ∧
      Scheme.cyclesOfCodim X 1 ≤ T.range

/-- **Named documentation `Prop` — site agreement (stated, never proved, never
used)**: the Cartier divisor groups computed on the small Zariski site and on
the small affine Zariski site agree.  This is the expected `Ext`-transport
along the dense-subsite equivalence (compare
`DeRhamSheaf.HyperHdRSpaceAgreement`); it is deliberately deferred and nothing
in this development assumes it. -/
def CDivSiteAgreement : Prop :=
  Nonempty (CDiv X ≃+ CDivAffine X)

end NamedProps

end CartierClass

end HodgePilot
