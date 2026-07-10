import HodgePilot.SingularResolution
import HodgePilot.SingularDegreeZero
import HodgePilot.AcyclicDescent

/-!
# The `𝒮⁰` spot of the augmented sheafified cochain complex: mono augmentation, stalkwise exactness at degree 0

This file closes the two binders left open by `HodgePilot.SingularResolution`
(see that module's docstring for its scope statement), in exactly the shapes
consumed by `HodgePilot.AcyclicDescent.spaceDescentEquiv`:

1. **`mono_augmentationSheaf`** — on *any* space, the augmentation
   `constQSheaf X ⟶ 𝒮⁰` is a monomorphism of abelian sheaves: the stalkwise
   injectivity `stalk_augmentationSheaf_injective` of `SingularResolution` is
   promoted to `Mono` by the pin's stalk-detection of sheaf monomorphisms
   (`TopCat.Presheaf.mono_of_stalk_mono`).
2. **`stalkFunctor_map_exact_augmentedShortComplex`** — on a strongly locally
   contractible space, the augmented short complex
   `constQSheaf X ⟶ 𝒮⁰ ⟶ 𝒮¹` of `SingularResolution` is exact on every
   stalk (in the `forget ∘ stalkFunctor` spelling of the stalkwise-exactness
   criterion).  The degree-0 content (`exists_eq_smul_unitCochainHom`) is:
   over a contractible subspace, a degree-0 singular cocycle of the genuine
   singular-cochain carrier is a rational multiple of the unit cochain — by
   the degree-0 left-exactness devices of `HodgePilot.SingularDegreeZero`
   (`dualDescend`) and the contractible-space degree-0 computation of
   `HodgePilot.ContractibleSingular`, with no simplex-level face-map
   computation anywhere.
3. **`stalkFunctor_map_exact_sheafifiedCochainComplex`** — the packaging of
   `SingularResolution.exactAt_sheafifiedCochainComplex` (positive degrees)
   into the stalkwise short-complex shape of the descent tool.
4. **`conditionalSpaceDescentEquiv`** — the assembly *conditional*: given, as
   a **carried hypothesis** (stage S5, consumed and not proven here), the
   `Γ`-acyclicity of the sheafified cochain sheaves
   (`Subsingleton (Sheaf.H (𝒮ⁱ) (m+1))`), the sheaf cohomology
   `Sheaf.H (constQSheaf X) (n+1)` of the constant `ℚ`-sheaf is additively
   equivalent to the `(n+1)`-st cohomology of the global-sections complex of
   the termwise-sheafified complex, by instantiating
   `AcyclicDescent.spaceDescentEquiv` at the data of 1–3.

Together with `SingularResolution`, the entitled claim is: *on a strongly
locally contractible space the constant `ℚ`-sheaf is resolved by the
termwise-sheafified singular cochain complex, in the sense of stalkwise
exactness of the full augmented complex with mono augmentation — exactly the
scope proven across the two files, and nothing more.*  **No identification
with singular cohomology is stated or implied — the sheafified complex's
global sections are not singular cochains.**  The degreewise carriers of the
sheafified complex are *sheafified cochain sheaves*, never called singular;
the word "singular" below refers exclusively to the genuine singular-cochain
objects on subspaces.  Nothing here identifies sheaf cohomology with singular
cohomology in any degree, and nothing here makes the Hodge conjecture
statable.  Everything is at universe `0`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicTopology
  HodgePilot.SingularCohomology HodgePilot.ContractibleSingular HodgePilot.SingularResolution
  HodgePilot.AcyclicDescent

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

namespace HodgePilot.SingularResolutionZero

/-! ## The mono augmentation -/

set_option backward.isDefEq.respectTransparency false in
/-- **The augmentation is a monomorphism of abelian sheaves**, on any
topological space: stalkwise injectivity
(`SingularResolution.stalk_augmentationSheaf_injective`) detects `Mono` via
the pin's `TopCat.Presheaf.mono_of_stalk_mono`. -/
instance mono_augmentationSheaf (X : TopCat.{0}) : Mono (augmentationSheaf X) := by
  haveI : ∀ x : ↑X, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map
      (augmentationSheaf X).hom) := fun x =>
    ConcreteCategory.mono_of_injective _ (stalk_augmentationSheaf_injective X x)
  exact TopCat.Presheaf.mono_of_stalk_mono (augmentationSheaf X)

/-! ## Degree-0 cocycles on a contractible space are multiples of the unit cochain

The route is dimension counting, not simplex combinatorics: the kernel of the
degree-`(0,1)` dual differential is identified with `Hom(H₀, ℚ)` by the
degree-0 left-exactness device `SingularDegreeZero.dualDescend`, hence with
the degree-0 singular cohomology of the space, which is `ℚ` on a contractible
space by `ContractibleSingular.contractibleCohomologyZeroEquiv`; a
one-dimensional `ℚ`-line is spanned by any nonzero vector, and the unit
cochain is a nonzero cocycle. -/

/-- A `ℚ`-module additively equivalent to `ℚ` is a `ℚ`-line: every element is
the evident rational multiple of any fixed nonzero element (additive maps
between `ℚ`-vector spaces are automatically `ℚ`-linear). -/
lemma eq_smul_of_addEquiv_rat {M : Type*} [AddCommGroup M] [Module ℚ M]
    (e : M ≃+ ℚ) {u : M} (hu : u ≠ 0) (s : M) : s = (e s / e u) • u := by
  have hne : e u ≠ 0 := fun h => hu (e.injective (h.trans (map_zero e).symm))
  apply e.injective
  rw [map_rat_smul e (e s / e u) u, smul_eq_mul, div_mul_cancel₀ _ hne]

set_option backward.isDefEq.respectTransparency false in
/-- The degree-0 singular cochain carrier, retyped **once** at the hom-module
spelling of the `ℚ`-dual (definitionally the same carrier; the retyping def
pins the inferred type, per the house retype-once idiom). -/
def cochainZeroHom (B : TopCat.{0}) (s : (singularCochainAbFunctor.obj (op B)).X 0) :
    (chainsFunctor.obj B).X 0 ⟶ Qcoef := s

set_option backward.isDefEq.respectTransparency false in
/-- **The degree-0 content of the `𝒮⁰` spot**: on a nonempty contractible
space, a degree-0 cocycle of the genuine singular cochain complex (in the
abelian-group carrier) is a rational multiple of the unit cochain. -/
lemma exists_eq_smul_unitCochainHom (B : TopCat.{0}) [ContractibleSpace ↑B] (b : ↑B)
    (s : (singularCochainAbFunctor.obj (op B)).X 0)
    (hs : (singularCochainAbFunctor.obj (op B)).d 0 1 s = 0) :
    ∃ q : ℚ, cochainZeroHom B s = q • unitCochainHom B := by
  -- the cocycle condition at the hom-module carrier
  have hs' : (chainsFunctor.obj B).d 1 0 ≫ cochainZeroHom B s = 0 := hs
  -- membership of both cocycles in the kernel of the dual differential
  have hmemS : cochainZeroHom B s ∈
      LinearMap.ker ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom) :=
    LinearMap.mem_ker.mpr
      (show ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom)
        (cochainZeroHom B s) = 0 from hs')
  have hmemU : unitCochainHom B ∈
      LinearMap.ker ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom) :=
    LinearMap.mem_ker.mpr
      (show ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom)
        (unitCochainHom B) = 0 from d_comp_unitCochainHom B)
  -- the kernel is `ℚ`: dual left-exactness + the contractible degree-0 computation
  let e : ↥(LinearMap.ker ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom)) ≃+ ℚ :=
    (AddEquiv.ofBijective (SingularDegreeZero.dualDescend (chainsFunctor.obj B))
        (SingularDegreeZero.bijective_dualDescend (chainsFunctor.obj B))).symm.trans
      ((SingularDegreeZero.dualHomologyZeroEquiv (chainsFunctor.obj B)).symm.trans
        (contractibleCohomologyZeroEquiv B))
  have hu : (⟨unitCochainHom B, hmemU⟩ :
      ↥(LinearMap.ker ((SingularDegreeZero.dualSc (chainsFunctor.obj B)).g.hom))) ≠ 0 :=
    fun h0 => unitCochainHom_ne_zero B b (congrArg Subtype.val h0)
  have hq := eq_smul_of_addEquiv_rat e hu ⟨cochainZeroHom B s, hmemS⟩
  exact ⟨_, congrArg Subtype.val hq⟩

/-! ## Stalkwise exactness at the `𝒮⁰` spot -/

set_option backward.isDefEq.respectTransparency false in
/-- **Presheaf-level stalkwise exactness at the `𝒮⁰` spot**: on a strongly
locally contractible space, the short complex
`constQPresheaf ⟶ 𝒮⁰-presheaf ⟶ 𝒮¹-presheaf` is exact on every stalk — a
degree-0 cocycle germ, shrunk into a contractible basis neighbourhood, is a
rational multiple of the unit cochain there, hence the germ of a constant
cochain. -/
theorem exact_stalk_augmentedPresheaf (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] (x : ↑X) :
    ((ShortComplex.mk (augmentationPresheaf X) ((singularPresheafComplex X).d 0 1)
        (augmentationPresheaf_comp_d X)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro z hz
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    ((singularPresheafComplex X).X 0) z
  have hz' : ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      ((singularPresheafComplex X).d 0 1))
      (((singularPresheafComplex X).X 0).germ U x hxU s) = 0 := hz
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hz'
  -- restrict to an open W where the coboundary of s vanishes on the nose
  have h0 : ((singularPresheafComplex X).X 1).germ U x hxU
      (((singularPresheafComplex X).d 0 1).app (op U) s) =
      ((singularPresheafComplex X).X 1).germ U x hxU 0 := by
    rw [hz']; simp
  obtain ⟨W, hxW, iWU, iWU', hres⟩ := TopCat.Presheaf.germ_eq _ x hxU hxU _ _ h0
  set sW := ((singularPresheafComplex X).X 0).map iWU.op s with hsW
  have hdW : ((singularPresheafComplex X).d 0 1).app (op W) sW = 0 := by
    rw [hsW, ← ConcreteCategory.comp_apply,
      ((singularPresheafComplex X).d 0 1).naturality iWU.op,
      ConcreteCategory.comp_apply, hres]
    simp
  -- shrink into a contractible basis neighbourhood B, then into an open O
  obtain ⟨B, ⟨hBmem, hBcontr⟩, hBW⟩ :=
    (contractible_basis (x : ↑X)).mem_iff.mp (W.isOpen.mem_nhds hxW)
  obtain ⟨O, hOB, hOopen, hxO⟩ := mem_nhds_iff.mp hBmem
  haveI := hBcontr
  let Wsp := (Opens.toTopCat X).obj W
  let bT : TopCat.{0} := TopCat.of ↥B
  let OW : Opens X := ⟨O, hOopen⟩
  have hOle : OW ⟶ W := homOfLE fun a ha => hBW (hOB ha)
  let ιBW : bT ⟶ Wsp := TopCat.ofHom ⟨Set.inclusion hBW, continuous_inclusion hBW⟩
  let ιOB : (Opens.toTopCat X).obj OW ⟶ bT :=
    TopCat.ofHom ⟨Set.inclusion hOB, continuous_inclusion hOB⟩
  have hglue : (Opens.toTopCat X).map hOle = ιOB ≫ ιBW :=
    TopCat.hom_ext (ContinuousMap.ext fun a => Subtype.ext rfl)
  -- transport the cocycle to B; it stays a cocycle
  have hsBzero : (singularCochainAbFunctor.obj (op bT)).d 0 1
      ((singularCochainAbFunctor.map ιBW.op).f 0 sW) = 0 := by
    rw [← ConcreteCategory.comp_apply,
      (singularCochainAbFunctor.map ιBW.op).comm 0 1,
      ConcreteCategory.comp_apply]
    have hbridge : (singularCochainAbFunctor.obj (op Wsp)).d 0 1 sW = 0 := hdW
    rw [hbridge]
    simp
  -- the degree-0 content: on the contractible B, the cocycle is a multiple of the unit cochain
  obtain ⟨q, hq⟩ := exists_eq_smul_unitCochainHom bT ⟨x, hOB hxO⟩
    ((singularCochainAbFunctor.map ιBW.op).f 0 sW) hsBzero
  -- the restriction of s to O is the corresponding constant cochain
  have hOres : ((singularPresheafComplex X).X 0).map hOle.op sW = smulUnitSection X OW q := by
    have hstep : ((singularPresheafComplex X).X 0).map hOle.op sW
        = (singularCochainFunctor.map ιOB.op).f 0
          (cochainZeroHom bT ((singularCochainAbFunctor.map ιBW.op).f 0 sW)) := by
      show (singularCochainAbFunctor.map ((Opens.toTopCat X).map hOle).op).f 0 sW
          = (singularCochainFunctor.map ιOB.op).f 0
            (cochainZeroHom bT ((singularCochainAbFunctor.map ιBW.op).f 0 sW))
      rw [hglue, op_comp, Functor.map_comp, HomologicalComplex.comp_f,
        ConcreteCategory.comp_apply]
      rfl
    refine hstep.trans (Eq.trans
      (congrArg (fun t => (singularCochainFunctor.map ιOB.op).f 0 t) hq) ?_)
    show (singularCochainFunctor.map ιOB.op).f 0 (q • unitCochainHom bT)
        = (q • unitCochainHom ((Opens.toTopCat X).obj OW) :
          (chainsFunctor.obj ((Opens.toTopCat X).obj OW)).X 0 ⟶ Qcoef)
    rw [map_smul]
    congr 1
    exact unitCochain_map ιOB
  -- the germ of the constant q maps to the original germ
  refine ⟨(constQPresheaf X).germ OW x hxO (ULift.up q), ?_⟩
  show ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (augmentationPresheaf X))
      ((constQPresheaf X).germ OW x hxO (ULift.up q))
      = ((singularPresheafComplex X).X 0).germ U x hxU s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  have happ : (augmentationPresheaf X).app (op OW) (ULift.up q) = smulUnitSection X OW q := rfl
  rw [happ, ← hOres, TopCat.Presheaf.germ_res_apply, hsW, TopCat.Presheaf.germ_res_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The `toSheafify` units are isomorphisms on stalks, so stalkwise exactness
of the augmented short complex transfers from the presheaf level to the sheaf
level. -/
lemma exact_map_stalk_augmented_of_exact (X : TopCat.{0}) (x : ↑X)
    (h : ((ShortComplex.mk (augmentationPresheaf X) ((singularPresheafComplex X).d 0 1)
        (augmentationPresheaf_comp_d X)).map
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact) :
    ((augmentedShortComplex X).map
      (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact := by
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat
    (constQPresheaf X)
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat
    ((singularPresheafComplex X).X 0)
  haveI := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x AddCommGrpCat
    ((singularPresheafComplex X).X 1)
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (toSheafify (Opens.grothendieckTopology X) (constQPresheaf X))))
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (toSheafify (Opens.grothendieckTopology X) ((singularPresheafComplex X).X 0))))
    (asIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      (toSheafify (Opens.grothendieckTopology X) ((singularPresheafComplex X).X 1))))
    ?_ ?_)).mp h
  · show (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (toSheafify (Opens.grothendieckTopology X) (constQPresheaf X))
        ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (sheafifyMap (Opens.grothendieckTopology X) (augmentationPresheaf X))
        = (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (augmentationPresheaf X)
        ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (toSheafify (Opens.grothendieckTopology X) ((singularPresheafComplex X).X 0))
    rw [← Functor.map_comp, ← Functor.map_comp, ← toSheafify_naturality]
  · show (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (toSheafify (Opens.grothendieckTopology X) ((singularPresheafComplex X).X 0))
        ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (sheafifyMap (Opens.grothendieckTopology X) ((singularPresheafComplex X).d 0 1))
        = (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((singularPresheafComplex X).d 0 1)
        ≫ (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
          (toSheafify (Opens.grothendieckTopology X) ((singularPresheafComplex X).X 1))
    rw [← Functor.map_comp, ← Functor.map_comp, ← toSheafify_naturality]

set_option backward.isDefEq.respectTransparency false in
/-- **Stalkwise exactness at the `𝒮⁰` spot** (see the module docstring for
scope): on a strongly locally contractible space, the augmented short complex
`constQSheaf X ⟶ 𝒮⁰ ⟶ 𝒮¹` of `SingularResolution` is exact on every stalk,
in exactly the shape consumed by `AcyclicDescent.spaceDescentEquiv`.  Nothing
about any cohomology — sheaf, singular, or otherwise — is stated or implied. -/
theorem stalkFunctor_map_exact_augmentedShortComplex (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] (x : ↑X) :
    ((augmentedShortComplex X).map
      (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact :=
  exact_map_stalk_augmented_of_exact X x (exact_stalk_augmentedPresheaf X x)

/-! ## The positive-degree exactness, repackaged for the descent tool -/

set_option backward.isDefEq.respectTransparency false in
/-- The positive-degree stalkwise exactness of
`SingularResolution.exactAt_sheafifiedCochainComplex`, repackaged into the
short-complex-per-degree shape consumed by
`AcyclicDescent.spaceDescentEquiv`. -/
theorem stalkFunctor_map_exact_sheafifiedCochainComplex (X : TopCat.{0})
    [StronglyLocallyContractibleSpace ↑X] (i : ℕ) (x : ↑X) :
    ((ShortComplex.mk ((sheafifiedCochainComplex X).d i (i + 1))
        ((sheafifiedCochainComplex X).d (i + 1) (i + 2))
        ((sheafifiedCochainComplex X).d_comp_d i (i + 1) (i + 2))).map
      (TopCat.Sheaf.forget AddCommGrpCat.{0} X ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x)).Exact := by
  have h := exactAt_sheafifiedCochainComplex X (i + 1) (Nat.succ_ne_zero i)
  rw [(sheafifiedCochainComplex X).exactAt_iff' i (i + 1) (i + 2) (by simp) (by simp),
    TopCat.Sheaf.exact_iff_stalkFunctor_map_exact] at h
  exact h x

/-! ## The assembly conditional

`AcyclicDescent.spaceDescentEquiv` instantiated at the augmented sheafified
cochain complex of `SingularResolution`, with the mono augmentation and both
stalkwise-exactness inputs proven above — leaving open exactly one binder:
the `Γ`-acyclicity of the sheafified cochain sheaves. -/

set_option backward.isDefEq.respectTransparency false in
/-- **The assembly conditional** (a conditional, not a theorem of the
comparison kind): *given*, as a **carried hypothesis** — stage S5, consumed
and not proven anywhere in this development — the `Γ`-acyclicity of the
sheafified cochain sheaves (`Subsingleton (Sheaf.H (𝒮ⁱ) (m+1))` for all `i`,
`m`), the sheaf cohomology `Sheaf.H (constQSheaf X) (n+1)` of the constant
`ℚ`-sheaf on a strongly locally contractible space is computed by the global
sections of the termwise-sheafified singular cochain complex: it is
additively equivalent to the `(n+1)`-st cohomology of the global-sections
complex `Γ(⊤, 𝒮^•)`.

**No identification with singular cohomology is stated or implied — the
sheafified complex's global sections are not singular cochains.**  The source
of this equivalence is the cohomology of the sections of the *sheafified*
objects; no singular cochain object appears in either side, no comparison
with the genuine singular carrier of `HodgePilot.SingularCohomology` is made
in any degree, and nothing here makes the Hodge conjecture statable. -/
def conditionalSpaceDescentEquiv (X : TopCat.{0}) [StronglyLocallyContractibleSpace ↑X]
    (hAc : ∀ i m, Subsingleton (Sheaf.H ((sheafifiedCochainComplex X).X i) (m + 1)))
    (n : ℕ) :
    (↥(sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)) ⧸
      ((sectionsCoboundaries (⊤ : Opens X) (sheafifiedCochainComplex X) n).addSubgroupOf
        (sectionsCocycles (⊤ : Opens X) (sheafifiedCochainComplex X) (n + 1)))) ≃+
      Sheaf.H (constQSheaf X) (n + 1) :=
  spaceDescentEquiv (augmentationSheaf_comp_d X) (mono_augmentationSheaf X)
    (fun x => stalkFunctor_map_exact_augmentedShortComplex X x)
    (fun i x => stalkFunctor_map_exact_sheafifiedCochainComplex X i x)
    hAc n

end HodgePilot.SingularResolutionZero
