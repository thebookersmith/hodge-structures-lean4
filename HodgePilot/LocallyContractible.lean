import HodgePilot.ChartsGlue
import Mathlib.Topology.Homotopy.LocallyContractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The SLC flag: strong local contractibility of the analytic point-spaces

`HodgePilot.ChartsGlue` provides the manifold flag: the analytic point-space
`SPoints sX` of a scheme `X` whose structure morphism `sX : X ⟶ Spec ℂ` is
smooth of relative dimension `d` carries an atlas of charts, each an
`OpenPartialHomeomorph (SPoints sX) (Fin d → ℂ)`, with every point in some
chart source.  This file converts that chart layer into the purely
*topological* flag expressed by Mathlib's `StronglyLocallyContractibleSpace`
class (a neighborhood basis of contractible sets at every point — a class
that ships with no instances at this pin):

* `slcOfNormed` — a real normed space is strongly locally contractible:
  balls form a neighborhood basis and are convex, hence contractible.
  Registered as an instance (the class's own TODO asks for exactly this
  example).
* `slcOfNormedComplex`, `slcModel` — a complex normed space (restriction of
  scalars to ℝ) and the model space `Fin n → ℂ` are strongly locally
  contractible.
* `slcOfIsOpen`, `slcOfIsOpenModel` — open subsets of a real normed space,
  in particular open subsets of the model space, are strongly locally
  contractible (Mathlib's `IsOpen.stronglyLocallyContractibleSpace`,
  instantiated through the instance above).
* `stronglyLocallyContractibleSpace_of_locally` — strong local
  contractibility is a local property: if every point has an *open*
  neighborhood that is strongly locally contractible as a subspace, the
  space is strongly locally contractible.  The contractible bases are pushed
  forward along the open embedding of the neighborhood
  (`Topology.IsEmbedding.homeomorphImage` transports contractibility of a
  basis set to its image).
* `stronglyLocallyContractibleSpace_sPointsSmooth` — **the SLC flag**: the
  analytic point-space of a ℂ-scheme whose structure morphism is smooth of
  relative dimension `d` is strongly locally contractible.  Each point lies
  in the source of a glued chart (`HodgePilot.ChartsGlue.glueChart`), an
  open set homeomorphic to an open subset of `Fin d → ℂ`; the three lemmas
  above glue these local bases.
* `locPathConnectedSpace_sPointsSmooth`,
  `locallyContractibleSpace_sPointsSmooth` — free consequences of the flag:
  the point-space is locally path-connected (Mathlib's priority-100
  instance) and locally contractible in the classical null-homotopic-
  inclusions sense.
* `stronglyLocallyContractibleSpace_sPoints_affine`,
  `stronglyLocallyContractibleSpace_cPoints`, `locPathConnectedSpace_cPoints`,
  `locallyContractibleSpace_cPoints` — the affine corollaries: for a smooth
  affine ℂ-scheme `Spec S` of relative dimension `d` the same flags hold for
  the scheme-level point-space and, transported along
  `HodgePilot.Analytic.affineSPointsHomeomorph`, for the affine carrier
  `CPoints S`.

The entitled summary is exactly: *the analytic point-space of a smooth
ℂ-scheme of relative dimension `d` is strongly locally contractible, hence
locally path-connected.*

Claim discipline.  Every statement in this file is a topological statement
about the carrier spaces — contractible neighborhood bases and their formal
consequences — and nothing more.  **No cohomological consequence of any kind
is claimed here**: in particular, no sheaf-vs-singular comparison of any
kind is stated, implied, or approached, and no cohomology group of any kind
is mentioned, computed, or related to another.  The classical comparison
statement on locally contractible spaces (P4 in the commentary of
`HodgePilot.HodgePredicate`, planned name `SingularSheafComparison`; Bredon,
*Sheaf Theory*, Ch. III; Godement, *Topologie algébrique et théorie des
faisceaux*) remains a future, unproved statement — planned there, declared
nowhere — and nothing in this file changes that: this module only supplies
the local topological input that later stages of that campaign would
consume.  Throughout, `d` is the *relative dimension* of the smooth
structure morphism (the rank of the Kähler module Ω¹ on each affine patch);
no Krull-dimension statement is made or claimed.
-/

open Topology Metric HodgePilot.Analytic HodgePilot.ChartsGlue AlgebraicGeometry

noncomputable section

namespace HodgePilot.LocallyContractible

/-! ## Normed spaces and the model space are strongly locally contractible -/

/-- **A real normed space is strongly locally contractible**: the balls at a
point form a neighborhood basis (`Metric.nhds_basis_ball`) and each ball is
convex, hence contractible (`Metric.contractibleSpace_ball`).  Registered as
an instance; at this pin the class `StronglyLocallyContractibleSpace` ships
with no instances, and its own TODO asks for this example. -/
instance slcOfNormed (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StronglyLocallyContractibleSpace E :=
  .of_bases (fun _ => nhds_basis_ball) fun _ _ hr => contractibleSpace_ball hr

/-- A complex normed space is strongly locally contractible: restriction of
scalars (`NormedSpace.complexToReal`) reduces to the real case. -/
theorem slcOfNormedComplex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    StronglyLocallyContractibleSpace E :=
  inferInstance

/-- The model space `Fin n → ℂ` of the manifold flag is strongly locally
contractible. -/
theorem slcModel (n : ℕ) : StronglyLocallyContractibleSpace (Fin n → ℂ) :=
  inferInstance

/-- An open subset of a real normed space is strongly locally contractible
(as a subspace). -/
theorem slcOfIsOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) : StronglyLocallyContractibleSpace U :=
  hU.stronglyLocallyContractibleSpace

/-- An open subset of the model space `Fin n → ℂ` is strongly locally
contractible (as a subspace) — the local shape of the glued charts of
`HodgePilot.ChartsGlue`. -/
theorem slcOfIsOpenModel {n : ℕ} {U : Set (Fin n → ℂ)} (hU : IsOpen U) :
    StronglyLocallyContractibleSpace U :=
  hU.stronglyLocallyContractibleSpace

/-! ## Strong local contractibility is a local property -/

/-- **Strong local contractibility is a local property**: if every point of
`Z` has an open neighborhood that is strongly locally contractible as a
subspace, then `Z` is strongly locally contractible.  The contractible
neighborhood basis at a point of the open neighborhood `U` is pushed forward
along the open embedding `U → Z`: images describe the neighborhood filter
(`Topology.IsOpenEmbedding.map_nhds_eq`), and each basis set is homeomorphic
to its image (`Topology.IsEmbedding.homeomorphImage`), so contractibility
transports. -/
theorem stronglyLocallyContractibleSpace_of_locally {Z : Type*} [TopologicalSpace Z]
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ StronglyLocallyContractibleSpace U) :
    StronglyLocallyContractibleSpace Z where
  contractible_basis z := by
    rw [Filter.hasBasis_self]
    intro t ht
    obtain ⟨U, hUo, hzU, hU⟩ := h z
    haveI := hU
    have hemb : IsOpenEmbedding (Subtype.val : U → Z) := hUo.isOpenEmbedding_subtypeVal
    have hmap : Filter.map (Subtype.val : U → Z) (𝓝 ⟨z, hzU⟩) = 𝓝 z :=
      hemb.map_nhds_eq ⟨z, hzU⟩
    rw [← hmap, Filter.mem_map] at ht
    obtain ⟨s, ⟨hs_mem, hs_contr⟩, hst⟩ :=
      (contractible_basis (⟨z, hzU⟩ : U)).mem_iff.mp ht
    refine ⟨Subtype.val '' s, ?_, ?_, ?_⟩
    · rw [← hmap]
      exact Filter.image_mem_map hs_mem
    · exact (hemb.toIsEmbedding.homeomorphImage s).contractibleSpace_iff.mp hs_contr
    · exact Set.image_subset_iff.mpr hst

/-! ## The SLC flag for smooth ℂ-schemes -/

section Scheme

variable {X : Scheme} (sX : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)

/-- **The SLC flag**: the analytic point-space of a ℂ-scheme whose structure
morphism `sX : X ⟶ Spec ℂ` is smooth of relative dimension `d`
(`AlgebraicGeometry.SmoothOfRelativeDimension`) is strongly locally
contractible.  Every point lies in the source of a glued chart
(`HodgePilot.ChartsGlue.glueChart`, centered at the point by
`HodgePilot.ChartsGlue.exists_sPatch_probe_eq`); the source is open and
homeomorphic to the chart's open target in `Fin d → ℂ`, which is strongly
locally contractible, and strong local contractibility is a local property.
This is a topological statement about the carrier `SPoints sX` only; no
cohomological consequence of any kind is claimed (see the module
docstring). -/
theorem stronglyLocallyContractibleSpace_sPointsSmooth [SmoothOfRelativeDimension d sX] :
    StronglyLocallyContractibleSpace (SPoints sX) := by
  refine stronglyLocallyContractibleSpace_of_locally fun pt => ?_
  obtain ⟨P, hP⟩ := exists_sPatch_probe_eq sX d pt
  have hmem : pt ∈ (glueChart P).source := by
    rw [← hP]
    exact mem_glueChart_source_center P
  haveI : StronglyLocallyContractibleSpace ((glueChart P).target) :=
    (glueChart P).open_target.stronglyLocallyContractibleSpace
  exact ⟨(glueChart P).source, (glueChart P).open_source, hmem,
    (glueChart P).toHomeomorphSourceTarget.isOpenEmbedding.stronglyLocallyContractibleSpace⟩

/-- The analytic point-space of a smooth ℂ-scheme of relative dimension `d`
is locally path-connected (a formal consequence of the SLC flag, through
Mathlib's priority-100 instance). -/
theorem locPathConnectedSpace_sPointsSmooth [SmoothOfRelativeDimension d sX] :
    LocPathConnectedSpace (SPoints sX) :=
  haveI := stronglyLocallyContractibleSpace_sPointsSmooth sX d
  inferInstance

/-- The analytic point-space of a smooth ℂ-scheme of relative dimension `d`
is locally contractible in the classical sense (null-homotopic inclusions;
`LocallyContractibleSpace`), a formal weakening of the SLC flag. -/
theorem locallyContractibleSpace_sPointsSmooth [SmoothOfRelativeDimension d sX] :
    LocallyContractibleSpace (SPoints sX) :=
  haveI := stronglyLocallyContractibleSpace_sPointsSmooth sX d
  StronglyLocallyContractibleSpace.locallyContractible

end Scheme

/-! ## Affine corollaries -/

section Affine

variable (S : Type) [CommRing S] [Algebra ℂ S] (d : ℕ)

/-- Affine sanity anchor: the scheme-level analytic point-space of a smooth
affine ℂ-scheme `Spec S` of relative dimension `d` is strongly locally
contractible — the flag specializes to the affine case. -/
theorem stronglyLocallyContractibleSpace_sPoints_affine
    [SmoothOfRelativeDimension d (structMor S)] :
    StronglyLocallyContractibleSpace (SPoints (structMor S)) :=
  stronglyLocallyContractibleSpace_sPointsSmooth (structMor S) d

/-- **The affine SLC corollary**: the affine analytic carrier `CPoints S` of
a smooth affine ℂ-scheme of relative dimension `d` is strongly locally
contractible, transporting the flag along the affine comparison homeomorphism
`HodgePilot.Analytic.affineSPointsHomeomorph` (a topological statement about
the carrier only). -/
theorem stronglyLocallyContractibleSpace_cPoints
    [SmoothOfRelativeDimension d (structMor S)] :
    StronglyLocallyContractibleSpace (CPoints S) :=
  haveI := stronglyLocallyContractibleSpace_sPointsSmooth (structMor S) d
  (affineSPointsHomeomorph S).isOpenEmbedding.stronglyLocallyContractibleSpace

/-- The affine analytic carrier `CPoints S` of a smooth affine ℂ-scheme of
relative dimension `d` is locally path-connected. -/
theorem locPathConnectedSpace_cPoints [SmoothOfRelativeDimension d (structMor S)] :
    LocPathConnectedSpace (CPoints S) :=
  haveI := stronglyLocallyContractibleSpace_cPoints S d
  inferInstance

/-- The affine analytic carrier `CPoints S` of a smooth affine ℂ-scheme of
relative dimension `d` is locally contractible in the classical sense. -/
theorem locallyContractibleSpace_cPoints [SmoothOfRelativeDimension d (structMor S)] :
    LocallyContractibleSpace (CPoints S) :=
  haveI := stronglyLocallyContractibleSpace_cPoints S d
  StronglyLocallyContractibleSpace.locallyContractible

end Affine

end HodgePilot.LocallyContractible
