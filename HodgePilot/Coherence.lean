import HodgePilot.Monoidal
import HodgePilot.Braiding

/-! # Coherence laws for the tensor product of pure rational Hodge structures

The pentagon, triangle and hexagon identities, as equalities of morphisms of
Hodge structures (`HodgeHom`s). Together with `Monoidal.lean` (unitors,
associator, zigzags) and `Braiding.lean` (braiding, involutivity) this
completes the coherence *laws* of a symmetric rigid tensor structure on pure
rational Hodge structures:

* `assocHom_pentagon_linear` / `assocHom_pentagon` — the two composites of
  associators around `((h ⊗ k) ⊗ l) ⊗ j ⟶ h ⊗ (k ⊗ (l ⊗ j))` agree, at the
  linear level and as morphisms of Hodge structures;
* `unitor_triangle_linear` / `unitor_triangle` — the triangle identity
  `(1 ⊗ λ) ∘ α = ρ ⊗ 1` relating the associator to the unitors;
* `braidHom_hexagon_hom` — the hexagon identity of `Braiding.lean`, upgraded
  from an equality of linear maps to an equality of morphisms of Hodge
  structures;
* `HodgeStructCat.monoidalCategory` — the bundled Mathlib
  `CategoryTheory.MonoidalCategory` instance on `HodgeStructCat 0`, the
  category of pure rational Hodge structures of weight `0`.

**Design notes.**

* Weight bookkeeping follows the `Braiding.lean`/`Monoidal.lean` playbook:
  each coherence morphism is `HodgeHom.castWeight` to the common final weight,
  and the resulting `weightCast` stacks collapse *definitionally* (proof
  irrelevance + structure eta — `weightCast` repackages only `Prop` fields, so
  no `Eq.rec` ever appears). All composites below typecheck as written.
* Equality of `HodgeHom`s reduces to equality of the underlying linear maps
  (`HodgeStructCat.hodgeHom_ext`); the linear-level identities hold on
  elementary tensors by `rfl` (`assoc_tmul`, `comm_tmul`, `map_tmul` are all
  definitional in this pin), so `TensorProduct.ext_fourfold`/`ext_threefold`
  with `fun _ .. => rfl` closes the pentagon and hexagon. The triangle needs
  one genuine identity, `TensorProduct.smul_tmul` (`(c • v) ⊗ w = v ⊗ (c • w)`),
  because the unitors act by scalars on different factors. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

/-! ## The pentagon identity

The two routes around the pentagon from `((h ⊗ k) ⊗ l) ⊗ j` to
`h ⊗ (k ⊗ (l ⊗ j))`: associating twice from the outside in, versus
associating three times through the middle. -/

section Pentagon

universe u

variable {n m p q : ℤ} {V W X Y : Type u}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
  [AddCommGroup X] [Module ℚ X] [Module.Finite ℚ X]
  [AddCommGroup Y] [Module ℚ Y] [Module.Finite ℚ Y]

/-- **The pentagon identity at the linear level**, stated for the underlying
maps of the Hodge associators: `α ∘ α = (1 ⊗ α) ∘ α ∘ (α ⊗ 1)` as linear maps
`((V ⊗ W) ⊗ X) ⊗ Y →ₗ[ℚ] V ⊗ (W ⊗ (X ⊗ Y))`. Both sides reassociate
elementary tensors identically, so the proof is `rfl` per generator. -/
theorem assocHom_pentagon_linear (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) (l : QHodgeStructure p X)
    (j : QHodgeStructure q Y) :
    (h.assocHom k (l.tensor j)).toLinearMap ∘ₗ
        ((h.tensor k).assocHom l j).toLinearMap =
      ((HodgeHom.id h).tensorHom (k.assocHom l j)).toLinearMap ∘ₗ
        (h.assocHom (k.tensor l) j).toLinearMap ∘ₗ
          ((h.assocHom k l).tensorHom (HodgeHom.id j)).toLinearMap :=
  TensorProduct.ext_fourfold fun _ _ _ _ => rfl

/-- **The pentagon identity for pure Hodge structures.** The two composites of
associator morphisms `((h ⊗ k) ⊗ l) ⊗ j ⟶ h ⊗ (k ⊗ (l ⊗ j))` agree as
morphisms of Hodge structures. Each leg is weight-cast to the common final
weight `n + (m + (p + q))`; the casts collapse definitionally, so the identity
reduces to the linear-level pentagon. -/
theorem assocHom_pentagon (h : QHodgeStructure n V) (k : QHodgeStructure m W)
    (l : QHodgeStructure p X) (j : QHodgeStructure q Y) :
    (h.assocHom k (l.tensor j)).comp
        (((h.tensor k).assocHom l j).castWeight (add_assoc n m (p + q))) =
      ((HodgeHom.id h).tensorHom (k.assocHom l j)).comp
        (((h.assocHom (k.tensor l) j).castWeight
            (show n + (m + p + q) = n + (m + (p + q)) by omega)).comp
          (((h.assocHom k l).tensorHom (HodgeHom.id j)).castWeight
            (show n + (m + p) + q = n + (m + (p + q)) by omega))) := by
  apply HodgeStructCat.hodgeHom_ext
  exact assocHom_pentagon_linear h k l j

end Pentagon

/-! ## The triangle identity

The compatibility of the associator with the unitors:
`(1 ⊗ λ) ∘ α = ρ ⊗ 1` on `(h ⊗ 𝟙(0)) ⊗ k`. -/

section Triangle

universe u

variable {n m : ℤ} {V W : Type u}
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- **The triangle identity at the linear level**, for the underlying maps of
the Hodge associator and unitors. On an elementary tensor `(v ⊗ c) ⊗ w` the
left side produces `v ⊗ (c • w)` and the right side `(c • v) ⊗ w`, so the
generator identity is `TensorProduct.smul_tmul`. -/
theorem unitor_triangle_linear (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    ((HodgeHom.id h).tensorHom k.leftUnitorHom).toLinearMap ∘ₗ
        (h.assocHom hodgeUnit k).toLinearMap =
      (h.rightUnitorHom.tensorHom (HodgeHom.id k)).toLinearMap := by
  refine TensorProduct.ext_threefold fun v c w => ?_
  show v ⊗ₜ[ℚ] (c • w) = (c • v) ⊗ₜ[ℚ] w
  exact (TensorProduct.smul_tmul c v w).symm

/-- **The triangle identity for pure Hodge structures:**
`(1_h ⊗ λ_k) ∘ α_{h,𝟙,k} = ρ_h ⊗ 1_k` as morphisms of Hodge structures
`(h ⊗ 𝟙(0)) ⊗ k ⟶ h ⊗ k` (the associator leg weight-cast from `n + (0 + m)`
to `n + m`). -/
theorem unitor_triangle (h : QHodgeStructure n V) (k : QHodgeStructure m W) :
    ((HodgeHom.id h).tensorHom k.leftUnitorHom).comp
        ((h.assocHom hodgeUnit k).castWeight
          (show n + (0 + m) = n + m by omega)) =
      h.rightUnitorHom.tensorHom (HodgeHom.id k) := by
  apply HodgeStructCat.hodgeHom_ext
  exact unitor_triangle_linear h k

end Triangle

/-! ## The hexagon identity as an equality of Hodge morphisms

`Braiding.lean` proved the hexagon for the underlying linear maps
(`braidHom_hexagon`); here it becomes an equality of morphisms of Hodge
structures, with every leg weight-cast to the common weight `n + (m + l)`. -/

section Hexagon

universe u

variable {l n m : ℤ} {U V W : Type u}
  [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
  [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]

/-- **The hexagon identity for pure Hodge structures:** braiding `f` past
`h ⊗ k` in one step agrees with braiding past `h` and `k` one at a time, up to
associators, as morphisms of Hodge structures
`((f ⊗ h) ⊗ k) ⟶ h ⊗ (k ⊗ f)` (all legs weight-cast to `n + (m + l)`). The
proof is the linear-level hexagon of `Braiding.lean`. -/
theorem braidHom_hexagon_hom (f : QHodgeStructure l U) (h : QHodgeStructure n V)
    (k : QHodgeStructure m W) :
    (h.assocHom k f).comp
        (((f.braidHom (h.tensor k)).castWeight
            (show n + m + l = n + (m + l) by omega)).comp
          ((f.assocHom h k).castWeight
            (show l + (n + m) = n + (m + l) by omega))) =
      ((HodgeHom.id h).tensorHom (f.braidHom k)).comp
        (((h.assocHom f k).castWeight
            (show n + (l + m) = n + (m + l) by omega)).comp
          (((f.braidHom h).tensorHom (HodgeHom.id k)).castWeight
            (show n + l + m = n + (m + l) by omega))) := by
  apply HodgeStructCat.hodgeHom_ext
  exact braidHom_hexagon f h k

end Hexagon

/-! ## The bundled monoidal category at weight zero

At weight `0` the weight bookkeeping trivializes definitionally
(`(0 : ℤ) + 0` *reduces* to `0`, unlike `n + 0` for a variable `n`), so the
tensor product, unit, associator and unitors assemble into a Mathlib
`CategoryTheory.MonoidalCategory` instance on `HodgeStructCat 0` with the
single collapsing weight cast `zero_add 0` on the tensor data. The instance
lives at universe `0` because the unit object's carrier is `ℚ : Type 0`. -/

section MonoidalInstance

open CategoryTheory

namespace HodgeStructCat

/-- **The monoidal category of pure rational Hodge structures of weight `0`.**
Tensor product of objects and morphisms, unit `ℚ(0)`, associator and unitors
are those of `Tensor.lean`/`Monoidal.lean`; all coherence laws reduce by
`hodgeHom_ext` to linear-level identities on elementary tensors. -/
noncomputable instance monoidalCategory : MonoidalCategory (HodgeStructCat.{0} 0) where
  tensorObj X Y := of (X.carrier ⊗[ℚ] Y.carrier)
    ((X.str.tensor Y.str).weightCast (zero_add 0))
  whiskerLeft X _ _ f := ((HodgeHom.id X.str).tensorHom f).castWeight (zero_add 0)
  whiskerRight f Y := (f.tensorHom (HodgeHom.id Y.str)).castWeight (zero_add 0)
  tensorHom f g := (f.tensorHom g).castWeight (zero_add 0)
  tensorUnit := of ℚ hodgeUnit
  associator X Y Z := X.str.assocIso Y.str Z.str
  leftUnitor X := X.str.leftUnitorIso
  rightUnitor X := X.str.rightUnitorIso
  tensorHom_def f g := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  id_tensorHom_id X₁ X₂ := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  whiskerLeft_id X Y := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  id_whiskerRight X Y := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun _ _ => rfl
  associator_naturality f₁ f₂ f₃ := by
    apply hodgeHom_ext
    exact TensorProduct.ext_threefold fun _ _ _ => rfl
  leftUnitor_naturality f := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun c v => (f.toLinearMap.map_smul c v).symm
  rightUnitor_naturality f := by
    apply hodgeHom_ext
    exact TensorProduct.ext' fun v c => (f.toLinearMap.map_smul c v).symm
  pentagon W X Y Z := by
    apply hodgeHom_ext
    exact TensorProduct.ext_fourfold fun _ _ _ _ => rfl
  triangle X Y := by
    apply hodgeHom_ext
    exact unitor_triangle_linear X.str Y.str

end HodgeStructCat

end MonoidalInstance

#check @assocHom_pentagon
#check @unitor_triangle
#check @braidHom_hexagon_hom
#check @HodgeStructCat.monoidalCategory

end HodgePilot
