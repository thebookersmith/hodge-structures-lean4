import HodgePilot.Tier6
import HodgePilot.Internal

/-! Tier 7 (the TRUE alive-gate per the audit): construct an actual
`QHodgeStructure` — the Tate structure `ℚ(m)` — discharging `isInternal` and
`conj_symm` concretely, sorry-free. -/

open scoped TensorProduct

noncomputable section

namespace HodgePilot

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

@[simp] theorem range_sigmaQ : LinearMap.range (sigmaQ V) = ⊤ :=
  LinearMap.range_eq_top.mpr (sigmaQ_surjective V)

@[simp] theorem map_top_sigmaQ :
    (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)).map (sigmaQ V) = ⊤ := by
  rw [Submodule.map_top, range_sigmaQ]

@[simp] theorem map_bot_sigmaQ :
    (⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)).map (sigmaQ V) = ⊥ :=
  Submodule.map_bot _

/-- The Tate Hodge structure `ℚ(m)`: pure of weight `-2m`, one-dimensional,
concentrated in bidegree `(-m, -m)`. -/
def tate (m : ℤ) : QHodgeStructure (-(2 * m)) ℚ where
  H := fun pq => if pq = (-m, -m) then ⊤ else ⊥
  supported := by
    intro pq hpq
    have hne : pq ≠ (-m, -m) := by
      rintro rfl
      exact hpq (by omega)
    simp [hne]
  isInternal := isInternal_of_eq_bot (fun i hi => if_neg hi) (if_pos rfl)
  conj_symm := by
    intro p q
    by_cases h : (p, q) = ((-m : ℤ), (-m : ℤ))
    · have hp : p = -m := (Prod.mk.injEq .. ▸ h).1
      have hq : q = -m := (Prod.mk.injEq .. ▸ h).2
      subst hp; subst hq
      simp
    · have h' : (q, p) ≠ ((-m : ℤ), (-m : ℤ)) := by
        intro hqp
        exact h (by
          have hq : q = -m := (Prod.mk.injEq .. ▸ hqp).1
          have hp : p = -m := (Prod.mk.injEq .. ▸ hqp).2
          subst hp; subst hq; rfl)
      simp [h, h']

#check @tate

end HodgePilot
