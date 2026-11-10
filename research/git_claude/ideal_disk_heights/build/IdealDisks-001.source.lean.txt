import IdealDisksTarget
import IdealDiskLimit

/-!
# Ideal design P5: the disks of a path design (proof, capstone)

`idealDisks_holds : idealDisksTarget`. A disk family for the tolerance "half the gap width" exists by
`idealDiskFamily_holds` (`exists_isDiskFamily`); the properties are `idealDiskDisjoint_holds`,
`idealDiskHoles_holds` and `idealDiskLimit_holds` applied to that one family. The instance is
`idealPathDesign_holds` for the uniform design; its paths have `m (|e| + 1) > 0` steps.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set Metric Real
open DS045CantorGapIntervals (leftEndpoint rightEndpoint leftEndpoint_lt_rightEndpoint)

theorem uniform_nil_not_mem (n₀ : ℕ) (s₀ : Bool) {m : ℕ} (hm : 0 < m) (e : List Bool) :
    ([] : List Step) ∉ uniformDesign n₀ s₀ m e := by
  rintro ⟨hlen, -⟩
  have h1 : 0 = m * (e.length + 1) := hlen
  have h2 : 0 < m * (e.length + 1) := Nat.mul_pos hm (Nat.succ_pos _)
  omega

/-- **The disks of a path design** (frozen `idealDisksTarget`). -/
theorem idealDisks_holds : idealDisksTarget := by
  refine ⟨fun P hP hne => ?_, fun n₀ s₀ m hm hn =>
    ⟨isPathDesign_uniform n₀ s₀ hm, uniform_nil_not_mem n₀ s₀ hm, uniform_nonempty n₀ s₀ m hn⟩⟩
  have hpos : ∀ e : List Bool, 0 < (rightEndpoint e - leftEndpoint e) / 2 := fun e => by
    have := leftEndpoint_lt_rightEndpoint e
    linarith
  have hlt : ∀ e : List Bool, (rightEndpoint e - leftEndpoint e) / 2 < rightEndpoint e - leftEndpoint e :=
    fun e => by
      have := leftEndpoint_lt_rightEndpoint e
      linarith
  obtain ⟨ε, κ, W, θ, hF⟩ := exists_isDiskFamily hP hpos
  obtain ⟨hflat, hdisj⟩ := idealDiskDisjoint_holds P hP hne _ ε κ W θ hlt hF
  obtain ⟨hholes, hown, hstage⟩ := idealDiskHoles_holds P hP hne _ ε κ W θ hlt hF
  exact ⟨ε, κ, W, θ, hF, hflat, hdisj, hholes, hown, hstage,
    idealDiskLimit_holds P hP hne _ ε κ W θ hlt hF⟩

end Poincare4D.IdealDesign
