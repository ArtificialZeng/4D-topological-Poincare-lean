import Submission.P4D.Port436
import Submission.P4D.UniverseReductionContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Filter

namespace DS065TopologicalUniverseReduction

universe u

/-- A second-countable T0 space is `Small.{0}`: points are separated by their
membership pattern in a countable basis, so the space embeds into the power set of
an encodable index type. -/
theorem small_of_secondCountable_t0 (X : Type u) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : Small.{0} X := by
  classical
  obtain ⟨b, hbcount, -, hbasis⟩ := TopologicalSpace.exists_countable_basis X
  -- the countable basis as an index type
  let ι := ↥b
  haveI hι : Countable ι := hbcount
  -- encode a point by the basis elements containing it
  let f : X → Set ι := fun x => {t | x ∈ (t : Set X)}
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply nhds_injective
    have hmem : ∀ t : Set X, t ∈ b → (x ∈ t ↔ y ∈ t) := by
      intro t ht
      have h2 : (⟨t, ht⟩ : ι) ∈ f x ↔ x ∈ ((⟨t, ht⟩ : ι) : Set X) := Iff.rfl
      have h3 : (⟨t, ht⟩ : ι) ∈ f y ↔ y ∈ ((⟨t, ht⟩ : ι) : Set X) := Iff.rfl
      have h1 : (⟨t, ht⟩ : ι) ∈ f x ↔ (⟨t, ht⟩ : ι) ∈ f y := by rw [hxy]
      rw [h2, h3] at h1
      exact h1
    have hx := hbasis.nhds_hasBasis (a := x)
    have hy := hbasis.nhds_hasBasis (a := y)
    refine le_antisymm ?_ ?_
    · rw [le_def]
      intro s hs
      obtain ⟨t, ⟨ht, hyt⟩, hts⟩ := hy.mem_iff.mp hs
      exact hx.mem_iff.mpr ⟨t, ⟨ht, (hmem t ht).mpr hyt⟩, hts⟩
    · rw [le_def]
      intro s hs
      obtain ⟨t, ⟨ht, hxt⟩, hts⟩ := hx.mem_iff.mp hs
      exact hy.mem_iff.mpr ⟨t, ⟨ht, (hmem t ht).mp hxt⟩, hts⟩
  -- the power set of a countable index type is Type-0 small
  have hsmallSet : Small.{0} (Set ι) := by
    obtain ⟨g, hg⟩ := exists_injective_nat ι
    have hinj : Function.Injective (fun s : Set ι => g '' s) := by
      intro s t hst
      have hst' : g '' s = g '' t := hst
      ext i
      constructor
      · intro hi
        have hmem' : g i ∈ g '' t := by rw [← hst']; exact ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hji⟩ := hmem'
        rwa [hg hji] at hj
      · intro hi
        have hmem' : g i ∈ g '' s := by rw [hst']; exact ⟨i, hi, rfl⟩
        obtain ⟨j, hj, hji⟩ := hmem'
        rwa [hg hji] at hj
    exact small_of_injective hinj
  haveI := hsmallSet
  exact small_of_injective hf_inj

/-- Every second-countable T0 space has a homeomorphic representative in `Type 0`,
via the existing `Shrink.homeomorph`. -/
theorem exists_type0_homeomorph (X : Type u) [TopologicalSpace X] [T0Space X]
    [SecondCountableTopology X] : DS065Contract.HomeomorphCheckpoint X := by
  haveI hsmall : Small.{0} X := small_of_secondCountable_t0 X
  exact ⟨Shrink.{0} X, Shrink.instTopologicalSpace X, ⟨Shrink.homeomorph X⟩⟩

end DS065TopologicalUniverseReduction

#print axioms DS065TopologicalUniverseReduction.small_of_secondCountable_t0
#print axioms DS065TopologicalUniverseReduction.exists_type0_homeomorph
