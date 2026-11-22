import ActualWhiteheadCrossingWires
import ActualWhiteheadCoreExteriorDeformation

noncomputable section
set_option autoImplicit false
open Set Function Topology Filter Real Metric

namespace Poincare4D.ActualDesignDatum
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)

theorem toPair_mem_annularCore_iff (b : Bool) (x : Parameters) :
    toPair x ∈ range (annularSignedCore b) ↔ x ∈ signedPrototypeCore b := by
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,injective_toPair_parameter hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,congrArg toPair hs⟩

/-- An open subset of the original signed deleted-core space used in the
marked exterior retraction. -/
def actualPrototypeCrossingNeighborhood (b : Bool) (u δ : ℝ) :
    Set (SignedPrototypeCoreComplement b) :=
  (fun x => toPair x.val) ⁻¹' actualCrossingBox b u δ

theorem actualPrototypeCrossingNeighborhood_open (b : Bool) (u δ : ℝ) :
    IsOpen (actualPrototypeCrossingNeighborhood b u δ) :=
  (actualCrossingBox_open b u δ).preimage (continuous_toPair_parameter.comp continuous_subtype_val)

theorem actualPrototypeCrossingNeighborhoods_disjoint {b : Bool} {d₁ d₂ : ℝ}
    (h₁ : OriginalCrossingRoom b 1 d₁) (h₂ : OriginalCrossingRoom b (-1) d₂) :
    Disjoint (actualPrototypeCrossingNeighborhood b 1 d₁)
      (actualPrototypeCrossingNeighborhood b (-1) d₂) :=
  Set.disjoint_left.mpr (fun _ hL hR => Set.disjoint_left.mp (actualCrossingBoxes_disjoint h₁ h₂) hL hR)

private theorem actualCrossingBox_norm_lt {b : Bool} {u δ : ℝ}
    (h : OriginalCrossingRoom b u δ) (x : actualCrossingBox b u δ) :
    ‖x.val.2‖ < 2 := by
  conv_lhs => rw [← crossingPhysicalWrite_read h x.property]
  exact crossingPhysicalWrite_norm_lt h (crossingPhysicalRead_mem h x.property)

private def crossingBoxToParameters {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ)
    (x : actualCrossingBox b u δ) : Parameters :=
  (x.val.1,⟨x.val.2,mem_closedBall_zero_iff.mpr (actualCrossingBox_norm_lt h x).le⟩)

private theorem crossingBoxToParameters_continuous {b : Bool} {u δ : ℝ} (h : OriginalCrossingRoom b u δ) :
    Continuous (crossingBoxToParameters h) :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def actualPrototypeCrossingNeighborhood_ambient {b : Bool} {u δ : ℝ}
    (h : OriginalCrossingRoom b u δ) : actualPrototypeCrossingNeighborhood b u δ ≃ₜ
      {x : actualCrossingBox b u δ // x.val ∉ range (annularSignedCore b)} where
  toFun x := ⟨⟨toPair x.val.val,x.property⟩,fun hn => x.val.property
    ((toPair_mem_annularCore_iff b x.val.val).mp hn)⟩
  invFun x := ⟨⟨crossingBoxToParameters h x.val,fun hn => x.property
    ((toPair_mem_annularCore_iff b (crossingBoxToParameters h x.val)).mpr hn)⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_toPair_parameter.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := (((crossingBoxToParameters_continuous h).comp
    continuous_subtype_val).subtype_mk _).subtype_mk _

/-- Actual local crossing complement as a product box with the two
signed crossing wires deleted. The source is the original closed
radius-two torus with exactly its original core removed. -/
def actualPrototypeCrossingChart {b : Bool} {u δ : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) : actualPrototypeCrossingNeighborhood b u δ ≃ₜ
      {q : standardCrossingBox δ // q.val ∉ standardCrossingWires b u} :=
  (actualPrototypeCrossingNeighborhood_ambient h).trans (actualCrossingBoxDeletedChart hu h)

theorem actualPrototypeCrossingChart_read {b : Bool} {u δ : ℝ} (hu : u = 1 ∨ u = -1)
    (h : OriginalCrossingRoom b u δ) (x : actualPrototypeCrossingNeighborhood b u δ) :
    ((actualPrototypeCrossingChart hu h x).val : (ℝ × ℝ) × ℝ) =
      crossingPhysicalRead b u (toPair x.val.val) := rfl

/-- The two disjoint actual crossing neighborhoods are available simultaneously. -/
theorem original_two_crossing_neighborhoods (b : Bool) :
    ∃ d₁ d₂, OriginalCrossingRoom b 1 d₁ ∧ OriginalCrossingRoom b (-1) d₂ ∧
      IsOpen (actualPrototypeCrossingNeighborhood b 1 d₁) ∧
      IsOpen (actualPrototypeCrossingNeighborhood b (-1) d₂) ∧
      Disjoint (actualPrototypeCrossingNeighborhood b 1 d₁) (actualPrototypeCrossingNeighborhood b (-1) d₂) ∧
      Nonempty (actualPrototypeCrossingNeighborhood b 1 d₁ ≃ₜ
        {q : standardCrossingBox d₁ // q.val ∉ standardCrossingWires b 1}) ∧
      Nonempty (actualPrototypeCrossingNeighborhood b (-1) d₂ ≃ₜ
        {q : standardCrossingBox d₂ // q.val ∉ standardCrossingWires b (-1)}) := by
  obtain ⟨d₁,h₁⟩ := exists_original_crossing_room b (u := 1) (Or.inl rfl)
  obtain ⟨d₂,h₂⟩ := exists_original_crossing_room b (u := -1) (Or.inr rfl)
  exact ⟨d₁,d₂,h₁,h₂,actualPrototypeCrossingNeighborhood_open b _ _,
    actualPrototypeCrossingNeighborhood_open b _ _,actualPrototypeCrossingNeighborhoods_disjoint h₁ h₂,
    ⟨actualPrototypeCrossingChart (Or.inl rfl) h₁⟩,⟨actualPrototypeCrossingChart (Or.inr rfl) h₂⟩⟩

end Poincare4D.ActualDesignDatum
