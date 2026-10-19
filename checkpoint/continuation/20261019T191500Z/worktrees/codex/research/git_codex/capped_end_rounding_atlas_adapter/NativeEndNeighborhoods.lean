import NativeJointEndFamilies

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.CappedEndRounding
open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseSlabCrossing ProperMorseHandleAttachment ProperJointHandles

variable {k : ℕ} {hk : k≤4} {c : ℝ}

/-- The original Morse chart's open smooth core, with no changed chart. -/
def baseNeighborhood {X : Type*} [TopologicalSpace X] [ChartedSpace Euclidean4 X]
    {f : X→ℝ} (D : MorseChart 4 k hk c fourModel f) : Set X :=
  D.χ '' {y : MorseModel 4 | morseNorm 4 y<min D.R D.smoothRadius}

theorem baseNeighborhood_isOpen {X : Type*} [TopologicalSpace X] [ChartedSpace Euclidean4 X]
    {f : X→ℝ} (D : MorseChart 4 k hk c fourModel f) : IsOpen (baseNeighborhood D) := by
  have hρ : Continuous (morseNorm 4) :=
    continuous_norm.comp (PiLp.continuous_toLp (p:=(2:ENNReal)) (β:=fun _ : Fin 4=>ℝ))
  exact D.χ.isOpen_image_of_subset_source (isOpen_lt hρ continuous_const)
    (fun y hy => D.closedBall_subset_source y (hy.trans_le (min_le_left _ _)).le)

theorem closedHandle_mem_baseNeighborhood {X : Type*} [TopologicalSpace X]
    [ChartedSpace Euclidean4 X] {f : X→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (q : StandardHandle k (4-k)) : closedHandle D q∈baseNeighborhood D :=
  ⟨_,original_handle_model_small D q,rfl⟩

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

def bottomNeighborhood {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f) :
    Set (CappedCylinder (U:Set P)) := {z | z.val.1∈baseNeighborhood D}

def topNeighborhood {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f) :
    Set (CappedCylinder (U:Set P)) := {z | z.val.1∈Subtype.val '' baseNeighborhood D}

theorem bottomNeighborhood_isOpen {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f) :
    IsOpen (bottomNeighborhood U D) :=
  (baseNeighborhood_isOpen D).preimage (smooth_base U).continuous

theorem topNeighborhood_isOpen {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f) :
    IsOpen (topNeighborhood U D) :=
  (U.isOpen.isOpenMap_subtype_val _ (baseNeighborhood_isOpen D)).preimage (smooth_base U).continuous

theorem topNeighborhood_base_mem {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    {z : CappedCylinder (U:Set P)} (hz : z∈topNeighborhood U D) : z.val.1∈U := by
  obtain ⟨x,_,he⟩ := hz
  exact he ▸ x.property

/-- A single actual open neighborhood of the entire original bottom box. -/
theorem bottom_box_subset_neighborhood {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (e : unitInterval) : range (bottomHalf U (closedHandle D) e)⊆bottomNeighborhood U D := by
  rintro z ⟨q,rfl⟩
  exact closedHandle_mem_baseNeighborhood D q.1

/-- A single actual open neighborhood of the entire original top box. -/
theorem top_box_subset_neighborhood {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (e : unitInterval) : range (topHalf U (closedHandle D) e)⊆topNeighborhood U D := by
  rintro z ⟨q,rfl⟩
  exact ⟨closedHandle D q.1,closedHandle_mem_baseNeighborhood D q.1,rfl⟩

theorem bottom_joint_smoothOn_neighborhood {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ : ℝ) :
    ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U:Set P) × ℝ => bottomEndFamily U D ε r δ R₀ R₁ w.2 w.1)
      (bottomNeighborhood U D ×ˢ univ) := by
  intro w hw
  obtain ⟨y,hy,he⟩ := hw.1
  exact (bottomEndFamily_joint_smooth_at U D ε r δ R₀ R₁ w.2 w.1 y hy he.symm).contMDiffWithinAt

theorem top_joint_smoothOn_neighborhood {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ : ℝ) :
    ContMDiffOn (((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U:Set P) × ℝ => topEndFamily U D ε r δ R₀ R₁ w.2 w.1)
      (topNeighborhood U D ×ˢ univ) := by
  intro w hw
  obtain ⟨x,⟨y,hy,rfl⟩,he⟩ := hw.1
  have hU : w.1.val.1∈U := he ▸ (D.χ y).property
  have he' : (⟨w.1.val.1,hU⟩ : U)=D.χ y := Subtype.ext he.symm
  exact (topEndFamily_joint_smooth_at U D ε r δ R₀ R₁ w.2 w.1 hU y hy he').contMDiffWithinAt

theorem bottom_regular_on_neighborhood {f : P→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U:Set P)) (hz : z∈bottomNeighborhood U D) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (bottomEndFamily U D ε r δ R₀ R₁ s) z := by
  obtain ⟨y,hy,he⟩ := hz
  exact bottomEndFamily_native_regular U D ε r δ R₀ R₁ s hδ hδR hs z y hy he.symm

theorem top_regular_on_neighborhood {f : U→ℝ} (D : MorseChart 4 k hk c fourModel f)
    (ε r δ R₀ R₁ s : ℝ) (hδ : 0<δ) (hδR : 40*δ<R₁^2-R₀^2)
    (hs : s∈Icc (0:ℝ) 1) (z : CappedCylinder (U:Set P)) (hz : z∈topNeighborhood U D) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1))
      (topEndFamily U D ε r δ R₀ R₁ s) z := by
  obtain ⟨x,⟨y,hy,rfl⟩,he⟩ := hz
  have hU : z.val.1∈U := he ▸ (D.χ y).property
  have he' : (⟨z.val.1,hU⟩ : U)=D.χ y := Subtype.ext he.symm
  exact topEndFamily_native_regular U D ε r δ R₀ R₁ s hδ hδR hs z hU y hy he'

end Poincare4D.CappedEndRounding
