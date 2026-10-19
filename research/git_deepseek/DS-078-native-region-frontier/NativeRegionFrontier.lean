import NativePhysicalEndCharts

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualBoundedEndPair

open DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ProperMorseHandleAttachment ProperMorseSlabCrossing ProperJointHandles
open CommonEndCutProducer ProperCobordism AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract ActualCompactCollarScaleContract
open Poincare4D.ActualEndRoundingPatch EndLocalRounding EndRoundingSameCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U : Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

theorem continuous_morseNorm4 : Continuous (fun y : MorseModel 4 => morseNorm 4 y) := by
  dsimp [morseNorm]
  exact continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal))
    (β := fun _ : Fin 4 => ℝ))

/-- The actual open W-neighbourhood of a strict-energy bottom region point. -/
def openBottomNeighborhood (p : BottomAt (f₀ := f₀) (u := u) (v := v) c)
    (_z : endRegion 4 (A.qB p).R₂) : Set (CappedCylinder (U : Set P)) :=
  {w | w.val.1 ∈ (F.bottom.D p.val).χ.target ∧
    morseNorm 4 ((F.bottom.D p.val).χ.symm w.val.1) ^ 2 + 2 * (w.val.2 : ℝ) <
      (A.qB p).R₂ ^ 2}

theorem isOpen_openBottomNeighborhood (p : BottomAt (f₀ := f₀) (u := u) (v := v) c)
    (z : endRegion 4 (A.qB p).R₂) : IsOpen (openBottomNeighborhood A p z) := by
  set D := F.bottom.D p.val with hD
  let base : CappedCylinder (U : Set P) → P := fun w => w.val.1
  let hgt : CappedCylinder (U : Set P) → ℝ := fun w => (w.val.2 : ℝ)
  have hbase : Continuous base := continuous_fst.comp continuous_subtype_val
  have hhgt : Continuous hgt := continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hs : IsOpen (base ⁻¹' D.χ.target) := D.χ.open_target.preimage hbase
  have hinv : ContinuousOn (fun w => D.χ.symm (base w)) (base ⁻¹' D.χ.target) :=
    D.χ.symm.continuousOn.comp hbase.continuousOn (fun w hw => hw)
  have hG : ContinuousOn
      (fun w : CappedCylinder (U : Set P) =>
        morseNorm 4 (D.χ.symm (base w)) ^ 2 + 2 * hgt w) (base ⁻¹' D.χ.target) :=
    ((continuous_morseNorm4.comp_continuousOn hinv).pow 2).add (hhgt.continuousOn.const_mul 2)
  have := hG.isOpen_inter_preimage (t := Set.Iio ((A.qB p).R₂ ^ 2)) hs isOpen_Iio
  simpa [openBottomNeighborhood, base, hgt, Set.preimage, Set.mem_Iio, Set.inter_def, hD] using this

theorem nativeBottomPoint_mem_openBottomNeighborhood
    (p : BottomAt (f₀ := f₀) (u := u) (v := v) c) (z : endRegion 4 (A.qB p).R₂)
    (hz : morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 < (A.qB p).R₂ ^ 2) :
    nativeBottomPoint A p z ∈ openBottomNeighborhood A p z := by
  set D := F.bottom.D p.val with hD
  have hsrc : z.val.1 ∈ D.χ.source := bottomRegion_source A p z
  have htarget : D.χ z.val.1 ∈ D.χ.target := D.χ.map_source hsrc
  have hleft : D.χ.symm (D.χ z.val.1) = z.val.1 := D.χ.left_inv hsrc
  refine ⟨?_, ?_⟩
  · simpa [nativeBottomPoint] using htarget
  · change morseNorm 4 (D.χ.symm (D.χ z.val.1))^2 + 2*z.val.2 < (A.qB p).R₂^2
    rw [hleft]
    exact hz

theorem openBottomNeighborhood_subset_range
    (p : BottomAt (f₀ := f₀) (u := u) (v := v) c) (z : endRegion 4 (A.qB p).R₂) :
    openBottomNeighborhood A p z ⊆ range (nativeBottomPoint A p) := by
  set D := F.bottom.D p.val with hD
  rintro w ⟨hw1, hw2⟩
  set y := D.χ.symm w.val.1 with hy
  have hright : D.χ y = w.val.1 := D.χ.right_inv hw1
  have ht0 : 0 ≤ (w.val.2 : ℝ) := w.val.2.property.1
  let z' : endRegion 4 (A.qB p).R₂ := ⟨(y, (w.val.2 : ℝ)), ht0, le_of_lt hw2⟩
  refine ⟨z', ?_⟩
  have hz'1 : z'.val.1 = y := rfl
  have hz'2 : z'.val.2 = (w.val.2 : ℝ) := rfl
  have hχ : D.χ z'.val.1 = w.val.1 := by rw [hz'1]; exact hright
  apply Subtype.ext
  apply Prod.ext
  · exact hχ
  · apply Subtype.ext
    exact hz'2

theorem nativeBottomPoint_mem_interior_range
    (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂)
    (hz : morseNorm 4 z.val.1^2+2*z.val.2 < (A.qB p).R₂^2) :
    nativeBottomPoint A p z ∈ interior (range (nativeBottomPoint A p)) := by
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((isOpen_openBottomNeighborhood A p z).mem_nhds
      (nativeBottomPoint_mem_openBottomNeighborhood A p z hz))
    (openBottomNeighborhood_subset_range A p z))

/-- CP2 (bottom): a frontier point of the native bottom range saturates the energy. -/
theorem nativeBottom_frontier_energy (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂)
    (hz : nativeBottomPoint A p z ∈ frontier (range (nativeBottomPoint A p))) :
    morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 = (A.qB p).R₂ ^ 2 := by
  have hle : morseNorm 4 z.val.1 ^ 2 + 2 * z.val.2 ≤ (A.qB p).R₂ ^ 2 := z.property.2
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hint := nativeBottomPoint_mem_interior_range A p z hlt
    have hnot : nativeBottomPoint A p z ∉ interior (range (nativeBottomPoint A p)) := by
      have h2 := hz
      rw [frontier, Set.mem_sdiff] at h2
      exact h2.2
    exact hnot hint
  · exact heq

end Poincare4D.ActualBoundedEndPair

#print axioms Poincare4D.ActualBoundedEndPair.nativeBottomPoint_mem_interior_range

#print axioms Poincare4D.ActualBoundedEndPair.nativeBottomPoint_mem_interior_range

#print axioms Poincare4D.ActualBoundedEndPair.nativeBottom_frontier_energy
