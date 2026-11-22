import R11FCalibration
import R11FProducer

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {S₀ S₁ : Set (W U)} {Q₀ : LevelTree}
  {ρ : ThreadingRequestR3 R S₀ S₁ Q₀}

/-- The seam test reads the actual native extension of the full target
framing on the literal H4 return, including the positive normal sample. -/
theorem returned_seam_probe_native (c : ReturnedChartR3 ρ) (z : GaugeCircle (rootR Q₀)) :
    seamProbe c.returned.chart ρ.radius_ok.1 z =
      ρ.targetFrame.frameExtension (z.val,normalProbe ρ.radius) := by
  let x := seamProbeParam ρ.radius_ok.1 z
  have hx : ρ.targetFrame.framed.cut < ‖(x.1 : ℂ)‖ := by
    change ρ.targetFrame.framed.cut < ‖z.val‖
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact ρ.targetFrame.framed.cut_lt
  let y : ThreadingContract.OpenCollar Q₀ ρ.targetFrame.framed.cut :=
    ⟨ThreadingContract.compactInOpen Q₀ ρ.radius ρ.radius_ok.2 x,hx⟩
  have h := ρ.targetFrame.frame_agree y
  exact (returned_full_mark c x hx).trans h.symm

section H4

variable {O : H1.H1Output R} {B : BlueprintR21 O} {Q : JointExportR4 B}

/-- Measurements are specified on the exact returned charts and exact
H3 shadows. In particular the outer ray is fixed before evaluating the
winding difference. -/
structure H4BoundaryPhaseReads (Pk : PackageR4 B Q) (Ho : R10F.H4R4.H4Output Pk.toR3) where
  b : ∀ i j, RelativePhaseRead _ _ (Ho.Hm.chosen i j).returned.chart
    (bCoreShadowOfReturn Pk.toR3 i j (Ho.Hm.chosen i j)).glue
    (range ((Pk.toR3.a.bsys (i+1)).d (bPair Pk i j).k))
    (range ((Pk.toR3.a.bsys (i+1)).a (bPair Pk i j).j))
  x : ∀ i j, RelativePhaseRead _ _ (Ho.H.Xchosen i j).returned.chart
    (xCoreShadowOfReturn Pk.toR3 i j (Ho.H.Xchosen i j)).glue
    (range (Pk.toR3.N.descending i (xPair Pk i j).k))
    (range (ascending Pk.toR3.T i (xPair Pk i j).a))

/-- The one named H4 residue. The integer is outer winding minus original
returned seam winding on each literal return. The measured charts are
fixed data, so the leaf cannot choose an unrelated constant loop. -/
def H4WhitneyFramingLeaf (Pk : PackageR4 B Q) (Ho : R10F.H4R4.H4Output Pk.toR3)
    (M : H4BoundaryPhaseReads Pk Ho) : Prop :=
  (∀ i j, (M.b i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0) ∧
  (∀ i j, (M.x i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0)

end H4

section Canonical

variable {seed : OriginalRealization U} (C : CanonicalReturns seed)
    (M : H4BoundaryPhaseReads C.h3 C.h4)

theorem canonicalB_fit_of_h4_framing
    (h : H4WhitneyFramingLeaf C.h3 C.h4 M) (i : ℕ) (j : C.BIndex i)
    (geometry : CalibratedAtlasInput (M.b i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.bFirst i j) (C.bSecond i j)) : canonicalBProductFitLeaf C i j := by
  obtain ⟨_,T,_⟩ := relativeAtlas_of_defect_zero (M.b i j) _ (h.1 i j) geometry
  exact ⟨markedProductFitOfAtlas T⟩

theorem canonicalX_fit_of_h4_framing
    (h : H4WhitneyFramingLeaf C.h3 C.h4 M) (i : ℕ) (j : C.XIndex i)
    (geometry : CalibratedAtlasInput (M.x i j) (FiniteKinkPorts.outerRadius_pos _)
      (C.xFirst i j) (C.xSecond i j)) : canonicalXProductFitLeaf C i j := by
  obtain ⟨_,T,_⟩ := relativeAtlas_of_defect_zero (M.x i j) _ (h.2 i j) geometry
  exact ⟨markedProductFitOfAtlas T⟩

end Canonical
end Poincare4D.R11F
