import I3CProjectionMotion
import I3CCapLift
import H1I3NativePhysicalInterior

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3MarkedAmbient I3NativePeriodic I3Middle I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem physical_height_open (w : PhysicalInterior U) : haHeight U w.val ∈ Ioo (0:ℝ) 1 := by
  have h := w.property
  change w.val ∈ nativeModel.interior (W U) at h
  rw [← physical_interior_native] at h
  refine ⟨lt_of_le_of_ne w.val.val.2.property.1 ?_,lt_of_le_of_ne w.val.val.2.property.2 ?_⟩
  · intro he
    exact disjoint_left.mp (interiorStratum_disjoint_side .bottom) h (by
      change w.val ∈ range (bottom (U : Set P))
      rw [ha_range_bottom]
      exact he.symm)
  · intro he
    exact disjoint_left.mp (interiorStratum_disjoint_side .top) h (by
      change w.val ∈ range (top (U : Set P))
      rw [ha_range_top]
      exact he)

/-- A horizontal move in the physical interior has no restriction on the
new base coordinate. The strict height keeps it inside the actual cap. -/
def rebasePhysical (q : P × PhysicalInterior U) : PhysicalInterior U := by
  let w : W U := ⟨(q.1,q.2.val.val.2),Or.inl (physical_height_open q.2).2⟩
  refine ⟨w,?_⟩
  change w ∈ nativeModel.interior (W U)
  rw [← physical_interior_native]
  exact interiorStratum_of_depth (physical_height_open q.2).1 (physical_height_open q.2).2

@[simp] theorem rebasePhysical_base (q : P × PhysicalInterior U) :
    haPi U (rebasePhysical q).val = q.1 := rfl

@[simp] theorem rebasePhysical_identity (w : PhysicalInterior U) :
    rebasePhysical (haPi U w.val,w) = w := by
  apply Subtype.ext
  apply Subtype.ext
  exact Prod.eta _

theorem rebasePhysical_continuous : Continuous (rebasePhysical (U := U)) :=
  ((continuous_fst.prodMk
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).comp continuous_snd)).subtype_mk _).subtype_mk _

theorem rebasePhysical_curve_smooth {g : ℝ → PhysicalInterior U} {b : ℝ → P} :
    let _ := physicalAtlas U
    ContMDiff 𝓘(ℝ) physicalModel ∞ g → ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ b →
    ContMDiff 𝓘(ℝ) physicalModel ∞ (fun t => rebasePhysical (b t,g t)) := by
  let _ := physicalAtlas U
  change ContMDiff 𝓘(ℝ) physicalModel ∞ g → ContMDiff 𝓘(ℝ) boundaryBaseModel ∞ b → _
  intro hg hb
  apply contMDiffOn_univ.mp
  apply physicalInterior_curve_smooth
  let f (t : ℝ) := (b t, haHeight U (g t).val)
  have hb' : ContMDiff 𝓘(ℝ) 𝓘(ℝ,Euclidean4) ∞ b := by
    simpa only [boundaryBaseModel,ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right]
      using hb
  have hf : ContMDiff 𝓘(ℝ) productModel ∞ f :=
    hb'.prodMk (haHeight_smooth.comp ((physicalInterior_val_smooth U).comp hg))
  have hrange : MapsTo f univ (range (capInProduct (U := U))) := fun t _ =>
    interior_in_range_cap (physical_height_open (g t))
  apply (liftToCap_smoothOn (g 0).val hf.contMDiffOn hrange).congr
  intro t _
  apply capInProduct_embedding.injective
  exact (capInProduct_liftToCap (g 0).val (hrange (mem_univ t))).symm

end Poincare4D.H1.Handle.I3C
