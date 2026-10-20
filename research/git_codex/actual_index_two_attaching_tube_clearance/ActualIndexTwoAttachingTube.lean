import NativeRegularTubeSmooth
import ActualNativeAttachingNeighborhood

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualIndexTwoAttachingTubeClearance
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

abbrev E1 := EuclideanSpace ℝ (Fin 1)

theorem cellBoundary2_set_eq_sphere :
    {x : E2 | ‖x‖ = 1} = Metric.sphere (0 : E2) 1 := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_sphere, dist_zero_right]

instance cellBoundary2ChartedSpace : ChartedSpace E1 (CellBoundary 2) :=
  equalSetChartedSpace cellBoundary2_set_eq_sphere
instance cellBoundary2IsManifold : IsManifold 𝓘(ℝ,E1) ∞ (CellBoundary 2) :=
  equalSet_isManifold 𝓘(ℝ,E1) cellBoundary2_set_eq_sphere

theorem cellBoundary2_val_smooth :
    ContMDiff 𝓘(ℝ,E1) 𝓘(ℝ,E2) ∞ (Subtype.val : CellBoundary 2 → E2) :=
  equalSet_val_smooth 𝓘(ℝ,E1) 𝓘(ℝ,E2) cellBoundary2_set_eq_sphere
    contMDiff_coe_sphere

abbrev AttachingNormalBall (r : ℝ) := {v : E3 // ‖v‖ < r}
abbrev AttachingCircleProduct (r : ℝ) :=
  AttachingNormalBall r × CellBoundary 2
abbrev AttachingCircleProductModel := (𝓘(ℝ,E3)).prod 𝓘(ℝ,E1)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
instance attachingNormalBallNonempty (r : ℝ) [Fact (0 < r)] :
    Nonempty (AttachingNormalBall r) :=
  ⟨⟨0, by simpa using (Fact.out : 0 < r)⟩⟩
@[instance_reducible] noncomputable instance attachingNormalBallChartedSpace (r : ℝ)
    [Fact (0 < r)] : ChartedSpace E3 (AttachingNormalBall r) := by
  have hOpen : IsOpen {v : E3 | ‖v‖ < r} := isOpen_lt continuous_norm continuous_const
  have he : IsOpenEmbedding (Subtype.val : AttachingNormalBall r → E3) := by
    change IsOpenEmbedding (Subtype.val : {v : E3 // v ∈ {x : E3 | ‖x‖ < r}} → E3)
    exact hOpen.isOpenEmbedding_subtypeVal
  exact he.singletonChartedSpace
noncomputable instance attachingNormalBallIsManifold (r : ℝ) [Fact (0 < r)] :
    IsManifold 𝓘(ℝ,E3) ∞ (AttachingNormalBall r) := by
  have hOpen : IsOpen {v : E3 | ‖v‖ < r} := isOpen_lt continuous_norm continuous_const
  have he : IsOpenEmbedding (Subtype.val : AttachingNormalBall r → E3) := by
    change IsOpenEmbedding (Subtype.val : {v : E3 // v ∈ {x : E3 | ‖x‖ < r}} → E3)
    exact hOpen.isOpenEmbedding_subtypeVal
  letI : ChartedSpace E3 (AttachingNormalBall r) := he.singletonChartedSpace
  exact he.isManifold_singleton

theorem attachingCircleProduct_val_smooth (r : ℝ) [Fact (0 < r)] :
    ContMDiff AttachingCircleProductModel 𝓘(ℝ,E3×E2) ∞
      (fun w : AttachingCircleProduct r => (w.1.val,w.2.val)) := by
  have he : IsOpenEmbedding (Subtype.val : AttachingNormalBall r → E3) := by
    have hOpen : IsOpen {v : E3 | ‖v‖ < r} := isOpen_lt continuous_norm continuous_const
    change IsOpenEmbedding (Subtype.val : {v : E3 // v ∈ {x : E3 | ‖x‖ < r}} → E3)
    exact hOpen.isOpenEmbedding_subtypeVal
  have hval : ContMDiff 𝓘(ℝ,E3) 𝓘(ℝ,E3) ∞
      (Subtype.val : AttachingNormalBall r → E3) :=
    contMDiff_isOpenEmbedding (I := 𝓘(ℝ,E3)) he
  simpa [AttachingCircleProductModel, ModelProd, Function.comp_def] using
    (hval.comp contMDiff_fst).prodMk_space
      (cellBoundary2_val_smooth.comp contMDiff_snd)

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c : ℝ}

/-- The actual index-two attaching map is the whole original B3×S1 tube. -/
theorem indexTwo_attachingTube_ambient_contMDiff
    (D : MorseChart 5 2 two_le_five c I f) :
    letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
    ContMDiff AttachingCircleProductModel I ∞
      (fun w : AttachingCircleProduct (handleRadius D) => (attachingTubeMap D w).val) := by
  letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
  letI : ChartedSpace E3 (AttachingNormalBall (handleRadius D)) :=
    attachingNormalBallChartedSpace (handleRadius D)
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  letI : ChartedSpace (ModelProd E3 E1)
      (AttachingCircleProduct (handleRadius D)) := by infer_instance
  intro w
  have hi := (attachingCircleProduct_val_smooth (handleRadius D)).contMDiffAt (x:=w)
  have hh := (attachingTube_ambient_smooth D w).comp w hi
  simpa only [Function.comp_def,attachingTubeMap,attachingModelPoint] using hh

/-- The original entire attaching circle, with its literal old closed-handle points. -/
theorem indexTwo_attachingCircle_ambient_contMDiff
    (D : MorseChart 5 2 two_le_five c I f) :
    ContMDiff 𝓘(ℝ,E1) I ∞
      (fun v : CellBoundary 2 => (attachingSphereAt D v).val) := by
  letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
  letI : ChartedSpace E3 (AttachingNormalBall (handleRadius D)) :=
    attachingNormalBallChartedSpace (handleRadius D)
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  letI : ChartedSpace (ModelProd E3 E1)
      (AttachingCircleProduct (handleRadius D)) := by infer_instance
  let z : {v : E3 // ‖v‖ < handleRadius D} :=
    ⟨0,by simpa using beltNormalRadius_pos D⟩
  have hi : ContMDiff 𝓘(ℝ,E1) AttachingCircleProductModel ∞
      (fun v : CellBoundary 2 => (z,v)) := contMDiff_const.prodMk contMDiff_id
  have hh := (indexTwo_attachingTube_ambient_contMDiff D).comp hi
  have he : (fun v : CellBoundary 2 => (attachingTubeMap D (z,v)).val) =
      (fun v : CellBoundary 2 => (attachingSphereAt D v).val) := by
    funext v
    exact congrArg Subtype.val (attachingTube_zero_section D v)
  change ContMDiff 𝓘(ℝ,E1) I ∞ (fun v : CellBoundary 2 => (attachingTubeMap D (z,v)).val) at hh
  rw [he] at hh
  exact hh

section ActualRegularLevel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {c : ℝ}

/-- The actual index-two attaching tube is smooth in the original native
five-dimensional model, after changing coordinates from MorseModel 5. -/
theorem indexTwo_attachingTube_native_ambient_contMDiff
    (D : MorseChart 5 2 two_le_five c fiveModel g) :
    letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
    ContMDiff AttachingCircleProductModel nativeModel ∞
      (fun w : AttachingCircleProduct (handleRadius D) =>
        (attachingTubeMap D w).val) := by
  letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
  letI : ChartedSpace E3 (AttachingNormalBall (handleRadius D)) :=
    attachingNormalBallChartedSpace (handleRadius D)
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right
    (I := nativeModel)).mp (indexTwo_attachingTube_ambient_contMDiff D)

/-- The whole original D3×S1 attaching tube is smooth into the literal
globally regular level at c-handleHeight D. -/
theorem actual_indexTwo_attachingTube_smooth
    (D : MorseChart 5 2 two_le_five c fiveModel g)
    (hrI : ∀ w : FullLevel U g (c-handleHeight D),
      nativeModel.IsInteriorPoint w.val → ¬ IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p)=c-handleHeight D →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p)=c-handleHeight D →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : U => g (top (U : Set P) x)) p) :
    letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff AttachingCircleProductModel (𝓡∂ 4) ∞
      (fun w : AttachingCircleProduct (handleRadius D) => attachingTubeMap D w) := by
  letI : Fact (0 < handleRadius D) := ⟨beltNormalRadius_pos D⟩
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  letI : ChartedSpace E3 (AttachingNormalBall (handleRadius D)) :=
    attachingNormalBallChartedSpace (handleRadius D)
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  exact (actualFullLevel_contMDiff_iff U g hg (c-handleHeight D) hrI hrB hrT le_rfl).mpr
    (indexTwo_attachingTube_native_ambient_contMDiff U g D)

/-- The original attaching circle itself is smooth in the native ambient
five-manifold; this is the actual zero section of the entire original tube. -/
theorem indexTwo_attachingCircle_native_ambient_contMDiff
    (D : MorseChart 5 2 two_le_five c fiveModel g) :
    ContMDiff 𝓘(ℝ,E1) nativeModel ∞
      (fun v : CellBoundary 2 => (attachingSphereAt D v).val) := by
  letI : Fact (0<handleRadius D) := ⟨beltNormalRadius_pos D⟩
  letI : ChartedSpace E3 (AttachingNormalBall (handleRadius D)) :=
    attachingNormalBallChartedSpace (handleRadius D)
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  exact (fiveCoordinates.contMDiff_transContinuousLinearEquiv_right
    (I:=nativeModel)).mp (indexTwo_attachingCircle_ambient_contMDiff D)

/-- The original attaching circle is smooth as a map into its literal
globally regular lower level, with regularity checked on interior and both
physical boundary faces. -/
theorem actual_indexTwo_attachingCircle_smooth
    (D : MorseChart 5 2 two_le_five c fiveModel g)
    (hrI : ∀ w : FullLevel U g (c-handleHeight D),
      nativeModel.IsInteriorPoint w.val → ¬ IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U:Set P) p)=c-handleHeight D →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : P => g (bottom (U:Set P) x)) p)
    (hrT : ∀ p : U, g (top (U:Set P) p)=c-handleHeight D →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : U => g (top (U:Set P) x)) p) :
    let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
    ContMDiff 𝓘(ℝ,E1) (𝓡∂ 4) ∞ (fun v : CellBoundary 2 => attachingSphereAt D v) := by
  let _ := actualFullLevelSmoothChartedSpace U g hg (c-handleHeight D) hrI hrB hrT
  letI : Fact (0<handleRadius D) := ⟨beltNormalRadius_pos D⟩
  letI : ChartedSpace E1 (CellBoundary 2) := cellBoundary2ChartedSpace
  exact (actualFullLevel_contMDiff_iff U g hg (c-handleHeight D) hrI hrB hrT le_rfl).mpr
    (indexTwo_attachingCircle_native_ambient_contMDiff U g D)

/-- The original index-two attaching circle and its own belt sphere lie on
strictly different literal levels.  Consequently a same-level curve-avoiding
argument cannot be applied to this chart's own attaching circle and belt
without an additional, geometrically justified transport. -/
theorem indexTwo_attaching_level_below_own_belt_level
    (D : MorseChart 5 2 two_le_five c fiveModel g) :
    c-handleHeight D < c+(handleRadius D)^2/2 := by
  have hh := attachingHeight_pos D
  have hr := beltNormalRadius_pos D
  nlinarith [sq_pos_of_pos hr]

/-- The original attaching circle and the same chart's original belt are
disjoint as subsets of the ambient five-manifold, solely because their Morse
function values differ.  This is the exact level obstruction relevant to
the proposed same-level CP2 interface. -/
theorem indexTwo_attaching_circle_disjoint_own_belt
    (D : MorseChart 5 2 two_le_five c fiveModel g) :
    Disjoint (range (fun u : CellBoundary 2 => (attachingSphereAt D u).val))
      (range (fun v : CellBoundary 3 => (beltSphereAt D v).val)) := by
  apply disjoint_left.mpr
  rintro x ⟨u,hu⟩ ⟨v,hv⟩
  have heq : (attachingSphereAt D u).val=(beltSphereAt D v).val := hu.trans hv.symm
  have hlevel := congrArg g heq
  rw [(attachingSphereAt D u).property,(beltSphereAt D v).property] at hlevel
  have hh := indexTwo_attaching_level_below_own_belt_level U g D
  exact (ne_of_lt hh) hlevel

end ActualRegularLevel

end Poincare4D.ActualIndexTwoAttachingTubeClearance
