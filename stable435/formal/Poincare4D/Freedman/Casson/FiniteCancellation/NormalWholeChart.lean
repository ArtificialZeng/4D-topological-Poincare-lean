import Poincare4D.Freedman.Casson.FiniteCancellation.ActualNormalNeighborhood
import Poincare4D.WholeChartStraightening

/-! The actual normal neighborhood supplies an entire Euclidean chart.
The separate radial factors are retained explicitly, including time zero,
so the subsequent outer-torus consumer can compute its complete marking. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonNormalCell
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonNormalProduct CassonDiskExtension
open CoreFramedTubeBridge GeneratorFiniteSpanningDisk GeneratorRadiusChange
open Round7PageChartFromCoordinates

/-- Explicit product radial chart in the fixed ordered real coordinates. -/
def normalBoxMap (τ : ℝ) (x : E3) : E3 :=
  CocoreBall.linearCoordinates
    (OpenPartialHomeomorph.univBall (0:ℝ) τ (CocoreBall.linearCoordinates.symm x).1,
      OpenPartialHomeomorph.univBall (0:Plane) expandedRadius
        (CocoreBall.linearCoordinates.symm x).2)

theorem isOpenEmbedding_normalBoxMap (τ : ℝ) : IsOpenEmbedding (normalBoxMap τ) :=
  (CocoreBall.linearCoordinates.isOpenEmbedding.comp
    (((OpenPartialHomeomorph.univBall (0:ℝ) τ).isOpenEmbedding (by simp)).prodMap
      ((OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).isOpenEmbedding (by simp)))).comp
        CocoreBall.linearCoordinates.symm.isOpenEmbedding

theorem normalBoxMap_mem {r τ : ℝ} (hτ : 0<τ)
    (hsub : ball (0:ℝ) τ ⊆ normalTimeRegion r) (x : E3) :
    normalBoxMap τ x ∈ normalOpenSource r := by
  change CocoreBall.linearCoordinates.symm (CocoreBall.linearCoordinates _) ∈
    normalTimeRegion r ×ˢ ball (0:Plane) expandedRadius
  rw [Homeomorph.symm_apply_apply]
  constructor
  · apply hsub
    rw [←OpenPartialHomeomorph.univBall_target (0:ℝ) hτ]
    exact (OpenPartialHomeomorph.univBall (0:ℝ) τ).map_source (by simp)
  · rw [←OpenPartialHomeomorph.univBall_target (0:Plane)
      (by norm_num [expandedRadius] : 0<expandedRadius)]
    exact (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).map_source (by simp)

def normalBoxEmbedding {r τ : ℝ} (hτ : 0<τ)
    (hsub : ball (0:ℝ) τ ⊆ normalTimeRegion r) : C(E3,normalOpenSource r) :=
  ⟨fun x=>⟨normalBoxMap τ x,normalBoxMap_mem hτ hsub x⟩,
    (isOpenEmbedding_normalBoxMap τ).continuous.subtype_mk _⟩

theorem isOpenEmbedding_normalBoxEmbedding {r τ : ℝ} (hτ : 0<τ)
    (hsub : ball (0:ℝ) τ ⊆ normalTimeRegion r) :
    IsOpenEmbedding (normalBoxEmbedding hτ hsub) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    (normalBoxEmbedding hτ hsub).continuous
  · intro x y h
    exact (isOpenEmbedding_normalBoxMap τ).injective (congrArg Subtype.val h)
  · exact (isOpenEmbedding_normalBoxMap τ).isOpenMap.subtype_mk _

/-- The old disk has a fixed explicit preimage; it is independent of the
chosen transverse radius, and is radial in its plane coordinate. -/
def oldDiskCoordinates (d : HandleDisk) : E3 :=
  CocoreBall.linearCoordinates (0,
    (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).symm (d:Plane))

theorem continuous_oldDiskCoordinates : Continuous oldDiskCoordinates := by
  apply CocoreBall.linearCoordinates.continuous.comp
  apply continuous_const.prodMk
  exact (OpenPartialHomeomorph.continuousOn_univBall_symm (0:Plane) expandedRadius).comp_continuous
    continuous_subtype_val (fun d => mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp d.property).trans_lt (by norm_num [expandedRadius])))

theorem normalBoxMap_old (τ : ℝ) (d : HandleDisk) :
    normalBoxMap τ (oldDiskCoordinates d)=CocoreBall.linearCoordinates (0,(d:Plane)) := by
  unfold normalBoxMap oldDiskCoordinates
  rw [Homeomorph.symm_apply_apply,OpenPartialHomeomorph.univBall_apply_zero]
  apply congrArg (fun z : Plane=>CocoreBall.linearCoordinates (0,z))
  apply (OpenPartialHomeomorph.univBall (0:Plane) expandedRadius).right_inv
  apply OpenPartialHomeomorph.ball_subset_univBall_target
  exact mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp d.property).trans_lt (by norm_num [expandedRadius]))

/-- Actual positive time radius, compact old-disk bound, whole chart and
same-sphere ambient straightening. The map N remains the SAME supplied map.
The full first-cell formula is retained for every disk parameter. -/
theorem exists_straightening_of_normal_neighborhood {r : ℝ} (hr : 0<r)
    (N : C(normalOpenSource r,S3)) (hN : IsOpenEmbedding N)
    (D : C(HandleDisk,S3))
    (hzero : ∀d : HandleDisk, ∃p : normalOpenSource r,
      p.val=CocoreBall.linearCoordinates (0,(d:Plane)) ∧ N p=D d) :
    ∃τ : ℝ, ∃hτ : 0<τ, ∃hsub : ball (0:ℝ) τ ⊆ normalTimeRegion r,
    ∃R : ℝ, ∃_hR : 0<R,
    ∃hbound : ∀d,‖R⁻¹ • oldDiskCoordinates d‖<1,
    ∃H : S3 ≃ₜ S3,
      (∀x : Disk 3,H (N (normalBoxEmbedding hτ hsub (R • (x:E3))))=lowerHemisphere 2 x) ∧
      (∀d : HandleDisk,H (D d)=lowerHemisphere 2
        ⟨R⁻¹ • oldDiskCoordinates d,mem_closedBall_zero_iff.mpr (hbound d).le⟩) := by
  have hz : (0:ℝ)∈normalTimeRegion r := by
    change |(0:ℝ)|<1/2 ∧ |2*Real.arctan 0|<r/2
    simpa only [Real.arctan_zero,mul_zero,abs_zero] using
      And.intro (by norm_num : (0:ℝ)<1/2) (half_pos hr)
  obtain ⟨τ,hτ,hsub⟩ := Metric.isOpen_iff.mp (isOpen_normalTimeRegion r) 0 hz
  obtain ⟨R,hR,hbound⟩ :=
    (isCompact_range continuous_oldDiskCoordinates).isBounded.exists_pos_norm_lt
  have hb (d : HandleDisk) : ‖R⁻¹ • oldDiskCoordinates d‖<1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR.le),←div_eq_inv_mul]
    exact (div_lt_one hR).mpr (hbound _ (mem_range_self d))
  let φ : E3→S3 := N ∘ normalBoxEmbedding hτ hsub ∘
    (Homeomorph.smulOfNeZero R hR.ne')
  have hφ : IsOpenEmbedding φ := hN.comp
    ((isOpenEmbedding_normalBoxEmbedding hτ hsub).comp
      (Homeomorph.smulOfNeZero R hR.ne').isOpenEmbedding)
  obtain ⟨H,hH⟩ := WholeChartStraightening.exists_chart_straightening hφ
  refine ⟨τ,hτ,hsub,R,hR,hb,H,hH,?_⟩
  intro d
  let x : Disk 3:=⟨R⁻¹ • oldDiskCoordinates d,mem_closedBall_zero_iff.mpr (hb d).le⟩
  have he : φ (x:E3)=D d := by
    obtain ⟨p,hp,he⟩:=hzero d
    change N (normalBoxEmbedding hτ hsub (R • (R⁻¹ • oldDiskCoordinates d)))=D d
    rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
    have hh : normalBoxEmbedding hτ hsub (oldDiskCoordinates d)=p := by
      apply Subtype.ext
      exact (normalBoxMap_old τ d).trans hp.symm
    rw [hh,he]
  exact he ▸ hH x

/-- The original sign data alone supply the neighborhood input. -/
theorem exists_actual_disk_straightening (sign : Fin 1→Bool) :
    ∃R : ℝ, ∃_hR : 0<R, ∃hbound : ∀d,‖R⁻¹ • oldDiskCoordinates d‖<1,
    ∃H : S3 ≃ₜ S3, ∀d : HandleDisk,
      H (finiteSpanningDisk sign d)=lowerHemisphere 2
        ⟨R⁻¹ • oldDiskCoordinates d,mem_closedBall_zero_iff.mpr (hbound d).le⟩ := by
  obtain ⟨N,hN,hzero⟩:=exists_actual_normal_neighborhood sign
  obtain ⟨τ,hτ,hsub,R,hR,hb,H,_,hH⟩:=exists_straightening_of_normal_neighborhood
    (Round7FiniteOuterDiskRead.radius_pos sign) N hN (finiteSpanningDisk sign) hzero
  exact ⟨R,hR,hb,H,hH⟩

end Poincare4D.CassonNormalCell
