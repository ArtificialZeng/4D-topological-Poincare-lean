import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorCompressionDiskRecognition

/-! The complete original capped compression is a marked closed disk.
Its SAME actual S3 embedding therefore supplies a spanning disk for the
original outer center, with the entire original circle parameter. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorWholeCompressionDisk
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorCentralCompression GeneratorCentralEmbedding GeneratorCentralFilledDisk
open GeneratorCompressionOutside GeneratorCompressionOuterPieces GeneratorOutsideCutSource
open GeneratorOutsideFilledBand GeneratorOutsideKeptHomeomorph GeneratorCompressionDiskRecognition
open GeneratorCompressionSphere GeneratorCompression GeneratorRadiusChange
variable {r : ℝ}

theorem range_planePieces (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (planePieces negative hr0 hrpi hr hstrip)=closedBall (0:Plane) 4 := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    rw [mem_closedBall_zero_iff]
    cases p with
    | inl p => exact (filledBand_norm_lt_three hstrip (centralToFilledDisk negative hr0 hrpi hr hstrip p)).le.trans (by norm_num)
    | inr p => cases p with
      | inl p => exact (mem_closedBall_zero_iff.mp p.val.property.1).trans (by norm_num)
      | inr p => change ‖outerPlane p‖≤4; rw [norm_outerPlane]; linarith [p.2.property.1]
  · intro hz
    have hn := mem_closedBall_zero_iff.mp hz
    by_cases h3 : ‖z‖≤3
    · by_cases hN : z∈filledBand hstrip
      · refine ⟨Sum.inl ((centralToFilledDisk negative hr0 hrpi hr hstrip).symm ⟨z,hN⟩),?_⟩
        exact congrArg Subtype.val ((centralToFilledDisk negative hr0 hrpi hr hstrip).apply_symm_apply ⟨z,hN⟩)
      · have hNi : z∉interior (filledBand hstrip) := fun hi=>hN (interior_subset hi)
        let p : ↥(closedBall (0:Plane) 3\interior (filledBand hstrip)) := ⟨z,mem_closedBall_zero_iff.mpr h3,hNi⟩
        let q := (outsideKeptHomeomorph negative hr0 hrpi hr hstrip).symm p
        refine ⟨Sum.inr (Sum.inl q),?_⟩
        exact congrArg Subtype.val ((outsideKeptHomeomorph negative hr0 hrpi hr hstrip).apply_symm_apply p)
    · have hnpos : 0<‖z‖ := lt_trans (by norm_num : (0:ℝ)<3) (lt_of_not_ge h3)
      let u : GeneratorOutsideSurface.OuterCircle :=
        ⟨(3/‖z‖) • z,mem_sphere_zero_iff_norm.mpr (by
          rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) hnpos.le),div_mul_cancel₀ _ hnpos.ne'])⟩
      let t : unitInterval := ⟨4-‖z‖,by constructor <;> linarith [lt_of_not_ge h3]⟩
      refine ⟨Sum.inr (Sum.inr (u,t)),?_⟩
      change ((4-(4-‖z‖))/3) • ((3/‖z‖) • z)=z
      rw [smul_smul]
      have hs : ((4-(4-‖z‖))/3)*(3/‖z‖)=1 := by field_simp; ring
      rw [hs,one_smul]

theorem isQuotientMap_originalPieces (negative : Bool) (hr0 : 0<r)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsQuotientMap (originalPieces negative hr0 hr hstrip) :=
  .of_surjective_continuous (surjective_originalPieces negative hr0 hr hstrip)
    (originalPieces negative hr0 hr hstrip).continuous

private theorem factors (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.FactorsThrough (planePieces negative hr0 hrpi hr hstrip)
      (originalPieces negative hr0 hr hstrip) :=
  fun p q he=>(planePieces_eq_iff negative hr0 hrpi hr hstrip p q).mpr he

/-- The actual whole-source gluing: no component of the original quotient
is omitted, and both directions of its fibres have already been proved. -/
def diskPlane (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    C(GeneratorCompression.Compression negative hr hr0 hstrip,Plane) :=
  (isQuotientMap_originalPieces negative hr0 hr hstrip).lift
    (planePieces negative hr0 hrpi hr hstrip) (factors negative hr0 hrpi hr hstrip)

theorem diskPlane_originalPieces (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (p : Pieces negative hr0 hr) :
    diskPlane negative hr0 hrpi hr hstrip (originalPieces negative hr0 hr hstrip p)=
      planePieces negative hr0 hrpi hr hstrip p :=
  congrArg (fun f : C(Pieces negative hr0 hr,Plane)=>f p)
    ((isQuotientMap_originalPieces negative hr0 hr hstrip).lift_comp
      (planePieces negative hr0 hrpi hr hstrip) (factors negative hr0 hrpi hr hstrip))

theorem injective_diskPlane (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    Function.Injective (diskPlane negative hr0 hrpi hr hstrip) := by
  intro p q he
  obtain ⟨a,rfl⟩ := surjective_originalPieces negative hr0 hr hstrip p
  obtain ⟨b,rfl⟩ := surjective_originalPieces negative hr0 hr hstrip q
  rw [diskPlane_originalPieces,diskPlane_originalPieces] at he
  exact (planePieces_eq_iff negative hr0 hrpi hr hstrip a b).mp he

theorem range_diskPlane (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    range (diskPlane negative hr0 hrpi hr hstrip)=closedBall (0:Plane) 4 := by
  rw [←range_planePieces negative hr0 hrpi hr hstrip]
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := surjective_originalPieces negative hr0 hr hstrip p
    rw [diskPlane_originalPieces]
    exact mem_range_self q
  · rintro ⟨p,rfl⟩
    exact ⟨originalPieces negative hr0 hr hstrip p,diskPlane_originalPieces negative hr0 hrpi hr hstrip p⟩

def compressionBallFour (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    GeneratorCompression.Compression negative hr hr0 hstrip≃ₜclosedBall (0:Plane) 4 :=
  ((diskPlane negative hr0 hrpi hr hstrip).continuous.isClosedEmbedding
    (injective_diskPlane negative hr0 hrpi hr hstrip)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_diskPlane negative hr0 hrpi hr hstrip))

def rescaleFour : closedBall (0:Plane) 4≃ₜHandleDisk where
  toFun p := ⟨(1/4:ℝ) • (p:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/4)]
    linarith [mem_closedBall_zero_iff.mp p.property])⟩
  invFun p := ⟨(4:ℝ) • (p:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤4)]
    linarith [mem_closedBall_zero_iff.mp p.property])⟩
  left_inv p := by apply Subtype.ext; simp only [smul_smul]; norm_num
  right_inv p := by apply Subtype.ext; simp only [smul_smul]; norm_num
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

/-- The ENTIRE original compression is a closed disk. -/
def compressionHomeomorph (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    GeneratorCompression.Compression negative hr hr0 hstrip≃ₜHandleDisk :=
  (compressionBallFour negative hr0 hrpi hr hstrip).trans rescaleFour

def originalCircleParameter (z : GeneratorOutsideSurface.OuterCircle) : HandleDisk :=
  ⟨(1/3:ℝ) • (z:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/3),
      mem_sphere_zero_iff_norm.mp z.property]
    norm_num)⟩

/-- The original outer center is matched pointwise, without replacing it
by a free-homotopic, homologous, or abstract boundary circle. -/
theorem compressionHomeomorph_originalOuterBoundary (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (z : GeneratorOutsideSurface.OuterCircle) :
    compressionHomeomorph negative hr0 hrpi hr hstrip (originalOuterBoundary negative hr0 hr hstrip z)=
      originalCircleParameter z := by
  apply Subtype.ext
  change (1/4:ℝ) • diskPlane negative hr0 hrpi hr hstrip
    (originalPieces negative hr0 hr hstrip (Sum.inr (Sum.inr (z,0))))=(1/3:ℝ) • (z:Plane)
  rw [diskPlane_originalPieces]
  change (1/4:ℝ) • (((4-(0:ℝ))/3) • (z:Plane))=(1/3:ℝ) • (z:Plane)
  rw [smul_smul]
  congr 1
  norm_num

/-- A genuine spanning disk in the SAME actual cancelled S3. -/
def spanningDisk (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :=
  (sphereCompression negative hr0 hr hstrip).comp
    ⟨(compressionHomeomorph negative hr0 hrpi hr hstrip).symm,
      (compressionHomeomorph negative hr0 hrpi hr hstrip).symm.continuous⟩

theorem isClosedEmbedding_spanningDisk (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius) :
    IsClosedEmbedding (spanningDisk negative hr0 hrpi hr hstrip) :=
  (isClosedEmbedding_sphereCompression negative hr0 hr hstrip).comp
    (compressionHomeomorph negative hr0 hrpi hr hstrip).symm.isClosedEmbedding

theorem spanningDisk_originalCircle (negative : Bool) (hr0 : 0<r) (hrpi : r<Real.pi)
    (hr : r<ExplicitProtectedTube.radius negative) (hstrip : r≤GeneratorOutsideRibbon.radius)
    (z : GeneratorOutsideSurface.OuterCircle) :
    spanningDisk negative hr0 hrpi hr hstrip (originalCircleParameter z)=
      sphereCompression negative hr0 hr hstrip (originalOuterBoundary negative hr0 hr hstrip z) := by
  change sphereCompression negative hr0 hr hstrip
    ((compressionHomeomorph negative hr0 hrpi hr hstrip).symm (originalCircleParameter z))=_
  rw [←compressionHomeomorph_originalOuterBoundary negative hr0 hrpi hr hstrip z,
    Homeomorph.symm_apply_apply]

end Poincare4D.CoreFramedTubeBridge.GeneratorWholeCompressionDisk
