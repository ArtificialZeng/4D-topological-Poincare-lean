import SmallNativeBeltBandShellTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmallNativeBeltBandShell

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualModelZeroCocoreAxis NormalTubeParallelTransversality FramedSphereTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

theorem indexTwo_radius {k : ℕ} {hk : k≤5} {c' : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (h : k=2) :
    handleRadius (indexTwoChart D h)=handleRadius D := by
  subst k
  rfl

/-- Only the true index equality is used; every original positive source
vector is the canonical metric-sphere vector, with no rotation or reflection. -/
theorem old_belt_axis {k : ℕ} {hk : k≤5} {c' : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (h : k=2) (z : CoreSphere) :
    (beltSphereAt (indexTwoChart D h) (cellBoundary3Sphere.symm z)).val=
      D.χ (recombine hk 0
        (handleRadius (indexTwoChart D h) •
          ((handleIndexHomeomorph k h ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).2 :
            EuclideanSpace ℝ (Fin (5-k))))) := by
  subst k
  change D.χ (recombine hk (_ • (0:EuclideanSpace ℝ (Fin 2)))
      (handleRadius D • (cellBoundary3Sphere.symm z).val))=
    D.χ (recombine hk 0 (handleRadius D • z.val))
  rw [smul_zero]
  rfl

theorem handleRadius_le_chart {n k : ℕ} {hk : k≤n} {c' : ℝ}
    {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
    {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}
    (D : MorseChart n k hk c' I f) : handleRadius D≤D.R := by
  have hm := min_le_left D.R D.smoothRadius
  have hp := lt_min D.radius_pos D.smoothRadius_pos
  dsimp only [handleRadius]
  linarith

def shellRadius (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (s : unitInterval) : ℝ :=
  (1-(s:ℝ))*Real.sqrt (2*(A.qI p).ε)+
    (s:ℝ)*handleRadius (indexTwoChart (F.interior.D p.val) h₂)

theorem small_radius_bounds (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    0<Real.sqrt (2*(A.qI p).ε) ∧
      Real.sqrt (2*(A.qI p).ε)<handleRadius (indexTwoChart (F.interior.D p.val) h₂) := by
  constructor
  · exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (A.qI p).ε_pos)
  · rw [indexTwo_radius]
    exact ((actual_axis_radius_bounds A p 0).2.2.1.trans
      ((A.qI p).R₀_R₁.trans (A.qI p).R₁_R₂)).trans (A.boundI p).1

theorem shellRadius_mem (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (s : unitInterval) :
    shellRadius A p h₂ s∈Icc (Real.sqrt (2*(A.qI p).ε))
      (handleRadius (indexTwoChart (F.interior.D p.val) h₂)) := by
  have hb := (small_radius_bounds A p h₂).2.le
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  dsimp only [shellRadius]
  constructor
  · nlinarith [mul_nonneg hs₀ (sub_nonneg.mpr hb)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr hb)]

theorem shellRadius_pos (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (s : unitInterval) : 0<shellRadius A p h₂ s :=
  (small_radius_bounds A p h₂).1.trans_le (shellRadius_mem A p h₂ s).1

theorem continuous_shellRadius (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    Continuous (shellRadius A p h₂) := by
  unfold shellRadius
  fun_prop

theorem shellRadius_zero (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    shellRadius A p h₂ 0=Real.sqrt (2*(A.qI p).ε) := by
  change (1-(0:ℝ))*_+0*_= _
  simp only [sub_zero,one_mul,zero_mul,add_zero]

theorem shellRadius_one (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    shellRadius A p h₂ 1=handleRadius (indexTwoChart (F.interior.D p.val) h₂) := by
  change (1-(1:ℝ))*_+1*_= _
  simp only [sub_self,zero_mul,one_mul,zero_add]

def shellModelPoint (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) : MorseModel 5 :=
  recombine (F.interior.hk p.val) 0
    (shellRadius A p h₂ sz.1 • positiveDirection F p h₂ sz.2)

theorem continuous_shellModelPoint (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    Continuous (shellModelPoint A p h₂) :=
  (continuous_recombine (F.interior.hk p.val)).comp
    (continuous_const.prodMk (((continuous_shellRadius A p h₂).comp continuous_fst).smul
      ((continuous_positiveDirection F p h₂).comp continuous_snd)))

theorem shellModelPoint_norm (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    morseNorm 5 (shellModelPoint A p h₂ sz)=shellRadius A p h₂ sz.1 := by
  have hr := shellRadius_pos A p h₂ sz.1
  have hs : morseNorm 5 (shellModelPoint A p h₂ sz)^2=(shellRadius A p h₂ sz.1)^2 := by
    rw [shellModelPoint,morseNorm_recombine_sq]
    simp only [norm_zero,zero_pow (by decide : 2≠0),zero_add,norm_smul,
      Real.norm_eq_abs,abs_of_pos hr,positiveDirection_norm,mul_one]
  have hn : 0≤morseNorm 5 (shellModelPoint A p h₂ sz) := norm_nonneg _
  nlinarith

theorem shellModelPoint_bound (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    morseNorm 5 (shellModelPoint A p h₂ sz)≤(F.interior.D p.val).R := by
  rw [shellModelPoint_norm]
  exact ((shellRadius_mem A p h₂ sz.1).2.trans_eq
    (indexTwo_radius (F.interior.D p.val) h₂)).trans
      (handleRadius_le_chart (F.interior.D p.val))

theorem shellModelPoint_source (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    shellModelPoint A p h₂ sz∈(F.interior.D p.val).χ.source :=
  (F.interior.D p.val).closedBall_subset_source _ (shellModelPoint_bound A p h₂ sz)

def shellCurve (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    C(unitInterval×CoreSphere,CappedCylinder (U:Set P)) :=
  ⟨fun sz=>(F.interior.D p.val).χ (shellModelPoint A p h₂ sz),
    (F.interior.D p.val).χ.continuousOn.comp_continuous
      (continuous_shellModelPoint A p h₂) (shellModelPoint_source A p h₂)⟩

theorem shellCurve_interior (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) : nativeModel.IsInteriorPoint (shellCurve A p h₂ sz) :=
  F.interior.interior p.val _ ((F.interior.D p.val).χ.map_source (shellModelPoint_source A p h₂ sz))

theorem shellCurve_value (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (sz : unitInterval×CoreSphere) :
    g (shellCurve A p h₂ sz)=c+(shellRadius A p h₂ sz.1)^2/2 := by
  have h := (F.interior.D p.val).normalForm_on _ (shellModelPoint_bound A p h₂ sz)
  change g ((F.interior.D p.val).χ (shellModelPoint A p h₂ sz))=_
  rw [h,morseNormalForm_split,p.property]
  simp only [shellModelPoint,negPart_recombine,posPart_recombine,norm_zero,
    zero_pow (by decide : 2≠0),sub_zero,norm_smul,Real.norm_eq_abs,
    abs_of_pos (shellRadius_pos A p h₂ sz.1),positiveDirection_norm,mul_one]
  ring

theorem shellCurve_old (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (z : CoreSphere) :
    shellCurve A p h₂ (1,z)=
      (beltSphereAt (indexTwoChart (F.interior.D p.val) h₂) (cellBoundary3Sphere.symm z)).val := by
  change (F.interior.D p.val).χ (recombine (F.interior.hk p.val) 0
    (shellRadius A p h₂ 1 • positiveDirection F p h₂ z))=_
  rw [shellRadius_one,old_belt_axis]
  rfl

end Poincare4D.ActualSmallNativeBeltBandShell
