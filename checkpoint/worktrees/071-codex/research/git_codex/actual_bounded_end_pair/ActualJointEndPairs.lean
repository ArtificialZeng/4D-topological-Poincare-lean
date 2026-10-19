import ActualCutModelPair
import OriginalEndBoxCore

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
open ActualJointRoundingContract ActualCompactCollarScaleContract EndRoundingSameCut ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- Actual DS073 producer, once for the unchanged whole JointRoundings. -/
def selectedScales : JointCompactCollarScales A :=
  (joint_compact_collar_scale_input F c η A).some

abbrev bottomCut (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) : CutData :=
  A.cut.d (.inr (.inl p))
abbrev topCut (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) : CutData :=
  A.cut.d (.inr (.inr p))

theorem bottomCut_radius_pos (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) : 0<(bottomCut A p).R := by
  rw [bottomCut,A.cut.R_eq]
  exact handleRadius_positive (F.bottom.D p.val)
theorem topCut_radius_pos (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) : 0<(topCut A p).R := by
  rw [topCut,A.cut.R_eq]
  exact handleRadius_positive (F.top.D p.val)

theorem bottomCut_epsilon (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    (bottomCut A p).δ=(A.qB p).ε :=
  (A.cut.δ_eq _).trans (A.cut_eq.trans (A.ratiosB p).1.symm)
theorem topCut_epsilon (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    (topCut A p).δ=(A.qT p).ε :=
  (A.cut.δ_eq _).trans (A.cut_eq.trans (A.ratiosT p).1.symm)

/-- Every original bottom critical point has its actual original cut-source
comparison. No r/L/depth/configuration/pair map remains as a caller input. -/
def bottomModelHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    cutSource (F.bottom.hk p.val) c (bottomCut A p) ≃ₜ
      initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ :=
  actualCutHomeomorph (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p)

def topModelHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    cutSource (F.top.hk p.val) c (topCut A p) ≃ₜ
      initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ :=
  actualCutHomeomorph (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p)

def bottomPhysicalHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) // z.1∈EndLocalRounding.endRegion 4 (A.qB p).R₂} ≃ₜ
    {z : initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ //
      z.1∈EndLocalRounding.endRegion 4 (A.qB p).R₂} :=
  actualCutPhysicalHomeomorph (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p)

def topPhysicalHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    {z : cutSource (F.top.hk p.val) c (topCut A p) // z.1∈EndLocalRounding.endRegion 4 (A.qT p).R₂} ≃ₜ
    {z : initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ //
      z.1∈EndLocalRounding.endRegion 4 (A.qT p).R₂} :=
  actualCutPhysicalHomeomorph (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p)

theorem bottomModel_end_iff (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p)) :
    (bottomModelHomeomorph A p z).1.2=0 ↔ z.1.2=0 :=
  actualCutHomeomorph_end_iff (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p) z

theorem topModel_end_iff (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p)) :
    (topModelHomeomorph A p z).1.2=0 ↔ z.1.2=0 :=
  actualCutHomeomorph_end_iff (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p) z

def bottomDeepWidth (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) : ℝ :=
  max ((selectedScales A).bottom p).depth ((A.qB p).r^2+(A.qB p).δ)/2
def topDeepWidth (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) : ℝ :=
  max ((selectedScales A).top p).depth ((A.qT p).r^2+(A.qT p).δ)/2

theorem bottomModel_deep_fixed (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p)) (ht : 0≤z.1.2)
    (hz : morseNormalForm (F.bottom.hk p.val) c z.1.1+z.1.2≤c-(bottomCut A p).δ-bottomDeepWidth A p) :
    (bottomModelHomeomorph A p z).1=z.1 := by
  apply actualCutHomeomorph_deep_fixed (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p) (bottomDeepWidth A p) _ _ z ht hz
  · dsimp [bottomDeepWidth]
    linarith only [le_max_left ((selectedScales A).bottom p).depth ((A.qB p).r^2+(A.qB p).δ)]
  · dsimp [bottomDeepWidth]
    linarith only [le_max_right ((selectedScales A).bottom p).depth ((A.qB p).r^2+(A.qB p).δ)]

theorem topModel_deep_fixed (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p)) (ht : 0≤z.1.2)
    (hz : morseNormalForm (F.top.hk p.val) c z.1.1+z.1.2≤c-(topCut A p).δ-topDeepWidth A p) :
    (topModelHomeomorph A p z).1=z.1 := by
  apply actualCutHomeomorph_deep_fixed (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p) (topDeepWidth A p) _ _ z ht hz
  · dsimp [topDeepWidth]
    linarith only [le_max_left ((selectedScales A).top p).depth ((A.qT p).r^2+(A.qT p).δ)]
  · dsimp [topDeepWidth]
    linarith only [le_max_right ((selectedScales A).top p).depth ((A.qT p).r^2+(A.qT p).δ)]

theorem bottomModel_outer_fixed (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p))
    (hz : (A.qB p).R₂^2≤morseNorm 4 z.1.1^2+2*z.1.2) :
    (bottomModelHomeomorph A p z).1=z.1 :=
  actualCutHomeomorph_outer_fixed (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((selectedScales A).bottom p) (bottomCut_epsilon A p) z hz

theorem topModel_outer_fixed (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p))
    (hz : (A.qT p).R₂^2≤morseNorm 4 z.1.1^2+2*z.1.2) :
    (topModelHomeomorph A p z).1=z.1 :=
  actualCutHomeomorph_outer_fixed (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((selectedScales A).top p) (topCut_epsilon A p) z hz

end Poincare4D.ActualBoundedEndPair
