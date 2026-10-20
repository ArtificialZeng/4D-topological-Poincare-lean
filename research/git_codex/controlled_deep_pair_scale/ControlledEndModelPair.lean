import ControlledCompactScales

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledDeepPairScale
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualCompactCollarScaleContract ActualBoundedEndPair ActualNativeJointEndPair

open EndRoundingSameCut EndLocalRounding DifferentialGeometry.Topology.Morse.CellAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

/-- Every original bottom critical point has its actual original cut-source
comparison. No r/L/depth/configuration/pair map remains as a caller input. -/
def bottomModelHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    cutSource (F.bottom.hk p.val) c (bottomCut A p) ≃ₜ
      initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ :=
  actualCutHomeomorph (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((controlledCompactCollarScales A).bottom p) (bottomCut_epsilon A p)

def topModelHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    cutSource (F.top.hk p.val) c (topCut A p) ≃ₜ
      initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ :=
  actualCutHomeomorph (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((controlledCompactCollarScales A).top p) (topCut_epsilon A p)

def bottomPhysicalHomeomorph (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    {z : cutSource (F.bottom.hk p.val) c (bottomCut A p) // z.1∈EndLocalRounding.endRegion 4 (A.qB p).R₂} ≃ₜ
    {z : initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ //
      z.1∈EndLocalRounding.endRegion 4 (A.qB p).R₂} :=
  actualCutPhysicalHomeomorph (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((controlledCompactCollarScales A).bottom p) (bottomCut_epsilon A p)

def topPhysicalHomeomorph (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    {z : cutSource (F.top.hk p.val) c (topCut A p) // z.1∈EndLocalRounding.endRegion 4 (A.qT p).R₂} ≃ₜ
    {z : initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ //
      z.1∈EndLocalRounding.endRegion 4 (A.qT p).R₂} :=
  actualCutPhysicalHomeomorph (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((controlledCompactCollarScales A).top p) (topCut_epsilon A p)

theorem bottomModel_end_iff (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p)) :
    (bottomModelHomeomorph A p z).1.2=0 ↔ z.1.2=0 :=
  actualCutHomeomorph_end_iff (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((controlledCompactCollarScales A).bottom p) (bottomCut_epsilon A p) z

theorem topModel_end_iff (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p)) :
    (topModelHomeomorph A p z).1.2=0 ↔ z.1.2=0 :=
  actualCutHomeomorph_end_iff (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((controlledCompactCollarScales A).top p) (topCut_epsilon A p) z

theorem bottomModel_deep_fixed (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p)) (ht : 0≤z.1.2)
    (hz : morseNormalForm (F.bottom.hk p.val) c z.1.1+z.1.2≤c-A.b) :
    (bottomModelHomeomorph A p z).1=z.1 := by
  exact actualCutHomeomorph_deep_fixed (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((controlledCompactCollarScales A).bottom p) (bottomCut_epsilon A p) (3*A.b/4)
    (by linarith [bottom_depth_le A p,A.positive])
    (by rw [bottom_energy A p]; linarith [A.positive]) z ht
    (by rw [bottomCut_quarter A p]; linarith)

theorem topModel_deep_fixed (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p)) (ht : 0≤z.1.2)
    (hz : morseNormalForm (F.top.hk p.val) c z.1.1+z.1.2≤c-A.b) :
    (topModelHomeomorph A p z).1=z.1 := by
  exact actualCutHomeomorph_deep_fixed (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((controlledCompactCollarScales A).top p) (topCut_epsilon A p) (3*A.b/4)
    (by linarith [top_depth_le A p,A.positive])
    (by rw [top_energy A p]; linarith [A.positive]) z ht
    (by rw [topCut_quarter A p]; linarith)

theorem bottomModel_outer_fixed (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : cutSource (F.bottom.hk p.val) c (bottomCut A p))
    (hz : (A.qB p).R₂^2≤morseNorm 4 z.1.1^2+2*z.1.2) :
    (bottomModelHomeomorph A p z).1=z.1 :=
  actualCutHomeomorph_outer_fixed (F.bottom.hk p.val) c (bottomCut A p) (bottomCut_radius_pos A p)
    (A.qB p) ((controlledCompactCollarScales A).bottom p) (bottomCut_epsilon A p) z hz

theorem topModel_outer_fixed (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : cutSource (F.top.hk p.val) c (topCut A p))
    (hz : (A.qT p).R₂^2≤morseNorm 4 z.1.1^2+2*z.1.2) :
    (topModelHomeomorph A p z).1=z.1 :=
  actualCutHomeomorph_outer_fixed (F.top.hk p.val) c (topCut A p) (topCut_radius_pos A p)
    (A.qT p) ((controlledCompactCollarScales A).top p) (topCut_epsilon A p) z hz

end Poincare4D.ControlledDeepPairScale
