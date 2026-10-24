import LocalBranchMain
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalTrackCompactCover
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualLocalTrackBranchReadout
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)

/-- Parameter subset of one ORIGINAL local branch; timezero is not included. -/
def branchRegion (b:Bool) : Set ℂ :=
  {z | 0<z.re ∧ z.re≤t₁ ∧ 0<z.im ∧ z.im<1/4 ∧ branchSide b z.im}

def originalBranchImage (T:LevelTree) (w:Vertex T 2) (K:Set ℂ) : Set (ieSet T (T.children 1 w).1) :=
  {y | ∃z∈K, ∃ht:z.re∈I, ∃hc:z.re≤t₁,
    y=truncC3Map T w (Sum.inr ⟨(⟨z.re,ht⟩,radialSource (T.kinkCount 2 w)
      (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) z.im),hc⟩)}

/-- Only original data and compact actual parameter set. NO cover or chart
membership input, no global smoothness claim for the original glued disk. -/
def localTrackCompactCoverTarget : Prop :=
  ∀(T:LevelTree)(w:Vertex T 2)(b:Bool)(K:Set ℂ), IsCompact K → K⊆branchRegion b →
    letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
    letI:=lIsManifold (ieFamily T (T.children 1 w).1)
    ∃n:ℕ,∃e:Fin n→ℂ→ieSet T (T.children 1 w).1,∃L:Fin n→Set ℂ,
      (∀i,ContMDiff IPlane JFour ∞ (e i)) ∧ (∀i,IsCompact (L i)) ∧
      (∀z∈K,∀ht:z.re∈I,∀hc:z.re≤t₁,
        ∃i,z∈L i ∧ e i z=truncC3Map T w (Sum.inr ⟨(⟨z.re,ht⟩,
          radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) z.im),hc⟩)) ∧
      originalBranchImage T w K ⊆ ⋃i,e i '' L i
end Poincare4D.ActualLocalTrackCompactCover
#print axioms Poincare4D.ActualLocalTrackCompactCover.localTrackCompactCoverTarget
