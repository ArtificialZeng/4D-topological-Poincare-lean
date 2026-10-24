import JunctionGeometricCover
import JunctionLocalInverseTarget
import JunctionOutside
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open ManifoldRelativeImmersion (IPlane JFour)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily fSrc fMap)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- The full original junction neighborhood follows from the single explicit
original-local inverse leaf. Both geometric and outside covers are real producers. -/
theorem junctionTrackPieceCover_of_localInverse (hinv : junctionLocalInverseTarget) :
    junctionTrackPieceCoverTarget := by
  intro T hT w j
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  obtain ⟨ε,hε,n,e,K,he,hK,hgeom⟩ := geometric_junction_cover T w j
  obtain ⟨δ₁,hδ₁,ht₁,heighth₁,hin⟩ := hinv T w j ε hε
  obtain ⟨δ₂,hδ₂,ht₂,heighth₂,_,_,_,m,f,L,hf,hL,hout⟩ :=
    ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds.2.2 T hT w j
  let δ := min δ₁ δ₂
  let g : Fin (n+m) → ℂ → ieSet T (T.children 1 w).1 := Fin.addCases e f
  let M : Fin (n+m) → Set ℂ := Fin.addCases K L
  have hδ : 0<δ := lt_min hδ₁ hδ₂
  have hδ1 : δ≤δ₁ := min_le_left _ _
  have hδ2 : δ≤δ₂ := min_le_right _ _
  refine ⟨δ,hδ,hδ1.trans_lt ht₁,hδ1.trans_lt heighth₁,n+m,g,M,?_,?_,?_⟩
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa [g] using he k
    · simpa [g] using hf k
  · intro i
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa [M] using hK k
    · simpa [M] using hL k
  · intro t ht τ hτ ht1
    by_cases hlocal : 0≤jSide j*(τ-jTau j)
    · obtain ⟨hq,hread,hneg,hphase,hnear⟩ := hin t (ht.trans hδ1) τ (hτ.trans hδ1) hlocal ht1
      have hc := hgeom (junctionReadout T w j t τ ht1) hq hneg hphase hnear
      rw [hread] at hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      apply mem_iUnion.mpr
      refine ⟨Fin.castAdd m i,?_⟩
      simpa [g,M] using hi
    · have hc := hout t (ht.trans hδ2) τ (hτ.trans hδ2) (le_of_lt (not_le.mp hlocal)) ht1
      obtain ⟨i,hi⟩ := mem_iUnion.mp hc
      apply mem_iUnion.mpr
      refine ⟨Fin.natAdd n i,?_⟩
      simpa [g,M] using hi

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCover_of_localInverse
