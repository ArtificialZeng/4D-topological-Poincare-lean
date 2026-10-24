import AmbientImageTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open FiniteBranchingPlumbingTower (LevelTree Vertex)

/-- The literal product annuli are cofinal among neighborhoods of the original
unit torus. Compactness supplies the radius; it is not an input. -/
theorem exists_annulus_subset {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hT : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → z∈U) :
    ∃ ρ : ℝ, 0<ρ ∧ NativeImmersedCap.annulus ρ ⊆ U := by
  let K : Set (ℂ × ℂ) := (closedBall (0:ℂ) 2 ×ˢ closedBall (0:ℂ) 2) ∩ Uᶜ
  let g : ℂ × ℂ → ℝ := fun z=>max |‖z.1‖-1| |‖z.2‖-1|
  have hK : IsCompact K :=
    ((isCompact_closedBall (0:ℂ) 2).prod (isCompact_closedBall (0:ℂ) 2)).inter_right
      hU.isClosed_compl
  have hg : Continuous g := by fun_prop
  have hpos : ∀ z∈K, 0<g z := by
    intro z hz
    by_contra hn
    have hn' : g z≤0 := le_of_not_gt hn
    have h1 : |‖z.1‖-1|≤0 := (le_max_left _ _).trans hn'
    have h2 : |‖z.2‖-1|≤0 := (le_max_right _ _).trans hn'
    have e1 : ‖z.1‖=1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))
    have e2 : ‖z.2‖=1 := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h2 (abs_nonneg _)))
    exact hz.2 (hT z e1 e2)
  obtain ⟨r,hr,hbound⟩:=hK.exists_forall_le' hg.continuousOn hpos
  refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
  intro z hz
  by_contra hn
  have hz1 : ‖z.1‖≤2 := by
    have hx : ‖z.1‖-1<1 := (le_abs_self _).trans_lt (hz.1.trans_le (min_le_right _ _))
    linarith
  have hz2 : ‖z.2‖≤2 := by
    have hx : ‖z.2‖-1<1 := (le_abs_self _).trans_lt (hz.2.trans_le (min_le_right _ _))
    linarith
  have hzK : z∈K := ⟨⟨by simpa using hz1,by simpa using hz2⟩,hn⟩
  exact (not_lt_of_ge (hbound z hzK))
    (max_lt (hz.1.trans_le (min_le_left _ _)) (hz.2.trans_le (min_le_left _ _)))

/-- The radius is chosen from an actual open ambient neighborhood in the
ORIGINAL incoming chart, retaining its source domain. -/
theorem original_annulus_in_ambient_neighborhood :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (U : Set (ieSet T v)), IsOpen U →
    (∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 →
      (ieMarkedChart T v hT j).toPartialEquiv z∈U) →
    ∃ ρ : ℝ, 0<ρ ∧
      NativeImmersedCap.annulus ρ ⊆ (ieMarkedChart T v hT j).source ∧
      (ieMarkedChart T v hT j).toPartialEquiv '' NativeImmersedCap.annulus ρ ⊆ U := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j U hU hTU
  let c:=ieMarkedChart T v hT j
  have hV : IsOpen (c.source ∩ c.toPartialEquiv ⁻¹' U) :=
    c.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage c.open_source hU
  obtain ⟨ρ,hρ,hs⟩:=exists_annulus_subset hV (by
    intro z h1 h2
    refine ⟨?_,hTU z h1 h2⟩
    apply ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
    change |‖z.1‖-1|<TorusNeighborhood.collarWidth/2 ∧
      |‖z.2‖-1|<TorusNeighborhood.collarWidth/2
    rw [h1,h2]
    norm_num [TorusNeighborhood.collarWidth])
  exact ⟨ρ,hρ,(fun z hz=>(hs hz).1),by
    rintro _ ⟨z,hz,rfl⟩
    exact (hs hz).2⟩

end Poincare4D.ActualCompressionWholeImage
