import A9XJoinSource5
import A9XJoinSupport5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

theorem negativeBendSource_off_ordinary {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (v : BendMarkSphere a)
    (hv : v ∈ leftBendClosedMark a ∪ rightBendClosedMark a)
    (u : unitInterval) (hu : 0 < u.val) :
    bendSourcePoint v u ∉ ordinaryTaperSupport a := by
  rintro ⟨w,hw,he⟩
  let z : coreExterior (FiniteKinkPorts.outerRadius (childCount Q 1 a)) :=
    ⟨bendSourcePoint v u,bendSourcePoint_mem_exterior _ _ hu⟩
  have hwz : w = z := Subtype.ext he
  subst w
  have hcoord : coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z = (v,u) :=
    bendSourcePoint_coordinates v u hu
  change coreExteriorCoordinates (FiniteKinkPorts.outerRadius_pos _) z ∈
    ordinaryTaperImage a false ∪ ordinaryTaperImage a true at hw
  rw [hcoord] at hw
  rcases hw with ⟨p,_,hp⟩ | ⟨p,_,hp⟩
  · exact Set.disjoint_left.mp (ordinaryMark_disjoint_bends a hb false)
      (show v ∈ ordinaryClosedMark a false from ⟨p.1,congrArg Prod.fst hp⟩) hv
  · exact Set.disjoint_left.mp (ordinaryMark_disjoint_bends a hb true)
      (show v ∈ ordinaryClosedMark a true from ⟨p.1,congrArg Prod.fst hp⟩) hv

/-- Pasting the ordinary joins preserves the full local negative-bend
regularity on the same terminal core. -/
theorem joinedCore_regular_at_negative_bends {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hb : Q.sign 1 a.1 a.2 = true)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : |s.val| ≤ bendWidth u.val) (z : Plane)
    (hz : z ∈ ({bendSourcePoint (leftBendMark a s) u,
      bendSourcePoint (rightBendMark a s) u} : Set Plane)) :
    letI := S.charts
    let f := fun w : Plane => (joinedCore a w).val
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z) := by
  letI := S.charts
  letI := S.manifold
  let f := fun w : Plane => (joinedCore a w).val
  let g := fun w : Plane => (negativeRoundedCore a hb w).val
  have hOff : z ∉ ordinaryTaperSupport a := by
    change z = bendSourcePoint (leftBendMark a s) u ∨
      z = bendSourcePoint (rightBendMark a s) u at hz
    rcases hz with h | h
    · rw [h]
      exact negativeBendSource_off_ordinary a hb _ (Or.inl ⟨s,rfl⟩) u hu₀
    · rw [h]
      apply negativeBendSource_off_ordinary a hb _ (Or.inr ?_) u hu₀
      rw [rightBendClosedMark_eq_range]
      exact mem_range_self s
  have he : f =ᶠ[𝓝 z] g := by
    apply Filter.eventuallyEq_of_mem ((ordinaryTaperSupport_closed a).isOpen_compl.mem_nhds hOff)
    intro w hw
    have h := joinTrack_eq_baseline_off_ordinary_taper a 1 w hw
    rw [coreJoinBaseline,dite_eq_left hb] at h
    exact congrArg Subtype.val h
  have hG := negativeRoundedCore_regular_at_bends S a hb u hu₀ hu₁ s hs z hz
  change ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
    Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z)
  refine ⟨hG.1.congr_of_eventuallyEq he,?_⟩
  rw [he.mfderiv_eq]
  exact (tangentSpaceCast (𝓡∂ 4) (g z) (f z)).injective.comp hG.2

end Poincare4D.A9X
