import R10FHostInteriorR42
import ActualGlobalEuclideanLocus
import R10FFiniteInteriorR42
import Lean

/-! Regular normal-rim points are dense in the actual positive frontier.
This transfers finite exterior witnesses without an extra end hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open ActualFrontier ActualOffLimitStage
open CoreCassonTarget (rootKinks)
open R41

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)
    (C : IterationControl I)

theorem read_range_eq_iInter_projections :
    range (I.reads C).read = ⋂ n, Prod.snd '' I.graph n := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact mem_iInter.mpr (fun n => ⟨(x,_),(I.reads C).readPoint_mem n x,rfl⟩)
  · intro hy
    let V (n : ℕ) : Set I.defining.K := {x | (x,y) ∈ I.graph n}
    have hV (n : ℕ) : IsClosed (V n) :=
      (I.graph_closed n).preimage (continuous_id.prodMk continuous_const)
    have hN (n : ℕ) : (V n).Nonempty := by
      obtain ⟨⟨x,z⟩,h,rfl⟩ := mem_iInter.mp hy n
      exact ⟨x,h⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      V (fun n _ h => C.graph_step n h) hN (hV 0).isCompact hV
    have hxs (n : ℕ) : x ∈ V n := mem_iInter.mp hx n
    exact ⟨x,(I.reads C).readPoint_eq x (fun n => hxs n)⟩

theorem read_interior_gives_euclidean (x : I.defining.K)
    (hi : (I.reads C).read x ∈ interior (range (I.reads C).read))
    (hb : (I.reads C).read x ∉ physicalBoundary Q 5) :
    x ∈ actualEuclideanLocus I.infinite := by
  let f := (I.reads C).read
  let Y := interior (range f)
  let e : I.defining.K ≃ₜ range f := (I.read_embedding C).isEmbedding.toHomeomorph
  let j : Y → I.defining.K := e.symm ∘ Set.inclusion interior_subset
  have hj : IsOpenEmbedding j := e.symm.isOpenEmbedding.comp
    (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val))
  letI : Nonempty Y := ⟨⟨f x,hi⟩⟩
  let a := isOpen_interior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Y → Stage Q 5)
  let b := hj.toOpenPartialHomeomorph j
  obtain ⟨k,hk⟩ := host_interior_chart (sourceHost Q hQ).smoothStage hb
  let z := k.symm (f x)
  have hz : z ∈ k.source := k.map_target hk
  have he : k z = f x := k.right_inv hk
  have ha : f x ∈ a.target := by
    rw [show a.target = range (Subtype.val : Y → Stage Q 5) from
      IsOpenEmbedding.toOpenPartialHomeomorph_target _ _]
    exact ⟨⟨f x,hi⟩,rfl⟩
  have hb' : a.symm (f x) ∈ b.source := by
    rw [show b.source = univ from IsOpenEmbedding.toOpenPartialHomeomorph_source _ _]
    exact mem_univ _
  let p := (k.trans a.symm).trans b
  have hp : z ∈ p.source := by
    change z ∈ (k.trans a.symm).source ∧ (k.trans a.symm) z ∈ b.source
    have hza : k z ∈ a.target := he.symm ▸ ha
    exact ⟨⟨hz,hza⟩, (show b.source (a.symm (k z)) by rw [he]; exact hb')⟩
  have hpx : p z = x := by
    have hA : a.symm (f x) = (⟨f x,hi⟩ : Y) := by
      have h := a.left_inv (show (⟨f x,hi⟩ : Y) ∈ a.source by
        rw [show a.source = univ from IsOpenEmbedding.toOpenPartialHomeomorph_source _ _]
        exact mem_univ _)
      exact h
    change j (a.symm (k z)) = x
    rw [he,hA]
    exact e.symm_apply_apply x
  exact ⟨p,hpx ▸ p.map_source hp⟩

theorem positive_read_not_interior (H : InitialBallBoundaryLeaf I) :
    ∀ x ∈ I.defining.positiveFrontier,
      (I.reads C).read x ∉ interior (range (I.reads C).read) := by
  let f := (I.reads C).read
  have hclosed : IsClosed (f ⁻¹' (interior (range f))ᶜ) :=
    isOpen_interior.isClosed_compl.preimage f.continuous
  rw [← closure_q_strictOffLimitRim I.infinite]
  apply closure_minimal ?_ hclosed
  rintro _ ⟨z,hz,rfl⟩ hi
  have hroot : I.defining.q z ∉ range I.defining.closedAttaching := by
    rintro ⟨a,ha⟩
    have he : standardMark (rootKinks I.tree) a = z :=
      (CorrectedPresentation.quotient_singleton_off_limit I.defining rfl hz.2 _).mp ha
    have hbase : ‖z.1.val‖ = FiniteKinkPorts.outerRadius (rootKinks I.tree) := by
      rw [← he]
      exact mem_sphere_zero_iff_norm.mp a.1.property
    exact (show ‖z.1.val‖ < FiniteKinkPorts.outerRadius (rootKinks I.tree) from hz.1.2).ne hbase
  have hB : f (I.defining.q z) ∉ physicalBoundary Q 5 := by
    intro hb
    have hm := host_boundary_of_balls I H ⟨⟨_,(I.reads C).readPoint_mem 0 _,rfl⟩,hb⟩
    obtain ⟨a,ha⟩ := hm
    have he := (I.read_embedding C).isEmbedding.injective ((I.negative_read C a).trans ha)
    exact hroot ⟨I.root.full a,he⟩
  have hnon : I.defining.q z ∉ actualEuclideanLocus I.infinite :=
    positiveFrontier_subset_nonEuclidean I.infinite ⟨z,Or.inl hz.1.1,rfl⟩
  exact hnon (read_interior_gives_euclidean I C _ hi hB)

include C in
theorem positive_exterior_of_initial_balls (H : InitialBallBoundaryLeaf I) :
    ∀ x ∈ I.defining.positiveFrontier, ∀ ε : ℝ, 0 < ε →
      ∃ n y, y ∉ Prod.snd '' I.graph n ∧ ∀ z, (x,z) ∈ I.graph n → dist y z < ε := by
  intro x hp ε hε
  let f := (I.reads C).read
  have hc : f x ∈ closure (range f)ᶜ := by
    rw [closure_compl]
    exact positive_read_not_interior I C H x hp
  obtain ⟨y,hy,hnear⟩ := Metric.mem_closure_iff.mp hc (ε/2) (half_pos hε)
  have hy' : y ∉ ⋂ n, Prod.snd '' I.graph n := (read_range_eq_iInter_projections I C) ▸ hy
  simp only [mem_iInter, not_forall] at hy'
  obtain ⟨n₀,hn₀⟩ := hy'
  obtain ⟨n₁,hn₁⟩ := (I.reads C).small x (ε/2) (half_pos hε)
  refine ⟨max n₀ n₁,y,?_,?_⟩
  · rintro ⟨p,hp,he⟩
    exact hn₀ ⟨p,(I.reads C).nested (le_max_left _ _) hp,he⟩
  · intro z hz
    have h := hn₁ _ _ ((I.reads C).readPoint_mem n₁ x)
      ((I.reads C).nested (le_max_right _ _) hz)
    change dist (f x) z < ε / 2 at h
    exact lt_of_le_of_lt (dist_triangle y (f x) z) (by
      linarith [dist_comm y (f x)])

def NegativeRootExposureLeaf : Prop :=
  ∀ x ∈ range I.defining.closedAttaching, x ∉ I.defining.positiveFrontier →
    ∃ (n : ℕ) (k : Stage I.tree (chunkDepth n)),
      JointAssociationR4.finiteInKR4 I.defining (chunkDepth n) k = x ∧
      I.finite n k ∈ interior (range (I.finite n))

include C in
theorem frontierControl_of_negative_and_initial_balls
    (R : NegativeRootExposureLeaf I) (H : InitialBallBoundaryLeaf I) :
    FrontierControlLeaf I := by
  refine ⟨?_,positive_exterior_of_initial_balls I C H,host_boundary_of_balls I H⟩
  intro x hx
  by_cases hn : x ∈ range I.defining.closedAttaching
  · exact R x hn hx
  · exact retained_interior_away_from_negative I x hx hn

open Lean Elab Command in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[``host_interior_chart, ``read_range_eq_iInter_projections,
      ``positive_exterior_of_initial_balls, ``frontierControl_of_negative_and_initial_balls] do
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do throwError "Unexpected axiom {a} in {n}"
  logInfo "R10F_POSITIVE_AUDIT5_PASS"

end Poincare4D.R10F.R42
