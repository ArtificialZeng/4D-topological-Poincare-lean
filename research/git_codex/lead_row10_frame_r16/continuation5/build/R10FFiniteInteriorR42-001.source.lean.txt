import R10FRegularGermsR42
import R10FInteriorRangeR42

/-! The retained interior exposure is automatic off the closed negative mark. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology Function
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open ActualOffLimitStage CorrectedPresentation
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (outerRadius)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open R41

def ambientHandle {T : LevelTree} (x : FullHandle T) : ℂ × ℂ :=
  (x.1.val,x.2.val)

theorem ambientHandle_embedding (T : LevelTree) :
    IsEmbedding (@ambientHandle T) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

/-- The stable portion of the finite exterior contains a planar neighborhood
at every point with both raw radii strictly inside their original cuts. -/
theorem ambient_stage_germ {T : LevelTree} (hT : NoTerminalVertices T) {m : ℕ}
    (z : offStageDomain hT m m) (hb : ‖z.val.val.1.val‖ < outerRadius (rootKinks T))
    (hn : ‖z.val.val.2.val‖ < normalRadius) :
    ambientHandle z.val.val ∈ interior (range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T))) := by
  let D := ActualStableStage.definingData T hT
  obtain ⟨A,hA,hAe⟩ := (ambientHandle_embedding T).isInducing.isOpen_iff.mp
    (isOpen_outsideLevel D m)
  let U : Set (ℂ × ℂ) := A ∩ (ball 0 (outerRadius (rootKinks T)) ×ˢ ball 0 normalRadius)
  have hU : IsOpen U := hA.inter (isOpen_ball.prod isOpen_ball)
  apply interior_maximal (t := U) ?_ hU
  · refine ⟨?_,mem_ball_zero_iff.mpr hb,mem_ball_zero_iff.mpr hn⟩
    have h : z.val.val ∈ outsideLevel D m := z.property
    rw [← hAe] at h
    exact h
  · rintro p ⟨hpA,hpb,hpn⟩
    let a : FullHandle T := (⟨p.1,ball_subset_closedBall hpb⟩,⟨p.2,ball_subset_closedBall hpn⟩)
    have ha : a ∈ outsideLevel D m := by
      rw [← hAe]
      exact hpA
    let p' : {x : FullHandle T | x ∉ ⋃ v, interior (D.region m v)} :=
      ⟨a,fun h => by
        obtain ⟨v,hv⟩ := mem_iUnion.mp h
        exact ha (mem_iUnion.mpr ⟨v,interior_subset hv⟩)⟩
    let k := (D.finiteModel m).symm p'
    have he : k.val = a := by
      have h := congrArg Subtype.val ((D.finiteModel m).apply_symm_apply p')
      exact (ActualStableStage.finiteModel_val hT m k).symm.trans h
    exact ⟨k,congrArg ambientHandle he⟩

theorem stage_germ_image_interior {T : LevelTree} {m : ℕ} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) Y]
    (f : C(Stage T m,Y)) (hf : IsEmbedding f) {x : Stage T m}
    (hx : ambientHandle x.val ∈
      interior (range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T)))) :
    f x ∈ interior (range f) := by
  let e : Stage T m ≃ₜ range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T)) :=
    ((ambientHandle_embedding T).comp IsEmbedding.subtypeVal).toHomeomorph
  let U := interior (range (ambientHandle ∘ (Subtype.val : Stage T m → FullHandle T)))
  let j : U → Stage T m := e.symm ∘ Set.inclusion interior_subset
  have hj : Continuous j := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hji : Injective j := e.symm.injective.comp (inclusion_injective interior_subset)
  have hJ := euclidean_germ_interior_range (U := U) isOpen_interior
    (f.continuous.comp hj) (hf.injective.comp hji) ⟨ambientHandle x.val,hx⟩
  have he : j ⟨ambientHandle x.val,hx⟩ = x := e.symm_apply_apply x
  have hs : range (f ∘ j) ⊆ range f := by rintro _ ⟨y,rfl⟩; exact mem_range_self _
  exact he ▸ interior_mono hs hJ

theorem retained_interior_away_from_negative
    {Q : LevelTree} {hQ : NoTerminalVertices Q}
    {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)
    (x : I.defining.K) (hx : x ∉ I.defining.positiveFrontier)
    (hneg : x ∉ range I.defining.closedAttaching) :
    ∃ (n : ℕ) (k : Stage I.tree (chunkDepth n)),
      finiteInKR4 I.defining (chunkDepth n) k = x ∧ I.finite n k ∈ interior (range (I.finite n)) := by
  letI := (sourceHost Q hQ).smoothStage.charts
  have hx' : x ∈ offLimit I.infinite := retained_subset_offLimit I.infinite hx
  obtain ⟨n,z,hz⟩ := regular_chunk_cover I ⟨x,hx'⟩
  have hz' : finiteInKR4 I.defining (chunkDepth n) z.val = x := congrArg Subtype.val hz
  have hn : ‖z.val.val.2.val‖ < normalRadius := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.val.val.2.property) ?_
    intro he
    exact hx (hz' ▸ (finite_positive_iff_norm I.infinite (chunkDepth n) z.val).mpr he)
  have hb : ‖z.val.val.1.val‖ < outerRadius (rootKinks I.tree) := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.val.val.1.property) ?_
    intro he
    let a : RootTorus I.tree := ⟨⟨z.val.val.1.val,mem_sphere_zero_iff_norm.mpr he⟩,z.val.val.2⟩
    exact hneg ⟨a,hz'⟩
  exact ⟨n,z.val,hz',stage_germ_image_interior (I.finite n) (I.finite_embedding n)
    (ambient_stage_germ I.infinite z hb hn)⟩

end Poincare4D.R10F.R42
