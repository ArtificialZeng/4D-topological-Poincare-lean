import R3CInhabit

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 450000
open Set Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R31
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (BlockPin)
open FiniteBranchingPlumbingTower (LevelTree)
open Row34R3 (CollarChain RestrictedTower TriangularStage collarCount)
open Row4Design (Reembedding diffInclusion)

/-- Every cumulative stage, including the last, has the agreement of all
three protected spines. This uses the literal composition equations. -/
theorem chain_stage_agrees {Q : LevelTree} {G : GeometricTower Q 3} {w : ℕ}
    (C : CollarChain G w) (j : Fin (w+1)) :
    (C.stage j).AgreesUpTo 2 (by decide) (by decide) := by
  induction j using Fin.induction with
  | zero => exact C.first_agrees
  | succ j ih =>
    intro i hi
    have H := ih i hi
    have J := C.step_agrees j i hi
    unfold InternalTower.Agreement at H J ⊢
    have hc : (C.stage j.succ).into.into =
        (C.stage j.castSucc).into.into.comp (C.step j).into :=
      ContinuousMap.ext (C.step_comp j)
    rw [hc]
    change (fun x => (C.stage j.castSucc).into.into ((C.step j).into x)) '' _ = _
    rw [← image_image,J,H]

/-- The stage-four carrier of the chosen inner tower already contains every
one of the required spine pieces, read as subsets of the stage-five host. -/
theorem chain_embedded_spine {Q : LevelTree} {G : GeometricTower Q 4}
    (G₃ : RestrictedTower (m := 3) G) {w : ℕ} (C : CollarChain G₃.tower w)
    (j : Fin (w+1)) (i : ℕ) (hi : i ≤ 2) :
    lowerSpine G.spines ⟨i,by omega⟩ ⊆ stageMap Q (Nat.le_succ 3) '' range (C.stage j).into.into := by
  have H := chain_stage_agrees C j i hi
  unfold InternalTower.Agreement at H
  have hR := stageMap_lowerSpine (Nat.le_succ 3) G.spines (⟨i,by omega⟩ : Fin 4)
  rw [← G₃.spines_eq,← H] at hR
  rw [← hR]
  exact image_mono (image_subset_range _ _)

/-- Regular-neighbourhood carrier and the remaining two fundamental-group
reads on the fixed last tower. The protected-spine fields are derived. -/
structure TriangularNeighbourhood {Q : LevelTree} {G : GeometricTower Q 4}
    (G₃ : RestrictedTower (m := 3) G) (C : CollarChain G₃.tower (collarCount Q)) where
  carrier : Set (Stage Q 4)
  compact : IsCompact carrier
  charts : ChartedSpace (EuclideanHalfSpace 4) ↥carrier
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ ↥carrier
  smooth : letI := charts; letI := G.smoothStage.charts
    SmoothEmbedding4 (Subtype.val : ↥carrier → Stage Q 4)
  inner_mem : stageMap Q (Nat.le_succ 3) '' range (C.stage (Fin.last _)).into.into ⊆ carrier
  null : ∀ (x : Stage Q 4) (γ : Path x x), range γ ⊆ carrier → γ.Homotopic (Path.refl x)
  outside_connected : PathConnectedSpace
    ↥(carrier \ (stageMap Q (Nat.le_succ 3) '' range (C.stage (Fin.last _)).into.into))
  outside_bijective : ∀ x, Function.Bijective (FundamentalGroup.map (diffInclusion carrier
    (chain_embedded_spine G₃ C (Fin.last _) 0 (by decide))) x)
  upper_null : ∀ (x : ↥(carrier \ lowerSpine G.spines 0)) (γ : Path x x),
    (∀ t, (γ t).val ∈ stageMap Q (Nat.le_succ 3) ''
      ((C.stage (Fin.last _)).into.into '' upperPart (C.stage (Fin.last _)).tree 3)) →
        γ.Homotopic (Path.refl x)

def TriangularNeighbourhood.toTriangularStage {Q : LevelTree} {G : GeometricTower Q 4}
    {G₃ : RestrictedTower (m := 3) G} {C : CollarChain G₃.tower (collarCount Q)}
    (V : TriangularNeighbourhood G₃ C) : TriangularStage G G₃ where
  carrier := V.carrier
  compact := V.compact
  charts := V.charts
  manifold := V.manifold
  smooth := V.smooth
  spine_mem := (chain_embedded_spine G₃ C (Fin.last _) 2 (by decide)).trans V.inner_mem
  null := V.null
  inner := C.stage (Fin.last _)
  inner_agrees := chain_stage_agrees C (Fin.last _)
  inner_mem := V.inner_mem
  core_mem := chain_embedded_spine G₃ C (Fin.last _) 0 (by decide)
  outside_connected := V.outside_connected
  outside_bijective := V.outside_bijective
  upper_null := V.upper_null

def triangularNeighbourhoodTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G →
    ∀ (G₃ : RestrictedTower (m := 3) G) (C : CollarChain G₃.tower (collarCount Q)),
      Nonempty (TriangularNeighbourhood G₃ C)

theorem triangularStageTarget_of_neighbourhood (h : triangularNeighbourhoodTarget) :
    Row34R3.triangularStageTarget := by
  intro Q G pin G₃ C
  obtain ⟨V⟩ := h Q G pin G₃ C
  exact ⟨V.toTriangularStage,rfl⟩

end Poincare4D.Row34R31
