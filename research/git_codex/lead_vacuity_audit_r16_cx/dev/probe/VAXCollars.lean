import VAXRimChart
import VAXPinned

noncomputable section
set_option autoImplicit false

namespace Poincare4D.VAX
open Set
open scoped Manifold
open Thm51Rows34 Thm51Rows34.R2
open PlacementContractR3 Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex)

theorem torus_not_everywhere_regular {Q : LevelTree} {m d : ℕ} (hd : d ≤ m)
    (a : PortIndex Q d) (A : OrientedCharts FourSpace (Handle Q))
    (F : ImmersedSurface (identityAmbient A)
      ((rootIn Q m).comp (distinguishedTorus Q m d hd a.1 a.2))) :
    F.source.regular ≠ univ := by
  intro heq
  obtain ⟨p,hp⟩ := torus_has_no_chart_at_rim Q d a
  have hreg := F.image_regular p (heq.symm ▸ mem_univ p)
  change (rootIn Q m (distinguishedTorus Q m d hd a.1 a.2 p)) ∈ A.regular at hreg
  exact hp (A.chart _).symm (A.mem_source _ hreg)

/-- The obstruction holds for every Euclidean chart of the full handle.
The rounded finite-stage half-space atlas still has a chart at the same point. -/
theorem finite_halfspace_chart_at_torus_rim {Q : LevelTree} {m d : ℕ} (hd : d ≤ m)
    (a : PortIndex Q d) (S : SmoothStage Q m) :
    ∃ p : S1 × S1,
      (∀ c : OpenPartialHomeomorph FourSpace (Handle Q),
        rootIn Q m (distinguishedTorus Q m d hd a.1 a.2 p) ∉ c.target) ∧
      ∃ c : OpenPartialHomeomorph (Stage Q m) (EuclideanHalfSpace 4),
        distinguishedTorus Q m d hd a.1 a.2 p ∈ c.source := by
  obtain ⟨p,hp⟩ := torus_has_no_chart_at_rim Q d a
  letI := S.charts
  let x := distinguishedTorus Q m d hd a.1 a.2 p
  exact ⟨p,hp,chartAt (EuclideanHalfSpace 4) x,mem_chart_source _ _⟩

theorem immersedCleanCollar_isEmpty {Q T : LevelTree} (S : SmoothStage Q 3)
    (I : InternalTower Q 3 T 3) (h : Nonempty (PortIndex Q 3)) :
    IsEmpty (ImmersedCleanCollar S I) := by
  obtain ⟨a⟩ := h
  exact ⟨fun C => torus_not_everywhere_regular le_rfl a C.charts
    (C.torus_immersion a) (C.torus_regular a)⟩

theorem portCollar_isEmpty {Q Q' T' : LevelTree} (S' : SmoothStage Q' 3)
    (I' : InternalTower Q' 3 T' 3) (p : PortIndex Q 3 → PortIndex Q' 3)
    (h : Nonempty (PortIndex Q 3)) :
    IsEmpty (PortCollar S' I' Q p) := by
  obtain ⟨a⟩ := h
  exact ⟨fun C => torus_not_everywhere_regular le_rfl (p a) C.charts
    (C.torus_immersion a) (C.torus_regular a)⟩

private theorem vertex_nonempty (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    ∀ d, d ≤ m → Nonempty (Vertex Q d) := by
  intro d
  induction d with
  | zero => exact fun _ => ⟨rootVertex Q⟩
  | succ d ih =>
      intro hd
      have hd' := (Nat.le_succ d).trans hd
      obtain ⟨v⟩ := ih hd'
      exact ⟨(Q.children d).symm ⟨v,⟨0,h d hd' v⟩⟩⟩

theorem port_nonempty (Q : LevelTree) (m : ℕ) (h : LowNonterminal Q m) :
    Nonempty (PortIndex Q m) := by
  obtain ⟨v⟩ := vertex_nonempty Q m h m le_rfl
  exact ⟨⟨v,⟨0,h m le_rfl v⟩⟩⟩

theorem collarChain_isEmpty {Q : LevelTree} (G : GeometricTower Q 3) (w : ℕ) :
    IsEmpty (CollarChain G w) :=
  ⟨fun C => (immersedCleanCollar_isEmpty _ _ (port_nonempty Q 3 (lowNonterminal G))).false
    C.first_collar⟩

theorem not_cleanCollarStrong : ¬ cleanCollarStrong := by
  intro h
  let Q := SmoothStageLead.unaryTree
  let G := pinnedTower Q 3 (unary_low 3)
  obtain ⟨R,_,_,_,⟨C⟩⟩ := h Q G (pinnedTower_pin Q 3 (unary_low 3))
  exact (immersedCleanCollar_isEmpty _ _ (port_nonempty Q 3 (lowNonterminal G))).false C

theorem not_cleanCollarTargetR2 : ¬ Thm51Rows34.R2.cleanCollarTarget := by
  intro h
  let Q := SmoothStageLead.unaryTree
  let G := pinnedTower Q 3 (unary_low 3)
  obtain ⟨T,G',I,_,_,_,_,_,⟨C⟩⟩ := h Q G (pinnedTower_pin Q 3 (unary_low 3))
  exact (immersedCleanCollar_isEmpty _ _ (port_nonempty Q 3 (lowNonterminal G))).false C

theorem not_collarChainTarget : ¬ collarChainTarget := by
  intro h
  let Q := SmoothStageLead.unaryTree
  let G := pinnedTower Q 3 (unary_low 3)
  obtain ⟨C⟩ := h Q G (pinnedTower_pin Q 3 (unary_low 3)) 0
  exact (collarChain_isEmpty G 0).false C

theorem vacuous_collarChainStep : collarChainStepTarget := by
  intro Q G _ w h
  obtain ⟨C⟩ := h
  exact ((collarChain_isEmpty G w).false C).elim

theorem vacuous_triangularStage : triangularStageTarget := by
  intro Q G _ G₃ C
  exact ((collarChain_isEmpty G₃.tower (collarCount Q)).false C).elim

end Poincare4D.VAX
