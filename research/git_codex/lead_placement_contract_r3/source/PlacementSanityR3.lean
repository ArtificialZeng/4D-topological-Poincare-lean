import PlacementProjectionR3
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower GlobalSelfPlumbing ThreadingContract
variable {Q : LevelTree} {G : GeometricTower Q 5}

theorem SourcePlacement.retained_interior (S : SourcePlacement G) (x : S.defining.Retained) :
    S.intoTower x.val ∈ interior (range S.intoTower) := by
  classical
  by_contra hi
  have hf : S.intoTower x.val ∈ frontier (range S.intoTower) := by
    rw [frontier,S.closedEmbedding.isClosed_range.closure_eq]
    exact ⟨mem_range_self _,hi⟩
  rw [S.stage_frontier] at hf
  obtain ⟨z,hz,he⟩ := hf
  exact x.property (S.embedding.injective he ▸ hz)

theorem SourcePlacement.root_not_stage_frontier (S : SourcePlacement G)
    (a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) :
    S.intoTower (S.defining.openAttaching a) ∉ frontier (range S.intoTower) := by
  intro hf
  exact hf.2 (S.retained_interior ⟨_,S.geometry.attaching_mem a⟩)

theorem SourcePlacement.no_finiteStage_retained (S : SourcePlacement G) (T : LevelTree) (m : ℕ)
    (e : Stage T m ≃ₜ S.defining.Retained) : False :=
  S.retained_not_compact (e.compactSpace)

theorem SourcePlacement.no_surjective_K_map (S : SourcePlacement G) : ¬ Function.Surjective S.intoTower := by
  intro hs
  have hp : S.defining.q S.geometry.endPoint.val ∈ S.defining.positiveFrontier :=
    ⟨S.geometry.endPoint.val,Or.inr S.geometry.endPoint.property,rfl⟩
  have hf : S.intoTower (S.defining.q S.geometry.endPoint.val) ∈ frontier (range S.intoTower) := by
    rw [S.stage_frontier]
    exact ⟨_,hp,rfl⟩
  rw [hs.range_eq,frontier_univ] at hf
  exact hf

/-- The old root-frontier and compact identity substitutions fail. -/
example (S : SourcePlacement G) (_a : OpenTorus (CoreCassonTarget.rootKinks S.tree)) : True := by
  fail_if_success
    have _hf : S.intoTower (S.defining.openAttaching _a) ∈ frontier (range S.intoTower) := by
      rw [S.stage_frontier]
      exact Or.inr ⟨_a,rfl⟩
  trivial

/-- The revision-2 extra-boundary-contact counterexample is excluded in the input. -/
theorem AdmissibleCollar.no_extra_boundary_contact {cut : ℝ} (C : AdmissibleCollar Q cut) :
    ¬ ∃ z, C.closedFrame z ∈ physicalBoundary Q 5 ∧ C.closedFrame z ∉ range (rootMark Q 5) := by
  rintro ⟨z,hz,hn⟩
  exact hn (C.boundary_contact z hz)

/-- The same necessary condition follows independently from any lift. -/
theorem CollarLift.lift_boundary_condition {cut : ℝ} {C : AdmissibleCollar Q cut}
    {S : SourcePlacement G} (L : CollarLift C S) (z : ClosedCollar Q C.closedCut)
    (hz : C.closedFrame z ∈ physicalBoundary Q 5) : C.closedFrame z ∈ range (rootMark Q 5) := by
  have hm : C.closedFrame z ∈ range S.intoTower ∩ physicalBoundary Q 5 :=
    ⟨⟨L.closedCollar z,L.closed_eq z⟩,hz⟩
  rwa [S.boundary_meet] at hm

/-- Every selected retained chart has a certified finite-stage provenance. -/
theorem RetainedGeometry.chart_has_finite_origin {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometry D) (r : OpenPartialHomeomorph D.Retained (EuclideanHalfSpace 4))
    (hr : r ∈ R.charts.atlas) : ∃ n c, r = (R.finiteCharts n c).symm := by
  rw [R.atlas_eq] at hr
  obtain ⟨n,c,hc⟩ := mem_iUnion.mp hr
  exact ⟨n,c,hc.symm⟩

theorem RetainedGeometry.finite_chart_agrees {T : LevelTree} {D : SBDefiningData T}
    (R : RetainedGeometry D) (n : ℕ) (c : D.FiniteChart n) (p : EuclideanHalfSpace 4)
    (hp : p ∈ c.val.target) (hm : D.stableFinitePoint n (c.val.symm p)) :
    (R.finiteCharts n c p).val = D.finitePoint n (c.val.symm p) :=
  R.value_eq n c p (by rw [R.source_eq]; exact ⟨hp,hm⟩)

theorem terminal_root_rejected (h : Q.kinkCount 0 (rootVertex Q) = 0) :
    ¬ Nonempty (GeometricTower Q 5) := by
  rintro ⟨G⟩
  have hn := G.nonterminal (⟨0,by decide⟩ : Fin 6) (rootVertex Q)
  change 0 < Q.kinkCount 0 (rootVertex Q) at hn
  rw [h] at hn
  exact (lt_irrefl 0) hn

example : True := by
  fail_if_success
    have _S : SourcePlacement G := {tree := Q,intoTower := ContinuousMap.id (Stage Q 5)}
  trivial
/-- Actual field instantiation with the corrected supplier. -/
example (T : LevelTree) (m : ℕ)
    (h : ∀ d : Fin (m+1), ∀ v, 0 < T.kinkCount d.val v)
    (sp : Spines T m) (sm : SmoothStage T m) : GeometricTower T m :=
  {nonterminal := h,calibration := correctedCalibration,spines := sp,smoothStage := sm}

example {T : LevelTree} (D : SBDefiningData T) : SBDefiningData T :=
  {D with calibration := correctedCalibration}
end Poincare4D.PlacementContractR3
