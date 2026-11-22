import ActualFirstSuccessorSpineReduction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)

section Gluing
variable {W G X : Type} [TopologicalSpace W] [TopologicalSpace G] [TopologicalSpace X]

/-- The elementary finite marked-point extension problem on the graph arm. -/
def GraphTipHEP (mark : C(W,G)) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] (g : C(G,Y)) (H : C(I × W,Y)),
    (∀ w, H (0,w) = g (mark w)) →
      ∃ E : C(I × G,Y), (∀ x, E (0,x) = g x) ∧ ∀ u w, E (u,mark w) = H (u,w)

variable (p : C(W,G)) (q : W → X)

private def descAdj {Y : Type} [TopologicalSpace Y] (g : C(G,Y)) (h : C(X,Y))
    (he : ∀ w, g (p w) = h (q w)) : C(AdjunctionSpace p q,Y) :=
  ⟨Quot.lift (Sum.elim g h) (by
    rintro _ _ ⟨w,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact he w
    · exact (he w).symm),
    continuous_adjunction_lift _ _ _ (g.continuous.sumElim h.continuous)⟩

private def graphCell : C(G,AdjunctionSpace p q) :=
  ⟨adjunctionCell p q,continuous_adjunctionCell p q⟩

private def coreCell : C(X,AdjunctionSpace p q) :=
  ⟨adjunctionLower (i := p) q,continuous_adjunctionLower p q⟩

private def wedgeCollapse : C(AdjunctionSpace p q,AdjunctionSpace p (fun _ => ())) :=
  descAdj p q (graphCell p (fun _ => ())) (ContinuousMap.const _ (coreCell p (fun _ => ()) ()))
    (adjunction_coherence p (fun _ => ()))

/-- A single graph-arm HEP supplies the actual collapse equivalence. Its
inverse and both homotopies descend the very same extension. -/
private theorem wedgeCollapse_equiv (hq : Continuous q) (hep : GraphTipHEP p) (hX : ContractibleSpace X) :
    ∃ e : AdjunctionSpace p q ≃ₕ AdjunctionSpace p (fun _ => ()),
      e.toFun = wedgeCollapse p q := by
  let _ := hX
  obtain ⟨x₀,⟨H⟩⟩ := id_nullhomotopic X
  have htrack : ∀ w, (coreCell p q) (H (0,q w)) = graphCell p q (p w) := by
    intro w
    rw [H.apply_zero]
    exact (adjunction_coherence p q w).symm
  have hH : Continuous (fun a : I × W => coreCell p q (H (a.1,q a.2))) := by
    exact (coreCell p q).continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (hq.comp continuous_snd)))
  obtain ⟨E,hzero,hmark⟩ := hep (graphCell p q)
    ⟨fun a => coreCell p q (H (a.1,q a.2)),hH⟩ htrack
  let F : C(G,AdjunctionSpace p q) := E.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩
  have hf : ∀ w, F (p w) = coreCell p q x₀ := by
    intro w
    change E (1,p w) = _
    rw [hmark]
    change coreCell p q (H (1,q w)) = coreCell p q x₀
    rw [H.apply_one]
    rfl
  let R : C(AdjunctionSpace p (fun _ => ()),AdjunctionSpace p q) :=
    descAdj p (fun _ => ()) F (ContinuousMap.const _ (coreCell p q x₀)) hf
  let hActual := ParametricAdjunction.desc p q E (((coreCell p q).comp H.toContinuousMap))
    (fun u w => hmark u w)
  let hCollapsed := ParametricAdjunction.desc p (fun _ : W => ())
    ((wedgeCollapse p q).comp E)
    (ContinuousMap.const _ (coreCell p (fun _ => ()) ())) (fun u w => by
      change wedgeCollapse p q (E (u,p w)) = _
      rw [hmark]
      rfl)
  have hActual₀ : ∀ x, hActual (0,x) = x := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · exact hzero x
      · exact congrArg (coreCell p q) (H.apply_zero x)
  have hActual₁ : ∀ x, hActual (1,x) = R (wedgeCollapse p q x) := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · rfl
      · exact congrArg (coreCell p q) (H.apply_one x)
  have hCollapsed₀ : ∀ x, hCollapsed (0,x) = x := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · exact congrArg (wedgeCollapse p q) (hzero x)
      · cases x
        rfl
  have hCollapsed₁ : ∀ x, hCollapsed (1,x) = wedgeCollapse p q (R x) := by
    intro x
    induction x using Quot.ind with
    | mk x =>
      rcases x with x | x
      · rfl
      · cases x
        rfl
  let HA : (ContinuousMap.id (AdjunctionSpace p q)).Homotopy (R.comp (wedgeCollapse p q)) :=
    ⟨hActual,hActual₀,hActual₁⟩
  let HB : (ContinuousMap.id (AdjunctionSpace p (fun _ => ()))).Homotopy
      ((wedgeCollapse p q).comp R) := ⟨hCollapsed,hCollapsed₀,hCollapsed₁⟩
  exact ⟨⟨wedgeCollapse p q,R,⟨HA.symm⟩,⟨HB.symm⟩⟩,rfl⟩

end Gluing

variable (T : LevelTree) (v : Vertex T 6)

theorem firstAxisCoreCollapse_of_tipHEP (h : GraphTipHEP (innerGraphTip T v)) :
    ∃ e : FirstGraphAdjunction T v ≃ₕ FirstAxisWedge T v, e.toFun = firstAxisCoreCollapse T v :=
  wedgeCollapse_equiv (innerGraphTip T v) (firstConnectingTreeTip T v) continuous_of_discreteTopology h
    (firstConnectingTree_contractible T v)

theorem firstCenterCoreCollapse_of_tipHEP (h : GraphTipHEP (firstCenterGraphTip T v)) :
    ∃ e : FirstFilledGraphAdjunction T v ≃ₕ FirstCenterWedge T v, e.toFun = firstCenterCoreCollapse T v :=
  wedgeCollapse_equiv (firstCenterGraphTip T v) (firstFilledParentCore T v) continuous_of_discreteTopology h
    (firstFilledParent_contractible T v)

end Poincare4D.ActualMitosis
