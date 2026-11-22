import R10FSphereProtectedR42

/-! The selected meeting makes the possible singular values countable.
The stronger nowhere-density test still needs geometric localization. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign

variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

theorem disk_q_constant (n : ℕ) (x y : ActualBetaDesign.Disk) :
    B.q (B.disk n x) = B.q (B.disk n y) := by
  have hsub : range (B.disk n) ⊆ B.support := fun _ h =>
    Or.inr (mem_iUnion.mpr ⟨n,h⟩)
  let f : ActualBetaDesign.Disk → B.support := fun z => ⟨B.disk n z,hsub (mem_range_self z)⟩
  haveI : PreconnectedSpace ActualBetaDesign.Disk :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  have hf : Continuous f := (B.disk n).continuous.subtype_mk _
  have hxy : f y ∈ connectedComponent (f x) :=
    (isPreconnected_range hf).subset_connectedComponent (mem_range_self _) (mem_range_self _)
  exact (B.q_eq_iff_of_mem_support (f x).2 (f y).2).mpr (componentLabel_eq_iff.mpr hxy)

theorem beta_singular_countable {O : OrderedAssociation T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) : (SingularValues M.B.q).Countable := by
  let a : ActualBetaDesign.Disk := ⟨0,mem_closedBall_self zero_le_one⟩
  let v (j : HoleIndex O.readout) : M.B.Unexplored := Quotient.out (M.gapIndex j)
  letI : Countable (DiskIndex O.readout) := ⟨⟨M.diskIndex.symm,M.diskIndex.symm.injective⟩⟩
  have hc (x : D.Retained) (hx : x ∈ M.B.support) :
      M.B.q x ∈ range (fun n : ℕ => M.B.q (M.B.disk n a)) ∪
        range (fun j : HoleIndex O.readout => M.B.q (v j).val) := by
    rcases hx with h | h
    · obtain ⟨u,hu⟩ := mem_iUnion.mp h
      obtain ⟨j,hj⟩ := M.gapIndex.surjective (ConnectedComponents.mk u)
      have he : M.B.bareGap (v j) = M.B.bareGap u := by
        rw [bareGap_eq_gapFor_mk, bareGap_eq_gapFor_mk, show ConnectedComponents.mk (v j) =
          ConnectedComponents.mk u from (Quotient.out_eq (M.gapIndex j)).trans hj]
      exact Or.inr ⟨j,bareGap_q_constant M.B (v j)
        (subset_closure (mem_connectedComponentIn (v j).2)) (he.symm ▸ hu)⟩
    · obtain ⟨n,z,rfl⟩ := mem_iUnion.mp h
      exact Or.inl ⟨n,disk_q_constant M.B n a z⟩
  have h1 : (range (fun n : ℕ => M.B.q (M.B.disk n a))).Countable := countable_range _
  have h2 : (range (fun j : HoleIndex O.readout => M.B.q (v j).val)).Countable := countable_range _
  apply (h1.union h2).mono
  rintro _ ⟨x,y,hne,hx,hy⟩
  rw [← hx]
  have hxy : M.B.q x = M.B.q y := hx.trans hy.symm
  exact hc x (by by_contra h; exact hne (M.B.singleton_off_support h hxy))

theorem beta_sphere_singular_countable {O : OrderedAssociation T} {Y : Type} [MetricSpace Y]
    (M : MeetingR4 O D Y) (g : BetaInteriorGeometryR4 M.B)
    (s : OnePoint M.B.Interior ≃ₜ DiagramSphere)
    (t : OnePoint (betaTargetInterior M.B) ≃ₜ DiagramSphere) :
    (SingularValues (betaSphereMapR4 M.B s (sphereFromInterior M.B g t))).Countable := by
  let q := betaInteriorOnePoint M.B g
  let W : Set (betaTargetInterior M.B) := Subtype.val ⁻¹' SingularValues M.B.q
  have hW : W.Countable := (beta_singular_countable M).preimage Subtype.val_injective
  apply ((hW.image OnePoint.some).image t).mono
  rintro z ⟨x,y,hne,hx,hy⟩
  change t (q (s.symm x)) = z at hx
  change t (q (s.symm y)) = z at hy
  have he := t.injective (hx.trans hy.symm)
  have hn : s.symm x ≠ s.symm y := fun h => hne (s.symm.injective h)
  generalize hX : s.symm x = p at hx he hn
  generalize hY : s.symm y = p' at he hn
  cases p using OnePoint.rec <;> cases p' using OnePoint.rec
  · exact (hn rfl).elim
  · exact (OnePoint.coe_ne_infty _ he.symm).elim
  · exact (OnePoint.coe_ne_infty _ he).elim
  · rename_i u v
    have huv : M.B.q u.val = M.B.q v.val :=
      congrArg Subtype.val (OnePoint.coe_injective he)
    refine ⟨q (OnePoint.some u),⟨betaInteriorMap M.B g u,?_,rfl⟩,hx⟩
    exact ⟨u.val,v.val,fun h => hn (congrArg OnePoint.some (Subtype.ext h)),rfl,huv.symm⟩

end Poincare4D.R10F.R42
