import I4CHalfCollar

/-! Half `ArcRequest` and smooth `.half s` `k = 1` subtracted site (`I4CHalfArc`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem exists_half_arcRequest_of_joined {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} {a b : frontierSide s X} (haO : a.val ∈ O) (hbO : b.val ∈ O)
    (hne : a.val ≠ b.val) (hjoin : JoinedIn (X ∩ sideSet U s ∩ O) a.val b.val) :
    ∃ A : H1I2.ArcRequest {x | N.ρ x ≤ N.c},
      A.placement = .half s ∧ A.support = O ∧ A.source = a.val ∧ A.target = b.val := by
  obtain ⟨pa, γa, hpa, hγa_all, hγa_gt⟩ := exists_inward_side_collar_path N hO a.property.1 a.property.2 haO
  obtain ⟨pb, γb, hpb, hγb_all, hγb_gt⟩ := exists_inward_side_collar_path N hO b.property.1 b.property.2 hbO
  have hjoin_pa : JoinedIn (X ∩ sideSet U s ∩ O) pa a.val :=
    ⟨γa.symm, fun t => ⟨⟨(hγa_all _).1, (hγa_all _).2.1⟩, (hγa_all _).2.2⟩⟩
  have hjoin_pb : JoinedIn (X ∩ sideSet U s ∩ O) b.val pb :=
    ⟨γb, fun t => ⟨⟨(hγb_all _).1, (hγb_all _).2.1⟩, (hγb_all _).2.2⟩⟩
  obtain ⟨γmid0, hγmid0⟩ := hjoin_pa.trans (hjoin.trans hjoin_pb)
  obtain ⟨γmid, hγmid⟩ := push_side_path_into_interiorX N hO hpa hpb γmid0 (range_subset_iff.mpr hγmid0)
  let γ := (γa.trans γmid).trans γb.symm
  have hγ_S : range γ ⊆ sideSet U s := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr fun t => (hγa_all t).2.1)
      (hγmid.trans (inter_subset_left.trans inter_subset_right))) (range_subset_iff.mpr fun t => (hγb_all t).2.1)
  have hγ_O : range γ ⊆ O := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr fun t => (hγa_all t).2.2)
      (hγmid.trans inter_subset_right)) (range_subset_iff.mpr fun t => (hγb_all t).2.2)
  have hγ_out : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ∉ ({x | N.ρ x ≤ N.c} : Set (W U)) := fun t ht0 ht1 => by
    suffices h : γ t ∈ interior X by
      rw [neat_interior_eq N] at h; exact not_le.mpr (show N.c < N.ρ (γ t) from h)
    change ((γa.trans γmid).trans γb.symm) t ∈ interior X
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · apply hγa_gt; intro hz
        have : (2 : ℝ) * ((2 : ℝ) * (t : ℝ)) = 0 := congrArg Subtype.val hz
        exact ht0 (Subtype.ext (show (t : ℝ) = 0 by linarith))
      · exact (hγmid (mem_range_self _)).1.1
    · apply hγb_gt; intro hz
      have : 1 - (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val hz
      exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith))
  exact ⟨{
    placement := .half s
    not_mixed := fun _ => by simp
    support := O
    open_support := hO
    source := a.val
    target := b.val
    distinct := hne
    path := γ
    in_support := hγ_O
    in_stratum := hγ_S
    source_frontier := by rw [neat_frontier_le_eq N]; exact a.property.1
    target_frontier := by rw [neat_frontier_le_eq N]; exact b.property.1
    outside := hγ_out }, rfl, rfl, rfl, rfl⟩

theorem singleHalfOneSite_of_arcRequest {X : Set (W U)} (N : NeatFrontier U X) {s : Side}
    (A : H1I2.ArcRequest {x | N.ρ x ≤ N.c}) (hpA : A.placement = .half s) :
    ∃ S : HandleSiteR2 X N .subtract, S.k = 1 ∧ S.placement = .half s ∧ S.disk ⊆ A.support ∧
      ∃ (haF : A.source ∈ frontierSide s X) (hbF : A.target ∈ frontierSide s X),
        Joined (⟨A.source, Or.inl haF⟩ : (frontierSide s X ∪ S.disk : Set (W U))) ⟨A.target, Or.inl hbF⟩ := by
  obtain ⟨S0, hk1, hpl, hdisk, hends⟩ := H1I2.arcSiteLeaf_holds {x | N.ρ x ≤ N.c} (negNeat N) A
  let S := handleSiteFromComplement S0
  have hS_pl : S.placement = .half s := hpl.trans hpA
  have hS_k : S.k = 1 := hk1
  have hsrc : A.source ∈ S.core '' attachArc S.placement S.k := by
    rw [show S.core '' attachArc S.placement S.k = {A.source, A.target} from hends]; simp
  have htgt : A.target ∈ S.core '' attachArc S.placement S.k := by
    rw [show S.core '' attachArc S.placement S.k = {A.source, A.target} from hends]; simp
  obtain ⟨u, hu, hfu⟩ := hsrc; obtain ⟨v, hv, hfv⟩ := htgt
  have hdom : coreDom S.placement S.k = closedBall (0 : Disk S.k) 1 := by rw [hS_pl]; rfl
  have hatt_eq : attachArc S.placement S.k = sphere (0 : Disk S.k) 1 := by rw [hS_pl]; rfl
  have hstr : S.disk ⊆ sideSet U s := by
    have h := S.in_stratum; unfold HandleSiteR2.disk; rw [hS_pl] at h ⊢; exact h
  have haS : A.source ∈ sideSet U s := hstr ⟨u, hdom.symm ▸ sphere_subset_closedBall (hatt_eq ▸ hu), hfu⟩
  have hbS : A.target ∈ sideSet U s := hstr ⟨v, hdom.symm ▸ sphere_subset_closedBall (hatt_eq ▸ hv), hfv⟩
  let seg (t : unitInterval) : Disk S.k := (1 - (t : ℝ)) • u + (t : ℝ) • v
  have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
    convex_closedBall 0 1 (sphere_subset_closedBall (hatt_eq ▸ hu)) (sphere_subset_closedBall (hatt_eq ▸ hv))
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  refine ⟨S, hS_k, hS_pl, hdisk, ⟨(neat_frontier_le_eq N).symm ▸ A.source_frontier, haS⟩,
    ⟨(neat_frontier_le_eq N).symm ▸ A.target_frontier, hbS⟩,
    ⟨⟨⟨fun t => ⟨S.core (seg t), Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩⟩,
      (S.smooth.continuous.comp (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))).subtype_mk _⟩,
      Subtype.ext (by simp [seg, hfu]), Subtype.ext (by simp [seg, hfv])⟩⟩⟩

end Poincare4D.H1.Handle.I4C
