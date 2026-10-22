import CompactTwoBranchExclusion

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.OriginalRawGenericWhitneyFilling
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualDoublePointNormalForm
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual finite swap-orbit representatives, genuine C3 simultaneous normal
forms, disjoint target neighbourhoods, and compact exclusion of every third
sheet. All of this is constructed for the SAME input map. -/
theorem finite_isolated_double_point_packet (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (hS : IsCompact S)
    (hi : ∀ z∈S, JFour.IsInteriorPoint (d z)) (ht : NativeSelfTransverse d S)
    (hn : selfTriples d S=∅) (hp : (selfPairs d S).Finite)
    (hswap : ActualPairInvolution d S) (himages : (doublePointImages d S).Finite) :
    Nonempty (IsolatedDoublePointPacket d S) := by
  obtain ⟨τ,R,hτ,hτne,hτswap,hRfin,hRorbit,hRmatch,hRinj,hRimage⟩ :=
    choose_actual_pair_representatives d S hn hp hswap
  let nf : ∀ i : R, DoublePointNormalForm d d i.val.val.1 i.val.val.2 (d i.val.val.1) :=
    fun i=>Classical.choice (normal_form_of_actual_self_pair d hd S hi ht i.val.val i.val.property)
  obtain ⟨U,hU,hUdisjoint⟩ := himages.t2_separation
  have hloc : ∀ i : R, ∃ (V : Set X) (L Q : Set ℂ),
      IsOpen V ∧ d i.val.val.1∈V ∧ V⊆U (d i.val.val.1) ∧ V⊆(nf i).chart.source ∧
      IsOpen L ∧ IsOpen Q ∧ i.val.val.1∈L ∧ i.val.val.2∈Q ∧ Disjoint L Q ∧
      MapsTo d L V ∧ MapsTo d Q V ∧
      (∀ z∈L, z-i.val.val.1∈ball (0 : ℂ) (nf i).radius) ∧
      (∀ z∈Q, z-i.val.val.2∈ball (0 : ℂ) (nf i).radius) ∧
      (∀ z∈L, (nf i).chart (d z)=(z-i.val.val.1,0)) ∧
      (∀ z∈Q, (nf i).chart (d z)=(0,z-i.val.val.2)) ∧
      ∀ z∈S, d z∈V ↔ z∈L ∨ z∈Q := by
    intro i
    exact compact_two_branch_exclusion d hd.continuous S hS hn i.val.val i.val.property (nf i)
      (U (d i.val.val.1)) (hU _).2 (hU _).1
  choose V L Q hVo hVc hVU hVchart hLo hQo hLc hQc hLQ hLT hQT hLd hQd hLa hQa hnohidden using hloc
  have hselected : ∀ i : R, d i.val.val.1∈doublePointImages d S := by
    intro i
    rw [←hRimage]
    exact mem_range_self i
  have hVpair : Pairwise (fun i j : R=>Disjoint (V i) (V j)) := by
    intro i j hij
    exact (hUdisjoint (hselected i) (hselected j) (hRinj.ne hij)).mono (hVU i) (hVU j)
  have hVisolate : ∀ i : R, V i∩doublePointImages d S={d i.val.val.1} := by
    intro i
    ext q
    constructor
    · rintro ⟨hqV,hqI⟩
      have hqR : q∈range (fun j : R=>d j.val.val.1) := by
        rw [hRimage]
        exact hqI
      obtain ⟨j,rfl⟩ := hqR
      by_cases hji : j=i
      · subst j
        exact mem_singleton _
      · exact False.elim (Set.disjoint_left.mp (hVpair (Ne.symm hji)) hqV (hVc j))
    · intro hq
      rw [mem_singleton_iff] at hq
      subst q
      exact ⟨hVc i,hselected i⟩
  exact ⟨{
    mate := τ
    mate_involutive := hτ
    mate_ne := hτne
    mate_swap := hτswap
    representatives := R
    representatives_finite := hRfin
    representative_orbits := hRorbit
    matching_bijective := hRmatch
    image_injective := hRinj
    image_range := hRimage
    normal_form := nf
    target := V
    target_open := hVo
    target_center := hVc
    target_chart := hVchart
    target_pairwise := hVpair
    target_isolates := hVisolate
    source_left := L
    source_right := Q
    source_left_open := hLo
    source_right_open := hQo
    source_left_center := hLc
    source_right_center := hQc
    source_disjoint := hLQ
    source_left_target := hLT
    source_right_target := hQT
    source_left_domain := hLd
    source_right_domain := hQd
    source_left_axis := hLa
    source_right_axis := hQa
    no_hidden_sheet := hnohidden
  }⟩

end Poincare4D.OriginalRawGenericWhitneyFilling
