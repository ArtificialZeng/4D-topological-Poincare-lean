import B2SSurvivorChartLocalScale

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical BigOperators

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

omit [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Pairwise original disjoint open rooms for a finite set of distinct
actual centers. Pair separation is performed in the native carrier. -/
private theorem finite_original_pairwise_rooms {Q G : Set (W U)} (hQ : Q.Finite)
    (hG : IsOpen G) (hQG : Q ⊆ G) :
    ∃ N : Q → Set (W U), (∀ p, IsOpen (N p) ∧ p.1 ∈ N p ∧ N p ⊆ G) ∧
      ∀ p q, p ≠ q → Disjoint (N p) (N q) := by
  let : Finite Q := hQ.to_subtype
  have hpair (p q : Q) : ∃ L R : Set (W U), IsOpen L ∧ IsOpen R ∧ p.1 ∈ L ∧ q.1 ∈ R ∧
      (p ≠ q → Disjoint L R) := by
    by_cases he : p = q
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,mem_univ _,mem_univ _,fun h => (h he).elim⟩
    · obtain ⟨L,R,hL,hR,hp,hq,hd⟩ := t2_separation (Subtype.val_injective.ne he)
      exact ⟨L,R,hL,hR,hp,hq,fun _ => hd⟩
  choose L R hL hR hp hq hd using hpair
  let N : Q → Set (W U) := fun p => G ∩ ⋂ q : Q, L p q ∩ R q p
  refine ⟨N,fun p => ⟨hG.inter (isOpen_iInter_of_finite fun q => (hL p q).inter (hR q p)),
    ⟨hQG p.2,mem_iInter.2 fun q => ⟨hp p q,hq q p⟩⟩,inter_subset_left⟩,?_⟩
  intro p q hpq
  refine (hd p q hpq).mono ?_ ?_
  · exact fun _ hx => (mem_iInter.1 hx.2 q).1
  · exact fun _ hx => (mem_iInter.1 hx.2 p).2

/-- The simultaneous normalized survivor charts and one smooth positive
scalar on the original carrier. -/
structure OriginalSurvivorChartScaleFamily (C : NativePair S) where
  chart : ∀ p : W U, p ∈ Crit S \ {C.p,C.q} → MorseNormalChart fiveModel S.f p
  same_map : ∀ p hp, (chart p hp).χ = (S.chart p hp.1.1 hp.1.2).χ
  same_index : ∀ p hp, (chart p hp).k = (S.chart p hp.1.1 hp.1.2).k
  room : {p : W U // p ∈ Crit S \ {C.p,C.q}} → Set (W U)
  room_open : ∀ p, IsOpen (room p)
  room_contains : ∀ p, p.1 ∈ room p
  room_disjoint : ∀ p q, p ≠ q → Disjoint (room p) (room q)
  room_safe : ∀ p, room p ⊆ originalCancellationRoom D ∩ (S.f ⁻¹' Icc C.a C.b)ᶜ
  image_in : ∀ p hp, (chart p hp).χ '' Metric.closedBall 0 (chart p hp).R ⊆ room ⟨p,hp⟩
  factor : W U → ℝ
  smooth : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ factor
  positive : ∀ x, 0 < factor x
  compact : HasCompactSupport (fun x => factor x - 1)
  support_in : tsupport (fun x => factor x - 1) ⊆
    originalCancellationRoom D ∩ (S.f ⁻¹' Icc C.a C.b)ᶜ
  model : ∀ p hp (y : Fin 5 → ℝ), ‖y‖ < (chart p hp).r₀ →
    let d := chart p hp
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
      (factor (d.χ y) • S.V (d.χ y)) = ModelField.modelField d.k d.r₀ y

/-- All survivors, including the empty case, are normalized by a single
positive scalar. It equals one off the union of finitely many actual
compact changes. Each retained model sees just its own factor. -/
theorem exists_originalSurvivorChartScaleFamily (C : NativePair S)
    (hmark : Disjoint (Crit S \ {C.p,C.q}) (closure D.N)) :
    Nonempty (OriginalSurvivorChartScaleFamily C) := by
  let Q : Set (W U) := Crit S \ {C.p,C.q}
  let G : Set (W U) := originalCancellationRoom D ∩ (S.f ⁻¹' Icc C.a C.b)ᶜ
  have hQ : Q.Finite := S.critical.subset sdiff_subset
  let : Fintype Q := hQ.fintype
  have hG : IsOpen G := (isOpen_interior.sdiff isClosed_closure).inter
    (isClosed_Icc.preimage S.smooth.continuous).isOpen_compl
  have hQG : Q ⊆ G := by
    intro x hx
    have hc := S.critical_interior x hx.1.1 hx.1.2
    have hm := original_surviving_critical_center_outside_closed_strip (C := C) hx
    exact ⟨⟨hc.1,fun hn => Set.disjoint_left.mp hmark hx hn⟩,
      fun h => hm.elim (fun l => l.not_ge h.1) (fun u => u.not_ge h.2)⟩
  obtain ⟨N,hN,hdis⟩ := finite_original_pairwise_rooms hQ hG hQG
  let A (p : Q) : OriginalSurvivorLocalScale p.2.1 (N p) :=
    Classical.choice (exists_originalSurvivorLocalScale p.2.1 (hN p).1 (hN p).2.1)
  let F : W U → ℝ := fun x => ∏ p : Q, (A p).factor x
  let J : Set (W U) := ⋃ p : Q, tsupport (fun x => (A p).factor x - 1)
  have hJ : IsCompact J := isCompact_iUnion fun p => (A p).compact
  have hJG : J ⊆ G := iUnion_subset fun p => (A p).support_in.trans (hN p).2.2
  have h1 (p : Q) {x : W U} (hx : x ∉ tsupport (fun y => (A p).factor y - 1)) :
      (A p).factor x = 1 :=
    sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport
      (f := fun y => (A p).factor y - 1) hx)
  have hFext {x : W U} (hx : x ∉ J) : F x = 1 :=
    Finset.prod_eq_one fun p _ => h1 p (fun h => hx (mem_iUnion.2 ⟨p,h⟩))
  have hFJ : tsupport (fun x => F x-1) ⊆ J := by
    apply closure_minimal _ hJ.isClosed
    intro x hx
    by_contra he
    exact hx (sub_eq_zero.mpr (hFext he))
  have hF p {x : W U} (hx : x ∈ N p) : F x = (A p).factor x := by
    unfold F
    apply Finset.prod_eq_single p
    · intro q _ hqp
      exact h1 q (fun h => Set.disjoint_left.mp (hdis q p hqp) ((A q).support_in h) hx)
    · exact fun hn => (hn (Finset.mem_univ p)).elim
  refine ⟨⟨fun p hp => (A ⟨p,hp⟩).chart, (fun p hp => (A ⟨p,hp⟩).same_map),
    (fun p hp => (A ⟨p,hp⟩).same_index),N,(fun p => (hN p).1),(fun p => (hN p).2.1),hdis,
    (fun p => (hN p).2.2),(fun p hp => (A ⟨p,hp⟩).small_image),F,
    ContMDiff.prod (fun p _ => (A p).smooth),(fun x => Finset.prod_pos (fun p _ => (A p).positive x)),
    hJ.of_isClosed_subset (isClosed_tsupport _) hFJ,hFJ.trans hJG,?_⟩⟩
  intro p hp y hy
  let d := (A ⟨p,hp⟩).chart
  have hyR : ‖y‖ ≤ d.R := by
    change ‖y‖ < d.r₀ at hy
    linarith [d.hr₀R,d.hr₀]
  have hm : d.χ y ∈ N ⟨p,hp⟩ := (A ⟨p,hp⟩).small_image (mem_image_of_mem _ (by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact hyR))
  change mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
    (F (d.χ y) • S.V (d.χ y)) = ModelField.modelField d.k d.r₀ y
  rw [hF ⟨p,hp⟩ hm]
  exact (A ⟨p,hp⟩).model y hy

end Poincare4D.B2S
