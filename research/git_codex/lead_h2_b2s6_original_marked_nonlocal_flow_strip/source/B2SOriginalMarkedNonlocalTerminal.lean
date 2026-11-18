import B2SOriginalNonlocalRank

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => (𝓡 1)
local notation "IC" => (ModelWithCorners.prod IR IS)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε lo hi : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F) {C : OriginalOldStrip F lo hi}
  (N : NativeBornTubeFlow F C.K)

local notation "hStart" => S.f p+(-R/2)
local notation "L" => bornOldExitTime B ε (-R/2)
local notation "T" => hStart-lo

def originalNonlocalJoined (q : ℝ × Circle) : W U :=
  if q.1 ≤ L then bornFlowCylinder G ε q else originalNonlocalCylinder G N (q.1-L,q.2)

omit [T2Space P] in
theorem originalNonlocalJoined_before {t : ℝ} (ht : t ≤ L) (z : Circle) :
    originalNonlocalJoined G N (t,z) = bornFlowCylinder G ε (t,z) := ite_eq_left ht

omit [T2Space P] in
theorem originalNonlocalJoined_after {s : ℝ} (hs : 0 ≤ s) (z : Circle) :
    originalNonlocalJoined G N (L+s,z) = originalNonlocalCylinder G N (s,z) := by
  rcases hs.eq_or_lt with h | h
  · rw [← h,add_zero,originalNonlocalJoined_before G N le_rfl,originalNonlocalCylinder_zero G N]
    rfl
  · have hne : ¬ L+s ≤ L := by linarith
    change (if L+s ≤ L then _ else _) = _
    rw [ite_eq_right hne,add_sub_cancel_left]

theorem originalNonlocalJoined_smooth (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀) : ContMDiff IC nativeModel ∞ (originalNonlocalJoined G N) := by
  obtain ⟨η,hη,hgerm⟩ := originalNonlocal_incoming_germ G N A H hR hε hr
  intro q
  by_cases hqL : q.1 ≤ L
  · have hoop : IsOpen {v : ℝ × Circle | v.1 < L+η} := isOpen_lt continuous_fst continuous_const
    have hn : q ∈ {v : ℝ × Circle | v.1 < L+η} := by change q.1 < L+η; linarith
    apply ((bornFlowCylinder_smooth G hε hr) q).congr_of_eventuallyEq
    filter_upwards [hoop.mem_nhds hn] with v hv
    rcases v with ⟨t,z⟩
    by_cases ht : t ≤ L
    · exact originalNonlocalJoined_before G N ht z
    · have hw : t-L ∈ Ioo (-η) η := by
        change t < L+η at hv
        exact ⟨by linarith [lt_of_not_ge ht],by linarith⟩
      have he := hgerm (t-L) hw z
      rw [show L+(t-L)=t by ring] at he
      exact (show originalNonlocalJoined G N (t,z) =
        originalNonlocalCylinder G N (t-L,z) from ite_eq_right ht).trans he
  · let shift : ℝ × Circle → ℝ × Circle := fun z => (z.1-L,z.2)
    have hshift : ContMDiff IC IC ∞ shift := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    apply ((originalNonlocalCylinder_smooth G N hε hr).comp hshift q).congr_of_eventuallyEq
    have hopen : IsOpen {v : ℝ × Circle | L < v.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (lt_of_not_ge hqL)] with v hv
    exact ite_eq_right (not_le_of_gt hv)

theorem originalNonlocalJoined_height (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    {t : ℝ} (ht : t ∈ Icc 0 (L+T)) (z : Circle) :
    B.f (originalNonlocalJoined G N (t,z)) = B.f (Q.chart (axis B.localBirth.r))-ε-t := by
  by_cases htL : t ≤ L
  · rw [originalNonlocalJoined_before G N htL]
    exact H.height t ⟨ht.1,htL⟩ z
  · have hw : t-L ∈ Icc 0 T := ⟨by linarith [lt_of_not_ge htL],by linarith [ht.2]⟩
    have hh := originalNonlocalCylinder_confine G N A H hR _ hw z
    have he : originalNonlocalJoined G N (t,z) = originalNonlocalCylinder G N (t-L,z) :=
      ite_eq_right htL
    rw [he,nonlocalOldRegion_height (C.clear hh.1),hh.2]
    unfold bornOldExitTime
    ring

theorem originalNonlocalJoined_closedEmbedding (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    IsClosedEmbedding (fun q : (Icc 0 (L+T) ×ˢ (univ : Set Circle)) => originalNonlocalJoined G N q.val) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let U := Icc 0 (L+T) ×ˢ (univ : Set Circle)
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hs := (originalNonlocalJoined_smooth G N A H hR hε hr).continuous.continuousOn (s := U)
  apply hs.domRestrict.isClosedEmbedding
  intro u v he
  have hh := congrArg B.f he
  change B.f (originalNonlocalJoined G N (u.val.1,u.val.2)) =
    B.f (originalNonlocalJoined G N (v.val.1,v.val.2)) at hh
  rw [originalNonlocalJoined_height G N A H hR u.property.1,
    originalNonlocalJoined_height G N A H hR v.property.1] at hh
  have ht : u.val.1 = v.val.1 := by linarith
  refine Subtype.ext (Prod.ext ht ?_)
  change originalNonlocalJoined G N (u.val.1,u.val.2) =
    originalNonlocalJoined G N (v.val.1,v.val.2) at he
  rw [← ht] at he
  by_cases hu : u.val.1 ≤ L
  · rw [originalNonlocalJoined_before G N hu,originalNonlocalJoined_before G N hu] at he
    exact bornDeeperFlow_time_injective G hε hr _ he
  · have hjoin (z : Circle) : originalNonlocalJoined G N (u.val.1,z) =
        originalNonlocalCylinder G N (u.val.1-L,z) := ite_eq_right hu
    rw [hjoin,hjoin] at he
    exact originalNonlocalMark_injective G N hε hr _ he

structure OriginalMarkedStripContinuation : Prop where
  support : tsupport N.field ⊆ nonlocalOldRegion F
  duration : R/8 < T
  exact_start : ∀ z : Circle, originalNonlocalCylinder G N (0,z) = bornFlowCylinder G ε (L,z)
  exact_incoming : ∀ t ≤ L, ∀ z : Circle, originalNonlocalJoined G N (t,z) = bornFlowCylinder G ε (t,z)
  exact_segment : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) (R/8+η), ∀ z : Circle,
    originalNonlocalCylinder G N (s,z) = bornDeeperExtension G (s,z)
  common_germ : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) η, ∀ z : Circle,
    originalNonlocalCylinder G N (s,z) = bornFlowCylinder G ε (L+s,z)
  trace : ∀ s ∈ Icc 0 T, ∀ z : Circle,
    originalNonlocalCylinder G N (s,z) ∈ C.K ∧
    S.f (originalNonlocalCylinder G N (s,z)) = hStart-s ∧
    B.f (originalNonlocalCylinder G N (s,z)) = hStart-s
  equation : ∀ s ∈ Icc 0 T, ∀ z : Circle,
    let x := originalNonlocalCylinder G N (s,z)
    HasMFDerivAt IR fiveModel (fun t => originalNonlocalCylinder G N (t,z)) s
      ((1:ℝ →L[ℝ] ℝ).smulRight (originalOldUnit S x)) ∧
    dfV fiveModel S.f (originalOldUnit S) x = -1
  smooth : ContMDiff IC nativeModel ∞ (originalNonlocalCylinder G N)
  rank : ∀ s ∈ Icc 0 T, ∀ z : Circle,
    Injective (mfderiv IC nativeModel (originalNonlocalCylinder G N) (s,z))
  embedded : IsClosedEmbedding (fun q : (Icc 0 T ×ˢ (univ : Set Circle)) =>
    originalNonlocalCylinder G N q.val)
  joined_smooth : ContMDiff IC nativeModel ∞ (originalNonlocalJoined G N)
  joined_embedded : IsClosedEmbedding (fun q : (Icc 0 (L+T) ×ˢ (univ : Set Circle)) =>
    originalNonlocalJoined G N q.val)
  end_mark_smooth : ContMDiff IS nativeModel ∞ (fun z : Circle => originalNonlocalJoined G N (L+T,z))
  end_mark_rank : ∀ z : Circle,
    Injective (mfderiv IS nativeModel (fun w : Circle => originalNonlocalJoined G N (L+T,w)) z)
  end_mark : ∀ z : Circle,
    let x := originalNonlocalJoined G N (L+T,z)
    x ∈ C.K ∧ S.f x = lo ∧ B.f x = lo ∧ x ∈ nonlocalOldRegion F

/-- Continue the fixed original outlet through the admitted compact strip. -/
theorem exists_originalMarkedStripContinuation (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀) :
    ∃ N : NativeBornTubeFlow F C.K, OriginalMarkedStripContinuation G N := by
  obtain ⟨N,hN⟩ := C.exists_flow
  have hc := originalNonlocalCylinder_confine G N A H hR
  have hd : R/8 < T := by linarith [A.lower]
  have hRpos : 0 < R := hR ▸ B.δ_pos
  have hT : 0 ≤ T := by linarith
  have hjoin := originalNonlocalJoined_smooth G N A H hR hε hr
  refine ⟨N, {
    support := hN
    duration := hd
    exact_start := originalNonlocalCylinder_zero G N
    exact_incoming := fun _ ht z => originalNonlocalJoined_before G N ht z
    exact_segment := originalNonlocal_initial_germ G N A H hR hε hr
    common_germ := originalNonlocal_incoming_germ G N A H hR hε hr
    trace := ?_
    equation := ?_
    smooth := originalNonlocalCylinder_smooth G N hε hr
    rank := fun _ hs z => originalNonlocalCylinder_rank G N A H hR hε hr (q := (_,z)) hs
    embedded := originalNonlocalCylinder_closedEmbedding G N A H hR hε hr
    joined_smooth := hjoin
    joined_embedded := originalNonlocalJoined_closedEmbedding G N A H hR hε hr
    end_mark_smooth := hjoin.comp (contMDiff_const.prodMk contMDiff_id)
    end_mark_rank := ?_
    end_mark := ?_ }⟩
  · intro s hs z
    have h := hc s hs z
    exact ⟨h.1,h.2,(nonlocalOldRegion_height (C.clear h.1)).trans h.2⟩
  · intro s hs z
    have hx := (hc s hs z).1
    have he := N.eq_old_nonlocal (N.tube_in hx) (C.clear hx)
    have eqn := N.integral (bornDeeperExit G z) s
    change HasMFDerivAt IR fiveModel (fun t => originalNonlocalCylinder G N (t,z)) s
        ((1:ℝ→L[ℝ]ℝ).smulRight (N.field (originalNonlocalCylinder G N (s,z)))) at eqn
    rw [he] at eqn
    exact ⟨eqn,originalOldUnit_rate S (nonlocalOldRegion_oldRate (C.clear hx))⟩
  · intro z
    have he : (fun w : Circle => originalNonlocalJoined G N (L+T,w)) =
        (fun w : Circle => originalNonlocalCylinder G N (T,w)) :=
      funext (originalNonlocalJoined_after G N hT)
    rw [he]
    exact originalNonlocalMark_rank G N hε hr T z
  · intro z
    change originalNonlocalJoined G N (L+T,z) ∈ C.K ∧ _
    rw [originalNonlocalJoined_after G N hT]
    have h := hc T ⟨hT,le_rfl⟩ z
    have he : S.f (originalNonlocalCylinder G N (T,z)) = lo := by rw [h.2]; ring
    exact ⟨h.1,he,(nonlocalOldRegion_height (C.clear h.1)).trans he,C.clear h.1⟩

/-- With an admitted bottom face outside the original chart, all final
marks of the same fixed circle lie outside that chart at the prescribed level. -/
theorem exists_originalMarkedNonlocalExit (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R) (hε : 0 < ε)
    (hr : √(2*ε) < F.low.r₀)
    (outside : C.K ∩ S.f ⁻¹' ({lo}:Set ℝ) ⊆ Q.chart.targetᶜ) :
    ∃ N : NativeBornTubeFlow F C.K, OriginalMarkedStripContinuation G N ∧
      ∀ z : Circle, originalNonlocalJoined G N (L+T,z) ∉ Q.chart.target := by
  obtain ⟨N,E⟩ := exists_originalMarkedStripContinuation G A H hR hε hr
  refine ⟨N,E,fun z => ?_⟩
  have h := E.end_mark z
  exact outside ⟨h.1,h.2.1⟩

end Poincare4D.B2S
