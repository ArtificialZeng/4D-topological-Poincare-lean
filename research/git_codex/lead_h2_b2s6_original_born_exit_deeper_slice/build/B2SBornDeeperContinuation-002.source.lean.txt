import B2SBornDeeperStrip

noncomputable section
set_option autoImplicit false

open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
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
local notation "IE" => 𝓘(ℝ,E5)
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F)

local notation "L" => bornOldExitTime B ε (-R/2)
local notation "pBorn" => Q.chart (axis B.localBirth.r)

omit [T2Space P] in
theorem bornDeeperCoord_smooth (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ContMDiff IC IE ∞ (bornDeeperCoord G) := by
  have hExit : ContMDiff (𝓡 1) nativeModel ∞ (bornDeeperExit G) :=
    (bornFlowCylinder_smooth G hε hr).comp (contMDiff_const.prodMk contMDiff_id)
  have hMark : ContMDiff (𝓡 1) IE ∞ (bornDeeperExitCoord G) := by
    intro z
    exact (Q.chart.contMDiffOn_invFun.contMDiffAt
      (Q.chart.open_target.mem_nhds (bornDeeperExit_target G H hR z))).comp z (hExit z)
  exact (hMark.comp contMDiff_snd).sub (contMDiff_fst.smul contMDiff_const)

omit [T2Space P] in
theorem bornDeeperExtension_smooth (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ContMDiffOn IC nativeModel ∞ (bornDeeperExtension G)
      (bornDeeperCoord G ⁻¹' ball (0:E5) R) :=
  Q.chart.contMDiffOn_toFun.comp (bornDeeperCoord_smooth G H hR hε hr).contMDiffOn
    (fun _ hy => B.ball_source (hR.symm ▸ hy))

/-- The outgoing solution agrees with the same incoming G on a
two-sided open time neighborhood of the entire seam. -/
theorem bornDeeperExtension_uniform_germ (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) η, ∀ z : Circle,
      bornDeeperExtension G (s,z) = bornFlowCylinder G ε (L+s,z) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let C := ball (0:E5) R ∩ {y : E5 | y 0 < -R/4}
  let A := bornDeeperCoord G ⁻¹' C
  have hA : IsOpen A :=
    (isOpen_ball.inter (isOpen_lt (continuous_apply 0) continuous_const)).preimage
      (bornDeeperCoord_smooth G H hR hε hr).continuous
  have hE := bornDeeperExtension_smooth G H hR hε hr
  have hEA : ContinuousOn (bornDeeperExtension G) A := hE.continuousOn.mono (fun _ h => h.1)
  let V := A ∩ bornDeeperExtension G ⁻¹' G.region
  have hV : IsOpen V := hEA.isOpen_inter_preimage hA G.open_region
  have hRpos : 0 < R := hR ▸ B.δ_pos
  have h0 : ({0}:Set ℝ) ×ˢ (univ:Set Circle) ⊆ V := by
    rintro ⟨t,z⟩ ⟨ht,_⟩
    change t = 0 at ht
    subst t
    have hz := (bornDeeperCoord_clear G H hR ⟨le_rfl,by linarith⟩ z).2
    refine ⟨hz,?_⟩
    change bornDeeperExtension G (0,z) ∈ G.region
    rw [bornDeeperExtension_zero G H]
    exact G.tube_in (H.stays L ⟨H.time_pos.le,le_rfl⟩ z)
  obtain ⟨I,V',hI,_,h0I,hVin,hsub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hV h0
  obtain ⟨η,hη,hηI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (h0I (mem_singleton (0:ℝ))))
  have hmem (s : ℝ) (hs : s ∈ Ioo (-η) η) (z : Circle) : (s,z) ∈ V := by
    apply hsub
    refine ⟨hηI ?_,hVin (mem_univ _)⟩
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_lt]
    exact hs
  refine ⟨η,hη,fun s hs z => ?_⟩
  have hRegional (t : ℝ) (ht : t ∈ Ioo (-η) η) :
      bornDeeperExtension G (t,z) ∈ G.region := (hmem t ht z).2
  have hC : IsMIntegralCurveOn (fun t => bornDeeperExtension G (t,z))
      G.field (Ioo (-η) η) := by
    intro t ht
    have hy := (hmem t ht z).1
    have hx : bornDeeperExtension G (t,z) ∈ bornDeeperStrip Q R := ⟨_,hy,rfl⟩
    have hoff := (bornDeeperStrip_safe (F := F) hR hx).2.2.2.2.2
    have he := (G.germ_old (hRegional t ht) hoff).eq_of_nhds
    have hfield : G.field (bornDeeperExtension G (t,z)) =
        originalOldUnit S (bornDeeperExtension G (t,z)) :=
      congrArg (fun v : TangentBundle fiveModel (W U) => (show E5 from v.2)) he
    rw [hfield]
    exact (bornDeeperExtension_integral G H hR hy.1).hasMFDerivWithinAt
  have hInt (t : ℝ) (ht : t ∈ Ioo (-η) η) :
      fiveModel.IsInteriorPoint (bornDeeperExtension G (t,z)) :=
    (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp
      ((G.region_in (hRegional t ht)).1)
  have hEq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
    (t₀ := 0) (show (0:ℝ) ∈ Ioo (-η) η from ⟨neg_neg_of_pos hη,hη⟩) hInt
    (G.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hC
    ((G.integral (bornDeeperExit G z)).isMIntegralCurveOn _)
    ((bornDeeperExtension_zero G H z).trans (G.zero _).symm)
  calc
    bornDeeperExtension G (s,z) = G.flow (bornDeeperExit G z) s := hEq hs
    _ = bornFlowCylinder G ε (L+s,z) := by
      change G.flow (G.flow (bornAttachingCircle F ε z) L) s = G.flow _ (L+s)
      rw [← G.add,add_comm s L]

/-- The original trajectory is retained through its marked time L.
Thereafter the outgoing chart line uses elapsed time measured from that mark. -/
def bornDeeperJoined (q : ℝ × Circle) : W U :=
  if q.1 ≤ L then bornFlowCylinder G ε q else bornDeeperExtension G (q.1-L,q.2)

omit [T2Space P] in
theorem bornDeeperJoined_before {t : ℝ} (ht : t ≤ L) (z : Circle) :
    bornDeeperJoined G (t,z) = bornFlowCylinder G ε (t,z) := ite_eq_left ht

omit [T2Space P] in
theorem bornDeeperJoined_after (H : BornDeeperOutlet G) {s : ℝ} (hs : 0 ≤ s) (z : Circle) :
    bornDeeperJoined G (L+s,z) = bornDeeperExtension G (s,z) := by
  rcases hs.eq_or_lt with h | h
  · rw [← h,add_zero,bornDeeperJoined_before G le_rfl,bornDeeperExtension_zero G H]
    rfl
  · have hne : ¬ L+s ≤ L := by linarith
    change (if L+s ≤ L then _ else _) = _
    rw [ite_eq_right hne,add_sub_cancel_left]

theorem bornDeeperJoined_smoothAt (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    {q : ℝ × Circle} (hq : q.1 ≤ L+R/8) : ContMDiffAt IC nativeModel ∞ (bornDeeperJoined G) q := by
  by_cases hqL : q.1 ≤ L
  · obtain ⟨η,hη,hgerm⟩ := bornDeeperExtension_uniform_germ G H hR hε hr
    have hopen : IsOpen {v : ℝ × Circle | v.1 < L+η} :=
      isOpen_lt continuous_fst continuous_const
    have hn : q ∈ {v : ℝ × Circle | v.1 < L+η} := by change q.1 < L+η; linarith
    apply ((bornFlowCylinder_smooth G hε hr) q).congr_of_eventuallyEq
    filter_upwards [hopen.mem_nhds hn] with v hv
    rcases v with ⟨t,z⟩
    by_cases ht : t ≤ L
    · exact bornDeeperJoined_before G ht z
    · have hw : t-L ∈ Ioo (-η) η := by
        change t < L+η at hv
        exact ⟨by linarith [lt_of_not_ge ht],by linarith⟩
      have he := hgerm (t-L) hw z
      rw [show L+(t-L)=t by ring] at he
      exact (show bornDeeperJoined G (t,z) = bornDeeperExtension G (t-L,z) from ite_eq_right ht).trans he
  · let shift : ℝ × Circle → ℝ × Circle := fun v => (v.1-L,v.2)
    have hshift : ContMDiff IC IC ∞ shift :=
      (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
    have htime : q.1-L ∈ Icc 0 (R/8) :=
      ⟨by linarith [lt_of_not_ge hqL],by linarith⟩
    have hy := (bornDeeperCoord_clear G H hR htime q.2).2.1
    have hw : IsOpen (bornDeeperCoord G ⁻¹' ball (0:E5) R) :=
      isOpen_ball.preimage (bornDeeperCoord_smooth G H hR hε hr).continuous
    have hs := (bornDeeperExtension_smooth G H hR hε hr).contMDiffAt (hw.mem_nhds hy)
    have hc := hs.comp q (hshift q)
    apply hc.congr_of_eventuallyEq
    have hopen : IsOpen {v : ℝ × Circle | L < v.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hopen.mem_nhds (lt_of_not_ge hqL)] with v hv
    exact ite_eq_right (not_le_of_gt hv)

theorem bornDeeperJoined_height (H : BornDeeperOutlet G) (hR : B.δ = R)
    {t : ℝ} (ht : t ∈ Icc 0 (L+R/8)) (z : Circle) :
    B.f (bornDeeperJoined G (t,z)) = B.f pBorn-ε-t := by
  by_cases htL : t ≤ L
  · rw [bornDeeperJoined_before G htL]
    exact H.height t ⟨ht.1,htL⟩ z
  · have hw : t-L ∈ Icc 0 (R/8) := ⟨by linarith [lt_of_not_ge htL],by linarith [ht.2]⟩
    have hx : bornDeeperExtension G (t-L,z) ∈ bornDeeperStrip Q R :=
      ⟨_,(bornDeeperCoord_clear G H hR hw z).2,rfl⟩
    have he : bornDeeperJoined G (t,z) = bornDeeperExtension G (t-L,z) := ite_eq_right htL
    rw [he,(bornDeeperStrip_fields (F := F) hR).1 hx,bornDeeperExtension_height G H hR hw z]
    unfold bornOldExitTime
    ring

theorem bornDeeperFlow_time_injective (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) (t : ℝ) :
    Injective (fun z : Circle => bornFlowCylinder G ε (t,z)) := by
  intro z w h
  have hz := congrArg (fun x => G.flow x (-t)) h
  change G.flow (G.flow (bornAttachingCircle F ε z) t) (-t) =
    G.flow (G.flow (bornAttachingCircle F ε w) t) (-t) at hz
  rw [← G.add,← G.add,neg_add_cancel,G.zero,G.zero] at hz
  exact (bornAttachingCircle_embedding F hε hr).injective hz

theorem bornDeeperExtension_time_injective (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) {s : ℝ} (hs : s ∈ Icc 0 (R/8)) :
    Injective (fun z : Circle => bornDeeperExtension G (s,z)) := by
  intro z w h
  have hEq := congrArg Q.chart.symm h
  change Q.chart.symm (bornDeeperExtension G (s,z)) =
    Q.chart.symm (bornDeeperExtension G (s,w)) at hEq
  rw [bornDeeperExtension_chart G hR (bornDeeperCoord_clear G H hR hs z).2.1,
    bornDeeperExtension_chart G hR (bornDeeperCoord_clear G H hR hs w).2.1] at hEq
  have hmark : bornDeeperExitCoord G z = bornDeeperExitCoord G w := by
    have he := congrArg (fun v : E5 => v + s • axis 1) hEq
    simpa [bornDeeperCoord] using he
  apply bornDeeperFlow_time_injective G hε hr L
  change bornDeeperExit G z = bornDeeperExit G w
  rw [← H.read z,← H.read w,hmark]

/-- The closed joined cylinder retains the original incoming embedding
and embeds the entire outgoing strip with the same phase. -/
theorem bornDeeperJoined_closedEmbedding (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) {d : ℝ} (hd : d ≤ R/8) :
    IsClosedEmbedding (fun q : (Icc 0 (L+d) ×ˢ (univ : Set Circle)) => bornDeeperJoined G q.val) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let T := Icc (0:ℝ) (L+d) ×ˢ (univ : Set Circle)
  let : CompactSpace T := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_univ)
  have hT (q : T) : q.val.1 ∈ Icc 0 (L+R/8) :=
    ⟨q.property.1.1,by linarith [q.property.1.2]⟩
  have hs : ContMDiffOn IC nativeModel ∞ (bornDeeperJoined G) T :=
    fun q hq => (bornDeeperJoined_smoothAt G H hR hε hr (hT ⟨q,hq⟩).2).contMDiffWithinAt
  apply hs.continuousOn.domRestrict.isClosedEmbedding
  intro u v he
  have hh := congrArg B.f he
  change B.f (bornDeeperJoined G (u.val.1,u.val.2)) =
    B.f (bornDeeperJoined G (v.val.1,v.val.2)) at hh
  rw [bornDeeperJoined_height G H hR (hT u),bornDeeperJoined_height G H hR (hT v)] at hh
  have htime : u.val.1 = v.val.1 := by linarith
  refine Subtype.ext (Prod.ext htime ?_)
  change bornDeeperJoined G (u.val.1,u.val.2) = bornDeeperJoined G (v.val.1,v.val.2) at he
  rw [← htime] at he
  by_cases ht : u.val.1 ≤ L
  · rw [bornDeeperJoined_before G ht,bornDeeperJoined_before G ht] at he
    exact bornDeeperFlow_time_injective G hε hr _ he
  · have htime : u.val.1-L ∈ Icc 0 (R/8) :=
      ⟨by linarith [lt_of_not_ge ht],by linarith [(hT u).2]⟩
    have hread (z : Circle) : bornDeeperJoined G (u.val.1,z) =
        bornDeeperExtension G (u.val.1-L,z) := ite_eq_right ht
    rw [hread,hread] at he
    exact bornDeeperExtension_time_injective G H hR hε hr htime he

end Poincare4D.B2S
