import R11FActualBracket

noncomputable section

namespace Poincare4D.R11F.R3

open Filter Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3 H45 H456

private theorem rightPoint {t u : unitInterval} (h : t < u) {S : Set unitInterval}
    (hS : S ∈ 𝓝 t) : ∃ q ∈ S, t < q ∧ q ≤ u := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp hS
  have htu : t.val < u.val := h
  let d := min (ε/2) ((u.val-t.val)/2)
  have hd : 0 < d := lt_min (by positivity) (by linarith)
  have hd1 : d ≤ ε/2 := min_le_left _ _
  have hd2 : d ≤ (u.val-t.val)/2 := min_le_right _ _
  have hu : t.val+d ≤ u.val := by linarith
  let v : unitInterval := ⟨t.val+d,⟨by linarith [t.property.1],hu.trans u.property.2⟩⟩
  refine ⟨v,hBall ?_,show t.val < t.val+d by linarith,hu⟩
  rw [Metric.mem_ball]
  change |(t.val+d)-t.val| < ε
  rw [show t.val+d-t.val = d by ring,abs_of_pos hd]
  linarith

/-- Local strict ascent to the right suffices on a compact real interval. -/
private theorem strict_of_local_ascent (f : C(unitInterval,ℝ))
    (up : ∀ t : unitInterval, ∀ᶠ u in 𝓝 t, t < u → f t < f u) : StrictMono f := by
  intro a b hab
  by_contra! hba
  obtain ⟨m,hm,hmx⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) f.continuous.continuousOn
  have hmb : m < b := by
    refine lt_of_le_of_ne hm.2 ?_
    intro he
    subst m
    obtain ⟨c,hc,hac,hcb⟩ := rightPoint hab (up a)
    exact (not_lt_of_ge ((hmx (show c ∈ Icc a b from ⟨hac.le,hcb⟩)).trans hba)) (hc hac)
  obtain ⟨c,hc,hmc,hcb⟩ := rightPoint hmb (up m)
  exact (not_lt_of_ge (hmx (show c ∈ Icc a b from ⟨hm.1.trans hmc.le,hcb⟩))) (hc hmc)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

/-- Local flow input with no domain requirement between distant points of a
trace. Endpoint height inequalities and a level read are the geometric part. -/
structure OriginalSegmentBracket (F : FlowExportR3 B) (source : Sphere2 → W U)
    (sign : ℝ) (obstacles target : Set (W U)) where
  duration : C(Sphere2,ℝ)
  direction : ∀ s, 0 < sign * duration s
  segment : ∀ (t : unitInterval) s, (t.val*duration s,source s) ∈ F.flow.domain
  startRegular : ∀ s, source s ∉ criticalSet B
  levelHeight : ℝ
  heightContinuous : Continuous (fun p : unitInterval × Sphere2 =>
    F.flow.height (F.flow.map (p.1.val*duration p.2) (source p.2)))
  zero_read : ∀ (t : unitInterval) s,
    sign * (F.flow.height (F.flow.map (t.val*duration s) (source s)) - levelHeight) = 0 →
      F.flow.map (t.val*duration s) (source s) ∈ target
  ends : ∀ s, source s ∉ obstacles →
    sign * (F.flow.height (F.flow.map 0 (source s)) - levelHeight) ≤ 0 ∧
      0 ≤ sign * (F.flow.height (F.flow.map (duration s) (source s)) - levelHeight)

variable {F : FlowExportR3 B} {source : Sphere2 → W U} {sign : ℝ}
  {obs target : Set (W U)} (L : OriginalSegmentBracket F source sign obs target)

private theorem local_flow_strict {w : W U} {a b : ℝ}
    (ab : a < b) (ha : (a,w) ∈ F.flow.domain) (hb : (b,w) ∈ F.flow.domain)
    (hd : (b-a,F.flow.map a w) ∈ F.flow.domain) (hreg : F.flow.map a w ∉ criticalSet B) :
    F.flow.height (F.flow.map a w) < F.flow.height (F.flow.map b w) := by
  have he : b-a+a = b := by ring
  have hh := F.flow.add (b-a) a w ha hd (he.symm ▸ hb)
  rw [he] at hh
  rw [hh]
  exact F.strict _ _ hd (sub_pos.mpr ab) hreg

private def OriginalSegmentBracket.clock (s : Sphere2) (t : unitInterval) : ℝ := t.val*L.duration s

private theorem OriginalSegmentBracket.clock_continuous (s : Sphere2) : Continuous (L.clock s) :=
  continuous_subtype_val.mul continuous_const

private theorem OriginalSegmentBracket.track_continuous (s : Sphere2) :
    Continuous (fun t => F.flow.map (L.clock s t) (source s)) :=
  F.flow.continuous.comp_continuous
    ((L.clock_continuous s).prodMk continuous_const) (fun t => L.segment t s)

/-- A regular start cannot hit a critical point inside an allowed segment.
The times spent at a fixed critical point are both open and closed. -/
theorem OriginalSegmentBracket.regular (t : unitInterval) (s : Sphere2) :
    F.flow.map (t.val*L.duration s) (source s) ∉ criticalSet B := by
  intro hc
  let tr := fun u => F.flow.map (L.clock s u) (source s)
  let p := tr t
  let S := {u | tr u = p}
  have hclosed : IsClosed S := isClosed_eq (L.track_continuous s) continuous_const
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr (by
    intro u hu
    have hg : Continuous (fun v : unitInterval => (L.clock s v-L.clock s u,tr u)) :=
      ((L.clock_continuous s).sub continuous_const).prodMk continuous_const
    have hd : (L.clock s u-L.clock s u,tr u) ∈ F.flow.domain := by
      rw [sub_self]
      exact F.domain_zero _
    have hvd : ∀ᶠ v in 𝓝 u, (L.clock s v-L.clock s u,tr u) ∈ F.flow.domain :=
      hg.continuousAt.tendsto (F.flow.domain_open.mem_nhds hd)
    filter_upwards [hvd] with v hv
    change tr v = p
    change tr u = p at hu
    have htime : L.clock s v-L.clock s u+L.clock s u = L.clock s v := by ring
    have he := F.flow.add (L.clock s v-L.clock s u) (L.clock s u) (source s)
      (L.segment u s) hv (htime.symm ▸ L.segment v s)
    rw [htime] at he
    change tr v = F.flow.map (L.clock s v-L.clock s u) (tr u) at he
    exact he.trans ((F.critical_fixed _ (hu.symm ▸ hc) _ hv).trans hu))
  have hcS : IsClopen S := ⟨hclosed,hopen⟩
  have hAll : S = univ := hcS.eq_univ ⟨t,rfl⟩
  have hz : (0 : unitInterval) ∈ S := by rw [hAll]; exact mem_univ _
  have he : tr 0 = source s := by
    change F.flow.map ((0 : unitInterval).val * L.duration s) (source s) = source s
    simpa using F.flow.zero (source s) (F.domain_zero _)
  exact L.startRegular s ((he.symm.trans hz).symm ▸ hc)

private theorem OriginalSegmentBracket.strictScore (s : Sphere2) :
    StrictMono (fun t : unitInterval =>
      sign * (F.flow.height (F.flow.map (t.val*L.duration s) (source s)) - L.levelHeight)) := by
  let f : C(unitInterval,ℝ) :=
    ⟨fun t => sign * (F.flow.height (F.flow.map (t.val*L.duration s) (source s)) - L.levelHeight),
      continuous_const.mul ((L.heightContinuous.comp (continuous_id.prodMk continuous_const)).sub
      continuous_const)⟩
  apply strict_of_local_ascent f
  intro t
  let τ := L.clock s
  let tr := fun u => F.flow.map (τ u) (source s)
  have hτ := L.clock_continuous s
  have htr := L.track_continuous s
  rcases mul_pos_iff.mp (L.direction s) with ⟨hsgn,htm⟩ | ⟨hsgn,htm⟩
  · have hg : Continuous (fun u => (τ u - τ t,tr t)) :=
      (hτ.sub continuous_const).prodMk continuous_const
    have hd0 : (τ t - τ t,tr t) ∈ F.flow.domain := by
      rw [sub_self]
      exact F.domain_zero _
    filter_upwards [(hg.continuousAt.tendsto (F.flow.domain_open.mem_nhds hd0))] with u hu htu
    have ht : τ t < τ u := mul_lt_mul_of_pos_right (show t.val < u.val from htu) htm
    have hh := local_flow_strict ht (L.segment t s) (L.segment u s) hu (L.regular t s)
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right hh _) hsgn
  · have hg : Continuous (fun u => (τ t - τ u,tr u)) :=
      (continuous_const.sub hτ).prodMk htr
    have hd0 : (τ t - τ t,tr t) ∈ F.flow.domain := by
      rw [sub_self]
      exact F.domain_zero _
    filter_upwards [(hg.continuousAt.tendsto (F.flow.domain_open.mem_nhds hd0))] with u hu htu
    have ht : τ u < τ t := mul_lt_mul_of_neg_right (show t.val < u.val from htu) htm
    have hh := local_flow_strict ht (L.segment u s) (L.segment t s) hu (L.regular u s)
    exact mul_lt_mul_of_neg_left (sub_lt_sub_right hh _) hsgn

def OriginalSegmentBracket.band (sourceContinuous : Continuous source) :
    ClearingBand (originalTransport F.flow) source obs target where
  duration := L.duration
  in_domain := L.segment
  trace := ⟨fun p => F.flow.map (p.1.val*L.duration p.2) (source p.2),
    F.flow.continuous.comp_continuous
      (((continuous_subtype_val.comp continuous_fst).mul
        (L.duration.continuous.comp continuous_snd)).prodMk (sourceContinuous.comp continuous_snd))
      (fun p => L.segment p.1 p.2)⟩
  trace_eq := fun _ _ => rfl
  score := ⟨fun p => sign * (F.flow.height (F.flow.map (p.1.val*L.duration p.2) (source p.2)) -
      L.levelHeight),continuous_const.mul (L.heightContinuous.sub continuous_const)⟩
  section_read := L.zero_read
  bracket s := by
    by_cases hs : source s ∈ obs
    · exact Or.inl hs
    · exact Or.inr ⟨by simpa using (L.ends s hs).1,by simpa using (L.ends s hs).2,
        L.strictScore s⟩

end Poincare4D.R11F.R3
