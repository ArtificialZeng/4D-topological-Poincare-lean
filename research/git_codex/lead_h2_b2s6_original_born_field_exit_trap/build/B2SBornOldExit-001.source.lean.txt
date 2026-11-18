import B2SBornOldChamber

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap

attribute [local instance] finrank_real_complex_fact'
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IE" => 𝓘(ℝ,E5)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}
  {F : NativeBirthField B O} {lo hi width : ℝ}

local notation "p" => e (axis B.localBirth.r)

def bornOldExitTime (B : NativeBirthHeight S e a h₀ b) (ε lo : ℝ) : ℝ :=
  B.f (e (axis B.localBirth.r)) - ε - (h₀ + lo)

/-- A point on a non-bottom wall has a backward trajectory outside the
open box, by the actual old chart line and uniqueness for the born field. -/
private theorem bornOldWall_backward (Q : NativeBornOldChamber F lo hi width)
    {T : Set (W U)} (G : NativeBornTubeFlow F T) {y : E5}
    (hy : y ∈ bornOldBox lo hi width) (hlo : lo < y 0)
    (ho : y ∉ bornOldOpenBox lo hi width) (hmem : e y ∈ T) :
    ∀ᶠ s : ℝ in 𝓝 0, s ≤ 0 → G.flow (e y) s ∉ e '' bornOldOpenBox lo hi width := by
  have hyball := Q.box_in hy
  have hr := G.tube_in hmem
  have hout := bornOldOffSupport Q hy ho
  obtain ⟨hcurve,hball⟩ := bornOldVertical_curve Q G hyball hout hr
  have hint := (G.region_in hr).1
  have hint₅ : fiveModel.IsInteriorPoint (e y) :=
    (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp hint
  have hintFlow : fiveModel.IsInteriorPoint (G.flow (e y) 0) := by rw [G.zero]; exact hint₅
  have hzero : G.flow (e y) 0 = e (y - (0:ℝ) • axis 1) := by rw [G.zero]; simp
  have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt hintFlow
    ((G.smooth_field.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contMDiffAt)
    ((G.integral (e y)).isMIntegralCurveAt 0) hcurve hzero
  filter_upwards [he,hball] with s hs hsb hs0
  rintro ⟨v,hv,hvW⟩
  change G.flow (e y) s = e (y - s • axis 1) at hs
  have hvy : v = y - s • axis 1 := by
    have hx := congrArg e.symm (hvW.trans hs)
    change e.symm (e v) = e.symm (e (y - s • axis 1)) at hx
    exact (e.left_inv (B.ball_source (Q.box_in (bornOldOpenBox_subset lo hi width hv)))).symm.trans
      (hx.trans (e.left_inv (B.ball_source hsb)))
  exact bornOldBackward_out hlo ho hs0 (hvy ▸ hv)

/-- The compact chart chamber plus the old vertical wall law supplies the
actual confinement and synchronized old bottom exit. -/
theorem exists_native_born_old_box_exit (Q : NativeBornOldChamber F lo hi width)
    {ε : ℝ} (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ G : NativeBornTubeFlow F (bornOldTube B ε lo hi width),
      0 < bornOldExitTime B ε lo ∧
      (∀ t ∈ Icc 0 (bornOldExitTime B ε lo), ∀ z : Circle,
        bornFlowCylinder G ε (t,z) ∈ bornOldTube B ε lo hi width) ∧
      (∀ z : Circle, bornFlowCylinder G ε (bornOldExitTime B ε lo,z) ∈
        (e '' bornOldFace lo hi width) \ F.K) := by
  let T := bornOldTube B ε lo hi width
  let V := bornOldOpenTube B ε lo hi width
  let L := bornOldExitTime B ε lo
  let c := h₀+lo
  let g₀ := B.f p - ε
  have hTc := bornOldTube_compact Q ε
  have hV := bornOldOpenTube_isOpen Q ε
  have hVT : V ⊆ T := bornOldOpenTube_subset (B := B) ε
  obtain ⟨G⟩ := exists_nativeBornTubeFlow F hTc (bornOldTube_regular Q hε)
  have hinK (z : Circle) : bornAttachingCircle F ε z ∈ F.K :=
    bornAttachingCircle_support F hε hr (mem_range_self z)
  let z₀ : Circle := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  have hc0 : c < g₀ := by
    have h := Q.support_above _ (hinK z₀)
    rw [bornAttachingCircle_level F hε hr z₀] at h
    exact h
  have hL : 0 < L := sub_pos.mpr hc0
  have confine (z : Circle) :
      (∀ t ∈ Ico 0 L, bornFlowCylinder G ε (t,z) ∈ V) := by
    let x := bornAttachingCircle F ε z
    let γ : ℝ → W U := G.flow x
    have hx : B.f x = g₀ := bornAttachingCircle_level F hε hr z
    have hinit : γ 0 ∈ V := by
      change G.flow x 0 ∈ V
      rw [G.zero]
      refine ⟨Q.contains_support (hinK z),?_⟩
      change B.f x ∈ Ioo c (B.f p-ε/2)
      rw [hx]
      exact ⟨hc0,by dsimp [g₀]; linarith⟩
    have hγ : Continuous γ := (G.integral x).continuous
    intro t ht
    change γ t ∈ V
    by_contra hn
    let E : Set ℝ := Icc 0 t ∩ γ ⁻¹' Vᶜ
    have hEc : IsClosed E := isClosed_Icc.inter (hV.isClosed_compl.preimage hγ)
    have hb : BddBelow E := ⟨0,fun _ hs => hs.1.1⟩
    let u := sInf E
    have hu : u ∈ E := hEc.csInf_mem ⟨t,⟨⟨ht.1,le_rfl⟩,hn⟩⟩ hb
    have hu0 : 0 < u := by
      rcases hu.1.1.eq_or_lt with h | h
      · exact False.elim (hu.2 (h ▸ hinit))
      · exact h
    have huL : u < L := hu.1.2.trans_lt ht.2
    have hbefore (s : ℝ) (hs : s ∈ Ico 0 u) : γ s ∈ V := by
      by_contra hno
      have he : s ∈ E := ⟨⟨hs.1,hs.2.le.trans hu.1.2⟩,hno⟩
      exact (not_le_of_gt hs.2) (csInf_le hb he)
    have hstay (s : ℝ) (hs : s ∈ Icc 0 u) : γ s ∈ T := by
      have hclosed : IsClosed (γ ⁻¹' T) := hTc.isClosed.preimage hγ
      have hsub : Ico 0 u ⊆ γ ⁻¹' T := fun v hv => hVT (hbefore v hv)
      have h := closure_minimal hsub hclosed
      rw [closure_Ico hu0.ne] at h
      exact h hs
    have hheight : B.f (γ u) = g₀-u := by
      exact (G.level_of_stays hu0.le (fun v hv => G.tube_in (hstay v hv))).trans
        (congrArg (fun r : ℝ => r-u) hx)
    have hmid : B.f (γ u) ∈ Ioo c (B.f p-ε/2) := by
      rw [hheight]
      have htL : u < g₀-c := huL
      exact ⟨by linarith,by dsimp [g₀]; linarith⟩
    obtain ⟨⟨y,hy,hyu⟩,_⟩ := hstay u ⟨hu0.le,le_rfl⟩
    have hwall : y ∉ bornOldOpenBox lo hi width := by
      intro hy'
      apply hu.2
      exact ⟨⟨y,hy',hyu⟩,hmid⟩
    have hout : e y ∉ F.K := bornOldOffSupport Q hy hwall
    have hold : B.f (γ u) = h₀+y 0 := by
      rw [← hyu,bornOldHeight_off (F := F) hout,Q.old_height _ (B.ball_source (Q.box_in hy))]
    have hlo : lo < y 0 := by
      have h : h₀+lo < B.f (γ u) := hmid.1
      rw [hold] at h
      linarith
    have hback := bornOldWall_backward Q G hy hlo hwall (hyu.symm ▸ hstay u ⟨hu0.le,le_rfl⟩)
    obtain ⟨ρ,hρ,hρs⟩ := Metric.mem_nhds_iff.mp hback
    let v := min (ρ/2) (u/2)
    have hv : 0 < v := lt_min (by linarith) (by linarith)
    have hvρ : v < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hvu : v < u := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hball : -v ∈ ball (0:ℝ) ρ := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_neg,abs_of_pos hv]
      exact hvρ
    have hno := hρs hball (neg_nonpos.mpr hv.le)
    rw [hyu,← G.add x u (-v)] at hno
    exact hno (hbefore (-v+u) ⟨by linarith,by linarith⟩).1
  have stays (t : ℝ) (ht : t ∈ Icc 0 L) (z : Circle) :
      bornFlowCylinder G ε (t,z) ∈ T := by
    let γ := G.flow (bornAttachingCircle F ε z)
    have hc : IsClosed (γ ⁻¹' T) := hTc.isClosed.preimage (G.integral _).continuous
    have hf : Ico 0 L ⊆ γ ⁻¹' T := fun t ht => hVT (confine z t ht)
    have hh := closure_minimal hf hc
    rw [closure_Ico hL.ne] at hh
    exact hh ht
  refine ⟨G,hL,stays,fun z => ?_⟩
  have hx := stays L ⟨hL.le,le_rfl⟩ z
  obtain ⟨y,hy,hyW⟩ := hx.1
  have hlev : B.f (bornFlowCylinder G ε (L,z)) = c := by
    change B.f (G.flow (bornAttachingCircle F ε z) L) = c
    rw [G.level_of_stays (x := bornAttachingCircle F ε z) hL.le
      (fun s hs => G.tube_in (stays s hs z)), bornAttachingCircle_level F hε hr z]
    change g₀ - (g₀-c) = c
    ring
  have hout : bornFlowCylinder G ε (L,z) ∉ F.K := by
    intro h
    have h' := Q.support_above _ h
    rw [hlev] at h'
    exact lt_irrefl _ h'
  refine ⟨⟨y,⟨hy,?_⟩,hyW⟩,hout⟩
  have hh := Q.old_height y (B.ball_source (Q.box_in hy))
  rw [hyW,← bornOldHeight_off (F := F) hout,hlev] at hh
  change h₀+lo = h₀+y 0 at hh
  change y 0 = lo
  linarith

end Poincare4D.B2S
