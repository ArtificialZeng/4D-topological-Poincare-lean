import ARCEndpointPreparation
import ARCConnectorLocal
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

def connectorCoord : Disk 1 →L[ℝ] ℝ := EuclideanSpace.proj 0

@[simp] theorem connectorCoord_single (t : ℝ) :
    connectorCoord (EuclideanSpace.single 0 t) = t := by simp [connectorCoord]

theorem connectorCoord_injective : Injective connectorCoord := by
  intro x y h
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact h

theorem single_connectorCoord (x : Disk 1) :
    EuclideanSpace.single 0 (connectorCoord x) = x :=
  connectorCoord_injective (connectorCoord_single _)

theorem connectorCoord_abs (x : Disk 1) : ‖x‖ = |connectorCoord x| := by
  conv_lhs => rw [← single_connectorCoord x]
  rw [show (EuclideanSpace.single 0 (connectorCoord x) : Disk 1) =
      PiLp.single 2 0 (connectorCoord x) from rfl,PiLp.norm_single,Real.norm_eq_abs]

theorem single_mem_coreDom (A : ArcRequest X) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    EuclideanSpace.single 0 t ∈ coreDom A.placement 1 := by
  rw [seed_coreDom_eq,mem_closedBall_zero_iff,connectorCoord_abs,connectorCoord_single]
  exact abs_le.mpr ht

theorem connectorCoord_mem_Icc (A : ArcRequest X) {x : Disk 1} (hx : x ∈ coreDom A.placement 1) :
    connectorCoord x ∈ Icc (-1:ℝ) 1 := by
  rw [seed_coreDom_eq,mem_closedBall_zero_iff,connectorCoord_abs] at hx
  exact abs_le.mp hx

theorem supplied_axis_injOn {N : NeatFrontier U X} (C : TargetCollar N A) :
    InjOn C.axis (Ioo (-C.ε) (5*C.ε)) := by
  intro s hs t ht he
  have h := congrArg C.chart he
  change C.chart (C.chart.symm (0,s)) = C.chart (C.chart.symm (0,t)) at h
  rw [C.chart.right_inv (C.axis_in s hs),C.chart.right_inv (C.axis_in t ht)] at h
  exact congrArg Prod.snd h

private theorem axis_continuousAt_of_mem {N : NeatFrontier U X} (C : TargetCollar N A)
    {s : ℝ} (hs : s ∈ Ioo (-C.ε) (5*C.ε)) : ContinuousAt C.axis s :=
  (supplied_axis_continuousOn C).continuousAt (isOpen_Ioo.mem_nhds hs)

private theorem seed_misses_axis_zero {N : NeatFrontier U X} (C : TargetCollar N A)
    (D : Prepared N A C) : C.axis 0 ∉ D.seed.core '' coreDom A.placement 1 := by
  rintro ⟨t,ht,he⟩
  have he' : (D.seed.core t).val = A.target := (congrArg Subtype.val he).trans C.center
  by_cases ht' : t = left
  · subst t
    exact A.distinct (D.seed.start.symm.trans he')
  · have htarget := frontier_subset_closure A.target_frontier
    rw [(neat_isClosed N).closure_eq] at htarget
    exact D.seed.outside t ht ht' (he'.symm ▸ htarget)

/-- The original axis misses the original seed near zero and meets it
only at its tip near the other end of the requested connector interval. -/
theorem original_axial_windows {N : NeatFrontier U X} (C : TargetCollar N A)
    (D : Prepared N A C) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo < hi ∧ hi < 3*C.ε ∧
      (∀ s ∈ Icc 0 lo, C.axis s ∉ D.seed.core '' coreDom A.placement 1) ∧
      (∀ s ∈ Icc hi (3*C.ε), C.axis s ∈ D.seed.core '' coreDom A.placement 1 → s = 3*C.ε) := by
  let L := 3*C.ε
  have hL : 0 < L := by dsimp [L]; linarith [C.positive]
  have hWhole : IsCompact (D.seed.core '' coreDom A.placement 1) := by
    rw [seed_coreDom_eq]
    exact (isCompact_closedBall _ _).image
      (Topology.IsInducing.subtypeVal.continuous_iff.mpr D.seed.smooth.continuous)
  obtain ⟨κ₀,hκ₀,hNear0⟩ := ARC.compact_avoids_axis hWhole
    (axis_continuousAt_of_mem C ⟨by linarith [C.positive],by linarith [C.positive]⟩)
    (seed_misses_axis_zero C D)
  let β := min D.b (C.ε / D.d)
  have hβ : 0 < β := lt_min D.b_pos (div_pos C.positive D.d_pos)
  have hβb : β ≤ D.b := min_le_left _ _
  have hβε : β * D.d ≤ C.ε := (le_div_iff₀ D.d_pos).mp (min_le_right _ _)
  let K := seedTrace D.seed '' Icc (-1:ℝ) (1-β)
  have hK : IsCompact K := isCompact_Icc.image (seedTrace_continuous D.seed)
  have htK : C.axis L ∉ K := by
    rintro ⟨t,ht,h⟩
    have htd : t ∈ Icc (-1:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have he : EuclideanSpace.single 0 t = right := D.seed.injOn
      (single_mem_coreDom A htd) (right_mem_seed_coreDom A) (h.trans D.tip.symm)
    have he' := congrArg connectorCoord he
    change connectorCoord (EuclideanSpace.single 0 t) = connectorCoord (EuclideanSpace.single 0 1) at he'
    rw [connectorCoord_single,connectorCoord_single] at he'
    linarith [ht.2]
  let a : ℝ → St A := fun s => C.axis (L-s)
  have hcont : ContinuousAt a 0 := by
    have hL' : L ∈ Ioo (-C.ε) (5*C.ε) := by dsimp [L]; constructor <;> linarith [C.positive]
    have hs : Continuous (fun s : ℝ => L-s) := continuous_const.sub continuous_id
    have hc : ContinuousAt C.axis ((fun s : ℝ => L-s) 0) := by
      simpa only [sub_zero] using axis_continuousAt_of_mem C hL'
    exact hc.comp hs.continuousAt
  have ha0 : a 0 ∉ K := by simpa [a] using htK
  obtain ⟨κ₁,hκ₁,hNearL⟩ := ARC.compact_avoids_axis hK hcont ha0
  let lo := min κ₀ (L/3)
  let hi := L-min κ₁ (L/3)
  have hlo : 0 < lo := lt_min hκ₀ (by linarith)
  have hh : 0 < min κ₁ (L/3) := lt_min hκ₁ (by linarith)
  have hloL : lo ≤ L/3 := min_le_right _ _
  have hhiL : L/3 < hi := by
    dsimp [hi]
    linarith [min_le_right κ₁ (L/3)]
  have hhi : hi < L := by dsimp [hi]; linarith
  refine ⟨lo,hi,hlo,hloL.trans_lt hhiL,hhi,?_,?_⟩
  · intro s hs
    exact hNear0 s ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  · intro s hs hmem
    obtain ⟨x,hx,hxs⟩ := hmem
    let t := connectorCoord x
    have ht : t ∈ Icc (-1:ℝ) 1 := connectorCoord_mem_Icc A hx
    have hxt : seedTrace D.seed t = C.axis s := by
      change D.seed.core (EuclideanSpace.single 0 (connectorCoord x)) = C.axis s
      rw [single_connectorCoord]
      exact hxs
    by_cases hEarly : t ≤ 1-β
    · have hdist : L-s ∈ Icc 0 κ₁ := by
        refine ⟨sub_nonneg.mpr hs.2,?_⟩
        have hh' : L - min κ₁ (L/3) ≤ s := hs.1
        linarith [min_le_left κ₁ (L/3)]
      apply False.elim (hNearL (L-s) hdist ?_)
      change C.axis (L-(L-s)) ∈ K
      rw [show L-(L-s)=s by ring]
      exact ⟨t,⟨ht.1,hEarly⟩,hxt⟩
    · have htlate : t ∈ Icc (1-D.b) 1 := ⟨by linarith,ht.2⟩
      let z := L+D.d*(1-t)
      have hzlo : L ≤ z := by dsimp [z]; linarith [mul_nonneg D.d_pos.le (sub_nonneg.mpr ht.2)]
      have hzhi : z ≤ L+C.ε := by
        have h := mul_le_mul_of_nonneg_right (show 1-t ≤ β by linarith) D.d_pos.le
        dsimp [z]
        linarith [hβε]
      have hsz : C.axis s = C.axis z := hxt.symm.trans (D.straight t htlate)
      have hsi : s ∈ Ioo (-C.ε) (5*C.ε) := by
        constructor <;> linarith [hs.1,hs.2,hhiL,C.positive]
      have hzi : z ∈ Ioo (-C.ε) (5*C.ε) := by
        constructor <;> linarith [hzlo,hzhi,C.positive]
      have he := supplied_axis_injOn C hsi hzi hsz
      linarith [hs.2,hzlo]

/-- A smooth middle cutoff together with the literal axial avoidance
windows for the original prepared seed. -/
structure ActualConnectorCutoff {N : NeatFrontier U X} {C : TargetCollar N A}
    (D : Prepared N A C) where
  lo : ℝ
  hi : ℝ
  lo_pos : 0 < lo
  ordered : lo < hi
  hi_lt : hi < 3*C.ε
  χ : ℝ → ℝ
  smooth : ContDiff ℝ ∞ χ
  pos : ∀ s ∈ Ioo lo hi, 0 < χ s
  zero_off : ∀ s, s ∉ Ioo lo hi → χ s = 0
  safe_lo : ∀ s ∈ Icc 0 lo, C.axis s ∉ D.seed.core '' coreDom A.placement 1
  safe_hi : ∀ s ∈ Icc hi (3*C.ε),
    C.axis s ∈ D.seed.core '' coreDom A.placement 1 → s = 3*C.ε

theorem actual_connector_cutoff {N : NeatFrontier U X} (C : TargetCollar N A)
    (D : Prepared N A C) : Nonempty (ActualConnectorCutoff D) := by
  obtain ⟨lo,hi,hlo,hord,hhi,hLow,hHigh⟩ := original_axial_windows C D
  obtain ⟨χ,hχ,_,hpos,hzero⟩ := ARC.connector_cutoff lo hi
  exact ⟨⟨lo,hi,hlo,hord,hhi,χ,hχ,hpos,hzero,hLow,hHigh⟩⟩
end Poincare4D.H1.Handle.H1I2.ARCTransport
