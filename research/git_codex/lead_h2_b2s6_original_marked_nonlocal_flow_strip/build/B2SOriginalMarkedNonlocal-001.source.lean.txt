import B2SOriginalOldStrip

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
local notation "IC" => (ModelWithCorners.prod IR (𝓡 1))

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {p : W U}
  {Q : OriginalOldFlowbox S p} {R a b ε lo hi : ℝ}
  {B : NativeBirthHeight S Q.chart a (S.f p) b}
  {F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))}
  (G : BornDeeperIncomingFlow (ε := ε) F)

local notation "L" => bornOldExitTime B ε (-R/2)
local notation "hStart" => S.f p+(-R/2)

structure OriginalMarkedStripAdmission (C : OriginalOldStrip F lo hi) : Prop where
  lower : lo < hStart-R/8
  upper : hStart < hi
  segment : ∀ s ∈ Icc 0 (R/8), ∀ z : Circle, bornDeeperExtension G (s,z) ∈ C.K

variable {C : OriginalOldStrip F lo hi} (N : NativeBornTubeFlow F C.K)

def originalNonlocalCylinder (q : ℝ × Circle) : W U :=
  N.flow (bornDeeperExit G q.2) q.1

omit [T2Space P] in
theorem originalNonlocalCylinder_zero (z : Circle) :
    originalNonlocalCylinder G N (0,z) = bornDeeperExit G z := N.zero _

omit [T2Space P] in
theorem originalNonlocalCylinder_smooth (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ContMDiff IC nativeModel ∞ (originalNonlocalCylinder G N) := by
  have hm : ContMDiff (𝓡 1) nativeModel ∞ (bornDeeperExit G) :=
    (bornFlowCylinder_smooth G hε hr).comp (contMDiff_const.prodMk contMDiff_id)
  exact N.smooth.comp (contMDiff_fst.prodMk (hm.comp contMDiff_snd))

theorem originalNonlocalCylinder_confine (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R) :
    ∀ s ∈ Icc 0 (hStart-lo), ∀ z : Circle,
      originalNonlocalCylinder G N (s,z) ∈ C.K ∧
        S.f (originalNonlocalCylinder G N (s,z)) = hStart-s := by
  have hRpos : 0 < R := hR ▸ B.δ_pos
  have h0 : (0:ℝ) ∈ Icc 0 (R/8) := ⟨le_rfl,by linarith⟩
  have hEnd (z : Circle) : S.f (bornDeeperExit G z) = hStart := by
    have hh := bornDeeperExtension_height G H hR h0 z
    rw [bornDeeperExtension_zero G H,sub_zero] at hh
    exact hh
  intro s hs z
  have hx := A.segment 0 h0 z
  rw [bornDeeperExtension_zero G H] at hx
  have hlev : S.f (bornDeeperExit G z) ∈ Ioo lo hi := by
    rw [hEnd]
    exact ⟨by linarith [A.lower],A.upper⟩
  have hs' : s ∈ Icc 0 (S.f (bornDeeperExit G z)-lo) := by rwa [hEnd]
  have hh := C.confine N hx hlev s hs'
  rw [hEnd] at hh
  exact hh

/-- A real open thickening of a compact time interval, including both ends. -/
theorem originalOld_interval_thicken {t : ℝ} {I : Set ℝ}
    (ht : 0 ≤ t) (hI : IsOpen I) (hsub : Icc 0 t ⊆ I) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (-δ) (t+δ) ⊆ I := by
  obtain ⟨r,hr,h0⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (hsub ⟨le_rfl,ht⟩))
  obtain ⟨s,hs,h1⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds (hsub ⟨ht,le_rfl⟩))
  let δ := min r s
  refine ⟨δ,lt_min hr hs,fun x hx => ?_⟩
  by_cases hneg : x < 0
  · apply h0
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_neg hneg]
    linarith [hx.1,min_le_left r s]
  · by_cases hhigh : t < x
    · apply h1
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hhigh)]
      linarith [hx.2,min_le_right r s]
    · exact hsub ⟨le_of_not_gt hneg,le_of_not_gt hhigh⟩

/-- Open overlap with the entire literal outgoing segment, obtained before
comparing solutions. This comparison preserves every original phase. -/
theorem originalNonlocal_initial_germ (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) (R/8+η), ∀ z : Circle,
      originalNonlocalCylinder G N (s,z) = bornDeeperExtension G (s,z) := by
  let : CompactSpace Circle := isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℂ) 1)
  let J := bornDeeperCoord G ⁻¹' ball (0:E5) R
  let V := J ∩ bornDeeperExtension G ⁻¹' (N.region ∩ nonlocalOldRegion F)
  have hJ : IsOpen J :=
    isOpen_ball.preimage (bornDeeperCoord_smooth G H hR hε hr).continuous
  have hV : IsOpen V := (bornDeeperExtension_smooth G H hR hε hr).continuousOn.isOpen_inter_preimage
    hJ (N.open_region.inter (isOpen_nonlocalOldRegion F))
  have hCompact : (Icc (0:ℝ) (R/8) ×ˢ (univ : Set Circle)) ⊆ V := by
    rintro ⟨s,z⟩ ⟨hs,_⟩
    exact ⟨(bornDeeperCoord_clear G H hR hs z).2.1,
      N.tube_in (A.segment s hs z), C.clear (A.segment s hs z)⟩
  obtain ⟨I,W,hI,_,hIT,hWU,hsub⟩ := generalized_tube_lemma isCompact_Icc isCompact_univ hV hCompact
  have hRpos : 0 < R := hR ▸ B.δ_pos
  obtain ⟨η,hη,hηI⟩ := originalOld_interval_thicken (by linarith : 0 ≤ R/8) hI hIT
  have hVmem (s : ℝ) (hs : s ∈ Ioo (-η) (R/8+η)) (z : Circle) : (s,z) ∈ V :=
    hsub (show (s,z) ∈ I ×ˢ W from ⟨hηI hs,hWU (mem_univ _)⟩)
  refine ⟨η,hη,fun s hs z => ?_⟩
  have hE : IsMIntegralCurveOn (fun t => bornDeeperExtension G (t,z))
      N.field (Ioo (-η) (R/8+η)) := by
    intro t ht
    have h := hVmem t ht z
    have he := N.eq_old_nonlocal h.2.1 h.2.2
    rw [he]
    exact (bornDeeperExtension_integral G H hR h.1).hasMFDerivWithinAt
  have hint (t : ℝ) (ht : t ∈ Ioo (-η) (R/8+η)) :
      fiveModel.IsInteriorPoint (bornDeeperExtension G (t,z)) :=
    (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp
      ((hVmem t ht z).2.2.1)
  have he := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
    (t₀ := 0) (show (0:ℝ) ∈ Ioo (-η) (R/8+η) from ⟨by linarith,by linarith⟩)
    hint (N.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hE
    ((N.integral (bornDeeperExit G z)).isMIntegralCurveOn _)
    ((bornDeeperExtension_zero G H z).trans (N.zero _).symm)
  exact (he hs).symm

theorem originalNonlocal_incoming_germ (A : OriginalMarkedStripAdmission G C)
    (H : BornDeeperOutlet G) (hR : B.δ = R)
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-η) η, ∀ z : Circle,
      originalNonlocalCylinder G N (s,z) = bornFlowCylinder G ε (L+s,z) := by
  obtain ⟨u,hu,hA⟩ := originalNonlocal_initial_germ G N A H hR hε hr
  obtain ⟨v,hv,hG⟩ := bornDeeperExtension_uniform_germ G H hR hε hr
  have hpos : 0 < R := hR ▸ B.δ_pos
  refine ⟨min u v,lt_min hu hv,fun s hs z => ?_⟩
  exact (hA s ⟨by linarith [hs.1,min_le_left u v],by linarith [hs.2,min_le_left u v]⟩ z).trans
    (hG s ⟨by linarith [hs.1,min_le_right u v],hs.2.trans_le (min_le_right u v)⟩ z)

end Poincare4D.B2S
