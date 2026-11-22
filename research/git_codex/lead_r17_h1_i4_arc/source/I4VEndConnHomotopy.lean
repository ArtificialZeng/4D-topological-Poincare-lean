import I4VEndPrepareHomotopy
import ARCActualConnector

/-!
# Homotopy-Retaining Target Connector (`I4VEndConnHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `connectorPathDom`: the curve `[-1, 1] → Dom N A` traced by a `Connector D`.
2. `homotopic_connector_for_prepared`: upgrades `ARCActualConnector.connector_for_prepared` using
   the convex tube `ball 0 r` of `connector_height_tube`, returning `K : Connector D` together with
   a path homotopy rel endpoints in `Dom N A` from `connectorPathDom N A K` to `(axisPathDom N A C).symm`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4U Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem connector_mem_dom {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    {C : TargetCollar N A} {D : Prepared N A C} (K : Connector D) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : K.core (EuclideanSpace.single 0 s) ∈ Dom N A := by
  have hd : EuclideanSpace.single 0 s ∈ coreDom A.placement 1 := single_mem_coreDom A hs
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · have hfin : (K.core (EuclideanSpace.single 0 1)).val = A.target := K.finish
    exact ⟨hfin.symm ▸ A.in_support ⟨1, A.path.target⟩, by rw [hfin]; exact ((neat_frontier_eq N).subset A.target_frontier).le⟩
  · have hne : EuclideanSpace.single 0 s ≠ right := fun he => by
      have := congrArg connectorCoord he; rw [connectorCoord_single] at this
      have : s = 1 := by simpa [right] using this
      linarith
    exact exterior_subset_dom N A ⟨K.support ⟨_, hd, rfl⟩, K.outside _ hd hne⟩

def connectorDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    {C : TargetCollar N A} {D : Prepared N A C} (K : Connector D) (s : ℝ) : Dom N A :=
  ⟨K.core (EuclideanSpace.single 0 (clampIcc (by norm_num : (-1 : ℝ) ≤ 1) s)),
    connector_mem_dom N K (clampIcc_mem _ s)⟩

lemma connectorDom_cont {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    {C : TargetCollar N A} {D : Prepared N A C} (K : Connector D) :
    Continuous (connectorDom N A K) :=
  (((Topology.IsInducing.subtypeVal.continuous_iff.mpr K.smooth.continuous).comp
    connectorLine_contDiff.continuous).comp (clampIcc_cont _)).subtype_mk _

lemma connectorDom_eq {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    {C : TargetCollar N A} {D : Prepared N A C} (K : Connector D)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (connectorDom N A K s).val = K.core (EuclideanSpace.single 0 s) := by
  change K.core (EuclideanSpace.single 0 (clampIcc _ s)) = _; rw [clampIcc_eq _ hs]

def connectorPathDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    {C : TargetCollar N A} {D : Prepared N A C} (K : Connector D) :
    Path (seedTipDom N A D.seed) (requestTargetDom N A) :=
  (intervalPath (connectorDom N A K) (by norm_num : (-1 : ℝ) ≤ 1) (connectorDom_cont N A K).continuousOn).cast
    (Subtype.ext ((connectorDom_eq N A K (s := -1) (by norm_num)).trans
      (show K.core (EuclideanSpace.single 0 (-1)) = D.seed.tip from K.start)).symm)
    (Subtype.ext (Subtype.ext ((congrArg Subtype.val (connectorDom_eq N A K (s := 1) (by norm_num))).trans
      (show (K.core (EuclideanSpace.single 0 1)).val = A.target from K.finish))).symm)

/-- Homotopy-retaining connector: upgrades `connector_for_prepared` using the convex ball `ball 0 r`
from `connector_height_tube`, giving `K : Connector D` homotopic in `Dom N A` to `(axisPathDom C).symm`! -/
theorem homotopic_connector_for_prepared {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (C : TargetCollar N A) (D : Prepared N A C) :
    ∃ K : Connector D,
      Path.Homotopic
        ((connectorPathDom N A K).cast (Subtype.ext D.tip.symm) rfl)
        (axisPathDom N A C).symm := by
  let L := 3 * C.ε
  have hL : 0 < L := by dsimp [L]; linarith [C.positive]
  obtain ⟨Kcut⟩ := actual_connector_cutoff C D
  obtain ⟨r, hr, V, hV, hIV, htube⟩ := connector_height_tube C Kcut.smooth
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin C.dim)) := by
    simpa using (show 2 ≤ C.dim by have := C.three_le; omega)
  obtain ⟨v, hv, hAvoid⟩ := ARC.connector_middle_avoidance_on hdim (connector_seed_read_smooth C D) Kcut.smooth hr
  have hintersection := original_seed_graph_intersection C D Kcut v (fun s hs => (htube v hv s (hIV hs)).1) hAvoid
  obtain ⟨clip, hclip_sm, hclipV, hclipid⟩ := smooth_clip_interval hL hV hIV
  let p := connectorPoint Kcut.χ v
  let depth := connectorDepth L
  let f : Disk 1 → St A := fun x => C.chart.symm (p (clip (depth x)))
  have hdepth (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : depth x ∈ Icc 0 L := connectorDepth_mem_Icc A hL hx
  have hleft : left ∈ coreDom A.placement 1 := single_mem_coreDom A (by norm_num [mem_Icc])
  have hright : right ∈ coreDom A.placement 1 := right_mem_seed_coreDom A
  have hψ : ContDiff ℝ ∞ (fun x => p (clip (depth x))) :=
    (connectorPoint_contDiff Kcut.smooth v).comp (hclip_sm.comp (connectorDepth_contDiff L))
  have hfs : ContMDiff 𝓘(ℝ, Disk 1) nativeModel ∞ (ambient f) := fun x => by
    change ContMDiffAt 𝓘(ℝ, Disk 1) nativeModel ∞
      ((fun y => (C.chart.symm y).val) ∘ (fun y => p (clip (depth y)))) x
    exact (C.smooth_inverse.contMDiffAt
      (C.chart.open_target.mem_nhds (htube v hv _ (hclipV (depth x))).1)).comp x hψ.contMDiff.contMDiffAt
  have hclip (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : (fun y => clip (depth y)) =ᶠ[𝓝 x] depth :=
    (hclipid (depth x) (hdepth x hx)).comp_tendsto (connectorDepth_contDiff L).continuous.continuousAt
  have hf (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : f x = C.chart.symm (p (depth x)) := by
    change C.chart.symm (p (clip (depth x))) = C.chart.symm (p (depth x))
    rw [show clip (depth x) = depth x from (hclip x hx).self_of_nhds]
  have hchart (s : ℝ) (hs : s ∈ Icc 0 L) : p s ∈ C.chart.target := (htube v hv s (hIV hs)).1
  have hχ0 : Kcut.χ 0 = 0 := Kcut.zero_off 0 (fun h => (not_lt_of_ge Kcut.lo_pos.le) h.1)
  have hχL : Kcut.χ L = 0 := Kcut.zero_off L (fun h => (not_lt_of_ge Kcut.hi_lt.le) h.2)
  have hstrict (u : unitInterval) : StrictAntiOn (connectorHeight C ∘ connectorPoint Kcut.χ ((u : ℝ) • v)) (Icc 0 L) := by
    have huv : (u : ℝ) • v ∈ ball (0 : EuclideanSpace ℝ (Fin C.dim)) r := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg u.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) u.property.2).trans_lt (mem_ball_zero_iff.mp hv)
    exact connector_height_strictAnti C Kcut.smooth ((u : ℝ) • v)
      (fun s hs => ⟨(htube _ huv s (hIV hs)).1, (htube _ huv s (hIV hs)).2.2⟩)
  have hbase (u : unitInterval) : (connectorHeight C ∘ connectorPoint Kcut.χ ((u : ℝ) • v)) 0 = N.c := by
    simpa only [comp_apply, connectorPoint, hχ0, zero_smul, connectorHeight, sub_zero] using C.level 0 ⟨le_rfl, by linarith [C.positive]⟩
  have hder (x : Disk 1) (hx : x ∈ coreDom A.placement 1) :
      fderiv ℝ (N.ρ ∘ ambient f) x = (connectorSlope C Kcut.χ v (depth x) * (-L / 2)) • connectorCoord := by
    have h := connector_graph_height_hasDerivAt C Kcut.smooth v (depth x) (hchart _ (hdepth x hx))
    have hc := h.comp_hasFDerivAt x (connectorDepth_hasFDerivAt L x)
    have he : (N.ρ ∘ ambient f) =ᶠ[𝓝 x] (connectorHeight C ∘ p) ∘ depth := by
      filter_upwards [hclip x hx] with y hy
      change connectorHeight C (p (clip (depth y))) = connectorHeight C (p (depth y))
      rw [show clip (depth y) = depth y from hy]
    exact he.fderiv_eq.trans (by simpa only [smul_smul] using hc.fderiv)
  have hcoef (x : Disk 1) (hx : x ∈ coreDom A.placement 1) : 0 < connectorSlope C Kcut.χ v (depth x) * (-L / 2) :=
    mul_pos_of_neg_of_neg (htube v hv _ (hIV (hdepth x hx))).2.2 (by linarith)
  let b := min 1 ((L - Kcut.hi) / L)
  let K : Connector D := {
    core := f, smooth := hfs
    injOn := fun x hx y hy hxy => by
      have h := congrArg C.chart hxy
      rw [hf x hx, hf y hy, C.chart.right_inv (hchart _ (hdepth x hx)), C.chart.right_inv (hchart _ (hdepth y hy))] at h
      exact connectorDepth_injective hL (congrArg Prod.snd h)
    immersion := fun x hx a b' hab => by
      have hchain := mfderiv_comp x
        (N.smooth.contMDiffAt.mdifferentiableAt (by simp)) (hfs.contMDiffAt.mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv, hder x hx] at hchain
      have h := congrArg (mfderiv nativeModel 𝓘(ℝ) N.ρ (ambient f x)) hab
      exact connectorCoord_injective (mul_left_cancel₀ (ne_of_gt (hcoef x hx))
        ((DFunLike.congr_fun hchain a).trans (h.trans (DFunLike.congr_fun hchain b').symm)))
    start := by rw [hf left hleft]; dsimp only [depth]; rw [connectorDepth_left]; simpa only [p, connectorPoint, hχL, zero_smul, TargetCollar.axis, L] using D.tip.symm
    finish := by rw [hf right hright]; dsimp only [depth]; rw [connectorDepth_right]; simpa only [p, connectorPoint, hχ0, zero_smul] using C.center
    outside := fun x hx hne => by
      have hpos : 0 < depth x := lt_of_le_of_ne (hdepth x hx).1 (fun he => hne (connectorDepth_injective hL (he.symm.trans (connectorDepth_right L).symm)))
      have hv1 := hstrict 1 ⟨le_rfl, hL.le⟩ (hdepth x hx) hpos
      simp only [Set.Icc.coe_one, one_smul] at hv1
      apply (positive_depth_iff_outside N (f x).val).mp; rw [hf x hx]
      exact sub_pos.mpr ((by simpa using hbase 1) ▸ hv1)
    support := by rintro _ ⟨x, hx, rfl⟩; change (f x).val ∈ A.support; rw [hf x hx]; exact (htube v hv _ (hIV (hdepth x hx))).2.1
    transverse := by
      change 0 < fderiv ℝ (N.ρ ∘ ambient f) right right; rw [hder right hright, _root_.smul_apply, smul_eq_mul]
      rw [show connectorCoord right = 1 from connectorCoord_single 1, mul_one]; exact hcoef right hright
    intersection := Subset.antisymm (fun z ⟨hseed, x, hx, hxz⟩ => hintersection ▸ ⟨hseed, depth x, hdepth x hx, (hf x hx).symm.trans hxz⟩)
      (fun z hz => by subst hz; exact ⟨⟨right, hright, rfl⟩, ⟨left, hleft, by rw [hf left hleft]; dsimp only [depth]; rw [connectorDepth_left]; simpa only [p, connectorPoint, hχL, zero_smul, TargetCollar.axis, L] using D.tip.symm⟩⟩)
    b := b, d := L / 2, b_pos := lt_min zero_lt_one (div_pos (sub_pos.mpr Kcut.hi_lt) hL), b_le := min_le_left _ _, d_pos := half_pos hL
    straight := fun t ht => by
      have hb1 : b ≤ 1 := min_le_left _ _
      have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1, by linarith [ht.2, hb1]⟩
      have hbd : b * L ≤ L - Kcut.hi := (le_div_iff₀ hL).mp (min_le_right _ _)
      have hmul : (t + 1) * L ≤ b * L := mul_le_mul_of_nonneg_right (by linarith [ht.2]) hL.le
      have hwin : Kcut.hi ≤ L - L / 2 * (t + 1) := by nlinarith [ht.1, hL, hbd, hmul]
      rw [hf _ (single_mem_coreDom A ht'), show depth (EuclideanSpace.single 0 t) = L - L / 2 * (t + 1) from connectorDepth_straight L t]
      simp only [p, connectorPoint, Kcut.zero_off _ (fun h => (not_lt_of_ge hwin) h.2), zero_smul, TargetCollar.axis, L] }
  have huv_ball (u : unitInterval) : (1 - (u : ℝ)) • v ∈ ball (0 : EuclideanSpace ℝ (Fin C.dim)) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr u.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg v) (sub_le_self 1 u.property.1)).trans_lt (mem_ball_zero_iff.mp hv)
  have hs_Icc (t : unitInterval) : L * (1 - (t : ℝ)) ∈ Icc 0 L :=
    ⟨mul_nonneg hL.le (sub_nonneg.mpr t.property.2), mul_le_of_le_one_right hL.le (sub_le_self 1 t.property.1)⟩
  have hH_mem (z : unitInterval × unitInterval) :
      C.chart.symm (connectorPoint Kcut.χ ((1 - (z.1 : ℝ)) • v) (L * (1 - (z.2 : ℝ)))) ∈ Dom N A := by
    have ht' := htube _ (huv_ball z.1) _ (hIV (hs_Icc z.2))
    refine ⟨ht'.2.1, ?_⟩
    rcases eq_or_lt_of_le (hs_Icc z.2).1 with h0 | hpos
    · rw [← h0]; exact le_of_eq (by simpa [connectorHeight, unitInterval.coe_symm_eq] using hbase (unitInterval.symm z.1))
    · have hle := (hstrict (unitInterval.symm z.1) ⟨le_rfl, hL.le⟩ (hs_Icc z.2) hpos).le
      rw [hbase (unitInterval.symm z.1)] at hle
      simpa only [Function.comp_apply, connectorHeight, unitInterval.coe_symm_eq] using hle
  have hH_cont : Continuous (fun z : unitInterval × unitInterval =>
      C.chart.symm (connectorPoint Kcut.χ ((1 - (z.1 : ℝ)) • v) (L * (1 - (z.2 : ℝ))))) :=
    C.chart.symm.continuousOn.comp_continuous
      (((Kcut.smooth.continuous.comp (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))).smul
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const)).prodMk
        (continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))
      (fun z => (htube _ (huv_ball z.1) _ (hIV (hs_Icc z.2))).1)
  refine ⟨K, ⟨{
    toFun := fun z => ⟨C.chart.symm (connectorPoint Kcut.χ ((1 - (z.1 : ℝ)) • v) (L * (1 - (z.2 : ℝ)))), hH_mem z⟩
    continuous_toFun := hH_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul]
      change C.chart.symm (p (L * (1 - (t : ℝ)))) = (connectorPathDom N A K t).val
      simp only [connectorPathDom, Path.cast_coe, intervalPath_apply]
      have hm : -1 + (1 - -1) * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [unitInterval.nonneg t], by nlinarith [unitInterval.le_one t]⟩
      rw [connectorDom_eq N A K hm]
      change C.chart.symm (p (L * (1 - (t : ℝ)))) = f (EuclideanSpace.single 0 (-1 + (1 - -1) * (t : ℝ)))
      rw [hf _ (single_mem_coreDom A hm), show depth (EuclideanSpace.single 0 (-1 + (1 - -1) * (t : ℝ))) = L * (1 - (t : ℝ)) by
        dsimp only [depth]; rw [connectorDepth_formula, connectorCoord_single]; ring])
    map_one_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_one, sub_self, zero_smul, connectorPoint, smul_zero]
      change C.axis (L * (1 - (t : ℝ))) = ((axisPathDom N A C).symm t).val
      rw [Path.symm_apply]; simp only [axisPathDom, Path.cast_coe, Function.comp_apply, intervalPath_apply]
      have hm : 0 + (3 * C.ε - 0) * (unitInterval.symm t : ℝ) ∈ Icc 0 (3 * C.ε) :=
        ⟨by nlinarith [C.positive, unitInterval.nonneg (unitInterval.symm t)],
         by nlinarith [C.positive, unitInterval.le_one (unitInterval.symm t)]⟩
      rw [axisDom_eq N A C hm]; congr 1; simp [L, unitInterval.coe_symm_eq])
    prop' := fun u t ht => Subtype.ext (by
      rcases ht with rfl | rfl
      · change C.chart.symm (connectorPoint Kcut.χ ((1 - (u : ℝ)) • v) (L * (1 - ((0 : unitInterval) : ℝ)))) =
          (((connectorPathDom N A K).cast (Subtype.ext (a1 := axisTipDom N A C) D.tip.symm) rfl) 0).val
        simp only [Set.Icc.coe_zero, sub_zero, mul_one, connectorPoint, hχL, zero_smul]
        rw [Path.source]; rfl
      · change C.chart.symm (connectorPoint Kcut.χ ((1 - (u : ℝ)) • v) (L * (1 - ((1 : unitInterval) : ℝ)))) =
          (((connectorPathDom N A K).cast (Subtype.ext (a1 := axisTipDom N A C) D.tip.symm) rfl) 1).val
        simp only [Set.Icc.coe_one, sub_self, mul_zero, connectorPoint, hχ0, zero_smul]
        rw [Path.target]; exact supplied_axis_target C) }⟩⟩

end Poincare4D.H1.Handle.I4V
