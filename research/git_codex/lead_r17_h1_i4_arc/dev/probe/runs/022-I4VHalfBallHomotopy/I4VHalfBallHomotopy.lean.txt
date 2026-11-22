import I4VPathTransport
import ARCJoinedTips

/-!
# Interval Paths & Straightened Half-Ball Homotopies (`I4VHalfBallHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `clampIcc`, `requestSourceDom`, `requestTargetDom`, `liftedRequestPathDom`, `seedTipDom`,
   `axisTipDom`, `seedTraceDom`, `axisDom`, `seedPathDom`, `axisPathDom`.
2. `intervalPath` & `intervalPath_split`: affine paths in any topological space and homotopy
   equivalence of splitting at an intermediate point.
3. `halfBall_paths_homotopic` & `halfBall_exterior_join`: straight-line homotopies and exterior
   joins inside straightened endpoint collar half-balls.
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

def clampIcc {a b : ℝ} (_hab : a ≤ b) (x : ℝ) : ℝ := max a (min b x)

lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc hab x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampIcc_eq {a b : ℝ} (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a b) : clampIcc hab x = x := by
  simp [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

lemma clampIcc_cont {a b : ℝ} (hab : a ≤ b) : Continuous (clampIcc hab) :=
  continuous_const.max (continuous_const.min continuous_id)

def requestSourceDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) : Dom N A :=
  ⟨requestSource A, requestSource_mem_dom N A⟩

def requestTargetDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) : Dom N A :=
  ⟨requestTarget A, requestTarget_mem_dom N A⟩

theorem liftedRequestPath_mem_dom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (t : unitInterval) : liftedRequestPath A t ∈ Dom N A := by
  by_cases h0 : t = 0
  · subst h0; rw [(liftedRequestPath A).source]; exact requestSource_mem_dom N A
  · by_cases h1 : t = 1
    · subst h1; rw [(liftedRequestPath A).target]; exact requestTarget_mem_dom N A
    · exact exterior_subset_dom N A (liftedRequestPath_exterior A t h0 h1)

def liftedRequestPathDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) :
    Path (requestSourceDom N A) (requestTargetDom N A) :=
  ⟨⟨fun t => ⟨liftedRequestPath A t, liftedRequestPath_mem_dom N A t⟩,
    (liftedRequestPath A).continuous.subtype_mk _⟩,
    Subtype.ext (liftedRequestPath A).source, Subtype.ext (liftedRequestPath A).target⟩

def seedTipDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (B : Seed N A) : Dom N A :=
  ⟨B.tip, exterior_subset_dom N A B.tip_exterior⟩

def axisTipDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (C : TargetCollar N A) : Dom N A :=
  ⟨C.axis (3 * C.ε), exterior_subset_dom N A (supplied_axis_exterior C (by linarith [C.positive]) le_rfl)⟩

theorem seedTrace_mem_dom {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (B : Seed N A) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : seedTrace B s ∈ Dom N A := by
  rcases eq_or_lt_of_le hs.1 with rfl | hlt
  · rw [seedTrace_source]; exact requestSource_mem_dom N A
  · exact exterior_subset_dom N A (seedTrace_exterior B hlt hs.2)

theorem axis_mem_dom {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (C : TargetCollar N A) {s : ℝ} (hs : s ∈ Icc 0 (3 * C.ε)) : C.axis s ∈ Dom N A := by
  have hp := supplied_axis_profile C hs
  exact ⟨hp.2.1, by linarith [hp.1, hs.1]⟩

/-- Affine path in any topological space along a continuous map on `[a, b]`. -/
def intervalPath {Z : Type*} [TopologicalSpace Z] (f : ℝ → Z) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) : Path (f a) (f b) :=
  ⟨⟨fun t => f (a + (b - a) * (t : ℝ)), hf.comp_continuous
    (continuous_const.add (continuous_const.mul continuous_subtype_val)) (fun t =>
      ⟨by nlinarith [unitInterval.nonneg t, sub_nonneg.mpr hab],
       by nlinarith [unitInterval.le_one t, sub_nonneg.mpr hab]⟩)⟩,
    by simp, by simp only [Set.Icc.coe_one, mul_one, add_sub_cancel]⟩

@[simp] lemma intervalPath_apply {Z : Type*} [TopologicalSpace Z] (f : ℝ → Z) {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (t : unitInterval) :
    intervalPath f hab hf t = f (a + (b - a) * (t : ℝ)) := rfl

theorem intervalPath_split {Z : Type*} [TopologicalSpace Z] (f : ℝ → Z) {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Path.Homotopic
      ((intervalPath f hac (hf.mono (Icc_subset_Icc_right hcb))).trans
        (intervalPath f hcb (hf.mono (Icc_subset_Icc_left hac))))
      (intervalPath f (hac.trans hcb) hf) := by
  let p1 : Path a c := intervalPath id hac continuous_id.continuousOn
  let p2 : Path c b := intervalPath id hcb continuous_id.continuousOn
  let p12 : Path a b := p1.trans p2
  let q : Path a b := intervalPath id (hac.trans hcb) continuous_id.continuousOn
  have hp12_mem (t : unitInterval) : p12 t ∈ Icc a b := by
    change (p1.trans p2) t ∈ Icc a b; rw [Path.trans_apply]; split_ifs with h
    · exact ⟨by dsimp [p1, intervalPath]; nlinarith [unitInterval.nonneg t, sub_nonneg.mpr hac],
        by dsimp [p1, intervalPath]; nlinarith [sub_nonneg.mpr hac, hcb]⟩
    · exact ⟨by dsimp [p2, intervalPath]; nlinarith [sub_nonneg.mpr hcb, hac],
        by dsimp [p2, intervalPath]; nlinarith [unitInterval.le_one t, sub_nonneg.mpr hcb]⟩
  have hq_mem (t : unitInterval) : q t ∈ Icc a b :=
    ⟨by dsimp [q, intervalPath]; nlinarith [unitInterval.nonneg t, sub_nonneg.mpr (hac.trans hcb)],
     by dsimp [q, intervalPath]; nlinarith [unitInterval.le_one t, sub_nonneg.mpr (hac.trans hcb)]⟩
  have hcomb (z : unitInterval × unitInterval) :
      (1 - (z.1 : ℝ)) * p12 z.2 + (z.1 : ℝ) * q z.2 ∈ Icc a b :=
    convex_Icc a b (hp12_mem z.2) (hq_mem z.2) (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _)
  have hcont : Continuous (fun z : unitInterval × unitInterval =>
      f ((1 - (z.1 : ℝ)) * p12 z.2 + (z.1 : ℝ) * q z.2)) :=
    hf.comp_continuous
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (p12.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul (q.continuous.comp continuous_snd)))
      hcomb
  refine ⟨{
    toFun := fun z => f ((1 - (z.1 : ℝ)) * p12 z.2 + (z.1 : ℝ) * q z.2)
    continuous_toFun := hcont
    map_zero_left := fun t => by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      change f ((p1.trans p2) t) =
        ((intervalPath f hac (hf.mono (Icc_subset_Icc_right hcb))).trans
          (intervalPath f hcb (hf.mono (Icc_subset_Icc_left hac)))) t
      rw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]; rfl
    prop' := fun u t ht => by
      change f ((1 - (u : ℝ)) * p12 t + (u : ℝ) * q t) = _
      have heq : q t = p12 t := by
        rcases ht with rfl | rfl
        · rw [q.source, p12.source]
        · rw [q.target, p12.target]
      rw [heq]; ring_nf
      change f (p12 t) = _; rcases ht with rfl | rfl
      · rw [p12.source]; exact (Path.source _).symm
      · rw [p12.target]; exact (Path.target _).symm }⟩

def seedTraceDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (B : Seed N A) (s : ℝ) : Dom N A :=
  ⟨seedTrace B (clampIcc (by norm_num : (-1 : ℝ) ≤ 1) s), seedTrace_mem_dom N B (clampIcc_mem _ s)⟩

lemma seedTraceDom_cont {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (B : Seed N A) :
    Continuous (seedTraceDom N A B) :=
  ((seedTrace_continuous B).comp (clampIcc_cont _)).subtype_mk _

lemma seedTraceDom_eq {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (B : Seed N A)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : (seedTraceDom N A B s).val = seedTrace B s := by
  change seedTrace B (clampIcc _ s) = seedTrace B s; rw [clampIcc_eq _ hs]

def seedPathDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (B : Seed N A) :
    Path (requestSourceDom N A) (seedTipDom N A B) :=
  (intervalPath (seedTraceDom N A B) (by norm_num : (-1 : ℝ) ≤ 1) (seedTraceDom_cont N A B).continuousOn).cast
    (Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_source B)).symm)
    (Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_tip B)).symm)

def axisDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (C : TargetCollar N A) (s : ℝ) : Dom N A :=
  ⟨C.axis (clampIcc (by linarith [C.positive] : (0 : ℝ) ≤ 3 * C.ε) s), axis_mem_dom N C (clampIcc_mem _ s)⟩

lemma axisDom_cont {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (C : TargetCollar N A) :
    Continuous (axisDom N A C) :=
  ((supplied_axis_continuousOn C).comp_continuous (clampIcc_cont _) fun s => by
    have hm := clampIcc_mem (by linarith [C.positive] : (0 : ℝ) ≤ 3 * C.ε) s
    exact ⟨by linarith [hm.1, C.positive], by linarith [hm.2, C.positive]⟩).subtype_mk _

lemma axisDom_eq {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (C : TargetCollar N A)
    {s : ℝ} (hs : s ∈ Icc 0 (3 * C.ε)) : (axisDom N A C s).val = C.axis s := by
  change C.axis (clampIcc _ s) = C.axis s; rw [clampIcc_eq _ hs]

def axisPathDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) (C : TargetCollar N A) :
    Path (requestTargetDom N A) (axisTipDom N A C) :=
  (intervalPath (axisDom N A C) (by linarith [C.positive] : (0 : ℝ) ≤ 3 * C.ε) (axisDom_cont N A C).continuousOn).cast
    (Subtype.ext ((axisDom_eq N A C ⟨le_rfl, by linarith [C.positive]⟩).trans (supplied_axis_target C)).symm)
    (Subtype.ext (axisDom_eq N A C ⟨by linarith [C.positive], le_rfl⟩).symm)

/-- Any two paths inside a straightened collar half-ball `D.chart.symm '' (ball 0 r ∩ {u | 0 ≤ u.2})`
with the same endpoints are path-homotopic rel endpoints in `Dom N A`. -/
theorem halfBall_paths_homotopic {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (D : TargetCollar N A) (hD : ∀ w ∈ D.chart.source, w.val ∈ A.support ∧ (D.chart w).2 = N.c - N.ρ w.val)
    {r : ℝ} (hrD : ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r ⊆ D.chart.target)
    {x y : Dom N A} (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ D.chart.source ∧ D.chart (p t).val ∈ ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r)
    (hq : ∀ t, (q t).val ∈ D.chart.source ∧ D.chart (q t).val ∈ ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r) :
    Path.Homotopic p q := by
  let E := EuclideanSpace ℝ (Fin D.dim) × ℝ
  let H : Set E := ball 0 r ∩ {u | 0 ≤ u.2}
  have hH : Convex ℝ H := (convex_ball (0 : E) r).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin D.dim)) ℝ))
  have hm (w : Dom N A) (hw : w.val ∈ D.chart.source ∧ D.chart w.val ∈ ball (0 : E) r) : D.chart w.val ∈ H :=
    ⟨hw.2, by change 0 ≤ (D.chart w.val).2; rw [(hD w.val hw.1).2]; linarith [w.property.2]⟩
  have hcomb (z : unitInterval × unitInterval) :
      (1 - (z.1 : ℝ)) • D.chart (p z.2).val + (z.1 : ℝ) • D.chart (q z.2).val ∈ H :=
    hH (hm _ (hp z.2)) (hm _ (hq z.2)) (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _)
  have hmaps (u : E) (hu : u ∈ H) : D.chart.symm u ∈ Dom N A := by
    have hut : u ∈ D.chart.target := hrD hu.1
    have hys := D.chart.map_target hut
    have h2 := (hD _ hys).2
    rw [D.chart.right_inv hut] at h2
    have hu2 : 0 ≤ u.2 := hu.2
    exact ⟨(hD _ hys).1, by linarith⟩
  have hcp : Continuous (fun t => D.chart (p t).val) :=
    D.chart.continuousOn.comp_continuous (continuous_subtype_val.comp p.continuous) (fun t => (hp t).1)
  have hcq : Continuous (fun t => D.chart (q t).val) :=
    D.chart.continuousOn.comp_continuous (continuous_subtype_val.comp q.continuous) (fun t => (hq t).1)
  have hcont : Continuous (fun z : unitInterval × unitInterval =>
      D.chart.symm ((1 - (z.1 : ℝ)) • D.chart (p z.2).val + (z.1 : ℝ) • D.chart (q z.2).val)) :=
    D.chart.symm.continuousOn.comp_continuous
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hcp.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hcq.comp continuous_snd)))
      (fun z => hrD (hcomb z).1)
  exact ⟨{
    toFun := fun z => ⟨D.chart.symm ((1 - (z.1 : ℝ)) • D.chart (p z.2).val + (z.1 : ℝ) • D.chart (q z.2).val),
      hmaps _ (hcomb z)⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact D.chart.left_inv (hp t).1)
    map_one_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact D.chart.left_inv (hq t).1)
    prop' := fun u t ht => Subtype.ext (by
      change D.chart.symm ((1 - (u : ℝ)) • D.chart (p t).val + (u : ℝ) • D.chart (q t).val) = (p t).val
      have heq : (q t).val = (p t).val := by
        rcases ht with rfl | rfl
        · rw [q.source, p.source]
        · rw [q.target, p.target]
      rw [heq, ← add_smul, sub_add_cancel, one_smul]; exact D.chart.left_inv (hp t).1) }⟩

/-- Straight-line path between two exterior points inside a straightened collar open half-ball,
staying strictly inside `exterior A`. -/
theorem halfBall_exterior_join {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (D : TargetCollar N A) (hD : ∀ w ∈ D.chart.source, w.val ∈ A.support ∧ (D.chart w).2 = N.c - N.ρ w.val)
    {r : ℝ} (hrD : ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r ⊆ D.chart.target)
    {x y : Dom N A} (hx : x.val ∈ D.chart.source ∧ D.chart x.val ∈ ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r)
    (hy : y.val ∈ D.chart.source ∧ D.chart y.val ∈ ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r)
    (hxE : x.val ∈ exterior A) (hyE : y.val ∈ exterior A) :
    ∃ j : Path x y, (∀ t, (j t).val ∈ exterior A) ∧
      (∀ t, (j t).val ∈ D.chart.source ∧ D.chart (j t).val ∈ ball (0 : EuclideanSpace ℝ (Fin D.dim) × ℝ) r) := by
  let E := EuclideanSpace ℝ (Fin D.dim) × ℝ
  let H : Set E := ball 0 r ∩ {u | 0 < u.2}
  have hH : Convex ℝ H := (convex_ball (0 : E) r).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin D.dim)) ℝ))
  have hpos (w : St A) (hw : w ∈ D.chart.source ∧ D.chart w ∈ ball (0 : E) r) (hwE : w ∈ exterior A) :
      D.chart w ∈ H :=
    ⟨hw.2, by change 0 < (D.chart w).2; rw [(hD w hw.1).2]; exact (positive_depth_iff_outside N w.val).mpr hwE.2⟩
  have hcomb (t : unitInterval) :
      (1 - (t : ℝ)) • D.chart x.val + (t : ℝ) • D.chart y.val ∈ H :=
    hH (hpos x.val hx hxE) (hpos y.val hy hyE) (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 _)
  have hmaps (u : E) (hu : u ∈ H) : D.chart.symm u ∈ exterior A := by
    have hut : u ∈ D.chart.target := hrD hu.1
    have hys := D.chart.map_target hut
    refine ⟨(hD _ hys).1, (positive_depth_iff_outside N _).mp ?_⟩
    rw [← (hD _ hys).2, D.chart.right_inv hut]; exact hu.2
  have hcont : Continuous (fun t : unitInterval =>
      D.chart.symm ((1 - (t : ℝ)) • D.chart x.val + (t : ℝ) • D.chart y.val)) :=
    D.chart.symm.continuousOn.comp_continuous
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
      (fun t => hrD (hcomb t).1)
  refine ⟨⟨⟨fun t => ⟨D.chart.symm ((1 - (t : ℝ)) • D.chart x.val + (t : ℝ) • D.chart y.val),
      exterior_subset_dom N A (hmaps _ (hcomb t))⟩, hcont.subtype_mk _⟩,
      Subtype.ext (by simp [D.chart.left_inv hx.1]), Subtype.ext (by simp [D.chart.left_inv hy.1])⟩,
    fun t => hmaps _ (hcomb t), fun t => ⟨D.chart.map_target (hrD (hcomb t).1), by
      change D.chart (D.chart.symm ((1 - (t : ℝ)) • D.chart x.val + (t : ℝ) • D.chart y.val)) ∈ ball 0 r
      rw [D.chart.right_inv (hrD (hcomb t).1)]; exact (hcomb t).1⟩⟩

end Poincare4D.H1.Handle.I4V
