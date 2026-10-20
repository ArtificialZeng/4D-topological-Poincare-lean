import NativeRegularFlowDomain
import DifferentialGeometry.Topology.Morse.Strip.TrajectoryCutoff

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
namespace RelativeGradientFlow
variable {D:GradientLikeStrip fiveModel g a b crit} (F:RelativeGradientFlow D)

def rightThick (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c r : ℝ) : Set (CappedCylinder (U:Set P)) :=
  F.flow (g p + ε - c) '' ((D.chart p hp).χ '' (D.chart p hp).rightTube ε r)

def leftThick (q : (CappedCylinder (U:Set P))) (hq : q ∈ crit) (ε c r : ℝ) : Set (CappedCylinder (U:Set P)) :=
  F.flow (g q - ε - c) '' ((D.chart q hq).χ '' (D.chart q hq).leftTube ε r)

def thick (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c r : ℝ) : Set (CappedCylinder (U:Set P)) :=
  if g p < c then F.rightThick p hp ε c r else F.leftThick p hp ε c r

omit [T2Space P] in
theorem isCompact_rightThick (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r : ℝ} (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε)
    (hR : 3 * ε ≤ (D.chart p hp).R ^ 2) (c : ℝ) : IsCompact (F.rightThick p hp ε c r) :=
  ((D.chart p hp).isCompact_image_rightTube hε hr hR).image (F.continuous_flow _)

omit [T2Space P] in
theorem isCompact_leftThick (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r : ℝ} (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε)
    (hR : 3 * ε ≤ (D.chart p hp).R ^ 2) (c : ℝ) : IsCompact (F.leftThick p hp ε c r) :=
  ((D.chart p hp).isCompact_image_leftTube hε hr hR).image (F.continuous_flow _)

omit [T2Space P] in
theorem isCompact_thick (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r : ℝ} (hε : 0 < ε) (hr : r ^ 2 ≤ 2 * ε)
    (hR : 3 * ε ≤ (D.chart p hp).R ^ 2) (c : ℝ) : IsCompact (F.thick p hp ε c r) := by
  unfold thick
  split_ifs
  · exact F.isCompact_rightThick p hp hε hr hR c
  · exact F.isCompact_leftThick p hp hε hr hR c

omit [T2Space P] in
theorem rightThick_mono (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c : ℝ) {r r' : ℝ} (h : r ≤ r') (hr : 0 ≤ r) :
    F.rightThick p hp ε c r ⊆ F.rightThick p hp ε c r' :=
  image_mono (image_mono ((D.chart p hp).rightTube_mono h hr))

omit [T2Space P] in
theorem leftThick_mono (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c : ℝ) {r r' : ℝ} (h : r ≤ r') (hr : 0 ≤ r) :
    F.leftThick p hp ε c r ⊆ F.leftThick p hp ε c r' :=
  image_mono (image_mono ((D.chart p hp).leftTube_mono h hr))

omit [T2Space P] in
theorem thick_mono (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c : ℝ) {r r' : ℝ} (h : r ≤ r') (hr : 0 ≤ r) :
    F.thick p hp ε c r ⊆ F.thick p hp ε c r' := by
  unfold thick
  split_ifs
  · exact F.rightThick_mono p hp ε c h hr
  · exact F.leftThick_mono p hp ε c h hr

omit [T2Space P] in
theorem mem_rightThick_iff (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (ε c r : ℝ) {x : (CappedCylinder (U:Set P))} :
    x ∈ F.rightThick p hp ε c r ↔
      F.flow (c - (g p + ε)) x ∈ (D.chart p hp).χ '' (D.chart p hp).rightTube ε r := by
  constructor
  · rintro ⟨x', hx', rfl⟩
    rwa [F.add, show g p + ε - c + (c - (g p + ε)) = 0 by ring, F.flow_zero]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [F.add, show c - (g p + ε) + (g p + ε - c) = 0 by ring, F.flow_zero]

omit [T2Space P] in
theorem mem_leftThick_iff (q : (CappedCylinder (U:Set P))) (hq : q ∈ crit) (ε c r : ℝ) {x : (CappedCylinder (U:Set P))} :
    x ∈ F.leftThick q hq ε c r ↔
      F.flow (c - (g q - ε)) x ∈ (D.chart q hq).χ '' (D.chart q hq).leftTube ε r := by
  constructor
  · rintro ⟨x', hx', rfl⟩
    rwa [F.add, show g q - ε - c + (c - (g q - ε)) = 0 by ring, F.flow_zero]
  · intro h
    refine ⟨_, h, ?_⟩
    rw [F.add, show c - (g q - ε) + (g q - ε - c) = 0 by ring, F.flow_zero]

theorem exists_rightThick_subset (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r₀ r₁ : ℝ} (hε : 0 < ε)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (hr₁ : r₁ ^ 2 ≤ 2 * ε) (hR : 3 * ε ≤ (D.chart p hp).R ^ 2)
    (c : ℝ) {O : Set (CappedCylinder (U:Set P))} (hU : IsOpen O) (hsub : F.rightThick p hp ε c r₀ ⊆ O) :
    ∃ r ∈ Ioc r₀ r₁, F.rightThick p hp ε c r ⊆ O := by
  set d := D.chart p hp with hd
  have hne : Nonempty (Ioc r₀ r₁) := ⟨⟨r₁, hr₀₁, le_rfl⟩⟩
  have hbound : ∀ r : Ioc r₀ r₁, r.1 ^ 2 ≤ 2 * ε := fun r =>
    (pow_le_pow_left₀ (hr₀.trans r.2.1.le) r.2.2 2).trans hr₁
  have hdir : Directed (· ⊇ ·) (fun r : Ioc r₀ r₁ => F.rightThick p hp ε c r.1) := by
    intro r r'
    refine ⟨⟨min r.1 r'.1, lt_min r.2.1 r'.2.1, (min_le_left _ _).trans r.2.2⟩, ?_, ?_⟩
    · exact F.rightThick_mono p hp ε c (min_le_left _ _) (hr₀.trans (lt_min r.2.1 r'.2.1).le)
    · exact F.rightThick_mono p hp ε c (min_le_right _ _) (hr₀.trans (lt_min r.2.1 r'.2.1).le)
  have hcpt : ∀ r : Ioc r₀ r₁, IsCompact (F.rightThick p hp ε c r.1) := fun r =>
    F.isCompact_rightThick p hp hε (hbound r) hR c
  have hinter : ⋂ r : Ioc r₀ r₁, F.rightThick p hp ε c r.1 ⊆ F.rightThick p hp ε c r₀ := by
    intro x hx
    rw [mem_iInter] at hx
    rw [F.mem_rightThick_iff]
    have h1 := hx ⟨r₁, hr₀₁, le_rfl⟩
    rw [F.mem_rightThick_iff] at h1
    have hball : F.flow (c - (g p + ε)) x ∈ d.χ '' Metric.ball 0 d.R' :=
      d.image_rightTube_subset_image_ball hε hr₁ hR h1
    refine d.mem_image_of_symm_mem hball ?_
    rw [← d.iInter_rightTube hr₀ hr₀₁, mem_iInter]
    intro r
    have := hx r
    rw [F.mem_rightThick_iff] at this
    exact d.symm_mem ((d.rightTube_subset_le hε (hbound r) hR).trans (d.le_subset_ball d.hRR'))
      this
  obtain ⟨r, hr⟩ := exists_subset_nhds_of_isCompact' hdir hcpt (fun r => (hcpt r).isClosed)
    (hU.mem_nhdsSet.2 (hinter.trans hsub))
  exact ⟨r.1, r.2, hr⟩

theorem exists_leftThick_subset (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r₀ r₁ : ℝ} (hε : 0 < ε)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (hr₁ : r₁ ^ 2 ≤ 2 * ε) (hR : 3 * ε ≤ (D.chart p hp).R ^ 2)
    (c : ℝ) {O : Set (CappedCylinder (U:Set P))} (hU : IsOpen O) (hsub : F.leftThick p hp ε c r₀ ⊆ O) :
    ∃ r ∈ Ioc r₀ r₁, F.leftThick p hp ε c r ⊆ O := by
  set d := D.chart p hp with hd
  have hne : Nonempty (Ioc r₀ r₁) := ⟨⟨r₁, hr₀₁, le_rfl⟩⟩
  have hbound : ∀ r : Ioc r₀ r₁, r.1 ^ 2 ≤ 2 * ε := fun r =>
    (pow_le_pow_left₀ (hr₀.trans r.2.1.le) r.2.2 2).trans hr₁
  have hdir : Directed (· ⊇ ·) (fun r : Ioc r₀ r₁ => F.leftThick p hp ε c r.1) := by
    intro r r'
    refine ⟨⟨min r.1 r'.1, lt_min r.2.1 r'.2.1, (min_le_left _ _).trans r.2.2⟩, ?_, ?_⟩
    · exact F.leftThick_mono p hp ε c (min_le_left _ _) (hr₀.trans (lt_min r.2.1 r'.2.1).le)
    · exact F.leftThick_mono p hp ε c (min_le_right _ _) (hr₀.trans (lt_min r.2.1 r'.2.1).le)
  have hcpt : ∀ r : Ioc r₀ r₁, IsCompact (F.leftThick p hp ε c r.1) := fun r =>
    F.isCompact_leftThick p hp hε (hbound r) hR c
  have hinter : ⋂ r : Ioc r₀ r₁, F.leftThick p hp ε c r.1 ⊆ F.leftThick p hp ε c r₀ := by
    intro x hx
    rw [mem_iInter] at hx
    rw [F.mem_leftThick_iff]
    have h1 := hx ⟨r₁, hr₀₁, le_rfl⟩
    rw [F.mem_leftThick_iff] at h1
    have hball : F.flow (c - (g p - ε)) x ∈ d.χ '' Metric.ball 0 d.R' :=
      d.image_leftTube_subset_image_ball hε hr₁ hR h1
    refine d.mem_image_of_symm_mem hball ?_
    rw [← d.iInter_leftTube hr₀ hr₀₁, mem_iInter]
    intro r
    have := hx r
    rw [F.mem_leftThick_iff] at this
    exact d.symm_mem ((d.leftTube_subset_le hε (hbound r) hR).trans (d.le_subset_ball d.hRR'))
      this
  obtain ⟨r, hr⟩ := exists_subset_nhds_of_isCompact' hdir hcpt (fun r => (hcpt r).isClosed)
    (hU.mem_nhdsSet.2 (hinter.trans hsub))
  exact ⟨r.1, r.2, hr⟩

theorem exists_thick_subset (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {ε r₀ r₁ : ℝ} (hε : 0 < ε)
    (hr₀ : 0 ≤ r₀) (hr₀₁ : r₀ < r₁) (hr₁ : r₁ ^ 2 ≤ 2 * ε) (hR : 3 * ε ≤ (D.chart p hp).R ^ 2)
    (c : ℝ) {O : Set (CappedCylinder (U:Set P))} (hU : IsOpen O) (hsub : F.thick p hp ε c r₀ ⊆ O) :
    ∃ r ∈ Ioc r₀ r₁, F.thick p hp ε c r ⊆ O := by
  unfold thick at hsub ⊢
  split_ifs at hsub ⊢
  · exact F.exists_rightThick_subset p hp hε hr₀ hr₀₁ hr₁ hR c hU hsub
  · exact F.exists_leftThick_subset p hp hε hr₀ hr₀₁ hr₁ hR c hU hsub

def throughBall (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (r c : ℝ) : Set (CappedCylinder (U:Set P)) :=
  {x | g x ∈ Ioo a b ∧ ∃ s ∈ uIcc 0 (g x - c),
    F.flow s x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r}}

omit [T2Space P] in
theorem isOpen_throughBall (hf : Continuous g) (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {r : ℝ}
    (hr : r ≤ (D.chart p hp).R') (c : ℝ) : IsOpen (F.throughBall p hp r c) := by
  have hB : IsOpen ((D.chart p hp).χ '' {y | morseNorm 5 y < r}) :=
    (D.chart p hp).isOpen_image_of_lt hr
  have heq : F.throughBall p hp r c = {x | g x ∈ Ioo a b} ∩
      ⋃ l ∈ Icc (0 : ℝ) 1,
        {x | F.flow (l * (g x - c)) x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r}} := by
    ext x
    simp only [throughBall, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
    exact and_congr_right fun _ => exists_mem_uIcc_zero_iff
  rw [heq]
  refine (isOpen_Ioo.preimage hf).inter (isOpen_biUnion fun l _ => ?_)
  have hc : Continuous fun x => F.flow (l * (g x - c)) x :=
    F.smooth.continuous.comp ((continuous_const.mul (hf.sub continuous_const)).prodMk
      continuous_id)
  exact hB.preimage hc

omit [T2Space P] in
theorem throughBall_mono (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {r r' : ℝ} (h : r ≤ r') (c : ℝ) :
    F.throughBall p hp r c ⊆ F.throughBall p hp r' c := by
  rintro x ⟨hx, s, hs, hmem⟩
  exact ⟨hx, s, hs, image_mono (fun y (hy : morseNorm 5 y < r) => lt_of_lt_of_le hy h) hmem⟩

omit [T2Space P] in
theorem mem_throughBall_of_mem_ball (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) {r c : ℝ}
    (hr : r ≤ (D.chart p hp).R') {x : (CappedCylinder (U:Set P))}
    (hx : x ∈ (D.chart p hp).χ '' {y | morseNorm 5 y < r}) : x ∈ F.throughBall p hp r c :=
  ⟨D.inStrip p hp ((D.chart p hp).image_lt_subset_image_ball hr hx), 0, left_mem_uIcc,
    by rw [F.flow_zero]; exact hx⟩

omit [T2Space P] in
theorem throughBall_subset_strip (p : (CappedCylinder (U:Set P))) (hp : p ∈ crit) (r c : ℝ) :
    F.throughBall p hp r c ⊆ g ⁻¹' Ioo a b := fun _ hx => hx.1

omit [T2Space P] in
theorem mem_regularFlowDomain_or_exists_throughBall {c : ℝ} (r : ∀ p ∈ crit, ℝ)
    (hr : ∀ p hp, (D.chart p hp).r₀ < r p hp) {x : (CappedCylinder (U:Set P))} (hx : g x ∈ Ioo a b) :
    x ∈ F.regularFlowDomain c ∨ ∃ p hp, x ∈ F.throughBall p hp (r p hp) c := by
  by_cases h : x ∈ F.regularFlowDomain c
  · exact Or.inl h
  · right
    simp only [regularFlowDomain, mem_ofPred_eq, not_and, not_forall, not_not] at h
    obtain ⟨s, hs, p, hp, hmem⟩ := h hx
    refine ⟨p, hp, hx, s, hs, ?_⟩
    obtain ⟨y, hy, hyx⟩ := hmem
    exact ⟨y, lt_of_le_of_lt hy (hr p hp), hyx⟩

end RelativeGradientFlow
end Poincare4D.NativeRelativeCriticalSwap
