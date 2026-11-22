import B2SBornCoreExit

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

def bornOldBox (lo hi width : ℝ) : Set E5 :=
  {y | (∀ j : Fin 5, j ≠ 0 → |y j| ≤ width) ∧ lo ≤ y 0 ∧ y 0 ≤ hi}

def bornOldOpenBox (lo hi width : ℝ) : Set E5 :=
  {y | (∀ j : Fin 5, j ≠ 0 → |y j| < width) ∧ lo < y 0 ∧ y 0 < hi}

def bornOldFace (lo hi width : ℝ) : Set E5 :=
  bornOldBox lo hi width ∩ {y | y 0 = lo}

theorem bornOldOpenBox_subset (lo hi width : ℝ) :
    bornOldOpenBox lo hi width ⊆ bornOldBox lo hi width :=
  fun _ hy => ⟨fun j hj => (hy.1 j hj).le,hy.2.1.le,hy.2.2.le⟩

theorem bornOldOpenBox_isOpen (lo hi width : ℝ) : IsOpen (bornOldOpenBox lo hi width) := by
  have h : {y : E5 | ∀ j : Fin 5, j ≠ 0 → |y j| < width} =
      ⋂ j : Fin 5, {y : E5 | j ≠ 0 → |y j| < width} := by ext y; simp
  change IsOpen ({y : E5 | ∀ j : Fin 5, j ≠ 0 → |y j| < width} ∩
    ({y : E5 | lo < y 0} ∩ {y : E5 | y 0 < hi}))
  rw [h]
  refine (isOpen_iInter_of_finite fun j => ?_).inter
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_apply 0) continuous_const))
  by_cases hj : j = 0
  · simp [hj]
  · simpa [hj] using isOpen_lt ((continuous_apply j).abs) (continuous_const (y := width))

theorem bornOldBox_compact (lo hi width : ℝ) : IsCompact (bornOldBox lo hi width) := by
  have h : bornOldBox lo hi width = Set.pi univ
      (fun j : Fin 5 => if j = 0 then Icc lo hi else Icc (-width) width) := by
    ext y
    constructor
    · intro hy j _
      by_cases hj : j = 0
      · subst j
        simpa [mem_Icc] using hy.2
      · simpa [hj, mem_Icc] using abs_le.mp (hy.1 j hj)
    · intro hy
      refine ⟨fun j hj => ?_,?_⟩
      · apply abs_le.mpr
        simpa [hj, mem_Icc] using hy j (mem_univ _)
      · simpa [mem_Icc] using hy 0 (mem_univ _)
  rw [h]
  exact isCompact_univ_pi fun j => by split_ifs <;> exact isCompact_Icc

theorem bornOldBackward_out {lo hi width : ℝ} {y : E5}
    (hlo : lo < y 0) (hy : y ∉ bornOldOpenBox lo hi width) {s : ℝ} (hs : s ≤ 0) :
    y - s • axis 1 ∉ bornOldOpenBox lo hi width := by
  intro h
  apply hy
  refine ⟨fun j hj => ?_,hlo,?_⟩
  · have hsides := h.1 j hj
    simpa [axis,hj] using hsides
  · have htop := h.2.2
    simp [axis] at htop
    linarith

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {e : PartialDiffeomorph IE nativeModel E5 (W U) ∞} {a h₀ b : ℝ}
  {B : NativeBirthHeight S e a h₀ b} {O : Set (W U)}

local notation "p" => e (axis B.localBirth.r)

/-- Geometric chart tests for the old outlet. The vertical equation is tested
only in the unchanged region of the original chart. -/
structure NativeBornOldChamber (F : NativeBirthField B O) (lo hi width : ℝ) : Prop where
  box_in : bornOldBox lo hi width ⊆ ball (0:E5) B.δ
  contains_support : F.K ⊆ e '' bornOldOpenBox lo hi width
  support_above : ∀ x ∈ F.K, h₀ + lo < B.f x
  old_height : ∀ y ∈ e.source, S.f (e y) = h₀ + y 0
  old_vertical : ∀ y ∈ ball (0:E5) B.δ, e y ∉ F.K →
    mfderiv IE fiveModel (modelChange U ∘ e) y (-axis 1) =
      (-dfV fiveModel S.f S.V (e y))⁻¹ • S.V (e y)

/-- The actual born-field regular portion of the trapping box. -/
def bornOldTube (B : NativeBirthHeight S e a h₀ b) (ε lo hi width : ℝ) : Set (W U) :=
  (e '' bornOldBox lo hi width) ∩ B.f ⁻¹' Icc (h₀+lo) (B.f (e (axis B.localBirth.r))-ε/2)

def bornOldOpenTube (B : NativeBirthHeight S e a h₀ b) (ε lo hi width : ℝ) : Set (W U) :=
  (e '' bornOldOpenBox lo hi width) ∩ B.f ⁻¹' Ioo (h₀+lo) (B.f (e (axis B.localBirth.r))-ε/2)

variable {F : NativeBirthField B O} {lo hi width : ℝ}

omit [T2Space P] in
theorem bornOldTube_compact (Q : NativeBornOldChamber F lo hi width) (ε : ℝ) :
    IsCompact (bornOldTube B ε lo hi width) := by
  have hK := (bornOldBox_compact lo hi width).image_of_continuousOn
    (e.contMDiffOn_toFun.continuousOn.mono (Q.box_in.trans B.ball_source))
  exact hK.inter_right (isClosed_Icc.preimage B.smooth.continuous)

omit [T2Space P] in
theorem bornOldOpenTube_isOpen (Q : NativeBornOldChamber F lo hi width) (ε : ℝ) :
    IsOpen (bornOldOpenTube B ε lo hi width) :=
  (e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (bornOldOpenBox_isOpen lo hi width)
    ((bornOldOpenBox_subset lo hi width).trans (Q.box_in.trans B.ball_source))).inter
    (isOpen_Ioo.preimage B.smooth.continuous)

omit [T2Space P] in
theorem bornOldOpenTube_subset (ε : ℝ) :
    bornOldOpenTube B ε lo hi width ⊆ bornOldTube B ε lo hi width :=
  fun _ hx => ⟨image_mono (bornOldOpenBox_subset lo hi width) hx.1, Ioo_subset_Icc_self hx.2⟩

omit [T2Space P] in
theorem bornOldTube_regular (Q : NativeBornOldChamber F lo hi width)
    {ε : ℝ} (hε : 0 < ε) : bornOldTube B ε lo hi width ⊆ bornRegularRegion F := by
  rintro x ⟨⟨y,hy,hx⟩,hxheight⟩
  have hyball := Q.box_in hy
  have hxball : x ∈ e '' ball (0:E5) B.δ := ⟨y,hyball,hx⟩
  have hclear := B.ball_inside hxball
  have hys := B.ball_source hyball
  have hint : nativeModel.IsInteriorPoint x := by
    rw [← hx]
    exact ((e.isLocalDiffeomorphAt _ _ _ hys).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  have hcarrier := interior_subset hclear.1
  refine ⟨hint,hclear,F.negative x hcarrier ?_⟩
  intro hcrit
  have hc : x ∈ Crit S ∪ {p, e (axis (-B.localBirth.r))} := by
    rw [← B.critical_exact]
    exact ⟨hcarrier,hcrit⟩
  have hupper : B.f x ≤ B.f p-ε/2 := hxheight.2
  rcases hc with hc | hc
  · exact (Set.disjoint_left.mp B.ball_regular hxball hc)
  · rcases (show x = p ∨ x = e (axis (-B.localBirth.r)) from by simpa using hc) with hp | hq
    · rw [hp] at hupper
      linarith
    · rw [hq,B.high_value,B.low_value] at hupper
      nlinarith [pow_pos B.localBirth.positive 3]

omit [T2Space P] in
theorem bornOldOffSupport (Q : NativeBornOldChamber F lo hi width)
    {y : E5} (hy : y ∈ bornOldBox lo hi width) (ho : y ∉ bornOldOpenBox lo hi width) :
    e y ∉ F.K := by
  intro hx
  obtain ⟨w,hw,he⟩ := Q.contains_support hx
  have hs := B.ball_source (Q.box_in (bornOldOpenBox_subset lo hi width hw))
  have ht := B.ball_source (Q.box_in hy)
  have heq : w = y := by
    have H := congrArg e.symm he
    change e.symm (e w) = e.symm (e y) at H
    exact (e.left_inv hs).symm.trans (H.trans (e.left_inv ht))
  exact ho (heq ▸ hw)

omit [T2Space P] in
theorem bornOldHeight_off {x : W U} (hx : x ∉ F.K) : B.f x = S.f x :=
  (B.germ_off x (fun h => hx (F.contains_height_support h))).eq_of_nhds

/-- In any actual overlap with the old normalization region the chart line is
a local integral curve of the same constructed tube field. -/
theorem bornOldVertical_curve (Q : NativeBornOldChamber F lo hi width)
    {T : Set (W U)} (G : NativeBornTubeFlow F T) {y : E5}
    (hy : y ∈ ball (0:E5) B.δ) (hout : e y ∉ F.K) (hreg : e y ∈ G.region) :
    IsMIntegralCurveAt (fun s : ℝ => e (y - s • axis 1)) G.field 0 ∧
      (∀ᶠ s : ℝ in 𝓝 0, y - s • axis 1 ∈ ball (0:E5) B.δ) := by
  let line : ℝ → E5 := fun s => y - s • axis 1
  have hl : Continuous line := continuous_const.sub (continuous_id.smul continuous_const)
  have h0 : line 0 = y := by simp [line]
  have hb : ∀ᶠ s : ℝ in 𝓝 0, line s ∈ ball (0:E5) B.δ :=
    hl.continuousAt.eventually_mem (isOpen_ball.mem_nhds (h0.symm ▸ hy))
  have he : ContinuousAt (fun s => e (line s)) 0 := by
    have hc := e.contMDiffOn_toFun.continuousOn.continuousAt (e.open_source.mem_nhds (B.ball_source hy))
    rw [← h0] at hc
    exact hc.comp hl.continuousAt
  have hx0 : e (line 0) = e y := congrArg e h0
  have hoff : ∀ᶠ s : ℝ in 𝓝 0, e (line s) ∉ F.K :=
    he.eventually_mem (F.compact.isClosed.isOpen_compl.mem_nhds (hx0.symm ▸ hout))
  have hR : ∀ᶠ s : ℝ in 𝓝 0, e (line s) ∈ G.region :=
    he.eventually_mem (G.open_region.mem_nhds (hx0.symm ▸ hreg))
  refine ⟨?_,hb⟩
  filter_upwards [hb,hoff,hR] with s hs hsOff hsReg
  have hd : HasDerivAt line (-axis 1) s := by
    have h := (hasDerivAt_const s y).sub ((hasDerivAt_id s).smul_const (axis 1))
    change HasDerivAt (fun s : ℝ => y - s • axis 1) (0 - (1:ℝ) • axis 1) s at h
    simpa only [line,one_smul,zero_sub] using h
  have hE : MDifferentiableAt IE fiveModel (modelChange U ∘ e) (line s) :=
    (((modelChange U).contMDiff (e (line s))).mdifferentiableAt (by simp)).comp _
      (((e.contMDiffOn_toFun _ (B.ball_source hs)).contMDiffAt
        (e.open_source.mem_nhds (B.ball_source hs))).mdifferentiableAt (by simp))
  have hOld := G.germ_old hsReg hsOff |>.eq_of_nhds
  have hval : G.field (e (line s)) =
      (-dfV fiveModel S.f S.V (e (line s)))⁻¹ • S.V (e (line s)) := by
    exact congrArg (fun v : TangentBundle fiveModel (W U) => (show E5 from v.2)) hOld
  have hcomp := hE.hasMFDerivAt.comp s hd.hasFDerivAt.hasMFDerivAt
  apply hcomp.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change mfderiv IE fiveModel (modelChange U ∘ e) (line s) ((1:ℝ) • (-axis 1)) =
    (1:ℝ) • G.field (e (line s))
  rw [one_smul,one_smul,hval]
  exact Q.old_vertical (line s) hs hsOff

end Poincare4D.B2S
