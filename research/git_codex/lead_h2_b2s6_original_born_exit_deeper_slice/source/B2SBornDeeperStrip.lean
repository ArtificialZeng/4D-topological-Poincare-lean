import B2SOriginalOldFlowbox
import B2SBornOldOutlet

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

abbrev BornDeeperIncomingFlow {R ε : ℝ}
    {B : NativeBirthHeight S Q.chart a (S.f p) b}
    (F : NativeBirthField B (Q.chart '' ball (0:E5) (R/4))) :=
  NativeBornTubeFlow F (bornOldTube B ε (-R/2) (R/2) (R/2))

local notation "L" => bornOldExitTime B ε (-R/2)
local notation "pBorn" => Q.chart (axis B.localBirth.r)

variable (G : BornDeeperIncomingFlow (ε := ε) F)

def bornDeeperExit (z : Circle) : W U := bornFlowCylinder G ε (L,z)

def bornDeeperExitCoord (z : Circle) : E5 := Q.chart.symm (bornDeeperExit G z)

/-- The input records only the already proved closed incoming tube and
its outlet. All subsequent theorems keep the exact flow parameter G. -/
structure BornDeeperOutlet : Prop where
  time_pos : 0 < L
  stays : ∀ t ∈ Icc 0 L, ∀ z : Circle, bornFlowCylinder G ε (t,z) ∈
    bornOldTube B ε (-R/2) (R/2) (R/2)
  height : ∀ t ∈ Icc 0 L, ∀ z : Circle, B.f (bornFlowCylinder G ε (t,z)) = B.f pBorn-ε-t
  face : ∀ z : Circle, bornDeeperExitCoord G z ∈ bornOldFace (-R/2) (R/2) (R/2)
  read : ∀ z : Circle, Q.chart (bornDeeperExitCoord G z) = bornDeeperExit G z

def bornDeeperCoord (q : ℝ × Circle) : E5 := bornDeeperExitCoord G q.2 - q.1 • axis 1

def bornDeeperExtension (q : ℝ × Circle) : W U := Q.chart (bornDeeperCoord G q)

def bornDeeperStrip (Q : OriginalOldFlowbox S p) (R : ℝ) : Set (W U) :=
  Q.chart '' (ball (0:E5) R ∩ {y | y 0 < -R/4})

omit [T2Space P] in
theorem isOpen_bornDeeperStrip (hR : B.δ = R) : IsOpen (bornDeeperStrip Q R) :=
  Q.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_ball.inter (isOpen_lt (continuous_apply 0) continuous_const))
    (inter_subset_left.trans (hR ▸ B.ball_source))

omit [T2Space P] in
theorem bornDeeperStrip_safe (hR : B.δ = R) {x : W U} (hx : x ∈ bornDeeperStrip Q R) :
    x ∈ Q.chart.target ∧ nativeModel.IsInteriorPoint x ∧
      x ∈ (interior Z.carrier \ closure D.N) \ oldMorseChartRegions S ∧
      S.f x ∈ Ioo a b ∧ dfV fiveModel S.f S.V x < 0 ∧ x ∉ F.K := by
  obtain ⟨y,⟨hy,hy0⟩,rfl⟩ := hx
  have hyB : y ∈ ball (0:E5) B.δ := hR.symm ▸ hy
  have hys := B.ball_source hyB
  have htarget := Q.chart.map_source hys
  have hreg := Q.motion.region_in (Q.target_in htarget)
  refine ⟨htarget,hreg.1,hreg.2.1,B.old_band y hyB,hreg.2.2,?_⟩
  intro hxK
  obtain ⟨u,hu,he⟩ := F.support_in hxK
  have hRpos : 0 < R := hR ▸ B.δ_pos
  have huS : u ∈ Q.chart.source := B.ball_source (hR.symm ▸
    (ball_subset_ball (show R/4 ≤ R by linarith) hu))
  have heq : u = y := Q.chart.injOn huS hys he
  have hn : ‖u‖ < R/4 := by simpa only [mem_ball,dist_zero_right] using hu
  have habs : |u 0| < R/4 := (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm u 0 :
    |u 0| ≤ ‖u‖).trans_lt hn
  have hl := (abs_lt.mp habs).1
  change y 0 < -R/4 at hy0
  rw [heq] at hl
  linarith

theorem bornDeeperStrip_fields (hR : B.δ = R) :
    EqOn B.f S.f (bornDeeperStrip Q R) ∧
      (∀ x ∈ bornDeeperStrip Q R, F.V x = S.V x ∧ bornUnitField F x = originalOldUnit S x) := by
  have hoff : ∀ x ∈ bornDeeperStrip Q R, x ∉ F.K :=
    fun _ hx => (bornDeeperStrip_safe (F := F) hR hx).2.2.2.2.2
  refine ⟨fun x hx => (B.germ_off x (fun h => hoff x hx (F.contains_height_support h))).eq_of_nhds,
    fun x hx => ⟨F.eq_off x (hoff x hx),?_⟩⟩
  exact congrArg (fun v : TangentBundle fiveModel (W U) => (show E5 from v.2))
    (bornUnitField_germ_off F (hoff x hx)).eq_of_nhds

omit [T2Space P] in
theorem bornDeeperCoord_axis (H : BornDeeperOutlet G) (s : ℝ) (z : Circle) :
    bornDeeperCoord G (s,z) 0 = -R/2-s := by
  have h := (H.face z).2
  change bornDeeperExitCoord G z 0 = -R/2 at h
  simp [bornDeeperCoord,axis,h]

omit [T2Space P] in
theorem bornDeeperCoord_lateral (s : ℝ) (z : Circle) {j : Fin 5} (hj : j ≠ 0) :
    bornDeeperCoord G (s,z) j = bornDeeperExitCoord G z j := by
  simp [bornDeeperCoord,axis,hj]

omit [T2Space P] in
theorem bornDeeperCoord_clear (H : BornDeeperOutlet G) (hR : B.δ = R)
    {s : ℝ} (hs : s ∈ Icc 0 (R/8)) (z : Circle) :
    ‖bornDeeperCoord G (s,z)‖ ≤ 5*R/8 ∧
      bornDeeperCoord G (s,z) ∈ ball (0:E5) R ∩ {y | y 0 < -R/4} := by
  have hr : 0 < R := hR ▸ B.δ_pos
  have hn : ‖bornDeeperCoord G (s,z)‖ ≤ 5*R/8 := by
    rw [pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ 5*R/8)]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j = 0
    · subst j
      rw [bornDeeperCoord_axis G H]
      exact abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · rw [bornDeeperCoord_lateral G s z hj]
      exact ((H.face z).1.1 j hj).trans (by linarith)
  refine ⟨hn, ?_,?_⟩
  · rw [mem_ball,dist_zero_right]
    exact hn.trans_lt (by linarith)
  · change bornDeeperCoord G (s,z) 0 < -R/4
    rw [bornDeeperCoord_axis G H]
    linarith [hs.1]

omit [T2Space P] in
theorem bornDeeperExit_target (H : BornDeeperOutlet G) (hR : B.δ = R) (z : Circle) :
    bornDeeperExit G z ∈ Q.chart.target := by
  have h0 : (0:ℝ) ∈ Icc 0 (R/8) := ⟨le_rfl,div_nonneg (hR ▸ B.δ_pos.le) (by norm_num)⟩
  have h := (bornDeeperCoord_clear G H hR h0 z).2.1
  have hsource : bornDeeperExitCoord G z ∈ Q.chart.source :=
    B.ball_source (hR.symm ▸ (by simpa [bornDeeperCoord] using h))
  rw [← H.read z]
  exact Q.chart.map_source hsource

omit [T2Space P] in
theorem bornDeeperExtension_zero (H : BornDeeperOutlet G) (z : Circle) :
    bornDeeperExtension G (0,z) = bornDeeperExit G z := by
  simpa [bornDeeperExtension,bornDeeperCoord] using H.read z

omit [T2Space P] in
theorem bornDeeperExtension_chart (hR : B.δ = R) {q : ℝ × Circle}
    (hq : bornDeeperCoord G q ∈ ball (0:E5) R) :
    Q.chart.symm (bornDeeperExtension G q) = bornDeeperCoord G q :=
  Q.chart.left_inv (B.ball_source (hR.symm ▸ hq))

omit [T2Space P] in
theorem bornDeeperExtension_height (H : BornDeeperOutlet G) (hR : B.δ = R)
    {s : ℝ} (hs : s ∈ Icc 0 (R/8)) (z : Circle) :
    S.f (bornDeeperExtension G (s,z)) = S.f p + (-R/2) - s := by
  have hy := (bornDeeperCoord_clear G H hR hs z).2.1
  change S.f (Q.chart (bornDeeperCoord G (s,z))) = _
  rw [Q.height _ (B.ball_source (hR.symm ▸ hy)),bornDeeperCoord_axis G H]
  ring

omit [T2Space P] in
/-- In the actual chart, the continuation of the fixed exit mark is the
old solution, also at both endpoints of the closed extension. -/
theorem bornDeeperExtension_integral (H : BornDeeperOutlet G) (hR : B.δ = R)
    {s : ℝ} {z : Circle} (hs : bornDeeperCoord G (s,z) ∈ ball (0:E5) R) :
    HasMFDerivAt IR fiveModel (fun t => bornDeeperExtension G (t,z)) s
      ((1:ℝ →L[ℝ] ℝ).smulRight (originalOldUnit S (bornDeeperExtension G (s,z)))) := by
  let x := bornDeeperExit G z
  have hx := bornDeeperExit_target G H hR z
  have hys : bornDeeperCoord G (s,z) ∈ Q.chart.source := B.ball_source (by rwa [hR])
  have hy := Q.chart.map_source hys
  have hcont : Continuous (fun t : ℝ => bornDeeperCoord G (t,z)) := by
    change Continuous (fun t : ℝ => bornDeeperExitCoord G z - t • axis 1)
    fun_prop
  have hEq : (fun t => bornDeeperExtension G (t,z)) =ᶠ[𝓝 s] Q.motion.flow x := by
    filter_upwards [hcont.continuousAt.eventually_mem (Q.chart.open_source.mem_nhds hys)] with t ht
    exact (Q.line _ (Q.chart.map_target hx) t ht).trans
      (congrArg (fun y => Q.motion.flow y t) (H.read z))
  have hvalue : Q.motion.flow x s = bornDeeperExtension G (s,z) := hEq.eq_of_nhds.symm
  have hfield : Q.motion.field (Q.motion.flow x s) =
      originalOldUnit S (Q.motion.flow x s) := by
    apply Q.motion.field_eq
    rw [hvalue]
    exact Q.target_in hy
  have h := Q.motion.integral x s
  rw [hfield] at h
  have hd := h.congr_of_eventuallyEq hEq
  have hcast (v : E5) :
      tangentSpaceCast fiveModel (Q.motion.flow x s) (bornDeeperExtension G (s,z)) v = v := by
    rw [hvalue]
    rfl
  apply hd.congr_mfderiv
  apply ContinuousLinearMap.ext_ring
  change tangentSpaceCast fiveModel (Q.motion.flow x s) (bornDeeperExtension G (s,z))
      ((1:ℝ) • originalOldUnit S (Q.motion.flow x s)) =
        (1:ℝ) • originalOldUnit S (bornDeeperExtension G (s,z))
  exact (hcast (show E5 from (1:ℝ) • originalOldUnit S (Q.motion.flow x s))).trans
    (congrArg (fun q : W U => (show E5 from (1:ℝ) • originalOldUnit S q)) hvalue)

end Poincare4D.B2S
