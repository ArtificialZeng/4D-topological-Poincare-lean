import B7ScaleActual

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace Poincare4D.B7IdentityScale

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open B7Thinning B7RetainedScale B7OuterCollar
open B7AngularRepair (Rooms port_delta_pos)
open B7Parent (NormalDisk zeroRead patchCoordinates)
open DifferentialGeometry.Topology
open SmoothStageLead
open SSRimCharts (rimSrc rimModelChart rimChart)

variable {Q : LevelTree} {I : Rooms Q} {W : OuterRooms I} {k : RootPort Q} {E : Extension Q k}
  (A : Band W k E)

def center (k : RootPort Q) (τ : ℝ) : ℝ × ℂ := (τ,(R k : ℂ))

def windowSize : ℝ := min (A.width/2) (min (1/8) (R k/4))

theorem windowSize_pos : 0 < windowSize A :=
  lt_min (by linarith [A.pos]) (lt_min (by norm_num)
    (by linarith [port_delta_pos Q k,(rootRooms Q).lower k]))

def baseWindow (τ : ℝ) : Set (ℝ × ℂ) := ball (center k τ) (windowSize A)

theorem center_mem (τ : ℝ) : center k τ ∈ baseWindow A τ :=
  mem_ball_self (windowSize_pos A)

theorem baseWindow_open (τ : ℝ) : IsOpen (baseWindow A τ) := isOpen_ball

theorem baseWindow_connected (τ : ℝ) : IsConnected (baseWindow A τ) :=
  (convex_ball (center k τ) (windowSize A)).isConnected ⟨_,center_mem A τ⟩

theorem baseWindow_bounds {τ : ℝ} {b : ℝ × ℂ} (hb : b ∈ baseWindow A τ) :
    |b.1-τ| < 1/4 ∧ R k-A.width < ‖b.2‖ ∧ ‖b.2‖ < R k+A.width ∧ 0 < b.2.re := by
  change dist b (center k τ) < windowSize A at hb
  rw [Prod.dist_eq,max_lt_iff] at hb
  have hR : 0 < R k := (port_delta_pos Q k).trans ((rootRooms Q).lower k)
  have hnorm : ‖(R k : ℂ)‖ = R k := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have h₁ : windowSize A ≤ A.width/2 := min_le_left _ _
  have h₂ : windowSize A ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : windowSize A ≤ R k/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hphase : |b.1-τ| < windowSize A := by simpa [center,Real.dist_eq] using hb.1
  have hz : ‖b.2-(R k : ℂ)‖ < windowSize A := by simpa [center,dist_eq_norm] using hb.2
  have hd := abs_norm_sub_norm_le b.2 (R k : ℂ)
  rw [hnorm] at hd
  have hre := Complex.abs_re_le_norm (b.2 - (R k : ℂ))
  rw [Complex.sub_re,Complex.ofReal_re] at hre
  exact ⟨by linarith,by linarith [(abs_le.mp hd).1,A.pos],by linarith [(abs_le.mp hd).2,A.pos],
    by linarith [(abs_le.mp hre).1]⟩

def pointOf (τ : ℝ) (b : baseWindow A τ) : RootPositive Q :=
  point E.rooms k ((b.val.1 : loopCircle),⟨b.val.2,mem_closedBall_zero_iff.mpr
    ((baseWindow_bounds A b.property).2.2.1.le.trans (by linarith [A.upper,A.pos]))⟩)

theorem pointOf_stage (τ : ℝ) (b : baseWindow A τ) :
    rootIn Q (pointOf A τ b).val = zeroRead (collar Q k) b.val :=
  point_stage E.rooms k b.val.1 _

theorem pointOf_identity (τ : ℝ) (b : baseWindow A τ) :
    pointOf A τ b ∈ identityRoom W k := by
  have h := (baseWindow_bounds A b.property).2.1
  exact extended_identity k E W _ (lt_trans (by linarith [A.lower,A.pos]) h)

theorem pointOf_scale (τ : ℝ) (b : baseWindow A τ) {c : ℝ} (hc : 0 < c) (hc' : c < 1) :
    (patchedScale A hc hc').scale (pointOf A τ b) = c :=
  scale_constant A c _ (baseWindow_bounds A b.property).2.1.le (baseWindow_bounds A b.property).2.2.1.le

theorem continuous_pointOf (τ : ℝ) : Continuous (pointOf A τ) := by
  have hphase : Continuous (fun b : baseWindow A τ => (b.val.1 : loopCircle)) :=
    continuous_quot_mk.comp (continuous_fst.comp continuous_subtype_val)
  have hnormal : Continuous (fun b : baseWindow A τ =>
      (⟨b.val.2,mem_closedBall_zero_iff.mpr ((baseWindow_bounds A b.property).2.2.1.le.trans
        (by linarith [A.upper,A.pos]))⟩ : NormalDisk (E.rooms.radius k))) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have h := (continuous_subtype_val.comp ((seamToRoot Q k).continuous.comp
    (continuous_subtype_val.comp (patchCoordinates (collar Q k) (E.rooms.upper k)).continuous))).comp
      (hphase.prodMk hnormal)
  exact h.subtype_mk _

theorem baseWindow_crosses (τ : ℝ) :
    (∃ b ∈ baseWindow A τ, ‖b.2‖ < R k) ∧ (∃ b ∈ baseWindow A τ, R k < ‖b.2‖) := by
  let s := windowSize A
  have hs : 0 < s := windowSize_pos A
  have hb : s ≤ R k/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hminus : 0 < R k-s/2 := by linarith [(rootRooms Q).lower k,port_delta_pos Q k]
  have hplus : 0 < R k+s/2 := by linarith
  constructor
  · refine ⟨(τ,(R k-s/2 : ℝ)),?_,?_⟩
    · change dist (τ,((R k-s/2 : ℝ) : ℂ)) (center k τ) < s
      rw [center,Prod.dist_eq,max_lt_iff,dist_self]
      refine ⟨hs,?_⟩
      change dist ((R k-s/2 : ℝ) : ℂ) (R k : ℂ) < s
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show (R k-s/2)-R k = -(s/2) by ring,abs_neg,abs_of_pos (by linarith)]
      linarith
    · change ‖((R k-s/2 : ℝ) : ℂ)‖ < R k
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hminus]
      linarith
  · refine ⟨(τ,(R k+s/2 : ℝ)),?_,?_⟩
    · change dist (τ,((R k+s/2 : ℝ) : ℂ)) (center k τ) < s
      rw [center,Prod.dist_eq,max_lt_iff,dist_self]
      refine ⟨hs,?_⟩
      change dist ((R k+s/2 : ℝ) : ℂ) (R k : ℂ) < s
      rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show (R k+s/2)-R k = s/2 by ring,abs_of_pos (by linarith)]
      linarith
    · change R k < ‖((R k+s/2 : ℝ) : ℂ)‖
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hplus]
      linarith

theorem original_rim_source (τ : ℝ) (b : baseWindow A τ) :
    (((b.val.1 : ℂ),b.val.2) : GlobalSelfPlumbing.Ambient) ∈ rimSrc (collar Q k) τ 0 := by
  obtain ⟨hphase,hl,hu,hre⟩ := baseWindow_bounds A b.property
  have hs : ‖b.val.2‖ < delta Q k + (collar Q k).ε :=
    hu.trans (lt_trans (by linarith [A.upper,A.pos] : R k+A.width < E.rooms.radius k) (E.rooms.upper k))
  have hδ : delta Q k < ‖b.val.2‖ := by linarith [support_above_mark A,A.pos,hl]
  refine ⟨⟨B7Parent.zeroCoord_mem_model (collar Q k) hs,?_⟩,?_,?_⟩
  · simpa [phaseWindow] using hphase
  · exact (sub_lt_self _ (collar Q k).ε_pos).trans hδ
  · simpa using (Complex.mem_slitPlane_iff.mpr (Or.inl hre))

theorem original_rim_read (τ : ℝ) (b : baseWindow A τ) :
    ((rimModelChart (collar Q k) τ 0) (rootIn Q (pointOf A τ b).val)).val =
      ((b.val.1 : ℂ),b.val.2) := by
  rw [pointOf_stage]
  exact congrArg Subtype.val
    (SSRimCharts.rimModelChart_apply (collar Q k) τ 0 ⟨_,original_rim_source A τ b⟩)

theorem original_rim_chart_read (τ : ℝ) (b : baseWindow A τ) :
    ((rimChart (collar Q k) τ 0) (rootIn Q (pointOf A τ b).val)).val =
      let q : GlobalSelfPlumbing.Ambient := ((b.val.1 : ℂ),b.val.2)
      !₂[(SSLeafPow.pow23 (SSRimCharts.forwardNormal (delta Q k) q)).re, b.val.1,
        (SSLeafPow.pow23 (SSRimCharts.forwardNormal (delta Q k) q)).im, argNear 0 b.val.2] := by
  rw [pointOf_stage]
  have he := SSRimCharts.rimChart_apply_val (collar Q k) τ 0 (original_rim_source A τ b)
  exact he

/-- The original strict-crossing readers stop at the attaching radius;
the open interval of radii at the actual room boundary lies beyond it. -/
theorem strict_crossing_excluded (τ υ : ℝ) (b : baseWindow A τ) :
    rootIn Q (pointOf A τ b).val ∉ (SSLeafCrossing.crossingPatch (B7OffSeam.oldHost (rootPort Q k)) υ).half.source := by
  intro hs
  have h := B7OffSeam.oldCoordinates_rep (rootPort Q k) υ hs
  let z := B7OffSeam.oldCoordinates (rootPort Q k) υ (rootIn Q (pointOf A τ b).val)
  have hm := (SSLeafCrossing.crossingSrc_model (B7OffSeam.oldHost (rootPort Q k)) υ h.1).1
  have hq := (original_rim_source A τ b).1.1
  have he : (collar Q k).Γ z = (collar Q k).Γ ((b.val.1 : ℂ),b.val.2) :=
    h.2.trans (pointOf_stage A τ b)
  have heq := ((collar Q k).inj z hm _ hq he).1
  change b.val.2 = z.2 at heq
  have hh : ‖z.2‖ < delta Q k := h.1.2.1
  have hl := (baseWindow_bounds A b.property).2.1
  rw [← heq] at hh
  linarith [support_above_mark A,A.pos]

end Poincare4D.B7IdentityScale
