import B2SBornExitCoordinates

noncomputable section
set_option autoImplicit false
open Set Metric Filter Function Topology TopologicalSpace Manifold Bundle
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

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

local notation "p" => e (axis B.localBirth.r)

omit [T2Space P] in
theorem bornAttaching_descent_of_sup_le (F : NativeBirthField B O) {s : ℝ}
    (hs : 0 < s) (z : Circle)
    (hy : ‖bornAttachingCoordinates F s z.val‖ ≤ F.low.r₀) :
    dfV fiveModel B.f F.V (bornAttachingCircle F s z) =
      -(ModelField.theta F.low.r₀ (bornAttachingCoordinates F s z.val) * (2*s)) := by
  let r := bornExitDrop F z
  have hsR : s ≤ r := ((bornExitDrop_norm F z).1.mp hy)
  have hsr : s/2 < r := by linarith
  have hcoords : Continuous (fun v : ℝ => bornAttachingCoordinates F v z.val) := by
    have h : Continuous (fun v : ℝ => √(2*v) • bornExitDirection F z) :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).smul
      (continuous_const (y := bornExitDirection F z))
    exact h.congr (fun v => (bornAttachingCoordinates_eq_exitDirection F v z).symm)
  have hchart : ContinuousOn (fun v : ℝ => bornAttachingCircle F v z) (Icc (s/2) r) := by
    apply F.low.χ.continuousOn.comp hcoords.continuousOn
    intro v hv
    have hn : ‖bornAttachingCoordinates F v z.val‖ ≤ F.low.r₀ :=
      (bornExitDrop_norm F z).1.mpr hv.2
    exact F.low.hball (mem_ball_of_morseNorm_lt
      ((bornCore_le_lt_chart F hn).trans F.low.hRR'))
  have hEq : EqOn (fun v => dfV fiveModel B.f F.V (bornAttachingCircle F v z))
      (fun v => -(ModelField.theta F.low.r₀ (bornAttachingCoordinates F v z.val) * (2*v)))
      (Ioo (s/2) r) := by
    intro v hv
    exact bornAttaching_descent_of_sup_lt F (by linarith [hv.1]) z
      ((bornExitDrop_norm F z).2.mpr hv.2)
  have hclosure : Icc (s/2) r ⊆ closure (Ioo (s/2) r) := by rw [closure_Ioo hsr.ne]
  exact hEq.of_subset_closure ((bornRate_smooth F).continuous.comp_continuousOn hchart)
    ((((ModelField.continuous_theta F.low.hr₀).comp hcoords).mul
      (continuous_const.mul continuous_id)).neg.continuousOn)
    Ioo_subset_Icc_self hclosure ⟨by linarith, hsR⟩

/-- The exact compact negative-plane chamber used for the outgoing face.
The lower squared radius retains an open time germ at the selected circle. -/
def bornExitChamber (F : NativeBirthField B O) (ε : ℝ) : Set E5 :=
  {y | ‖y‖ ≤ F.low.r₀ ∧ posPart F.low.hk y = 0 ∧ ε ≤ morseNorm 5 y ^ 2}

def bornExitChamberImage (F : NativeBirthField B O) (ε : ℝ) : Set (W U) :=
  F.low.χ '' bornExitChamber F ε

omit [T2Space P] in
theorem bornExitChamber_ball (F : NativeBirthField B O) (ε : ℝ) :
    bornExitChamber F ε ⊆ ball (0:E5) F.low.R' := fun _ hy =>
  mem_ball_of_morseNorm_lt ((bornCore_le_lt_chart F hy.1).trans F.low.hRR')

omit [T2Space P] in
theorem bornExitChamberImage_compact (F : NativeBirthField B O) (ε : ℝ) :
    IsCompact (bornExitChamberImage F ε) := by
  have hK : IsCompact (bornExitChamber F ε) := by
    apply (isCompact_closedBall (0:E5) F.low.r₀).of_isClosed_subset
    · exact (isClosed_le continuous_norm continuous_const).inter
        ((isClosed_eq F.low.continuous_posPart continuous_const).inter
          (isClosed_le continuous_const ((continuous_morseNorm (n := 5)).pow 2)))
    · intro y hy
      rw [mem_closedBall, dist_zero_right]
      exact hy.1
  exact hK.image_of_continuousOn
    (F.low.χ.continuousOn.mono ((bornExitChamber_ball F ε).trans F.low.hball))

omit [T2Space P] in
theorem bornExitChamberImage_regular (F : NativeBirthField B O) {ε : ℝ} (hε : 0 < ε) :
    bornExitChamberImage F ε ⊆ bornRegularRegion F := by
  rintro _ ⟨y,hy,rfl⟩
  have hball := bornExitChamber_ball F ε hy
  have hclear := F.interior_support (F.low_in (mem_image_of_mem _ hball))
  refine ⟨bornLow_isInterior F hball,hclear,?_⟩
  let s := morseNorm 5 y ^ 2 / 2
  have hs : 0 < s := by change 0 < morseNorm 5 y ^ 2 / 2; linarith [hy.2.2]
  have hm : y ∈ F.low.leftModelSphere s := by
    refine ⟨hy.2.1,?_⟩
    have he := morseNorm_sq_eq_negPart_add_posPart F.low.hk y
    rw [hy.2.1,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] at he
    unfold s
    linarith
  rw [← range_bornAttachingCoordinates F hs] at hm
  obtain ⟨z, hz⟩ := hm
  change bornAttachingCoordinates F s z.val = y at hz
  have hn : ‖bornAttachingCoordinates F s z.val‖ ≤ F.low.r₀ := hz ▸ hy.1
  have hneg : dfV fiveModel B.f F.V (bornAttachingCircle F s z) < 0 := by
    rw [bornAttaching_descent_of_sup_le F hs z hn]
    exact neg_neg_of_pos (mul_pos (ModelField.theta_pos F.low.hr₀ _) (by positivity))
  have hχ : bornAttachingCircle F s z = F.low.χ y := congrArg F.low.χ hz
  exact hχ ▸ hneg

def bornFaceExitTime (F : NativeBirthField B O) (ε : ℝ) (z : Circle) : ℝ :=
  bornExitDrop F z - ε

omit [T2Space P] in
theorem bornFaceExitTime_pos (F : NativeBirthField B O) {ε : ℝ}
    (hr : √(2*ε) < F.low.r₀) (z : Circle) :
    0 < bornFaceExitTime F ε z := by
  have hh := (Real.sqrt_lt' F.low.hr₀).mp hr
  unfold bornFaceExitTime
  linarith [(bornExitDrop_bounds F z).1]

omit [T2Space P] in
theorem bornExitParam_mem (F : NativeBirthField B O) {ε t : ℝ} (hε : 0 < ε)
    (z : Circle) (ht : t ∈ Icc (-(ε/2)) (bornFaceExitTime F ε z)) :
    bornAttachingCoordinates F (ε+t) z.val ∈ bornExitChamber F ε := by
  have hpos : 0 ≤ ε+t := by linarith [ht.1]
  have hs := bornAttachingCoordinates_mem F (ε+t) hpos z
  have he : ε+t ≤ bornExitDrop F z := by
    have h := ht.2
    unfold bornFaceExitTime at h
    linarith
  exact ⟨(bornExitDrop_norm F z).1.mpr he, hs.1,
    by rw [F.low.morseNorm_sq_of_mem_leftModelSphere hs]; linarith [ht.1]⟩

theorem bornExitFlow_eq (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀)
    (G : NativeBornTubeFlow F (bornExitChamberImage F ε)) (z : Circle) :
    EqOn (fun t => bornFlowCylinder G ε (t,z)) (fun t => bornCylinder F ε (t,z))
      (Icc (-(ε/2)) (bornFaceExitTime F ε z)) := by
  let l := -(ε/2)
  let r := bornFaceExitTime F ε z
  have hr0 := bornFaceExitTime_pos F hr z
  have hl0 : l < 0 := by dsimp [l]; linarith
  have hlr : l < r := hl0.trans hr0
  have himg (t : ℝ) (ht : t ∈ Icc l r) :
      bornCylinder F ε (t,z) ∈ bornExitChamberImage F ε :=
    ⟨_, bornExitParam_mem F hε z ht,rfl⟩
  have hC : IsMIntegralCurveOn (fun t => bornCylinder F ε (t,z)) G.field (Ioo l r) := by
    intro t ht
    have hp : 0 < ε+t := by linarith [show -(ε/2) < t from ht.1]
    have he : ε+t < bornExitDrop F z := by
      have hh : t < bornExitDrop F z - ε := ht.2
      linarith
    rw [G.field_eq _ (G.tube_in (himg t (Ioo_subset_Icc_self ht)))]
    exact (bornCylinder_integral_of_sup_lt F ε t z hp
      ((bornExitDrop_norm F z).2.mpr he)).hasMFDerivWithinAt
  have hint (t : ℝ) (ht : t ∈ Ioo l r) :
      fiveModel.IsInteriorPoint (bornCylinder F ε (t,z)) := by
    have hn := (bornExitChamberImage_regular F hε (himg t (Ioo_subset_Icc_self ht))).1
    exact (((modelChange U).isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).mp hn
  have h := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff
    (t₀ := 0) (show (0:ℝ) ∈ Ioo l r from ⟨hl0,hr0⟩) hint
    (G.smooth_field.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) hC
    ((G.integral (bornAttachingCircle F ε z)).isMIntegralCurveOn _)
    ((bornCylinder_zero F ε z).trans (G.zero _).symm)
  have hs : ContinuousOn (fun t => bornCylinder F ε (t,z)) (Icc l r) := by
    intro t ht
    have hp : 0 < ε+t := by linarith [show -(ε/2) ≤ t from ht.1]
    have H := bornCylinder_smoothAt_of_sup_le F ε (t,z) hp (bornExitParam_mem F hε z ht).1
    have hjoin : ContinuousAt (fun v : ℝ => (v,z)) t :=
      (continuous_id.prodMk continuous_const).continuousAt
    have hc : ContinuousAt ((bornCylinder F ε) ∘ (fun v : ℝ => (v,z))) t :=
      ContinuousAt.comp (f := fun v : ℝ => (v,z)) (g := bornCylinder F ε) (x := t) H.continuousAt hjoin
    exact hc.continuousWithinAt
  have hjoin : Continuous (fun v : ℝ => (v,bornAttachingCircle F ε z)) :=
    continuous_id.prodMk continuous_const
  have hG : Continuous (fun t => bornFlowCylinder G ε (t,z)) :=
    G.smooth.continuous.comp hjoin
  exact h.symm.of_subset_closure hG.continuousOn hs Ioo_subset_Icc_self
    (by rw [closure_Ioo hlr.ne])

/-- All actual normalized trajectories hit the outward face of the selected
lower chart. The factor is positive, so the individual coordinate signs are fixed up to that face. -/
theorem exists_native_born_core_exit (F : NativeBirthField B O) {ε : ℝ}
    (hε : 0 < ε) (hr : √(2*ε) < F.low.r₀) :
    ∃ G : NativeBornTubeFlow F (bornExitChamberImage F ε), tsupport G.field ⊆ F.K ∧
      ∀ z : Circle, 0 < bornFaceExitTime F ε z ∧
        bornFaceExitTime F ε z ≤ 5 * F.low.r₀ ^ 2 / 2 - ε ∧
        (∀ t ∈ Icc 0 (bornFaceExitTime F ε z),
          bornFlowCylinder G ε (t,z) ∈ bornExitChamberImage F ε ∧
          B.f (bornFlowCylinder G ε (t,z)) = B.f p-ε-t ∧
          F.low.χ.symm (bornFlowCylinder G ε (t,z)) = √(2*(ε+t)) • bornExitDirection F z) ∧
        (∀ t ∈ Ico 0 (bornFaceExitTime F ε z),
          ‖F.low.χ.symm (bornFlowCylinder G ε (t,z))‖ < F.low.r₀) ∧
        ‖F.low.χ.symm (bornFlowCylinder G ε (bornFaceExitTime F ε z,z))‖ = F.low.r₀ := by
  let T := bornExitChamberImage F ε
  have hTR := bornExitChamberImage_regular F hε
  have hTχ : T ⊆ F.low.χ '' ball (0:E5) F.low.R' :=
    image_mono (bornExitChamber_ball F ε)
  obtain ⟨G,hG⟩ := exists_nativeBornTubeFlow_in F (bornExitChamberImage_compact F ε)
    (F.low.isOpen_image_ball.inter (isOpen_bornRegularRegion F))
    (fun _ hx => ⟨hTχ hx,hTR hx⟩) inter_subset_right
  refine ⟨G,hG.trans (inter_subset_left.trans F.low_in),fun z => ?_⟩
  have hp := bornFaceExitTime_pos F hr z
  have he (t : ℝ) (ht : t ∈ Icc (-(ε/2)) (bornFaceExitTime F ε z)) :
      bornFlowCylinder G ε (t,z) = bornCylinder F ε (t,z) := bornExitFlow_eq F hε hr G z ht
  have hphase (t : ℝ) (ht : t ∈ Icc 0 (bornFaceExitTime F ε z)) :
      F.low.χ.symm (bornFlowCylinder G ε (t,z)) =
        bornAttachingCoordinates F (ε+t) z.val := by
    have ht' : t ∈ Icc (-(ε/2)) (bornFaceExitTime F ε z) :=
      ⟨by linarith [ht.1],ht.2⟩
    rw [he t ht']
    exact F.low.χ.left_inv (F.low.hball (bornExitChamber_ball F ε (bornExitParam_mem F hε z ht')))
  refine ⟨hp,by
      unfold bornFaceExitTime
      linarith [(bornExitDrop_bounds F z).2], ?_, ?_, ?_⟩
  · intro t ht
    have ht' : t ∈ Icc (-(ε/2)) (bornFaceExitTime F ε z) :=
      ⟨by linarith [ht.1],ht.2⟩
    have hm := bornExitParam_mem F hε z ht'
    refine ⟨?_,?_,(hphase t ht).trans (bornAttachingCoordinates_eq_exitDirection F (ε+t) z)⟩
    · rw [he t ht']
      exact ⟨_,hm,rfl⟩
    · rw [he t ht']
      change B.f (bornAttachingCircle F (ε+t) z) = _
      rw [bornAttaching_level_of_sup_le F (by linarith [ht.1]) z hm.1]
      ring
  · intro t ht
    rw [hphase t ⟨ht.1,ht.2.le⟩]
    apply (bornExitDrop_norm F z).2.mpr
    have hh := ht.2
    unfold bornFaceExitTime at hh
    linarith
  · rw [hphase _ ⟨hp.le,le_rfl⟩]
    rw [show ε + bornFaceExitTime F ε z = bornExitDrop F z by
      unfold bornFaceExitTime
      ring]
    exact bornExitDrop_face F z

end Poincare4D.B2S
