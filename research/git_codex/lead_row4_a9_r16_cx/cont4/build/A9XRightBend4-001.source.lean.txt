import A9XBendRank4

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (localCoordinates polarMap gap leftParameter rightParameter)
open Thm51Rows34.R2

/-- The reflected bend in the second arm of the negative generator. Its
parameter is the displacement from the bend in the direction of the long arc. -/
def rightBendRaw (m t s : ℝ) : FourSpace :=
  KinkyPlumbing.signedSwap true (leftBendRaw m t s)

theorem rightBendRaw_continuous :
    Continuous (fun q : ℝ × ℝ × ℝ => rightBendRaw q.1 q.2.1 q.2.2) :=
  (KinkyPlumbing.signedSwap true).continuous.comp leftBendRaw_continuous

theorem rightBendRaw_closedCross (m u : unitInterval) {s : ℝ} (hs : |s| ≤ 1/64) :
    rightBendRaw m.val u.val s ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain h | h := leftBendRaw_closedCross m u hs
  · right
    simpa [rightBendRaw,KinkyPlumbing.closedTube] using And.intro h.2 h.1
  · left
    simpa [rightBendRaw,KinkyPlumbing.closedTube] using And.intro h.2 h.1

theorem rightBendRaw_off_axes (m u : unitInterval) (hu : 0 < u.val) (s : ℝ) :
    (rightBendRaw m.val u.val s).1 ≠ 0 ∧ (rightBendRaw m.val u.val s).2 ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := leftBendRaw_off_axes m u hu s
  exact ⟨fun h => h₂ ((KinkyPlumbing.planeTwist true).injective (h.trans (map_zero _).symm)),
    fun h => h₁ ((KinkyPlumbing.planeTwist true).injective (h.trans (map_zero _).symm))⟩

theorem rightBendRaw_stationary (m t s : ℝ) (h : bendWidth t ≤ |s|) :
    rightBendRaw m t s = rightBendRaw 0 t s := by
  rw [rightBendRaw,rightBendRaw,leftBend_stationary m t s h]

theorem rightBendRaw_strict (m u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    {s : ℝ} (hs : |s| ≤ bendWidth u.val) :
    unscaleGenerator (rightBendRaw m.val u.val s) ∈ strictStrip := by
  have hL := (leftBendRaw_strict m u hu₀ hu₁ hs).1
  have hr : ‖(leftBendRaw m.val u.val s).1‖ < portRadius := by
    change ‖(8 : ℝ) • (leftBendRaw m.val u.val s).1‖ < 1 at hL
    rw [norm_smul,show ‖(8 : ℝ)‖ = 8 by norm_num] at hL
    norm_num [portRadius]
    linarith
  have hh : ‖(leftBendRaw m.val u.val s).2‖ < normalRadius := by
    change ‖(u.val*normalRadius) • (Circle.exp (leftBendAngle m.val u.val s) : ℂ)‖ < normalRadius
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg (by positivity)]
    exact mul_lt_of_lt_one_left (by norm_num [normalRadius]) hu₁
  obtain ⟨h₁,h₂⟩ := rightBendRaw_off_axes m u hu₀ s
  exact unscaleGenerator_strict _ (by simpa [rightBendRaw] using hh)
    (by simpa [rightBendRaw] using hr) h₁ h₂

theorem rightBend_terminal_regular (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => rightBendRaw 1 p.1 p.2) (u.val,s) ∧
      Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => rightBendRaw 1 p.1 p.2) (u.val,s)) := by
  obtain ⟨hL,hR⟩ := leftBend_terminal_regular u hu₀ hu₁ s
  let A := (KinkyPlumbing.signedSwap true).toContinuousLinearMap
  have hd : HasFDerivAt (fun p : ℝ × ℝ => rightBendRaw 1 p.1 p.2)
      (A.comp (fderiv ℝ (fun p : ℝ × ℝ => leftBendRaw 1 p.1 p.2) (u.val,s))) (u.val,s) :=
    A.hasFDerivAt.comp _ (hL.differentiableAt (by simp)).hasFDerivAt
  exact ⟨A.contDiff.contDiffAt.comp (u.val,s) hL,
    hd.fderiv.symm ▸ (KinkyPlumbing.signedSwap true).injective.comp hR⟩

private theorem twist_circle (x : ℝ) :
    KinkyPlumbing.planeTwist true (Circle.exp x : ℂ) = Circle.exp (2*Real.pi-x) := by
  change Complex.conjCLE (Circle.exp x : ℂ) = _
  rw [Circle.coe_exp,Circle.coe_exp]
  rw [Complex.conjCLE_apply,← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]
  have he : ((2*Real.pi-x : ℝ) : ℂ) * Complex.I =
      -((x : ℂ)*Complex.I) + 2*(Real.pi : ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

private theorem negativeRight_boundary (ℓ : ℝ) (hℓ : 3*Real.pi/2 ≤ ℓ)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) :
    generatorLocalCoordinates true (generatorTimeAt true ℓ h) =
      (normalRadius • (Circle.exp (3*Real.pi/2) : ℂ),
        (normalRadius + (ℓ - 3*Real.pi/2)) • (Circle.exp (3*Real.pi/2) : ℂ)) := by
  rw [generatorLocalCoordinates,generatorTimeAt_read]
  have he : localCoordinates true (ℓ,0,0) = (3*Real.pi/2 - ℓ,3*Real.pi/2,3*Real.pi/2) := by
    have hzero : 3*Real.pi/2 ≤ ℓ + 0 / 2 := by simpa using hℓ
    let σ := (BoundaryLocalFlowbox.graph (ℓ+0/2)-ℓ+0/2)/2
    let φ := (BoundaryLocalFlowbox.graph (ℓ+0/2)+ℓ+3*0/2)/2
    change (σ,φ + (-1:ℝ) * BoundaryPeriodicLocal.weight σ * 0,
      -(-1:ℝ)*φ + 0 + (1-BoundaryPeriodicLocal.weight σ)*0) = _
    dsimp only [σ,φ]
    rw [BoundaryLocalFlowbox.graph_right hzero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  rw [he]
  have hn : 3*Real.pi/2-ℓ ≤ 0 := sub_nonpos.mpr hℓ
  have he' : -(3*Real.pi/2-ℓ) = ℓ-3*Real.pi/2 := by ring
  simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,hn,he',hℓ]

theorem negativeRight_flow (ℓ : ℝ) (hℓ : 3*Real.pi/2 ≤ ℓ)
    (h : ℓ ∈ Icc (leftParameter true) (rightParameter true)) (u : unitInterval) :
    generatorLocalFlowCoords true (generatorTimeAt true ℓ h) u =
      (((u : ℝ)*normalRadius) • (Circle.exp (3*Real.pi/2) : ℂ),
        ((u : ℝ)*normalRadius + (2-(u : ℝ))*(ℓ-3*Real.pi/2)) • (Circle.exp (3*Real.pi/2) : ℂ)) := by
  let v := generatorLocalCoordinates true (generatorTimeAt true ℓ h)
  let η := ℓ-3*Real.pi/2
  let z := (Circle.exp (3*Real.pi/2) : ℂ)
  have hη : 0 ≤ η := sub_nonneg.mpr hℓ
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hn : 0 < normalRadius + η := by norm_num [normalRadius]; linarith
  have hv : v = (normalRadius • z,(normalRadius+η) • z) := negativeRight_boundary ℓ hℓ h
  have hv₁ : ‖v.1‖ = normalRadius := by
    rw [hv]; change ‖normalRadius • z‖ = _
    rw [norm_smul,hz,mul_one,Real.norm_of_nonneg (by norm_num [normalRadius])]
  have hv₂ : ‖v.2‖ = normalRadius + η := by
    rw [hv]; change ‖(normalRadius+η) • z‖ = _
    rw [norm_smul,hz,mul_one,Real.norm_of_nonneg hn.le]
  have hr : v.swap ∈ BlockSpineConstruction.localRim := by
    refine ⟨?_,?_,Or.inl ⟨?_,?_⟩⟩
    · change normalRadius ≤ ‖v.2‖; rw [hv₂]; linarith
    · exact hv₁.ge
    · change ‖v.2‖ ≤ portRadius; rw [hv₂]
      have hh : ℓ ≤ 3*Real.pi/2+gap := h.2
      dsimp [η]
      norm_num [normalRadius,portRadius,gap] at *
      linarith
    · exact hv₁
  have hle : ‖v.swap.2‖ ≤ ‖v.swap.1‖ := by
    change ‖v.1‖ ≤ ‖v.2‖; rw [hv₁,hv₂]; linarith
  have he := BlockSpineConstruction.localCylinder_arm u v.swap hr hle
  rw [BlockSpineConstruction.localCylinder_swap] at he
  have hs := congrArg Prod.swap he
  change generatorLocalFlowCoords true (generatorTimeAt true ℓ h) u = _
  change BlockSpineConstruction.localCylinder u v = _
  rw [show BlockSpineConstruction.localCylinder u v =
      (BlockSpineConstruction.localCylinder u v).swap.swap from rfl,hs]
  have hvn : ‖v.swap.1‖ = normalRadius + η := hv₂
  rw [hvn,hv]
  let k := u.val + (1-u.val)*(2*(normalRadius+η-normalRadius)/(normalRadius+η))
  change (u.val • (normalRadius • z),k • ((normalRadius+η) • z)) =
    ((u.val*normalRadius) • z,(u.val*normalRadius+(2-u.val)*η) • z)
  have hk : k * (normalRadius+η) = u.val*normalRadius+(2-u.val)*η := by
    dsimp [k]
    field_simp [hn.ne']
    ring
  rw [smul_smul,smul_smul,hk]

theorem rightBendRaw_literal (s : ℝ) (hs : |s| ≤ 1/64) (u : unitInterval) :
    ∃ h : 3*Real.pi/2-s ∈ Icc (leftParameter true) (rightParameter true),
      rightBendRaw 0 u.val s = generatorLocalFlowCoords true (generatorTimeAt true (3*Real.pi/2-s) h) u := by
  have hg : (1/64 : ℝ) < gap := by norm_num [gap,normalRadius,portRadius]
  obtain ⟨hN,hP⟩ := abs_le.mp hs
  have h : 3*Real.pi/2-s ∈ Icc (leftParameter true) (rightParameter true) := by
    change Real.pi/2-gap ≤ _ ∧ _ ≤ 3*Real.pi/2+gap
    exact ⟨by linarith [Real.pi_pos],by linarith⟩
  refine ⟨h,?_⟩
  simp only [rightBendRaw,leftBendRaw,leftBendAngle,leftBendRadius,movingBend_zero,
    KinkyPlumbing.signedSwap_apply,map_smul,twist_circle]
  rcases le_total s 0 with hz | hz
  · rw [max_eq_right hz,add_zero,zero_sub,negativeRight_flow _ (by linarith) h u,
      show 2*Real.pi-Real.pi/2 = 3*Real.pi/2 by ring,
      show 3*Real.pi/2-s-3*Real.pi/2 = -s by ring]
  · rw [max_eq_left hz,sub_self,mul_zero,add_zero,negativeMiddle_flow _
      (by linarith [Real.two_le_pi]) (by linarith) h u,
      show 2*Real.pi-(Real.pi/2+s) = 3*Real.pi/2-s by ring]

end Poincare4D.A9X
