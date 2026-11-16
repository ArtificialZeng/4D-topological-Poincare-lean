import PCA2ReadoutInj
import PCSOutside

/-! Actual outside-chart inverse families on the extended disk. Global strip uniqueness is separate. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius Ambient)

def outsidePolarReadout {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (x : Ambient) : ℝ × ℂ × ℝ :=
  (normalRadius-‖x.2‖,x.1-FiniteKinkGeneratorTubes.blockCenter k,argAt (Real.pi/2) x.2)

theorem outsidePolarReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) :
    outsidePolarReadout sign k (parentCoord sign k q) = outsideF (sign k) q := by
  have hκ : 0 ≤ C.κ := (profile_nonneg C.profile 0).trans (C.profile.2.2.2.2 0)
  have hn : 0 < normalRadius+q.1.im := by
    have hh := (neg_le_abs q.1.im).trans_lt hq.1.1
    norm_num [normalRadius]
    linarith [C.fits,C.η_small]
  have hu : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small)
  have hv : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans C.small)
  have hw : |BoundaryPeriodicFamily.normalAngle (sign k) (2-2*q.1.re) q.2.re q.2.im-Real.pi/2| < Real.pi :=
    (normalAngle_window (sign k) (by linarith [ht.2]) (by linarith [ht.1]) hu hv).trans
      (by linarith [Real.pi_pos])
  have hnorm : ‖(parentCoord sign k q).2‖ = normalRadius+q.1.im := by
    simp only [parentCoord,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one]
    exact abs_of_pos hn
  have harg : argAt (Real.pi/2) (parentCoord sign k q).2 =
      BoundaryPeriodicFamily.normalAngle (sign k) (2-2*q.1.re) q.2.re q.2.im := argAt_polar hn hw
  unfold outsidePolarReadout outsideF
  rw [hnorm,harg]
  simp only [parentCoord,add_sub_cancel_left]
  congr 1 <;> ring

/-- One accepted outside coordinate inverse, chosen before an image point is evaluated. -/
structure OutsideInverse (negative : Bool) (q₀ : ℂ × ℂ) where
  U : Set (ℂ × ℂ)
  open_U : IsOpen U
  mem_U : q₀ ∈ U
  Q : (ℝ × ℂ × ℝ) → ℂ × ℂ
  left : ∀ q ∈ U, Q (outsideF negative q) = q
  continuous_Q : ContinuousOn Q (outsideF negative '' U)

theorem exists_outsideInverse (negative : Bool) (q₀ : ℂ × ℂ)
    (ht : q₀.1.re ∈ Icc (1/2 : ℝ) 1) (hζ : ‖q₀.2‖ < 1/16) :
    Nonempty (OutsideInverse negative q₀) := by
  obtain ⟨U,hU,hq,hF,hI,hO,Q,hQ,hleft⟩ := pcollA3OutsideTarget_holds negative q₀ ht hζ
  exact ⟨⟨U,hU,hq,Q,hleft,hQ.continuousOn⟩⟩

def outsideInverseAt (negative : Bool) (q₀ : ℂ × ℂ)
    (ht : q₀.1.re ∈ Icc (1/2 : ℝ) 1) (hζ : ‖q₀.2‖ < 1/16) : OutsideInverse negative q₀ :=
  Classical.choice (exists_outsideInverse negative q₀ ht hζ)

def outsideAmbientReadout {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {q₀ : ℂ × ℂ}
    (I : OutsideInverse (sign k) q₀) (x : Ambient) : ℂ × ℂ := I.Q (outsidePolarReadout sign k x)

theorem outsideAmbientReadout_left {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) {q₀ : ℂ × ℂ} (I : OutsideInverse (sign k) q₀) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (hU : q ∈ I.U) :
    outsideAmbientReadout sign k I (parentCoord sign k q) = q := by
  unfold outsideAmbientReadout
  rw [outsidePolarReadout_left C q hq ht]
  exact I.left q hU

/-- Outside injection whenever the two source points are in one certified outside inverse domain. -/
theorem same_outside_inverse_domain_inj {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) {q₀ : ℂ × ℂ} (I : OutsideInverse (sign k) q₀) (q q' : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (hq' : q' ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε)
    (ht : q.1.re ∈ Icc (1/2 : ℝ) 1) (ht' : q'.1.re ∈ Icc (1/2 : ℝ) 1)
    (hU : q ∈ I.U) (hU' : q' ∈ I.U)
    (he : parentCoord sign k q = parentCoord sign k q') : q = q' := by
  have h := congrArg (outsideAmbientReadout sign k I) he
  simpa only [outsideAmbientReadout_left C I q hq ht hU,outsideAmbientReadout_left C I q' hq' ht' hU'] using h

end Poincare4D.ParentCollarLead.PCA2
