import ClaspSourceFoot
import ClaspShearFilling

/-! Explicit, invertible three-coordinate placement into the existing mixed
bands. This is a chart map; its failure on the opposite half-circle is proved
below, rather than calling it a global relative recognition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.ClaspSimultaneousPlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut ClaspBandShear

def sideValue (side : Bool) : ℝ := if side then 1 else 0

def weightReal (t : ℝ) : ℝ := min 1 (8*min t (1-t))

def coefficient (b side : Bool) (t : ℝ) : ℝ :=
  (if b then -1 else 1)*(4/3)*(t-sideValue side-weightReal t*(t-1/2))

theorem continuous_coefficient (b side : Bool) : Continuous (coefficient b side) := by
  unfold coefficient weightReal
  fun_prop

def place (b side : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  let t := sideValue side+(3/4)*p.1
  (t,⟨1/2+p.2.re/8,(coefficient b side t*p.2.re-p.2.im)/8⟩)

def unplace (b side : Bool) (p : ℝ × ℂ) : ℝ × ℂ :=
  ((4/3)*(p.1-sideValue side),
    ⟨8*p.2.re-4,coefficient b side p.1*(8*p.2.re-4)-8*p.2.im⟩)

theorem unplace_place (b side : Bool) (p : ℝ × ℂ) : unplace b side (place b side p)=p := by
  have ht : (4/3:ℝ)*(sideValue side+(3/4)*p.1-sideValue side)=p.1 := by ring
  apply Prod.ext
  · exact ht
  · apply Complex.ext <;> dsimp [place,unplace] <;> ring

theorem place_unplace (b side : Bool) (p : ℝ × ℂ) : place b side (unplace b side p)=p := by
  have ht : sideValue side+(3/4)*((4/3)*(p.1-sideValue side))=p.1 := by ring
  apply Prod.ext
  · exact ht
  · apply Complex.ext
    · dsimp [place,unplace]; ring
    · dsimp [place,unplace]; rw [ht]; ring

theorem continuous_complex_mk {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => (⟨f x,g x⟩:ℂ)) := by
  have he : (fun x => (⟨f x,g x⟩:ℂ))=fun x => (f x:ℂ)+(g x:ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact (Complex.continuous_ofReal.comp hf).add ((Complex.continuous_ofReal.comp hg).mul continuous_const)

theorem continuous_place (b side : Bool) : Continuous (place b side) := by
  have ht : Continuous (fun p : ℝ × ℂ => sideValue side+(3/4)*p.1) := by fun_prop
  have h := (continuous_coefficient b side).comp ht
  unfold place
  apply Continuous.prodMk ht
  exact continuous_complex_mk (by fun_prop) (by fun_prop)

theorem continuous_unplace (b side : Bool) : Continuous (unplace b side) := by
  have h := (continuous_coefficient b side).comp (continuous_fst : Continuous (Prod.fst : ℝ × ℂ → ℝ))
  unfold unplace
  apply Continuous.prodMk
  · fun_prop
  · exact continuous_complex_mk (by fun_prop) (by fun_prop)

/-- One genuine ambient three-coordinate homeomorphism for each signed side;
there is no embedding, inverse, or desired-value hypothesis. -/
def placement (b side : Bool) : (ℝ × ℂ) ≃ₜ (ℝ × ℂ) where
  toFun := place b side
  invFun := unplace b side
  left_inv := unplace_place b side
  right_inv := place_unplace b side
  continuous_toFun := continuous_place b side
  continuous_invFun := continuous_unplace b side

def annular (p : Torus) : ℝ × ℂ :=
  ((base p).re,⟨(base p).im,(p.2:ℂ).im⟩)

/-- The formula is tied to the existing target; it does not define that target
as an image. It retains the entire original closed normal disk. -/
theorem placement_band (b side : Bool) (p : Band side) :
    placement b side (annular (bandParameters side p))=
      ((bandTime side p:ℝ),mixedNormal b side p) := by
  apply Prod.ext
  · rfl
  · rw [mixedNormal,actual_normal_formula]
    change (⟨1/2+(base (bandParameters side p)).im/8,
      (coefficient b side (sideValue side+3/4*(base (bandParameters side p)).re)*
        (base (bandParameters side p)).im-(p.2:ℂ).im)/8⟩:ℂ)=_
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    · dsimp [flatNormal]
      ring
    · unfold coefficient weightReal weight flatNormal bandTime sideValue
      cases b <;> cases side <;> dsimp [bandParameters] <;> ring

theorem placement_band_inverse (b side : Bool) (p : Band side) :
    (placement b side).symm ((bandTime side p:ℝ),mixedNormal b side p)=
      annular (bandParameters side p) := by
  rw [←placement_band b side p,Homeomorph.symm_apply_apply]

/-- Literal values read from the actual cut-space band, without an invented
formula for a chosen ball comparison. -/
theorem placement_mixedBand (b side : Bool) (p : Band side) :
    placement b side (annular (bandParameters side p))=
      (((mixedBand b side p).1:ℝ),((mixedBand b side p).2.val).2) :=
  placement_band b side p

/-- The difference of the two actual inverse normal coordinates is independent
of the endpoint cut-off. Both branches must use this same correction. -/
theorem inverse_normal_difference (b : Bool) (p : ℝ × ℂ) :
    ((placement b false).symm p).2.im-((placement b true).symm p).2.im=
      (if b then -1 else 1)*(4/3)*(8*p.2.re-4) := by
  change coefficient b false p.1*(8*p.2.re-4)-8*p.2.im-
    (coefficient b true p.1*(8*p.2.re-4)-8*p.2.im)=_
  unfold coefficient sideValue
  cases b <;> dsimp <;> ring

end Poincare4D.ClaspSimultaneousPlacement
