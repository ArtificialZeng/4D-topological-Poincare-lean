import EndModelFamily

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

/-- The cap used by the existing actual rounder cuts strictly below the sharp
lower boundary on the upper half of its transition interval. -/
theorem smoothCap_lt_sharp_boundary (ε r δ : ℝ) (hδ : 0 < δ) :
    smoothCap ε r δ (r^2+2*ε+δ/2) < r^2+δ/2 := by
  have harg : ((r^2+2*ε+δ/2) - (r^2+2*ε-δ))/(2*δ) = (3/4:ℝ) := by
    field_simp
    ring
  have ht := Real.smoothTransition.lt_one_of_lt_one (x := (3/4:ℝ)) (by norm_num)
  dsimp [smoothCap]
  rw [harg]
  nlinarith

/-- Numerical core of the forbidden full-lower-pointwise-fixed contract:
`a` is the negative squared radius and `b` the positive squared radius.
The old function is exactly on its lower boundary, while the initial attached
function is strictly above its zero level. This is an obstruction to that
auxiliary contract, not to the original topological theorem. -/
theorem lower_boundary_excluded (c ε r δ : ℝ) (hδ : 0 < δ) :
    let a := r^2+2*ε+δ/2
    let b := r^2+δ/2
    c+(b-a)/2 = c-ε ∧ c+(b-smoothCap ε r δ a)/2 > c := by
  dsimp only
  constructor
  · ring
  · have h := smoothCap_lt_sharp_boundary ε r δ hδ
    linarith

/-- A genuine original four-dimensional Morse point realizing the obstruction.
The endpoint time is the original physical time zero. -/
theorem exists_actual_boundary_point (c ε r δ R₀ R₁ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hR0 : 0 ≤ R₀) (hR : R₀ < R₁)
    (hbig : 2*(r^2+2*ε+δ) ≤ R₀^2) :
    ∃ y : MorseModel 4,
      morseNormalForm (by decide : 1 ≤ 4) c y = c-ε ∧
      EndLocalRounding.endFamily (by decide : 1 ≤ 4) c ε r δ R₀ R₁ 0 (y,0) > 0 := by
  let a := r^2+2*ε+δ/2
  let b := r^2+δ/2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => Real.sqrt a)
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
    (fun i => if i=0 then Real.sqrt b else 0)
  let y := recombine (by decide : 1 ≤ 4) u v
  have hu : ‖u‖^2 = a := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [u, Real.sq_sqrt ha]
  have hv : ‖v‖^2 = b := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v, Real.sq_sqrt hb]
  have hneg : ‖negPart (by decide : 1 ≤ 4) y‖^2 = a := by
    simpa [y, negPart_recombine] using hu
  have hpos : ‖posPart (by decide : 1 ≤ 4) y‖^2 = b := by
    simpa [y, posPart_recombine] using hv
  have hsq : morseNorm 4 y ^ 2 = a+b := by
    simpa [y, hu, hv] using morseNorm_recombine_sq (by decide : 1 ≤ 4) u v
  have hnorm : morseNorm 4 y ≤ R₀ := by
    have hn : 0 ≤ morseNorm 4 y := norm_nonneg _
    dsimp [a,b] at hsq
    nlinarith [hsq]
  refine ⟨y, ?_, ?_⟩
  · rw [morseNormalForm_split, hneg, hpos]
    dsimp [a,b]
    ring
  · have heq : EndLocalRounding.endFamily (by decide : 1 ≤ 4)
          c ε r δ R₀ R₁ 0 (y,0) =
          modelRoundedFunction (by decide : 1 ≤ 4) c ε r δ R₀ R₁ y-c := by
      rw [EndLocalRounding.endFamily_boundary]
      simp [modelSublevelFamily]
    rw [heq, modelRoundedFunction_eq_attached_of_norm_le
      (by decide : 1 ≤ 4) c ε r δ R₀ R₁ hR hR0 hnorm]
    have h := smoothCap_lt_sharp_boundary ε r δ hδ
    change c+(1/2:ℝ)*(‖posPart (by decide : 1 ≤ 4) y‖^2-
      smoothCap ε r δ (‖negPart (by decide : 1 ≤ 4) y‖^2))-c > 0
    rw [hneg,hpos]
    dsimp [a,b]
    linarith

end Poincare4D.EndRoundingSameCut
