import MovingCornerSignTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualMovingCornerSignNormalization
open CleanArcRealization WhitneyBoundaryRealization

/-- Reflection fixes the entire real source, not just its two endpoints. -/
theorem normalReflection_real (t : ℝ) :
    Complex.conjCLE (t : Plane) = (t : Plane) := by
  simp

/-- The actual derivative under reflection; only a neighborhood in the given
open smooth domain is used. -/
theorem fderiv_comp_normalReflection
    (χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ) :
    fderiv ℝ (χ ∘ Complex.conjCLE) (t : Plane) =
      (fderiv ℝ χ (t : Plane)).comp Complex.conjCLE.toContinuousLinearMap := by
  have hd : DifferentiableAt ℝ χ (t : Plane) :=
    (hχ.contDiffAt (hUχ.mem_nhds ht)).differentiableAt (by simp)
  have hd' : HasFDerivAt χ (fderiv ℝ χ (t : Plane))
      (Complex.conjCLE (t : Plane)) := by
    simpa only [normalReflection_real] using hd.hasFDerivAt
  exact (hd'.comp (t : Plane) Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).fderiv

/-- The imaginary derivative reverses once and uniformly along the source. -/
theorem normalReflection_fderiv_imag
    (χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ) :
    fderiv ℝ (χ ∘ Complex.conjCLE) (t : Plane) Complex.I =
      -(fderiv ℝ χ (t : Plane) Complex.I) := by
  rw [fderiv_comp_normalReflection χ Uχ hUχ hχ t ht]
  simp [ContinuousLinearMap.comp_apply]

/-- The real derivative is unchanged. -/
theorem normalReflection_fderiv_real
    (χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ) :
    fderiv ℝ (χ ∘ Complex.conjCLE) (t : Plane) 1 =
      fderiv ℝ χ (t : Plane) 1 := by
  rw [fderiv_comp_normalReflection χ Uχ hUχ hχ t ht]
  simp [ContinuousLinearMap.comp_apply]

/-- The two disk columns stay literal; only the moving normal column changes. -/
theorem boundaryColumns_normalReflection
    (δ χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ) :
    boundaryColumns δ (χ ∘ Complex.conjCLE) t =
      ![fderiv ℝ δ (t : Plane) 1, fderiv ℝ δ (t : Plane) Complex.I,
        -(fderiv ℝ χ (t : Plane) Complex.I)] := by
  simp only [boundaryColumns, normalReflection_fderiv_imag χ Uχ hUχ hχ t ht]

/-- Negation of the third boundary column reverses its volume covector. -/
theorem volumeCovector_third_neg (a b c x : FourSpace) :
    volumeCovector ![a,b,-c] x = -volumeCovector ![a,b,c] x := by
  rw [volumeCovector_apply, volumeCovector_apply]
  change fourBasis.det ![x,a,b,-c] = -fourBasis.det ![x,a,b,c]
  have he : (![x,a,b,-c] : Fin 4 → FourSpace) =
      fun i => (![1,1,1,-1] : Fin 4 → ℝ) i • (![x,a,b,c] : Fin 4 → FourSpace) i := by
    funext i
    fin_cases i <;> simp
  rw [he, AlternatingMap.map_smul_univ]
  simp [Fin.prod_univ_succ]

/-- The actual corner volume reverses, with the original disk and fourth
(stationary) vector unchanged. -/
theorem cornerVolume_normalReflection
    (δ χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ) (x : FourSpace) :
    volumeCovector (boundaryColumns δ (χ ∘ Complex.conjCLE) t) x =
      -volumeCovector (boundaryColumns δ χ t) x := by
  rw [boundaryColumns_normalReflection δ χ Uχ hUχ hχ t ht]
  exact volumeCovector_third_neg _ _ _ _

/-- Reversing precisely the moving normal column preserves the clean rank. -/
theorem linearIndependent_third_neg (a b c : FourSpace)
    (h : LinearIndependent ℝ (![a,b,c] : Fin 3 → FourSpace)) :
    LinearIndependent ℝ (![a,b,-c] : Fin 3 → FourSpace) := by
  have hs := h.units_smul (![1,1,-1] : Fin 3 → ℝˣ)
  convert hs using 1
  funext i
  fin_cases i <;> simp

theorem cleanColumns_normalReflection
    (δ χ : Plane → FourSpace) (Uχ : Set Plane) (hUχ : IsOpen Uχ)
    (hχ : ContDiffOn ℝ ∞ χ Uχ) (t : ℝ) (ht : (t : Plane) ∈ Uχ)
    (h : LinearIndependent ℝ (boundaryColumns δ χ t)) :
    LinearIndependent ℝ (boundaryColumns δ (χ ∘ Complex.conjCLE) t) := by
  rw [boundaryColumns_normalReflection δ χ Uχ hUχ hχ t ht]
  exact linearIndependent_third_neg _ _ _ h

end Poincare4D.ActualMovingCornerSignNormalization
