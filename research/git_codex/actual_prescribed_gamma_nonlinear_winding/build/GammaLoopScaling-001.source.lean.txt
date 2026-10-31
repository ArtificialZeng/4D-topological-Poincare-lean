import GammaNonlinearTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPrescribedGammaNonlinearWinding
open Set Function Metric Topology
open ActualIntegerFramingObstruction

/-- Positive real scaling is homotopic through actual nonzero values. -/
def scalingHomotopy (r : ℝ) (hr : 0<r) (c : C(Circle,Punctured)) :
    c.Homotopy (scaledReading r hr c) where
  toFun p := ⟨((1-(p.1:ℝ))+(p.1:ℝ)*r) • (c p.2).val, by
    apply smul_ne_zero
    · have ht0 := p.1.property.1
      have ht1 := p.1.property.2
      have hp : 0 < (1-(p.1:ℝ))+(p.1:ℝ)*r := by
        by_cases h : (p.1:ℝ)=0
        · simp [h]
        · have hpos : 0<(p.1:ℝ) := lt_of_le_of_ne ht0 (Ne.symm h)
          nlinarith
      exact hp.ne'
    · exact (c p.2).property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have ht : Continuous (fun p : unitInterval × Circle => (p.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ht).add (ht.mul continuous_const)).smul
      (continuous_subtype_val.comp (c.continuous.comp continuous_snd))
  map_zero_left := by
    intro u
    apply Subtype.ext
    simp
  map_one_left := by
    intro u
    apply Subtype.ext
    simp [scaledReading]

theorem scaledReading_winding (r : ℝ) (hr : 0<r) (c : C(Circle,Punctured)) :
    integerWinding (scaledReading r hr c)=integerWinding c :=
  (integerWinding_homotopy ⟨scalingHomotopy r hr c⟩).symm

end Poincare4D.ActualPrescribedGammaNonlinearWinding
