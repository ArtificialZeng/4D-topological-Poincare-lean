import ManifoldArcFrame
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The actual velocity of a regular manifold arc in the constructed smooth
parallel coordinates. A smooth global coefficient curve is obtained by a
true time clamp, retaining the complete compact interval germ. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Filter
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def arcVelocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ,ℝ) I γ t (1:ℝ)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
 theorem contMDiff_arcVelocity {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ) :
    ContMDiff 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (arcVelocity (I := I) γ t) : TangentBundle I M)) := by
  have hs : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ)).tangent ∞
      (fun t => (TotalSpace.mk' ℝ t (1:ℝ) : TangentBundle 𝓘(ℝ,ℝ) ℝ)) := by
    intro t
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id,?_⟩
    simpa using (contMDiffAt_const : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun _ : ℝ => (1:ℝ)) t)
  exact (hγ.contMDiff_tangentMap (m := ∞) (by simp)).comp hs

/-- The nonzero coefficient curve and its reconstruction are derived from
the actual manifold derivative, not supplied as a moving-frame hypothesis. -/
theorem exists_smooth_arc_velocity_coordinates
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ F : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t),
      ∃ u : ℝ → (Fin (Module.finrank ℝ E) → ℝ),
      ContDiff ℝ ∞ u ∧
      (∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
        (fun t => (TotalSpace.mk' E (γ t) (F i t) : TangentBundle I M))
        (Ioo (-ε) (1+ε))) ∧
      (∀ t ∈ Icc (0:ℝ) 1, u t ≠ 0) ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        arcVelocity (I := I) γ t = ∑ i, u t i • F i t) := by
  obtain ⟨ε,hε,F,hFs,hleft,_,hsmooth⟩ := exists_smooth_arc_tangent_coordinates g γ hγ
  have hcc : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  let u₀ := fun t => frameCoordinates g γ F t (arcVelocity (I := I) γ t)
  have hu₀ : ContDiffOn ℝ ∞ u₀ (Ioo (-ε) (1+ε)) :=
    hsmooth (arcVelocity (I := I) γ) (contMDiff_arcVelocity hγ).contMDiffOn
  obtain ⟨u,hu,hue⟩ := hu₀.contMDiffOn.exists_extension_uIcc isOpen_Ioo
    (a := 0) (b := 1) (by simpa only [uIcc_of_le zero_le_one] using hcc)
  have heq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = u₀ t :=
    (hue t (by simpa only [uIcc_of_le zero_le_one] using ht)).eq_of_nhds
  have hreconstruct (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      arcVelocity (I := I) γ t = ∑ i, u t i • F i t := by
    rw [heq t ht]
    exact (hleft t (hcc ht) _).symm
  refine ⟨ε,hε,F,u,hu.contDiff,hFs,?_,hreconstruct⟩
  intro t ht hz
  have hv : arcVelocity (I := I) γ t = 0 := by
    rw [hreconstruct t ht,hz]
    simp
  have he : mfderiv 𝓘(ℝ,ℝ) I γ t (1:ℝ) = mfderiv 𝓘(ℝ,ℝ) I γ t 0 := by
    simpa only [arcVelocity,map_zero] using hv
  have hone : (1:ℝ) = 0 := hreg t ht he
  exact one_ne_zero hone

end Poincare4D.ManifoldArcRealization
