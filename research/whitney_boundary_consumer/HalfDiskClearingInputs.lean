import HalfDiskParameterComposition
import HalfDiskParameterGeometry
import HalfDiskParameterDerivative

/-! Actual source conversion for the finite-clearing interface. The same
explicit map transports global finite-corner smoothness, closed-disk immersion
and complete fibres, and both boundary/interior image comparisons. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
open Set Filter Metric Topology Function
open scoped ContDiff

def exceptionalParameters (E : Set ℂ) : Set ℂ := corners ∪ psi '' E

theorem finite_exceptionalParameters {E : Set ℂ} (hE : E.Finite) :
    (exceptionalParameters E).Finite :=
  (show corners.Finite from (Set.finite_singleton (1 : ℂ)).insert (-1)).union (hE.image psi)

private theorem not_mem_target_exceptional {E : Set ℂ} {z : ℂ}
    (hz : z∈closedBall (0 : ℂ) 1) (hne : z∉exceptionalParameters E) : phi z∉E := by
  intro he
  exact hne (Or.inr ⟨phi z,he,psi_phi_of_mem_closedBall hz⟩)

/-- No smoothness on an open set missing entire lines is substituted for the
clearing theorem's global finite-exception condition. The finite exceptional
set is actually constructed from the old one and the two corner parameters. -/
theorem parameterized_filling_data
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : C(ℂ,F)) (hd : ContDiffOn ℝ ∞ d cornersᶜ)
    (E : Set ℂ) (hE : E.Finite)
    (himm : ∀ z∈closedHalfDisk,z∉E → Injective (fderiv ℝ d z))
    (hunique : ∀ z∈closedHalfDisk,z∉E → ∀ w∈closedHalfDisk,d w=d z → w=z) :
    (exceptionalParameters E).Finite ∧
    ContinuousOn (d ∘ phi) (closedBall (0 : ℂ) 1) ∧
    ContDiffOn ℝ ∞ (d ∘ phi) (exceptionalParameters E)ᶜ ∧
    (∀ z : ℂ,‖z‖≤1 → z∉exceptionalParameters E → Injective (fderiv ℝ (d ∘ phi) z)) ∧
    (∀ z : ℂ,‖z‖≤1 → z∉exceptionalParameters E →
      ∀ w : ℂ,‖w‖≤1 → (d ∘ phi) w=(d ∘ phi) z → w=z) ∧
    (d ∘ phi) '' ball (0 : ℂ) 1=d '' openHalfDisk ∧
    (d ∘ phi) '' sphere (0 : ℂ) 1=d '' halfBoundary := by
  have hfinite : corners.Finite := (Set.finite_singleton (1 : ℂ)).insert (-1)
  have hO : IsOpen cornersᶜ := hfinite.isClosed.isOpen_compl
  refine ⟨finite_exceptionalParameters hE,(d.continuous.comp continuous_phi).continuousOn,
    (contDiffOn_comp_phi hd).mono (by intro z hz hc;exact hz (Or.inl hc)),?_,?_,?_,?_⟩
  · intro z hz hne
    have hzD : z∈closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hz
    have hzc : z∉corners := fun hc => hne (Or.inl hc)
    have hφc : phi z∉corners := fun hc => hzc ((phi_mem_corners_iff z).mp hc)
    have hdAt : DifferentiableAt ℝ d (phi z) :=
      (hd.contDiffAt (hO.mem_nhds hφc)).differentiableAt (by simp)
    have hφAt : DifferentiableAt ℝ phi z := (contDiffAt_phi hzc).differentiableAt (by simp)
    rw [fderiv_comp z hdAt hφAt]
    exact (himm _ (phi_mem_closedHalfDisk hzD) (not_mem_target_exceptional hzD hne)).comp
      (injective_fderiv_phi hzD hzc)
  · intro z hz hne w hw he
    have hzD := mem_closedBall_zero_iff.mpr hz
    have hwD := mem_closedBall_zero_iff.mpr hw
    have hh : phi w=phi z := hunique _ (phi_mem_closedHalfDisk hzD)
      (not_mem_target_exceptional hzD hne) _ (phi_mem_closedHalfDisk hwD) he
    calc w=psi (phi w) := (psi_phi_of_mem_closedBall hwD).symm
         _=psi (phi z) := congrArg psi hh
         _=z := psi_phi_of_mem_closedBall hzD
  · rw [Set.image_comp,image_phi_ball]
  · rw [Set.image_comp,image_phi_sphere]

/-- The two source-shape comparisons needed by ClearedBoundaryTransfer are
proved for the actual parameterized disk, including every boundary point. -/
theorem boundary_and_interior_images
    {F : Type*} (d σ : ℂ → F) (J : Set ℂ) (hΓJ : halfBoundary⊆J)
    (hagree : EqOn d σ J) :
    (∀ z∈halfBoundary,σ z∈(d ∘ phi) '' sphere (0 : ℂ) 1) ∧
    ∀ z : ℂ,‖z‖<1 → 0<z.im → d z∈(d ∘ phi) '' ball (0 : ℂ) 1 := by
  constructor
  · intro z hz
    rw [Set.image_comp,image_phi_sphere]
    exact ⟨z,hz,hagree (hΓJ hz)⟩
  · intro z hz him
    rw [Set.image_comp,image_phi_ball]
    exact ⟨z,⟨hz,him⟩,rfl⟩

/-- Finiteness of actual interior hits transports using the concrete inverse;
no global injectivity of the whole-plane parameter map is needed. -/
theorem finite_parameterized_hits {F : Type*} (d : ℂ → F) (S : Set F)
    (hfinite : {z | z∈openHalfDisk ∧ d z∈S}.Finite) :
    {z : ℂ | ‖z‖<1 ∧ (d ∘ phi) z∈S}.Finite := by
  apply (hfinite.image psi).subset
  rintro z ⟨hz,hmem⟩
  refine ⟨phi z,⟨?_,hmem⟩,psi_phi_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le)⟩
  rw [← image_phi_ball]
  exact ⟨z,mem_ball_zero_iff.mpr hz,rfl⟩

end Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
