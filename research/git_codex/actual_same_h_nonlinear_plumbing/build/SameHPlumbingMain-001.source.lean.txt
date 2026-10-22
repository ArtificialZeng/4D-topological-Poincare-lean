import SameHPair
import FiniteRoomRadius

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameHNonlinearPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

open ActualPrescribedPlumbingNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Shrink only the common input polydisk; retain both exact nonlinear maps,
open targets, full matches, prescribed jets and actual collision relation. -/
def restrict_pair_radii (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (i : P.representatives) {b δ ρ : ℝ} (J : SameHPairNormalization Tn P i b b)
    (hd : δ≤b) (hr : ρ≤b) : SameHPairNormalization Tn P i δ ρ :=
  { J with
    left_domain := fun p hp=>J.left_domain ⟨hp.1.trans_le hd,hp.2.trans_le hr⟩
    right_domain := fun p hp=>J.right_domain ⟨hp.1.trans_le hd,hp.2.trans_le hr⟩
    left_axis := fun a ha=>J.left_axis a (ha.trans_le hd)
    right_axis := fun a ha=>J.right_axis a (ha.trans_le hd) }

/-- Exact original finite producer for the selected prescribed H. No new H,
normal frame, successful normalization or global injection is accepted. -/
theorem sameHPrescribedFinitePlumbingTarget_holds : sameHPrescribedFinitePlumbingTarget := by
  intro X _ _ _ _ d hd S _hS hi O u hu Tn P hcenters
  have hpair : ∀ i:P.representatives,∃ b:ℝ,0<b ∧ Nonempty (SameHPairNormalization Tn P i b b) := by
    intro i
    exact same_h_pair_room hd hi hu Tn P i (hcenters i).1 (hcenters i).2
  choose b hb hJ using hpair
  let J := fun i=>Classical.choice (hJ i)
  letI : Fintype P.representatives := P.representatives_finite.fintype
  obtain ⟨δ,hδ,hδb⟩ := finite_common_positive_radius b hb
  let ρ := min δ (Tn.radius/2)
  have hρ : 0<ρ := lt_min hδ (half_pos Tn.radius_pos)
  have hρδ : ρ≤δ := min_le_left _ _
  have hρr : ρ<Tn.radius := (min_le_right _ _).trans_lt (half_lt_self Tn.radius_pos)
  refine ⟨δ,ρ,hδ,hρ,hρr,?_,?_⟩
  · intro i
    constructor
    · rintro _ ⟨a,ha,rfl⟩
      have hab : a∈ball (0:ℂ) (b i) := (Metric.mem_closedBall.mp ha).trans_lt (hδb i)
      have hp : (a,0)∈(J i).left.source :=
        (J i).left_domain ⟨hab,mem_ball_self (hb i)⟩
      have hh := (J i).left_room (a,0) hp
      rw [(J i).left_axis a hab] at hh
      exact hh.1.2
    · rintro _ ⟨a,ha,rfl⟩
      have hab : a∈ball (0:ℂ) (b i) := (Metric.mem_closedBall.mp ha).trans_lt (hδb i)
      have hp : (a,0)∈(J i).right.source :=
        (J i).right_domain ⟨hab,mem_ball_self (hb i)⟩
      have hh := (J i).right_room (a,0) hp
      rw [(J i).right_axis a hab] at hh
      exact hh.1.2
  · intro i
    exact ⟨restrict_pair_radii Tn P i (J i) (hδb i).le (hρδ.trans (hδb i).le)⟩

end Poincare4D.ActualSameHNonlinearPlumbing
#print axioms Poincare4D.ActualSameHNonlinearPlumbing.sameHPrescribedFinitePlumbingTarget_holds
