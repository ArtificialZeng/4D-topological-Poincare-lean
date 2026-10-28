import OriginalBoundaryCleanTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open Set Function Filter Metric Topology
open ActualIncomingImmersedCap (compactSourceCollar)

/-- The permitted source consists only of inner points whose OLD image
already avoids the whole opposing disk. -/
def cleanSource {X : Type} (d g : ℂ → X) (K : Set ℂ) (a : ℝ) : Set ℂ :=
  ball (0:ℂ) (1-a/4)∩d ⁻¹' (g '' K)ᶜ

theorem cleanSource_open {X : Type} [TopologicalSpace X] [T2Space X]
    (d g : ℂ → X) (hd : Continuous d) (hg : Continuous g)
    (K : Set ℂ) (hK : IsCompact K) (a : ℝ) : IsOpen (cleanSource d g K a) :=
  isOpen_ball.inter (((hK.image hg).isClosed.isOpen_compl).preimage hd)

theorem cleanSource_mapsTo {X : Type} (d g : ℂ → X) (K : Set ℂ) (a : ℝ) :
    MapsTo d (cleanSource d g K a) (g '' K)ᶜ := fun _ hz => hz.2

/-- Protected-source injectivity is SUPPLIED by the actual collar and the
actual TWO-cap/ONE-opposing mixed-triple exclusion, not a new success input. -/
theorem protected_source_injective {X : Type} (d g : ℂ → X) (K : Set ℂ) (a : ℝ)
    (hCollar : InjOn d (compactSourceCollar (a/4)))
    (hNo : ∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈K, x≠x' → d x=d x' → d x=g y → False) :
    InjOn d (closedBall (0:ℂ) 1\cleanSource d g K a) := by
  have hColl (z : ℂ) (hz : z∈closedBall (0:ℂ) 1\cleanSource d g K a)
      (hzImg : d z∉g '' K) : z∈compactSourceCollar (a/4) := by
    have hn : z∉ball (0:ℂ) (1-a/4) := fun hb => hz.2 ⟨hb,hzImg⟩
    have hlo : 1-a/4≤‖z‖ := by
      apply le_of_not_gt
      intro h
      exact hn (mem_ball_zero_iff.mpr h)
    have hhi : ‖z‖≤1 := mem_closedBall_zero_iff.mp hz.1
    change |‖z‖-1|≤a/4
    rw [abs_of_nonpos (by linarith)]
    linarith
  intro x hx x' hx' heq
  by_cases hImg : d x∈g '' K
  · obtain ⟨y,hy,hgy⟩ := hImg
    by_contra hne
    exact hNo x hx.1 x' hx'.1 y hy hne heq hgy.symm
  · have hImg' : d x'∉g '' K := by rwa [←heq]
    exact hCollar (hColl x hx hImg) (hColl x' hx' hImg') heq

theorem cleanSource_circle_protected {X : Type} (d g : ℂ → X) (K : Set ℂ)
    (a : ℝ) (ha : 0<a) :
    sphere (0:ℂ) 1⊆closedBall (0:ℂ) 1\cleanSource d g K a := by
  intro z hz
  refine ⟨sphere_subset_closedBall hz,?_⟩
  intro hU
  have hb : ‖z‖<1-a/4 := mem_ball_zero_iff.mp hU.1
  have hn : ‖z‖=1 := mem_sphere_zero_iff_norm.mp hz
  linarith

/-- The whole new marked annulus is outside the permitted source. -/
theorem cleanSource_annulus_not_mem {X : Type} (d g : ℂ → X) (K : Set ℂ)
    (a : ℝ) (z : ℂ) (hz : |‖z‖-1|<(a/2)/2) : z∉cleanSource d g K a := by
  intro hU
  have hb : ‖z‖<1-a/4 := mem_ball_zero_iff.mp hU.1
  have hab := (abs_lt.mp hz).1
  linarith

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.protected_source_injective
