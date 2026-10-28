import ControlledProtectedCurvesTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)

variable {X ι : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {d β : ℂ → X} {S U : Set ℂ} {A : Set X} {Bs : ι → Set ℂ} {Os : ι → Set X}

/-- Actual equality germs, not just equality at isolated source points. -/
theorem controlled_fixed_germ (h : ControlledDiskReplacement d β S U A Bs Os)
    (z : ℂ) (hz : z∉U) : β =ᶠ[𝓝 z] d := by
  rcases h with ⟨_hβ,_hrank,_hint,_htrans,_hno,_hrel,_hpairs,_hinv,_himages,
    C,_hC,hCU,hGerm,_hHomotopy⟩
  exact hGerm z (fun hzC => hz (hCU hzC))

theorem controlled_fixed_value (h : ControlledDiskReplacement d β S U A Bs Os)
    (z : ℂ) (hz : z∉U) : β z=d z :=
  (controlled_fixed_germ h z hz).eq_of_nhds

/-- A genuinely moved source point cannot enter a forbidden target: its
endpoint lies in the actual caller's target-free region. -/
theorem controlled_moved_image (h : ControlledDiskReplacement d β S U A Bs Os)
    (z : ℂ) (hne : β z≠d z) : β z∈A := by
  rcases h with ⟨_hβ,_hrank,_hint,_htrans,_hno,_hrel,_hpairs,_hinv,_himages,
    C,_hC,_hCU,_hGerm,H,hEnds,hFixed,hTarget,_hOther⟩
  by_cases hzC : z∈C
  · have hm := hTarget 1 hzC
    change H (1,z)∈A at hm
    rwa [(hEnds z).2] at hm
  · exact False.elim (hne ((hEnds z).2.symm.trans (hFixed 1 z hzC)))

theorem controlled_endpoint_images (h : ControlledDiskReplacement d β S U A Bs Os) :
    ∀ j, MapsTo β (Bs j) (Os j) := by
  rcases h with ⟨_hβ,_hrank,_hint,_htrans,_hno,_hrel,_hpairs,_hinv,_himages,
    _C,_hC,_hCU,_hGerm,_H,hEnds,_hFixed,_hTarget,hControl⟩
  intro j z hz
  have hm := hControl 1 j hz
  change _H (1,z)∈Os j at hm
  rwa [(hEnds z).2] at hm

/-- Incidence with EVERY forbidden target point is literally unchanged,
provided the permitted source already maps into the target-free region. -/
theorem controlled_forbidden_incidence (h : ControlledDiskReplacement d β S U A Bs Os)
    (hdUA : MapsTo d U A) (z : ℂ) (q : X) (hq : q∉A) :
    β z=q ↔ d z=q := by
  constructor
  · intro heq
    by_cases hsame : β z=d z
    · exact hsame.symm.trans heq
    · exact False.elim (hq (heq ▸ controlled_moved_image h z hsame))
  · intro heq
    have hzU : z∉U := fun hz => hq (heq ▸ hdUA hz)
    exact (controlled_fixed_value h z hzU).trans heq

/-- At an actual forbidden incidence, an entire equality germ is fixed;
this is the real derivative-transport input for the original mixed ledger. -/
theorem controlled_forbidden_germ (h : ControlledDiskReplacement d β S U A Bs Os)
    (hdUA : MapsTo d U A) (z : ℂ) (q : X) (hq : q∉A) (heq : β z=q) :
    β =ᶠ[𝓝 z] d := by
  have hdq := (controlled_forbidden_incidence h hdUA z q hq).mp heq
  exact controlled_fixed_germ h z (fun hz => hq (hdq ▸ hdUA hz))

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlled_moved_image
