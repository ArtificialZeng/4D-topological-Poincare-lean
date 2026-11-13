import PCJSmall4
import PCA2JunctionSmall

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- The A2 worker's exact frozen arbitrarily small uniform-in-junction target. -/
theorem junctionSmallTarget_holds : junctionSmallTarget := by
  intro negative ρ hρ η₁ hη₁
  obtain ⟨η, c, p, hη, hη₁bound, hηsmall, hc, hp, hp1, hpacket⟩ :=
    pcj_actual_uniform_packet4 negative hρ η₁ hη₁
  refine ⟨η, c, hη, hη₁bound, hηsmall, hc, ?_⟩
  intro j δ lam L κ hδ hδρ hprof hL hκ
  obtain ⟨hs, hd⟩ := hpacket j δ lam L κ hδ hδρ hprof hL hκ
  have hμ : 0 < p / 16 := by positivity
  have hneg : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0}, ∀ v,
      (p / 16) * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v := by
    intro q hq v
    have hi : q.1.im < 0 := hq.2
    exact hd q ⟨hq.1, hi.le⟩ v
  have hmneg : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
      ∀ r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im < 0},
        (p / 16) * nsq (q - r) ≤ jPair p j
          (jPolarR2 negative j lam η q - jPolarR2 negative j lam η r) (q - r) := by
    intro q hq r hr
    exact pcj_strong_mono_interior hs hneg hq hr
  have hmclosed : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
      ∀ r ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
        (p / 16) * nsq (q - r) ≤ jPair p j
          (jPolarR2 negative j lam η q - jPolarR2 negative j lam η r) (q - r) := by
    intro q hq r hr
    exact pcj_strong_mono_closed hs.continuousOn hmneg hq hr
  have hinv : ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0},
      (fderiv ℝ (jPolarR2 negative j lam η) q).IsInvertible := by
    intro q hq
    exact pcj_inv_of_coercive hμ (hd q hq)
  exact ⟨hs, pcj_inj_of_coercive hμ hmclosed, hinv, pcj_open_image hs hinv⟩

/-- Consistency with the previously accepted uniform statement. -/
theorem junctionUniformTarget_holds' : junctionUniformTarget :=
  junctionUniformTarget_of_junctionSmall junctionSmallTarget_holds

end Poincare4D.ParentCollarLead
