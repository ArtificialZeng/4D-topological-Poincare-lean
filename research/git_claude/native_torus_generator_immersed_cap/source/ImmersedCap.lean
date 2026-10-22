import CapCollarify

/-!
# CL-NATIVE-TORUS-GENERATOR-IMMERSED-CAP: the immersed cap

`immersedCap_holds : immersedCapTarget`. The collared cap `δ = collarCap F c η β` of `CapCollarify` is fed
ONCE into the already-proved Codex2 relative completion
`ManifoldRelativeCompletion.exact_expanded_raw_consumer`, which is `rawTarget_holds` for the original
`manifoldRelativeImmersionTarget`. Its sets are:
- `S = closedBall 0 1`, the whole closed disk;
- `N = closedBall 0 (1/2)`, which contains all non-smoothness (the cap part and the seam);
- `U = ball 0 (1 − 2η)`.

So `N ⊆ U ⊆ S`. `δ` is smooth off `N`, immersed on `S \ U` (inside the collar `|‖z‖ − 1| < 3η`), and every
`δ(z)`, `z ∈ S`, is `JFour`-interior because it lies in `Y`.

The producer returns a smooth `d` immersed on all of `S`, equal to `δ` near every point outside a compact
`C ⊆ U`, and a homotopy from `δ` to `d` fixed off `U`. With `ε' = 2η`:
- `|‖z‖ − 1| < ε'` forces `z ∉ U ⊇ C`, so `d z = δ z = c(z, β)`, the SAME literal annular germ;
- the homotopy is fixed there and starts at `δ`, whose closed-disk values lie in `Y`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.NativeImmersedCap

open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)

/-- **The immersed cap (proved at the exact frozen type).** -/
theorem immersedCap_holds : immersedCapTarget := by
  intro X _ _ _ _ Y hY c ε hε hsrc himg β hnull
  obtain ⟨F, hF⟩ := exists_cap Y c hε hsrc himg β hnull
  have hη := collarEta_pos hε
  obtain ⟨h4ε, h4⟩ := collarEta_le (ε := ε)
  obtain ⟨d, hd, himm, -, C, -, hCU, hCd, H, hH, hHfix⟩ :=
    ManifoldRelativeCompletion.exact_expanded_raw_consumer (collarCap F c (collarEta ε) β)
      (continuous_collarCap F c hε hsrc β hF) (closedBall 0 1) (closedBall 0 (1 / 2))
      (ball 0 (1 - 2 * collarEta ε)) (isCompact_closedBall _ _) (isCompact_closedBall _ _) isOpen_ball
      (closedBall_subset_ball (by linarith))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (fun z hz => collarCap_smooth F c hε hsrc β (not_le.mp fun h => hz (mem_closedBall_zero_iff.mpr h)))
      (fun z hzS hzU => by
        have a := mem_closedBall_zero_iff.mp hzS
        have b := not_lt.mp fun h => hzU (mem_ball_zero_iff.mpr h)
        exact collarCap_immersion F c hε hsrc β (abs_lt.mpr ⟨by linarith, by linarith⟩))
      (fun z _ => hY _ (collarCap_mem F c hε himg β z))
  have hout : ∀ z : ℂ, |‖z‖ - 1| < 2 * collarEta ε → z ∉ ball (0 : ℂ) (1 - 2 * collarEta ε) := by
    intro z hz hU
    have := mem_ball_zero_iff.mp hU
    rw [abs_lt] at hz
    linarith
  have hcol : ∀ z : ℂ, |‖z‖ - 1| < 2 * collarEta ε →
      collarCap F c (collarEta ε) β z = c.toPartialEquiv (z, (β : ℂ)) :=
    fun z hz => collarCap_collar F c β (by linarith [hz]) hε
  refine ⟨d, hd, himm, 2 * collarEta ε, by linarith, by linarith, fun z hz => ?_, H, fun z => (hH z).2,
    fun z _ => ?_, fun t z hz => ?_⟩
  · rw [← hcol z hz]
    exact (hCd z fun hC => hout z hz (hCU hC)).eq_of_nhds
  · rw [(hH z).1]
    exact collarCap_mem F c hε himg β z
  · rw [hHfix t z (hout z hz), hcol z hz]

end Poincare4D.NativeImmersedCap

