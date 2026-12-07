import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_17_BumpedLongitudeEntry4D

/-! The selected-family foreign-shell part of the longitude exit gap.
The exact radial intervals are preserved by both angular twists.
A factor-two choice of expansion radii, as used internally by the
finite halving plan, protects the complete ChildA entry band.
Pairwise shell disjointness alone is not that stronger condition. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Both corrected Case-A thick shell images have the exact original
radial interval bounds. -/
theorem cdx25p1_wide_shell_radial_bounds
    {τ φ s ε_s ε_t0 ε_t1 : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (sgn : Bool) {z : Euc4} (hz : z ∈ swarmFullThickTorus4D) :
    let q := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z
    1 + ε_s - ε_t0 ≤ ‖torusThickInvV q‖ ∧
      ‖torusThickInvV q‖ ≤ 1 + ε_s + ε_t0 := by
  dsimp only
  unfold cdxUltra25_widePinchedA
  simp only [Function.comp_apply, cdxUltra25_wideAngularTwist_radial]
  have hmem : s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z ∈
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D :=
    ⟨z,hz,rfl⟩
  rw [s2bShellPinched_image_fullThick] at hmem
  obtain ⟨w,hw,heq⟩ := hmem
  have hnorm := (s2bShellMid_mem_and_leftInv false hp sgn (s2b_fullThick_sub_openDom hw)).2.1
  have hw0 : |(tgReflY2D (!sgn) (torusThickInvV w)) 0| ≤ 1 := by
    have he : (tgReflY2D (!sgn) (torusThickInvV w)) 0 = (torusThickInvV w) 0 := by
      cases sgn <;> simp [tgReflY2D]
    rw [he]
    exact (s2b_fullThick_v_le_one hw).1
  rw [← heq, hnorm]
  constructor <;> nlinarith [(abs_le.mp hw0).1,(abs_le.mp hw0).2,hp.hεt0_pos]

/-- Every point of the ChildA entry gap of shell p misses a shell q
at a factor-two separated radial level. No angular assumptions or
generic-cap injectivity are needed for this Euclidean exclusion. -/
theorem cdx25p1_wide_foreign_shell_off_entry_gap
    {τ φ s ε_q ε_t0 ε_t1 ε_p : ℝ}
    (hp : S2BShellParams τ φ s ε_q ε_t0 ε_t1) (hεp : 0 < ε_p)
    (hhalf : ε_q ≤ ε_p / 2 ∨ ε_p ≤ ε_q / 2)
    (sgn : Bool) {z : Euc4}
    (hlo : 1 + (15 / 16 : ℝ) * ε_p ≤ ‖torusThickInvV z‖)
    (hhi : ‖torusThickInvV z‖ ≤ 1 + (25 / 16 : ℝ) * ε_p) :
    z ∉ cdxUltra25_widePinchedA τ φ s ε_q ε_t0 ε_t1 sgn '' swarmFullThickTorus4D := by
  rintro ⟨w,hw,rfl⟩
  have hb := cdx25p1_wide_shell_radial_bounds hp sgn hw
  have ht := hp.hεt0_le.trans hp.hεt1_le
  rcases hhalf with h | h <;> linarith [hb.1,hb.2,hp.hεs0]

/-- Exact arithmetic audit: mere separation of the two shell intervals
(the exported weak radial separation) need not separate the ChildA
entry band from the foreign shell interval. This is a scalar witness,
not an asserted geometric collision of actual selected shell maps. -/
theorem cdx25p1_radial_separation_not_entry_band_separation :
    ∃ (ε_p ε_q w_p w_q a : ℝ),
      0 < ε_p ∧ ε_p ≤ 1 / 64 ∧ 0 < ε_q ∧ ε_q ≤ 1 / 64 ∧
      0 < w_p ∧ w_p ≤ ε_p / 16 ∧ 0 < w_q ∧ w_q ≤ ε_q / 16 ∧
      w_p + w_q < |ε_p - ε_q| ∧
      1 + (15 / 16 : ℝ) * ε_p < a ∧ a < 1 + (25 / 16 : ℝ) * ε_p ∧
      1 + ε_q - w_q ≤ a ∧ a ≤ 1 + ε_q + w_q := by
  refine ⟨1/100,11/1000,1/10000,1/10000,1+11/1000,?_⟩
  norm_num

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Global foreign wide shells are excluded by the selected radial band
on the same target torus, and by Voronoi disjointness on foreign tori.
This covers all foreign raw shell sets; kept bases and finger necks are
not included in this conclusion. -/
theorem cdx25p1_global_wide_foreign_shell_off_gap
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {Idx : Type}
    (t : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1)
    (τ φ s ε_s ε_t0 ε_t1 : Idx → ℝ) (sgn : Idx → Bool)
    (hp : ∀ p, S2BShellParams (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p))
    (hWide : ∀ p, Set.MapsTo (cdxUltra25_widePinchedA (τ p) (φ p) (s p)
      (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) swarmFullThickTorus4D (V.V_inj (t p)))
    (hHalf : ∀ p q, p ≠ q → t p = t q → ε_s q ≤ ε_s p / 2 ∨ ε_s p ≤ ε_s q / 2)
    (p : Idx) (z : Euc4) (hz : z ∈ V.V_inj (t p))
    (hlo : 1 + (15 / 16 : ℝ) * ε_s p ≤ ‖torusThickInvV z‖)
    (hhi : ‖torusThickInvV z‖ ≤ 1 + (25 / 16 : ℝ) * ε_s p)
    (q : Idx) (hpq : p ≠ q) :
    (S1.t (t p).1).torusMap (t p).2.1 z ∉
      ((S1.t (t q).1).torusMap (t q).2.1 ∘ cdxUltra25_widePinchedA (τ q) (φ q) (s q)
        (ε_s q) (ε_t0 q) (ε_t1 q) (sgn q)) '' swarmFullThickTorus4D := by
  rintro ⟨w,hw,heq⟩
  let v := cdxUltra25_widePinchedA (τ q) (φ q) (s q)
    (ε_s q) (ε_t0 q) (ε_t1 q) (sgn q) w
  let F := fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
    (S1.t t.1).torusMap t.2.1
  change F (t q) v = F (t p) z at heq
  have hv : v ∈ V.V_inj (t q) := hWide q hw
  by_cases ht : t p = t q
  · have hz' := hz
    rw [ht] at hz'
    have heq' := heq
    rw [ht] at heq'
    have hvz := V.hVinj_inj (t q) hv hz' heq'
    exact cdx25p1_wide_foreign_shell_off_entry_gap (hp q) (hp p).hεs0
      (hHalf p q hpq ht) (sgn q) hlo hhi ⟨w,hw,hvz⟩
  · have h1 := V.hVinj_Utor (t q) ⟨v,hv,rfl⟩
    have h2 := V.hVinj_Utor (t p) ⟨z,hz,rfl⟩
    change F (t p) z ∈ V.U_tor (t p) at h2
    rw [← heq] at h2
    exact Set.disjoint_left.mp (V.hUtor_pw (Ne.symm ht)) h1 h2

#print axioms cdx25p1_wide_shell_radial_bounds
#print axioms cdx25p1_wide_foreign_shell_off_entry_gap
#print axioms cdx25p1_radial_separation_not_entry_band_separation
#print axioms cdx25p1_global_wide_foreign_shell_off_gap
end Poincare4DModern.Core
