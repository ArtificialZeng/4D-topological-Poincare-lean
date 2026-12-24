import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_BeltArcTransits
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05F_PreparedTwists
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05G_PreparedBounds

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact truncation of original crossing trajectories at a regular
strip section, retaining their original strip projection. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section Truncation
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
  {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F)
  {X : SmoothVectorField 5 M} (hnn : ∀ x, 0 ≤ X.lieDeriv F x)

include hF hnn in
omit [SecondCountableTopology M] in
/-- Split a genuine transit at a strictly intermediate height. Both
pieces remain in the original set and in the appropriate closed half-band. -/
theorem w2_swarm_transit_split_height_5d
    {K : Set M} {x y : M} (h : W2SwarmTransit5D X K x y)
    {b : ℝ} (hx : F x < b) (hy : b < F y) :
    ∃ z, F z = b ∧
      W2SwarmTransit5D X (K ∩ {w | F w ≤ b}) x z ∧
      W2SwarmTransit5D X (K ∩ {w | b ≤ F w}) z y := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,hK⟩ := h
  have hc := hγ.1.mono hsub
  have hcol : IsPosCollinearCurve X γ 0 T :=
    isPosCollinearCurve_of_isIntegralCurve hc
      ⟨hc.mono Set.Ioo_subset_Icc_self,fun t ht => hγ.2 t (hsub (Set.Ioo_subset_Icc_self ht))⟩
  have hm := isPosCollinearCurve_monotoneOn hcol hF hnn
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hT.le (hF.continuous.comp_continuousOn hc)
    (show b ∈ Set.Icc (F (γ 0)) (F (γ T)) from by rw [hxγ,hyγ]; exact ⟨hx.le,hy.le⟩)
  change F (γ t) = b at he
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun hh => by rw [← hh,hxγ] at he; linarith)
  have htT : t < T := lt_of_le_of_ne ht.2 (fun hh => by rw [hh,hyγ] at he; linarith)
  refine ⟨γ t,he,?_,?_⟩
  · rw [← hxγ]
    have hsub' : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    exact w2_swarm_transit_of_segment_5d ht0 γ (hc.mono hsub')
      ⟨hc.mono (Set.Ioo_subset_Icc_self.trans hsub'),fun s hs => hγ.2 s (hsub (hsub' (Set.Ioo_subset_Icc_self hs)))⟩
      (fun s hs => ⟨hK s (hsub' hs),by rw [← he]; exact hm (hsub' hs) ht hs.2⟩)
  · rw [← hyγ]
    have hsub' : Set.Icc t T ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_left ht.1
    exact w2_swarm_transit_of_segment_5d htT γ (hc.mono hsub')
      ⟨hc.mono (Set.Ioo_subset_Icc_self.trans hsub'),fun s hs => hγ.2 s (hsub (hsub' (Set.Ioo_subset_Icc_self hs)))⟩
      (fun s hs => ⟨hK s (hsub' hs),by rw [← he]; exact hm ht (hsub' hs) hs.1⟩)

include hnn in
/-- Any positive finite transit contained between two interior strip
heights has unchanged strip projection. -/
theorem w2_swarm_transit_strip_projection_5d
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {K : Set M} {x y : M} (h : W2SwarmTransit5D X K x y)
    (hx : l < F x) (hy : F y < u) :
    S.π_M4 x = S.π_M4 y := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hxγ,hyγ,hK⟩ := h
  have hc := hγ.1.mono hsub
  have hcol : IsPosCollinearCurve X γ 0 T :=
    isPosCollinearCurve_of_isIntegralCurve hc
      ⟨hc.mono Set.Ioo_subset_Icc_self,fun t ht => hγ.2 t (hsub (Set.Ioo_subset_Icc_self ht))⟩
  rw [← hxγ] at hx
  rw [← hyγ] at hy
  rw [← hxγ,← hyγ]
  exact w2_swarm_strip_collinear_projection hnn S hband hT.le hcol hx hy

include hnn in
/-- Truncate a forward crossing to the lower section of the strip;
its endpoint is exactly the product point over the given middle point. -/
theorem w2_swarm_transit_to_lower_strip_5d
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {K : Set M} {x : M} (y : {x : M // F x = c})
    (h : W2SwarmTransit5D X K x y.1)
    {b : ℝ} (hx : F x < b) (hl : l < b) (hb : b < c) (hu : c < u) :
    W2SwarmTransit5D X (K ∩ {w | F w ≤ b}) x (S.Ψ (y,b)) := by
  obtain ⟨z,hz,h₁,h₂⟩ := w2_swarm_transit_split_height_5d hF hnn h hx (by rw [y.2]; exact hb)
  have hp := w2_swarm_transit_strip_projection_5d hF hnn S hband h₂
    (by rw [hz]; exact hl) (by rw [y.2]; exact hu)
  have hpy : S.π_M4 y.1 = y := by
    have he := (S.hΨ_inv y c ⟨hl.trans hb,hu⟩).1
    rwa [S.hΨ_mid y] at he
  rw [hpy] at hp
  have he := S.hUcol_inv z (by rw [hz]; exact hl) (by rw [hz]; exact hb.trans hu)
  rw [hp,hz] at he
  rwa [he]

include hnn in
/-- The forward upper-strip version, used before reversing the
directed high-end trajectory back into its cancellation direction. -/
theorem w2_swarm_transit_from_upper_strip_5d
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {K : Set M} {x : M} (y : {x : M // F x = c})
    (h : W2SwarmTransit5D X K y.1 x)
    {b : ℝ} (hx : b < F x) (hl : l < c) (hb : c < b) (hu : b < u) :
    W2SwarmTransit5D X (K ∩ {w | b ≤ F w}) (S.Ψ (y,b)) x := by
  obtain ⟨z,hz,h₁,h₂⟩ := w2_swarm_transit_split_height_5d hF hnn h (by rw [y.2]; exact hb) hx
  have hp := w2_swarm_transit_strip_projection_5d hF hnn S hband h₁
    (by rw [y.2]; exact hl) (by rw [hz]; exact hu)
  have hpy : S.π_M4 y.1 = y := by
    have he := (S.hΨ_inv y c ⟨hl,hb.trans hu⟩).1
    rwa [S.hΨ_mid y] at he
  rw [hpy] at hp
  have he := S.hUcol_inv z (by rw [hz]; exact hl.trans hb) (by rw [hz]; exact hu)
  rw [← hp,hz] at he
  rwa [he]

omit [SecondCountableTopology M] in
/-- Double negation of the smooth field is exact, not merely an
equality of the corresponding positive-collinear curves. -/
theorem w2_swarm_vf_neg_neg_5d (Y : SmoothVectorField 5 M) : Y.neg.neg = Y := by
  cases Y with
  | mk f hf =>
    unfold SmoothVectorField.neg SmoothVectorField.smul
    congr 1
    funext x
    simp

end Truncation

#print axioms w2_swarm_transit_split_height_5d
#print axioms w2_swarm_transit_strip_projection_5d
#print axioms w2_swarm_transit_to_lower_strip_5d
#print axioms w2_swarm_transit_from_upper_strip_5d
#print axioms w2_swarm_vf_neg_neg_5d
end Poincare4DModern.Outer
