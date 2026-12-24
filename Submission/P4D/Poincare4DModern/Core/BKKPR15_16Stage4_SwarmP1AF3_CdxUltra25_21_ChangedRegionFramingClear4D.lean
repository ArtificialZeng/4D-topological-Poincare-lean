import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_20_HighBandFramingClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_16_SeamSafeBump4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The actual changed locus of every sufficiently narrow wide Case-A shell
chart avoids all independently thinned generic cap framings. No special
choice of source puncture, generic cap, or deleted angular region is
assumed. Unchanged regions can retain their old clearance proofs; gluing
new shells to actual warm arms remains separate.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Function Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {η_cap η_pre2 η_sep : ControlRadius}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  (G : Extra05EGenericCapFamily
    (extra05E_sub25_parBdry (S1:=S1) (hG_eq:=sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))

theorem cdxUltra25_widePinchedA_changed_mem_highBand
    {τ φ s ε_s ε_t0 ε_t1 a : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hτ : |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16) (ha : ε_s ≤ a)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom)
    (hchanged : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z ≠
      s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) :
    cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z ∈
      Metric.cthickening a cdxUltra25_highBandTorus := by
  obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ := cdxUltra25_widePinchedA_repr hp sgn hτ hz
  let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
  have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
  have hlim (j : Fin 2) : |v j| < 2 := by
    refine (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v j).trans_lt ?_
    linarith only [hv,hp.hεs_le]
  have hNew : torusThickInvV (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z) = v := by
    rw [hEq]
    exact (torusThickInv_leftInverse_open (norm_eq_one_of_boundaryS1 Θ)
      (norm_eq_one_of_boundaryS1 Φ) (hlim 0) (hlim 1)).2.2.1
  have hSame :
    torusThickInvV (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z) =
      torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z) :=
    cdxUltra25_wideAngularTwist_radial _ _
  have hHigh : 15/32 < |v 1| := by
    by_contra! h
    apply hchanged
    apply cdxUltra25_widePinchedA_agrees_near_axis
    rw [← hSame,hNew]
    exact h
  rw [hEq]
  exact cdxUltra25_highBand_expanded_mem_cthickening Θ Φ v hp.hεs0.le hp.hεs_le ha hQ.le hv.le hHigh

/-- Uniform thresholds on all generic-cap normal thinnings and target
Stage-1 shell radii: the genuinely changed image of the wide Case-A shell
does not meet *any* full thinned generic framing. The statement does not
assume a particular glued neck or a priori shell clearance. -/
theorem cdxUltra25_wideCaseA_changed_disj_thin_generic :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ,
      (∀ t, 0 < a t) ∧
      ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        ∃ (rmin ρmax : ℝ), 0 < rmin ∧ rmin < 1 ∧ 0 < ρmax ∧ ρmax ≤ 1 ∧
        ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
          rmin ≤ r₀ → ρ' ≤ ρmax →
          ∀ (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
            {τ φ s ε_s ε_t0 ε_t1 : ℝ}
            (_hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
            |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s ≤ a t →
            let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
            let D := {z ∈ swarmParTorusOpenDom |
              S z ≠ s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z}
            Disjoint (((S1.t t.1).torusMap t.2.1 ∘ S) '' D)
              (Set.range ((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing) := by
  obtain ⟨a,ha,_,_,hThin⟩ := cdxUltra25_highBand_thin_all_generic_framings G
  refine ⟨a,ha,?_⟩
  intro x
  obtain ⟨rmin,ρmax,hrmin,hrmin1,hρmax,hρmax1,hclear⟩ := hThin x
  refine ⟨rmin,ρmax,hrmin,hrmin1,hρmax,hρmax1,?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hr0 hr1 hR hρ t τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hs
  apply (hclear hρ'0 hρ'1 hr0 hr1 hR hρ).symm.mono_left
  rintro _ ⟨z,hz,rfl⟩
  exact mem_iUnion.mpr ⟨t,_,cdxUltra25_widePinchedA_changed_mem_highBand hp sgn hτ hs hz.1 hz.2,rfl⟩

#print axioms cdxUltra25_widePinchedA_changed_mem_highBand
#print axioms cdxUltra25_wideCaseA_changed_disj_thin_generic

end Poincare4DModern.Core
