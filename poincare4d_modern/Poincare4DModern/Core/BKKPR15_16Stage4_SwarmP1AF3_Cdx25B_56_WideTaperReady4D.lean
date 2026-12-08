import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_55_WideSphereAndTurnInputs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_RadialTaperMeridian4D

/-! One radial taper on the actual selected target torus, chosen below
every wide shell and the entire shortened positive-time exit. This
allows an old-model corridor to match the actual wide attaching frame
while the low-radius Stage-1 seam remains unchanged. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical



lemma cdx25B_pinch_preserves_normal {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    torusThickInvV (s2bPinchTorus z) = torusThickInvV z := by
  obtain ⟨hθ,hφ⟩ := s2b_torusThickInv_unit hz.1
  have hv₀ : |(torusThickInvV z) 0| < 2 := hz.2.1.trans (by norm_num)
  have hv₁ : |(torusThickInvV z) 1| < 2 := hz.2.2.trans (by norm_num)
  have hφ' : ‖s2bPinch2D (torusThickInvPhi z)‖ = 1 := by rw [norm_s2bPinch2D,hφ]
  conv_lhs => rw [← torusThickMap_torusThickInv hz.1,s2bPinchTorus_on_thick hv₁]
  exact (torusThickInv_leftInverse_open hθ hφ' hv₀ hv₁).2.2.1

theorem cdx25B_old_framed_exit_radial_lower
    {τ φ s ε_s ε_t0 ε_t1 d : ℝ} (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1)
    (sgn : Bool) (hd : 0 ≤ d) (hd' : d ≤ 1/16) (q : unitInterval × attachingRegion) :
    1+ε_s-(1+d)*ε_t0 ≤ ‖torusThickInvV
      (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn (cdxUltra25_wideExitRawFramed d q))‖ := by
  let z := cdxUltra25_wideExitRawFramed d q
  have h := cdxUltra25_wideExitRawFramed_radial_project hd hd' q
  have hz : z ∈ swarmParTorusOpenDom := h.1
  have hnorm : ‖torusThickInvV z‖ = 1+q.1.1*d := h.2.1
  have heq := (s2bShellMid_mem_and_leftInv false hp sgn (s2bPinchTorus_mapsTo_openDom hz)).2.1
  change _ ≤ ‖torusThickInvV (s2bShellMid false τ φ s ε_s ε_t0 ε_t1 sgn (s2bPinchTorus z))‖
  rw [heq,cdx25B_pinch_preserves_normal hz]
  have hflip : (tgReflY2D (!sgn) (torusThickInvV z)) 0 = (torusThickInvV z) 0 := by
    cases sgn <;> simp [tgReflY2D]
  rw [hflip]
  have hw0 : |(torusThickInvV z) 0| ≤ 1+d := by
    calc
      |(torusThickInvV z) 0| ≤ ‖torusThickInvV z‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (torusThickInvV z) (0:Fin 2)
      _ ≤ 1+d := by rw [hnorm]; linarith [mul_le_of_le_one_left hd q.1.2.2]
  nlinarith [(abs_le.mp hw0).1,hp.hεt0_pos]

section Pointwise
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}




set_option maxHeartbeats 1000000 in
theorem cdx25B_wide_exit_taper_ready
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := W.old.ε_min_tor t
    let lo := 1+μ/4
    let hi := 1+μ/2
    let twist := cdxUltra25_radialTaperTwist (Real.pi/2+1/8) lo hi
    ∃ d : ℝ, Cdx25BWideExitReady B x j Sph d ∧
      1 < lo ∧ lo < hi ∧
      (∀ q : S2BPuncIdx Sel, s2bParBranchTorusIdx (Sel.partner q.1 q.2).1 = t →
        ∀ sgn : Bool, ∀ z ∈ swarmFullThickTorus4D,
          twist (s2bShellPinched false (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
            (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn z) =
          cdxUltra25_widePinchedA (W.old.τ_star q) (W.old.φ_star q) (W.old.s_star q)
            (W.old.ε_s q) (W.old.ε_t0 q) (W.old.ε_t1 q) sgn z) ∧
      (∀ q : unitInterval × attachingRegion,
        twist (s2bShellPinched false (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
          (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 (cdxUltra25_wideExitRawFramed d q)) =
        cdxUltra25_widePinchedA (W.old.τ_star p) (W.old.φ_star p) (W.old.s_star p)
          (W.old.ε_s p) (W.old.ε_t0 p) (W.old.ε_t1 p) (GN.glued p).sgnV1 (cdxUltra25_wideExitRawFramed d q)) ∧
      (∀ z : Euc4, ‖torusThickInvV z‖ ≤ lo → twist z = z) := by
  intro p t μ lo hi twist
  let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
  have hμ : 0 < μ := W.old.hεmin_pos t
  have hlo : 1 < lo := by dsimp [lo]; linarith
  have hhi : lo < hi := by dsimp [lo,hi]; linarith
  obtain ⟨d₀,hd₀,hd₀',hOpen,hExact,hSphere,hSmall⟩ := cdx25B_wide_exit_clear_sphere B x j Sph
  let d := min d₀ (μ/(4*W.old.ε_t0 p))
  have ht0 := (W.old.hp_params p).hεt0_pos
  have hd : 0 < d := lt_min hd₀ (div_pos hμ (by positivity))
  have hdd : d ≤ d₀ := min_le_left _ _
  have hd' : d ≤ 1/16 := hdd.trans hd₀'
  have hdt : d * W.old.ε_t0 p ≤ μ/4 := by
    have hh := (le_div_iff₀ (show 0 < 4*W.old.ε_t0 p by positivity)).mp (min_le_right d₀ (μ/(4*W.old.ε_t0 p)))
    linarith
  obtain ⟨hMono,hMonoO⟩ := cdx25B_exit_image_mono hd₀ hd₀' hd hdd
  have hSub : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_annulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMono ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  have hSubO : (F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus ⊆
      (F ∘ cdxUltra25_meridianExitAnnulusModel d₀) '' cdx25B_openAnnulus := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,heq⟩ := hMonoO ⟨z,hz,rfl⟩
    exact ⟨w,hw,congrArg F heq⟩
  have hExit : Cdx25BWideExitReady B x j Sph d :=
    ⟨hd,hd',hOpen.mono_left hSubO,hExact.mono_left hSub,hSphere.mono_left hSub,hSmall.mono hSub⟩
  refine ⟨d,hExit,hlo,hhi,?_,?_,fun z hz => cdxUltra25_radialTaperTwist_eq_id _ (by linarith) hhi hz⟩
  · intro q ht sgn z hz
    have hm := W.old.hεmin_le q
    rw [ht] at hm
    have hrad := cdxUltra25_oldShell_radial_lower (W.old.hp_params q) sgn _ ⟨z,hz,rfl⟩
    apply cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) hhi
    dsimp [hi,μ] at *
    linarith
  · intro q
    have hrad := cdx25B_old_framed_exit_radial_lower (W.old.hp_params p) (GN.glued p).sgnV1 hd.le hd' q
    have hm : μ ≤ W.old.ε_s p-W.old.ε_t0 p := W.old.hεmin_le p
    apply cdxUltra25_radialTaperTwist_eq_wide _ (by linarith) hhi
    dsimp [hi]
    linarith

end Pointwise
#print axioms cdx25B_pinch_preserves_normal
#print axioms cdx25B_old_framed_exit_radial_lower
#print axioms cdx25B_wide_exit_taper_ready
end Poincare4DModern.Core
