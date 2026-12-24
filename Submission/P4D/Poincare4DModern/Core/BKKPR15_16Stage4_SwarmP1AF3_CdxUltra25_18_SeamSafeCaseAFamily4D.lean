import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_16_SeamSafeBump4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Combine the actual seam-safe widened Case-A angular regular embedding with the
uniform exterior clearance for closed fixed obstacles. This establishes a
thickened shell chart, not a glued puncture-and-arm assembly. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}

theorem cdxUltra25_exists_wideCaseA_fixed_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    ∃ a : ℝ, 0 < a ∧
      ∀ {τ φ s ε_s ε_t0 ε_t1 : ℝ}
        (_hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
        |τ| + (5/4 : ℝ)*ε_t1 ≤ 1/16 → ε_s < a →
        let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        let G := (S1.t k).torusMap j ∘ S
        ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G swarmParTorusOpenDom ∧
        (∀ z ∈ swarmParTorusOpenDom, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z)) ∧
        Set.InjOn G swarmParTorusOpenDom ∧
        Disjoint (G '' swarmParTorusOpenDom)
          (v6StepDKbB Qv ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪ cdxUltra25_fixedShellObs sep k j) ∧
        HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (G '' swarmParTorusOpenDom) ∧
        HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (G '' swarmParTorusOpenDom) := by
  obtain ⟨a,ha,hA⟩ := cdxUltra25_exists_widePinchedA_lift Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
    S1 hClear.2.2.1 hExt k j hpar
  obtain ⟨b,hb,hB⟩ := cdxUltra25_exists_exterior_fixed_clear hFull hCr hClear sep k j hpar
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro τ φ s ε_s ε_t0 ε_t1 hp sgn hτ hsmall
  obtain ⟨hcd,hbij,hinj,hBb,hT,hη,hBranch⟩ := hA hp sgn hτ (hsmall.trans_le (min_le_left _ _))
  dsimp only at hcd hbij hinj hBb hT hη hBranch ⊢
  let S := cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
  let G := (S1.t k).torusMap j ∘ S
  have hFixed : Disjoint (G '' swarmParTorusOpenDom) (cdxUltra25_fixedShellObs sep k j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hObs
    obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ := cdxUltra25_widePinchedA_repr hp sgn hτ hz
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
    have hClear' := (hB Θ Φ v ε_s hp.hεs0.le
      (hsmall.trans_le (min_le_right _ _)) hQ.le hv.le).2
    change (S1.t k).torusMap j (S z) ∈ _ at hObs
    have hEq' : S z = torusThickMap Θ.1 Φ.1 v := hEq
    rw [hEq'] at hObs
    exact hClear' hObs
  have hAllT : Disjoint (G '' swarmParTorusOpenDom) (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = k
    · subst l
      rw [S1.stage1_thickening_eq k]
      refine Disjoint.union_right (hFixed.mono_right ?_) (disjoint_iUnion_right.mpr fun i => ?_)
      · exact fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · by_cases hi : i = j
        · subst i; exact hT
        · refine hFixed.mono_right fun x hx => ?_
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,hx⟩)))))
    · refine hFixed.mono_right fun x hx => ?_
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l,hl⟩,hx⟩)))))))
  exact ⟨hcd,hbij,hinj,Disjoint.union_right (Disjoint.union_right hBb hAllT) hFixed,hη,hBranch⟩

#print axioms cdxUltra25_exists_wideCaseA_fixed_clear


theorem cdxUltra25_exists_wideCaseA_family_pw
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ t, 0 < a t) ∧
      ∀ {Idx : Type} (t : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1)
        (τ φ s ε_s ε_t0 ε_t1 : Idx → ℝ) (sgn : Idx → Bool),
        (∀ p, S2BShellParams (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p)) →
        (∀ p, |τ p| + (5/4 : ℝ)*ε_t1 p ≤ 1/16) →
        (∀ p, ε_s p < a (t p)) →
        (∀ p q, p ≠ q → t p = t q → ε_t0 p + ε_t0 q < |ε_s p - ε_s q|) →
        Pairwise (Disjoint on fun p =>
          ((S1.t (t p).1).torusMap (t p).2.1 ∘
            cdxUltra25_widePinchedA (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) ''
              swarmFullThickTorus4D) := by
  classical
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  have hex (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
      (V.hVinj_open t) (V.hMod_Vinj t)
  choose a ha hsub using hex
  refine ⟨a,ha,?_⟩
  intro Idx t τ φ s ε_s ε_t0 ε_t1 sgn hp hangle hsmall hsep
  let S (p : Idx) := cdxUltra25_widePinchedA (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)
  have hVin (p : Idx) : Set.MapsTo (S p) swarmFullThickTorus4D (V.V_inj (t p)) := by
    intro z hz
    obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ :=
      cdxUltra25_widePinchedA_repr (hp p) (sgn p) (hangle p) (swarmFullThickTorus4D_subset_openDom hz)
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_wideBumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hQ := cdxUltra25_wideBumpedAngle_exterior hδ Φ.1 v
    obtain ⟨v₀,hv₀,hd⟩ := r2b_torusThickMap_dist_v_proj (θ:=Θ) (φ:=Φ) (hp p).hεs0.le hv.le
    apply hsub (t p)
    rw [show S p z = torusThickMap Θ.1 Φ.1 v from hEq]
    refine Metric.mem_thickening_iff.mpr ⟨_, ?_, hd.trans_lt (hsmall p)⟩
    exact ⟨((Θ,Φ),⟨v₀,mem_closedBall_zero_iff.mpr hv₀⟩), ⟨by
      change (1/16 : ℝ) ≤ ‖Θ.1-torusBaseE0‖^2+‖Φ.1-torusBaseE0‖^2
      linarith only [hQ],trivial⟩,rfl⟩
  intro p q hpq
  change Disjoint (((S1.t (t p).1).torusMap (t p).2.1 ∘ S p) '' swarmFullThickTorus4D)
    (((S1.t (t q).1).torusMap (t q).2.1 ∘ S q) '' swarmFullThickTorus4D)
  rw [Set.disjoint_left]
  rintro x ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
  change (S1.t (t q).1).torusMap (t q).2.1 (S q w) =
    (S1.t (t p).1).torusMap (t p).2.1 (S p z) at heq
  by_cases ht : t p = t q
  · have hh := hVin q hw
    rw [← ht] at hh
    have heq' : (S1.t (t p).1).torusMap (t p).2.1 (S q w) =
        (S1.t (t p).1).torusMap (t p).2.1 (S p z) := by
      exact (congrArg (fun tt : SwarmV5.SwarmStage1ParPunctureIdx S1 =>
        (S1.t tt.1).torusMap tt.2.1 (S q w)) ht).trans heq
    have hzw := V.hVinj_inj (t p) hh (hVin p hz) heq'
    exact Set.disjoint_left.mp (cdxUltra25_widePinchedA_disj_of_eps_sep (hp p) (hp q)
      (sgn p) (sgn q) (hsep p q hpq ht)) ⟨z,hz,rfl⟩ ⟨w,hw,hzw⟩
  · have h1 := V.hVinj_Utor (t p) ⟨S p z,hVin p hz,rfl⟩
    have h2 := V.hVinj_Utor (t q) ⟨S q w,hVin q hw,heq⟩
    exact Set.disjoint_left.mp (V.hUtor_pw ht) h1 h2

#print axioms cdxUltra25_exists_wideCaseA_family_pw

end Poincare4DModern.Core
