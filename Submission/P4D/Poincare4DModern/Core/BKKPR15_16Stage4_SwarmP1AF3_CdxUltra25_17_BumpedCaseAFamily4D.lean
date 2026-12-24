import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pairwise disjointness of actual lifted Case-A shell images, with arbitrary
index sets. Different Stage-1 targets use a common global Voronoi family;
same-target pairs use separated annular radii and the common injective twist. -/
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
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)

theorem cdxUltra25_exists_bumpedCaseA_family_pw :
    ∃ a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ, (∀ t, 0 < a t) ∧
      ∀ {Idx : Type} (t : Idx → SwarmV5.SwarmStage1ParPunctureIdx S1)
        (τ φ s ε_s ε_t0 ε_t1 : Idx → ℝ) (sgn : Idx → Bool),
        (∀ p, S2BShellParams (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p)) →
        (∀ p, |τ p| + (5/4 : ℝ)*ε_t1 p ≤ 1/16) →
        (∀ p, ε_s p < a (t p)) →
        (∀ p q, p ≠ q → t p = t q → ε_t0 p + ε_t0 q < |ε_s p - ε_s q|) →
        Pairwise (Disjoint on fun p =>
          ((S1.t (t p).1).torusMap (t p).2.1 ∘
            cdxUltra25_bumpedPinchedA (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)) ''
              swarmFullThickTorus4D) := by
  classical
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  have hex (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :=
    v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
      (V.hVinj_open t) (V.hMod_Vinj t)
  choose a ha hsub using hex
  refine ⟨a,ha,?_⟩
  intro Idx t τ φ s ε_s ε_t0 ε_t1 sgn hp hangle hsmall hsep
  let S (p : Idx) := cdxUltra25_bumpedPinchedA (τ p) (φ p) (s p) (ε_s p) (ε_t0 p) (ε_t1 p) (sgn p)
  have hVin (p : Idx) : Set.MapsTo (S p) swarmFullThickTorus4D (V.V_inj (t p)) := by
    intro z hz
    obtain ⟨δ,Φ,v,hδ,_,hv,hEq⟩ :=
      cdxUltra25_bumpedPinchedA_repr (hp p) (sgn p) (hangle p) (swarmFullThickTorus4D_subset_openDom hz)
    let Θ : BoundaryS1 := ⟨rotAngle2D (cdxUltra25_bumpedAngle δ v) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D,norm_torusBaseE0])⟩
    have hQ := cdxUltra25_bumpedAngle_exterior hδ Φ.1 v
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
    exact Set.disjoint_left.mp (cdxUltra25_bumpedPinchedA_disj_of_eps_sep (hp p) (hp q)
      (sgn p) (sgn q) (hsep p q hpq ht)) ⟨z,hz,rfl⟩ ⟨w,hw,hzw⟩
  · have h1 := V.hVinj_Utor (t p) ⟨S p z,hVin p hz,rfl⟩
    have h2 := V.hVinj_Utor (t q) ⟨S q w,hVin q hw,heq⟩
    exact Set.disjoint_left.mp (V.hUtor_pw ht) h1 h2

#print axioms cdxUltra25_exists_bumpedCaseA_family_pw

end Poincare4DModern.Core
