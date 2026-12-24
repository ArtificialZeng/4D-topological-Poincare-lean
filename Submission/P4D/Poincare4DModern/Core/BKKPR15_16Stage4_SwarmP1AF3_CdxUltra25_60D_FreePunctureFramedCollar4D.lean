import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_59C_AllRound1CoresFreeSweep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An exact full-framed inward collar on the free-puncture construction:
enlarge the deleted disk by one unit in its product stereographic chart
and retain the whole intervening annular band. The collar and the larger
punctured body meet exactly at the common framed rim. This is a local
geometric seam, not an identification with an initial-finger seam. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

def cdxUltra25_freeCollarParam (p q : BoundaryS1) (z : Euc2 × Euc2) : Euc4 :=
  torusThickMap (cdxUltra25_productStereo p q z.1).1.1
    (cdxUltra25_productStereo p q z.1).2.1 z.2

def cdxUltra25_freeRetained (p q : BoundaryS1) (R : ℝ) : Set (BoundaryS1 × BoundaryS1) :=
  Set.univ \ cdxUltra25_productStereo p q '' ball (0:Euc2) R

def cdxUltra25_freeCollarDom (R : ℝ) : Set (Euc2 × Euc2) :=
  {z | R ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ R+1 ∧ ‖z.2‖ ≤ 1}

def cdxUltra25_freeCollarRim (R : ℝ) : Set (Euc2 × Euc2) :=
  {z | ‖z.1‖ = R+1 ∧ ‖z.2‖ ≤ 1}

theorem cdxUltra25_freeCollarParam_mem (p q : BoundaryS1) (R : ℝ) (z : Euc2 × Euc2)
    (hn : ‖z.2‖ ≤ 1) :
    cdxUltra25_freeCollarParam p q z ∈ cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) ↔
      R ≤ ‖z.1‖ := by
  constructor
  · rintro ⟨⟨w,n⟩,hw,he⟩
    let s := cdxUltra25_productStereo p q z.1
    obtain ⟨h1,h2,h3⟩ := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp w.1.2) (mem_sphere_zero_iff_norm.mp w.2.2)
      (mem_closedBall_zero_iff.mp n.2)
    obtain ⟨k1,k2,k3⟩ := torusThickInv_leftInverse
      (mem_sphere_zero_iff_norm.mp s.1.2) (mem_sphere_zero_iff_norm.mp s.2.2) hn
    change torusThickMap w.1.1 w.2.1 n.1 = torusThickMap s.1.1 s.2.1 z.2 at he
    rw [he,k1] at h1
    rw [he,k2] at h2
    have hs : w = s := Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
    by_contra! h
    exact hw.1.2 ⟨z.1,mem_ball_zero_iff.mpr h,hs.symm⟩
  · intro h
    let s := cdxUltra25_productStereo p q z.1
    refine ⟨(s,⟨z.2,mem_closedBall_zero_iff.mpr hn⟩),⟨⟨mem_univ _,?_⟩,mem_univ _⟩,rfl⟩
    rintro ⟨a,ha,he⟩
    have hEq : a = z.1 := cdxUltra25_productStereo_inj p q he
    exact (not_lt_of_ge h) (hEq ▸ mem_ball_zero_iff.mp ha)

theorem cdxUltra25_freeCollarParam_inj (p q : BoundaryS1) :
    InjOn (cdxUltra25_freeCollarParam p q) {z : Euc2 × Euc2 | ‖z.2‖ ≤ 1} := by
  intro z hz w hw he
  let s := cdxUltra25_productStereo p q z.1
  let b := cdxUltra25_productStereo p q w.1
  obtain ⟨h1,h2,h3⟩ := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp s.1.2) (mem_sphere_zero_iff_norm.mp s.2.2) hz
  obtain ⟨k1,k2,k3⟩ := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp b.1.2) (mem_sphere_zero_iff_norm.mp b.2.2) hw
  change torusThickMap s.1.1 s.2.1 z.2 = torusThickMap b.1.1 b.2.1 w.2 at he
  rw [he,k1] at h1
  rw [he,k2] at h2
  rw [he,k3] at h3
  exact Prod.ext (cdxUltra25_productStereo_inj p q
    (Prod.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm))) h3.symm

theorem cdxUltra25_freeCollarParam_smooth (p q : BoundaryS1) :
    ContDiff ℝ ∞ (cdxUltra25_freeCollarParam p q) := by
  have hS := (cdxUltra25_productStereo_smooth p q).comp
    (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Euc2 × Euc2 → Euc2))
  have hv (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc2 × Euc2 => z.2 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hA (i : Fin 2) : ContDiff ℝ ∞ (fun z : Euc2 × Euc2 => 1+(1/4:ℝ)*z.2 i) :=
    contDiff_const.add (contDiff_const.mul (hv i))
  unfold cdxUltra25_freeCollarParam torusThickMap
  exact contDiff_euc2ProdToEuc4.comp (((hA 0).smul hS.fst).prodMk ((hA 1).smul hS.snd))

section Geometric
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Exact carrier split. Only the common framed rim lies on both the
larger punctured body and the inward collar. -/
theorem cdxUltra25_freeCollar_exact_seam
    (p q : BoundaryS1) (R : ℝ) (F : Euc4 → M)
    (hF : InjOn F (cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R))) :
    let B := F '' cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q (R+1))
    let H := F ∘ cdxUltra25_freeCollarParam p q
    InjOn H (cdxUltra25_freeCollarDom R) ∧
    H '' cdxUltra25_freeCollarDom R ∩ B = H '' cdxUltra25_freeCollarRim R ∧
    B ∪ H '' cdxUltra25_freeCollarDom R ⊆
      F '' cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) := by
  intro B H
  have hSub : cdxUltra25_freeRetained p q (R+1) ⊆ cdxUltra25_freeRetained p q R := by
    intro x hx
    exact ⟨mem_univ _, fun h => hx.2 (image_mono (ball_subset_ball (by linarith)) h)⟩
  have hB : cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q (R+1)) ⊆
      cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) :=
    image_mono (Set.prod_mono hSub subset_rfl)
  have hDom (z : Euc2 × Euc2) (hz : z ∈ cdxUltra25_freeCollarDom R) :=
    (cdxUltra25_freeCollarParam_mem p q R z hz.2.2).2 hz.1
  refine ⟨?_,?_,union_subset (image_mono hB) ?_⟩
  · intro z hz w hw h
    exact cdxUltra25_freeCollarParam_inj p q hz.2.2 hw.2.2
      (hF (hDom z hz) (hDom w hw) h)
  · ext y
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,w,hw,he⟩
      have hEq : w = cdxUltra25_freeCollarParam p q z :=
        hF (hB hw) (hDom z hz) he
      have h1 := (cdxUltra25_freeCollarParam_mem p q (R+1) z hz.2.2).1 (hEq ▸ hw)
      exact ⟨z,⟨le_antisymm hz.2.1 h1,hz.2.2⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      have hzr : R ≤ ‖z.1‖ := by rw [hz.1]; linarith
      exact ⟨⟨z,⟨hzr,hz.1.le,hz.2⟩,rfl⟩,
        _,(cdxUltra25_freeCollarParam_mem p q (R+1) z hz.2).2 hz.1.ge,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hDom z hz,rfl⟩

/-- The collar is smooth as a four-dimensional map, including at the
two boundary levels and at the boundary of the normal disk. -/
theorem cdxUltra25_freeCollar_smoothOn
    (p q : BoundaryS1) (R : ℝ) (F : Euc4 → M)
    (hF : ∀ z ∈ cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R),
      ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z) :
    ∀ z ∈ cdxUltra25_freeCollarDom R,
      ContMDiffAt (𝓘(ℝ,Euc2 × Euc2)) (𝓘(ℝ,Euc4)) ∞
        (F ∘ cdxUltra25_freeCollarParam p q) z := by
  intro z hz
  exact (hF _ ((cdxUltra25_freeCollarParam_mem p q R z hz.2.2).2 hz.1)).comp z
    ((cdxUltra25_freeCollarParam_smooth p q).contDiffAt.contMDiffAt)

end Geometric

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Actual separated cores: the free punctured body and its exact
four-dimensional framed inward annulus are simultaneously controlled
and clear. In particular, the positive inward part does not intersect
the retained body. The original prescribed finger seam is not assumed
to be this new free rim. -/
theorem cdxUltra25_exists_allCoreClear_freeBody_and_framedCollar
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (m : Qv.Q.S.κ) (α : ℝ) (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧ ∃ p q : BoundaryS1, ∃ R t : ℝ,
      0 < R ∧ 0 < t ∧ t < 1/8 ∧
      let C := (Qv.Q.cornerChart m).chart
      let F := cdxUltra25_freeSweepBody C α v t
      let A := cdxUltra25_freeRetained p q (R+1)
      let T := cdxUltra25_freeThickModel A
      let B := F '' T
      let H := F ∘ cdxUltra25_freeCollarParam p q
      let E := B ∪ H '' cdxUltra25_freeCollarDom R
      (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆ A ∧
      InjOn F T ∧
      (∀ z ∈ T, ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F z ∧
        Bijective (fderiv ℝ (cdxUltra25_freeSweepCoord C α v t) z)) ∧
      InjOn H (cdxUltra25_freeCollarDom R) ∧
      (∀ z ∈ cdxUltra25_freeCollarDom R,
        ContMDiffAt (𝓘(ℝ,Euc2 × Euc2)) (𝓘(ℝ,Euc4)) ∞ H z) ∧
      H '' cdxUltra25_freeCollarDom R ∩ B = H '' cdxUltra25_freeCollarRim R ∧
      E ⊆ C.imgOpenBall ∧ Disjoint E Z ∧
      (∀ n, Disjoint E (Set.range (sep.M_A1 n).disc.core)) ∧
      (∀ n, Disjoint E (Set.range (sep.M_B1 n).disc.core)) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) E ∧
      HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) E ∧
      (∀ n, Disjoint E ((Qv.Q.cornerChart n).chart.scaledEmbed '' cdxUltra25_lowSweepFixedEnvelope)) := by
  obtain ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlices,hI,hReg,hIn,hZclear,hA,hB,hBud1,hBud2,hFix⟩ :=
    cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores sep hFull m α Z hZ hClear ε hε
  let C := (Qv.Q.cornerChart m).chart
  let F := cdxUltra25_freeSweepBody C α v t
  obtain ⟨hHI,hSeam,hSub⟩ := cdxUltra25_freeCollar_exact_seam p q R F hI
  have hT : cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q (R+1)) ⊆
      cdxUltra25_freeThickModel (cdxUltra25_freeRetained p q R) := by
    apply image_mono
    apply Set.prod_mono _ subset_rfl
    intro x hx
    exact ⟨mem_univ _, fun h => hx.2 (image_mono (ball_subset_ball (by linarith)) h)⟩
  have hSlice : (({p} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {q})) ⊆
      cdxUltra25_freeRetained p q (R+1) := by
    intro w hw
    refine ⟨mem_univ _,?_⟩
    rintro ⟨z,_,rfl⟩
    have h := cdxUltra25_productStereo_avoids_poles p q z
    rcases hw with hw|hw
    · exact h.1 hw.1
    · exact h.2 hw.2
  exact ⟨v,hv,p,q,R,t,hR,ht,ht8,hSlice,hI.mono hT,
    fun z hz => hReg z (hT hz),hHI,
    cdxUltra25_freeCollar_smoothOn p q R F (fun z hz => (hReg z hz).1),
    hSeam,hSub.trans hIn,hZclear.mono_left hSub,fun n => (hA n).mono_left hSub,
    fun n => (hB n).mono_left hSub,hBud1.mono hSub,hBud2.mono hSub,
    fun n => (hFix n).mono_left hSub⟩

end Actual
#print axioms cdxUltra25_freeCollarParam_mem
#print axioms cdxUltra25_freeCollarParam_inj
#print axioms cdxUltra25_freeCollarParam_smooth
#print axioms cdxUltra25_freeCollar_exact_seam
#print axioms cdxUltra25_freeCollar_smoothOn
#print axioms cdxUltra25_exists_allCoreClear_freeBody_and_framedCollar
end Poincare4DModern.Core
