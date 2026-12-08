import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_02_HalfThinInjectivity4D

/-! Sharp control for relative inner repairs. The compact union of the proposed
core and the prescribed outer framing is the only set on which the diameter
estimate must be supplied. A relative thinning constructs control on the
whole handle at the very same radius. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Thinning preserves the core and every framed point on the prescribed
outer half. Control on their union is necessary and sufficient. -/
theorem cdxAstra25_relative_frame_control_iff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) (η : ControlRadius)
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    HasControlDiameter r η (C.disc.framing '' caseASepSHalf) ↔
      ∃ D : SmoothCap4D b,
        (∀ u : ClosedD2, D.disc.core u = C.disc.core u) ∧
        (∀ p : StandardHandle, (1/2 : ℝ) ≤ ‖p.1.1‖ → D.disc.framing p = C.disc.framing p) ∧
        Set.range D.disc.framing ⊆ Set.range C.disc.framing ∧
        HasControlDiameter r η (Set.range D.disc.framing) := by
  constructor
  · intro h
    let f : StandardHandle → HalfLine := fun p => r (C.disc.framing p)
    have hf : Continuous f := hr.comp C.disc.framing.continuous
    let O := {p : StandardHandle × StandardHandle | dist (f p.1) (f p.2) < η (f p.1)}
    have hopen : IsOpen O :=
      isOpen_lt ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
        (η.continuous_toFun.comp (hf.comp continuous_fst))
    have hsub : caseASepSHalf ×ˢ caseASepSHalf ⊆ O := fun p hp =>
      h _ ⟨p.1,hp.1,rfl⟩ _ ⟨p.2,hp.2,rfl⟩
    obtain ⟨U,V,hU,hV,hSU,hSV,hUV⟩ := generalized_tube_lemma
      caseASepSHalf_isCompact caseASepSHalf_isCompact hopen hsub
    obtain ⟨ρ,a,hρ0,hρ1,ha0,ha1,ht⟩ := caseASep_thinHalfCollar_monotone_nhd
      (hU.inter hV) (subset_inter hSU hSV)
    have ht' := ht hρ0 hρ1 ha0 ha1 le_rfl le_rfl
    refine ⟨C.thinHalfCollar_v5 hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_core_eq_v5 hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1,
      C.thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1,?_⟩
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
    simp only [caseASepThinHandle_apply_framing]
    exact hUV (show (caseASepThinHandle (a := a) hρ0 hρ1 p,
      caseASepThinHandle (a := a) hρ0 hρ1 q) ∈ U ×ˢ V from ⟨(ht' p).1,(ht' q).2⟩)
  · rintro ⟨D,hCore,hOuter,_,h⟩
    apply h.mono
    rintro _ ⟨p,hp,rfl⟩
    rcases hp with h0 | hO
    · let q : StandardHandle := (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
      have he : p = q := Prod.ext rfl (Subtype.ext h0)
      exact ⟨q, (hCore p.1).trans (congrArg C.disc.framing he.symm)⟩
    · exact ⟨p,hOuter p hO⟩

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

/-- Per-branch core control under the actual prescribed collar, together with
collectively embedded B cores, suffices for every framing and separation test. -/
theorem cdxAstra25_innerCandidate_of_controlled_core_and_collar
    (C : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      SmoothCap4D (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x))
    (hCol : ∀ x (p : StandardHandle), x.2.1.isRight = true → (1/2 : ℝ) ≤ ‖p.1.1‖ →
      (C x).disc.framing p = (extra05E_sub25_initCap sep x).disc.framing p)
    (hSmall : ∀ x, x.2.1.isRight = true →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) ((C x).disc.framing '' caseASepSHalf))
    (hAvoid : ∀ x (u : ClosedD2), x.2.1.isRight = true → ‖u.1‖ < 1/2 →
      (C x).disc.core u ∉ extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x)
    (hInj : ∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v)) :
    CdxUltra25BInnerCandidateGeom sep := by
  classical
  have hex (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      ∃ D : SmoothCap4D (extra05E_sub25_parBdry x),
        (∀ u, D.disc.core u = (C x).disc.core u) ∧
        (∀ p : StandardHandle, (1/2 : ℝ) ≤ ‖p.1.1‖ → D.disc.framing p = (C x).disc.framing p) ∧
        (x.2.1.isRight = true → HasControlDiameter r (extra05_r1WhitRadius η_fill)
          (Set.range D.disc.framing)) := by
    by_cases hx : x.2.1.isRight = true
    · obtain ⟨D,hD,hO,_,hS⟩ := (cdxAstra25_relative_frame_control_iff P.continuous_r
        (extra05_r1WhitRadius η_fill) (C x)).mp (hSmall x hx)
      exact ⟨D,hD,hO,fun _ => hS⟩
    · exact ⟨C x,fun _ => rfl,fun _ _ => rfl,fun he => (hx he).elim⟩
  choose D hCore hO hS using hex
  refine ⟨D,fun x p hx hp => (hO x p hp).trans (hCol x p hx hp),hS,?_,?_,?_,?_⟩
  · intro x u hx hu h
    exact hAvoid x u hx hu (Or.inl (hCore x u ▸ h))
  · intro x u hx hu h
    exact hAvoid x u hx hu (Or.inr (hCore x u ▸ h))
  · intro x y u v hx hy _ _ he
    exact hInj x y u v hx hy ((hCore x u).symm.trans (he.trans (hCore y v)))
  · intro x y u v hx hy hu hv he
    have hV : (C y).disc.core v = (extra05E_sub25_initCap sep y).disc.core v :=
      hCol y (v,⟨0,mem_closedBall_self zero_le_one⟩) hy hv
    have huv : u = v := congrArg Prod.snd
      (hInj x y u v hx hy ((hCore x u).symm.trans (he.trans hV.symm)))
    exact (not_lt_of_ge hv) (huv ▸ hu)

end
#print axioms cdxAstra25_relative_frame_control_iff
#print axioms cdxAstra25_innerCandidate_of_controlled_core_and_collar
end Poincare4DModern.Core
