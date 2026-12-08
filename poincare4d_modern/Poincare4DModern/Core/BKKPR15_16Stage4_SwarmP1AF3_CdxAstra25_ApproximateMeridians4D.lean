import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D

/-! Exact small-displacement criterion for the separated base meridians. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)

private def baseMap (k : Qv.Q.S.κ) (b : Bool) : C(ClosedD2,M) :=
  if b then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core

/-- Strict-inner pair and self coincidences with a B sheet persist under small
continuous changes of both base meridians. The two preimages stay distinct
as labeled points. The input disks may move freely at the boundary. -/
theorem cdxAstra25_base_hit_displacement
    (k m : Qv.Q.S.κ) (b : Bool) (u v : ClosedD2)
    (hne : ((k,b),u) ≠ ((m,true),v))
    (he : (if b then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core) u =
      (sep.M_B1 m).disc.core v) :
    ∃ ε > 0, ∀ f : Qv.Q.S.κ → Bool → C(ClosedD2,M),
      (∀ i a w, dist ((if a then (sep.M_B1 i).disc.core else (sep.M_A1 i).disc.core) w)
        (f i a w) < ε) →
      ∃ p q : ClosedD2, ‖p.1‖ < 1/2 ∧ ‖q.1‖ < 1/2 ∧
        ((k,b),p) ≠ ((m,true),q) ∧ f k b p = f m true q := by
  have hi := sep.hM1_hit_inner k m b u v hne he
  have ht := sep.hM1_hit_transv k m b u v hne he
  let O := ball (0 : Euc 2) (1/2)
  have hO : IsOpen O := isOpen_ball
  have hOD : O ⊆ OpenD2 := ball_subset_ball (by norm_num)
  have hu : u.1 ∈ O := mem_ball_zero_iff.mpr hi.1
  have hv : v.1 ∈ O := mem_ball_zero_iff.mpr hi.2
  have localize : ∃ V W : Set (Euc 2), IsOpen V ∧ IsOpen W ∧ V ⊆ O ∧ W ⊆ O ∧
      u.1 ∈ V ∧ v.1 ∈ W ∧ ∀ p q : ClosedD2, p.1 ∈ V → q.1 ∈ W →
        ((k,b),p) ≠ ((m,true),q) := by
    by_cases hl : (k,b) = (m,true)
    · have huv : u.1 ≠ v.1 := fun h => hne (Prod.ext hl (Subtype.ext h))
      obtain ⟨V,W,hV,hW,huV,hvW,hd⟩ := t2_separation huv
      refine ⟨V ∩ O,W ∩ O,hV.inter hO,hW.inter hO,inter_subset_right,inter_subset_right,
        ⟨huV,hu⟩,⟨hvW,hv⟩,?_⟩
      intro p q hp hq heq
      have hpq : p = q := congrArg Prod.snd heq
      exact disjoint_left.mp hd hp.1 (hpq ▸ hq.1)
    · exact ⟨O,O,hO,hO,Subset.rfl,Subset.rfl,hu,hv,
        fun _ _ _ _ h => hl (congrArg Prod.fst h)⟩
  obtain ⟨V,W,hV,hW,hVO,hWO,huV,hvW,hd⟩ := localize
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at he ht
  all_goals
    obtain ⟨ε,hε,hpersist⟩ := cdxUltra25_transverse_caps_local_repair_hits
      _ (sep.M_B1 m) u v hV hW (hVO.trans hOD) (hWO.trans hOD) huV hvW he ht
    refine ⟨ε,hε,?_⟩
    intro f hf
  · obtain ⟨p,q,hp,hq,eqn⟩ := hpersist (f k false) (f m true) (hf k false) (hf m true)
    exact ⟨p,q,mem_ball_zero_iff.mp (hVO hp),mem_ball_zero_iff.mp (hWO hq),hd p q hp hq,eqn⟩
  · obtain ⟨p,q,hp,hq,eqn⟩ := hpersist (f k true) (f m true) (hf k true) (hf m true)
    exact ⟨p,q,mem_ball_zero_iff.mp (hVO hp),mem_ball_zero_iff.mp (hWO hq),hd p q hp hq,eqn⟩

/-- Arbitrarily close continuously deformed meridians can have clean inner
B sheets exactly when the original base meridians already meet the two
global core conditions used in the parallel push-off construction. -/
theorem cdxAstra25_clean_meridians_iff_continuously_approximable :
    ((∀ k m (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 m).disc.core v → (k,u) = (m,v)) ∧
      (∀ k m, Disjoint (range (sep.M_B1 k).disc.core) (range (sep.M_A1 m).disc.core))) ↔
    ∀ ε > (0 : ℝ), ∃ f : Qv.Q.S.κ → Bool → C(ClosedD2,M),
      (∀ i a w, dist ((if a then (sep.M_B1 i).disc.core else (sep.M_A1 i).disc.core) w)
        (f i a w) < ε) ∧
      (∀ k m b (p q : ClosedD2), ‖p.1‖ < 1/2 → ‖q.1‖ < 1/2 →
        f k b p = f m true q → ((k,b),p) = ((m,true),q)) := by
  constructor
  · rintro ⟨hB,hA⟩ ε hε
    refine ⟨baseMap sep,fun i a w => by cases a <;> simpa [baseMap] using hε,?_⟩
    intro k m b p q _ _ he
    cases b
    · exact False.elim (disjoint_left.mp (hA m k) ⟨q,he.symm⟩ ⟨p,rfl⟩)
    · exact congrArg (fun z : Qv.Q.S.κ × ClosedD2 => ((z.1,true),z.2)) (hB k m p q he)
  · intro h
    have clean (k m : Qv.Q.S.κ) (b : Bool) (p q : ClosedD2)
        (he : (if b then (sep.M_B1 k).disc.core else (sep.M_A1 k).disc.core) p =
          (sep.M_B1 m).disc.core q) : ((k,b),p) = ((m,true),q) := by
      by_contra hne
      obtain ⟨ε,hε,hp⟩ := cdxAstra25_base_hit_displacement sep k m b p q hne he
      obtain ⟨f,hclose,hi⟩ := h ε hε
      obtain ⟨s,t,hs,ht,hst,hft⟩ := hp f hclose
      exact hst (hi k m b s t hs ht hft)
    refine ⟨fun k m p q he => congrArg (fun z : (Qv.Q.S.κ × Bool) × ClosedD2 =>
      (z.1.1,z.2)) (clean k m true p q he),?_⟩
    intro k m
    rw [disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,he⟩
    have hb := congrArg (fun z : (Qv.Q.S.κ × Bool) × ClosedD2 => z.1.2) (clean m k false q p he)
    cases hb

/-- Prepared A framings and the strict-inner part of prepared B framings
miss every frozen B outer framing. This remains true after any injective
ambient change fixing the latter pointwise. -/
theorem cdxAstra25_transported_prepared_point_clear
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (Φ : M → M) (hΦ : Function.Injective Φ)
    (l : Qv.Q.S.κ)
    (hfix : ∀ z ∈ (Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {p : StandardHandle | (1/2 : ℝ) ≤ ‖p.1.1‖}), Φ z = z)
    (k : Qv.Q.S.κ) (b : Bool) (p : StandardHandle) (hp : b = false ∨ ‖p.1.1‖ < 1/2) :
    Φ ((Qv.capSmooth k (if b then extra05_capBIdx Qv k else extra05_capAIdx Qv k)).disc.framing p)
      ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1/2 : ℝ) ≤ ‖q.1.1‖}) := by
  let z := (Qv.capSmooth k (if b then extra05_capBIdx Qv k else extra05_capAIdx Qv k)).disc.framing p
  change Φ z ∉ _
  intro hbad
  have hz : Φ z = z := hΦ (hfix _ hbad)
  rw [hz] at hbad
  have hsep : (k,b) ≠ (l,true) ∨ ‖p.1.1‖ < 1/2 := by
    rcases hp with hb | hr
    · exact Or.inl (fun he => by simpa [hb] using congrArg Prod.snd he)
    · exact Or.inr hr
  exact (by simpa [z,extra05_capAIdx,extra05_capBIdx] using hFull.cap_outer_meridian_disj k l b true p hsep :
    z ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
      (swarmModelMeridianB.framing '' {q : StandardHandle | (1/2 : ℝ) ≤ ‖q.1.1‖})) hbad

/-- A sufficient push-off test on one legal separator. The input allows
continuous preliminary motions of the two base families and separate
injective changes for their prepared inner points. -/
theorem cdxAstra25_candidate_of_transported_approximations
    {η_fill : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P'}
    {L : SwarmCliffordModelLiftEq_v5 Q} {oc : Sub24OutwardCaps Q L}
    {S : SwarmV5.SwarmTorusStage1NeckHandoff Q L}
    (R : Extra05Round1SeparatedCapsV2 η_fill Q L oc S)
    (H : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P' Q L)
    {ε : SwarmV5.SwarmV4CapLabel Q → ℝ} {Z : Set M} (hClear : P1AStage4Stage1Clear ε Z S)
    (hApprox : ∀ δ > (0 : ℝ), ∃ f : Q.Q.S.κ → Bool → C(ClosedD2,M),
      (∀ i a w, dist ((if a then (R.M_B1 i).disc.core else (R.M_A1 i).disc.core) w)
        (f i a w) < δ) ∧
      (∀ k m b (p q : ClosedD2), ‖p.1‖ < 1/2 → ‖q.1‖ < 1/2 →
        f k b p = f m true q → ((k,b),p) = ((m,true),q)))
    (hTrack : ∀ k (b : Bool) (u : ClosedD2), ‖u.1‖ < 1/2 →
      ∃ (Φ : M → M) (l : Q.Q.S.κ) (a : Bool) (p : StandardHandle),
        Injective Φ ∧ (∀ n z, z ∈ (Q.Q.cornerChart n).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {q : StandardHandle | (1/2 : ℝ) ≤ ‖q.1.1‖}) → Φ z = z) ∧
        (a = false ∨ ‖p.1.1‖ < 1/2) ∧
        (if b then (R.M_B1 k).disc.core else (R.M_A1 k).disc.core) u =
          Φ ((Q.capSmooth l (if a then extra05_capBIdx Q l else extra05_capAIdx Q l)).disc.framing p)) :
    CdxUltra25BInnerCandidateGeom R := by
  obtain ⟨hinj,hdisj⟩ := (cdxAstra25_clean_meridians_iff_continuously_approximable R).mpr hApprox
  have hOuter (k n : Q.Q.S.κ) (b : Bool) (u : ClosedD2) (hu : ‖u.1‖ < 1/2) :
      (if b then (R.M_B1 k).disc.core else (R.M_A1 k).disc.core) u ∉
        (Q.Q.cornerChart n).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {q : StandardHandle | (1/2 : ℝ) ≤ ‖q.1.1‖}) := by
    obtain ⟨Φ,l,a,p,hΦ,hfix,hp,he⟩ := hTrack k b u hu
    rw [he]
    exact cdxAstra25_transported_prepared_point_clear H Φ hΦ n (hfix n) l a p hp
  exact caseASep_innerCandidateGeom_of_clean_MB1 R H hClear
    (fun k l u v _ _ => hinj k l u v)
    (fun k l u v _ _ he => disjoint_left.mp (hdisj k l) ⟨u,rfl⟩ ⟨v,he.symm⟩)
    (fun k n u => hOuter k n true u) (fun k n u => hOuter k n false u)

#print axioms cdxAstra25_base_hit_displacement
#print axioms cdxAstra25_clean_meridians_iff_continuously_approximable
#print axioms cdxAstra25_transported_prepared_point_clear
#print axioms cdxAstra25_candidate_of_transported_approximations
end Poincare4DModern.Core
