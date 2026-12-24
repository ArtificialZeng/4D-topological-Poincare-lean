import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.GPTLead32PositiveObstacle4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69D_AActualKinkPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A prescribed self-intersection has only two preimages. Every puncture
selection removes exactly one and retains the other as its actual partner. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- One of the two parameters is removed. The equality records the retained
parameter and its branch, including the unpunctured status of that parameter. -/
def CdxAstra25SelectedSelfPair {I : Type} {Kobs : Set M}
    {b : I → FramedDiskBoundary M Kobs} {C : ∀ i, SmoothCap4D (b i)}
    {o : SmoothOrientation4D M} {Z : Set M} {F : I → Set M}
    {H : Extra05EGenericCapFamily b C o Z F} (Sel : Extra05EPunctureSelection H)
    (k : I) (u v : ClosedD2) : Prop :=
  (∃ h : u ∈ Sel.P k, Sel.partner k ⟨u,h⟩ = (k,v) ∧ v ∉ Sel.P k) ∨
  (∃ h : v ∈ Sel.P k, Sel.partner k ⟨v,h⟩ = (k,u) ∧ u ∉ Sel.P k)

/-- Partner uniqueness for the selected preimage of any actual self-hit. -/
theorem cdxAstra25_selected_self_hit_exact {I : Type} {Kobs : Set M}
    {b : I → FramedDiskBoundary M Kobs} {C : ∀ i, SmoothCap4D (b i)}
    {o : SmoothOrientation4D M} {Z : Set M} {F : I → Set M}
    {H : Extra05EGenericCapFamily b C o Z F} (Sel : Extra05EPunctureSelection H)
    {k : I} {u v : ClosedD2} (hne : u ≠ v) (he : (H.C k).disc.core u = (H.C k).disc.core v) :
    CdxAstra25SelectedSelfPair Sel k u v := by
  have partner {a d : ClosedD2} (ha : a ∈ Sel.P k) (had : a ≠ d)
      (hit : (H.C k).disc.core a = (H.C k).disc.core d) :
      Sel.partner k ⟨a,ha⟩ = (k,d) ∧ d ∉ Sel.P k := by
    obtain h | h := Sel.partner_unique k ⟨a,ha⟩ k d ((Sel.partner_hit k ⟨a,ha⟩).symm.trans hit)
    · exact (had (congrArg Prod.snd h).symm).elim
    · have hfree := Sel.partner_not_P k ⟨a,ha⟩
      rw [← h] at hfree
      exact ⟨h.symm,hfree⟩
  by_cases hu : u ∈ Sel.P k
  · exact Or.inl ⟨hu, partner hu hne he⟩
  · have hv : v ∈ Sel.P k := by
      by_contra h
      exact Sel.self_inj_off_P k u v hu h hne he
    exact Or.inr ⟨hv, partner hv hne.symm he.symm⟩

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Gen" => Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)

/-- Insert a self-hit on the chosen branch of the literal separator. The same
two parameters work for every selection of the resulting family. -/
theorem cdxAstra25_insert_forced_selected_self_pair
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (G : Gen) (k : I) :
    ∃ (H : Gen) (u v : ClosedD2),
      (∀ x, x ≠ k → H.C x = G.C x) ∧
      (∀ x y, x ≠ y → ∀ a b : ClosedD2, (H.C x).disc.core a = (H.C y).disc.core b ↔
        (G.C x).disc.core a = (G.C y).disc.core b) ∧
      u ≠ v ∧ (H.C k).disc.core u = (H.C k).disc.core v ∧
      ∀ Sel : Extra05EPunctureSelection H, CdxAstra25SelectedSelfPair Sel k u v := by
  obtain ⟨H,hoff,hcross,u,v,huv,hh⟩ := cdxUltra25_insert_actual_A_self_hit hFull G k
  exact ⟨H,u,v,hoff,hcross,huv,hh,fun Sel => cdxAstra25_selected_self_hit_exact Sel huv hh⟩

/-- Simultaneous selected self-pairs on any two distinct branches of one
legal separator. The second local change preserves the first core literally. -/
theorem cdxAstra25_two_parallel_forced_self_pairs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (x y : I) (hxy : x ≠ y) :
    ∃ (H : Gen) (a b c d : ClosedD2), a ≠ b ∧ c ≠ d ∧
      (H.C x).disc.core a = (H.C x).disc.core b ∧
      (H.C y).disc.core c = (H.C y).disc.core d ∧
      ∀ Sel : Extra05EPunctureSelection H,
        CdxAstra25SelectedSelfPair Sel x a b ∧ CdxAstra25SelectedSelfPair Sel y c d := by
  obtain ⟨G,_⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨G',_,_,a,b,hab,hx⟩ := cdxUltra25_insert_actual_A_self_hit hFull G x
  obtain ⟨H,c,d,hoff,_,hcd,hy,hsel⟩ := cdxAstra25_insert_forced_selected_self_pair hFull G' y
  have hx' : (H.C x).disc.core a = (H.C x).disc.core b := by rwa [hoff x hxy]
  exact ⟨H,a,b,c,d,hab,hcd,hx',hy,fun Sel => ⟨cdxAstra25_selected_self_hit_exact Sel hab hx',hsel Sel⟩⟩

/-- A local insertion confined to one B branch produces a legal generic
family on which every selection retains a B partner at this very collision. -/
theorem cdxAstra25_forced_B_partner_on_one_family
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (k : I) (hk : k.2.1.isRight = true) :
    ∃ (H : Gen) (u v : ClosedD2), u ≠ v ∧ (H.C k).disc.core u = (H.C k).disc.core v ∧
      ∀ Sel : Extra05EPunctureSelection H,
        CdxAstra25SelectedSelfPair Sel k u v ∧
        ¬ (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) := by
  obtain ⟨G,_⟩ := s2b_step1_generic_and_selection Qv hLift hFull outCaps S1 sep
  obtain ⟨H,u,v,_,_,huv,he,hpair⟩ := cdxAstra25_insert_forced_selected_self_pair hFull G k
  refine ⟨H,u,v,huv,he,fun Sel => ⟨hpair Sel,?_⟩⟩
  intro hA
  have contra {a d : ClosedD2} (ha : a ∈ Sel.P k) (h : Sel.partner k ⟨a,ha⟩ = (k,d)) : False := by
    have hc := hA ⟨k,⟨a,ha⟩⟩
    change (Sel.partner k ⟨a,ha⟩).1.2.1.isRight = false at hc
    rw [h] at hc
    exact Bool.noConfusion (hk.symm.trans hc)
  rcases hpair Sel with ⟨ha,h,_⟩ | ⟨ha,h,_⟩ <;> exact contra ha h

/-- Both cap sides of a particular parallel handle support distinguished
self-pairs simultaneously on the two actual nonempty core obstacles. -/
theorem cdxAstra25_parallel_handle_selected_self_pairs
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g} (hj : S1.isParTorus k j) :
    ∃ (x y : I) (H : Gen) (a b c d : ClosedD2), x.1 = k ∧ y.1 = k ∧
      (Sum.elim id id x.2.1).val = j.val ∧ (Sum.elim id id y.2.1).val = j.val ∧
      x.2.1.isRight = false ∧ y.2.1.isRight = true ∧
      (s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty ∧
      a ≠ b ∧ c ≠ d ∧ (H.C x).disc.core a = (H.C x).disc.core b ∧
      (H.C y).disc.core c = (H.C y).disc.core d ∧
      ∀ Sel : Extra05EPunctureSelection H,
        CdxAstra25SelectedSelfPair Sel x a b ∧ CdxAstra25SelectedSelfPair Sel y c d := by
  let q := j.cast (sep.hG_eq k).symm
  have hq : S1.isParTorus k (q.cast (sep.hG_eq k)) := by simpa [q] using hj
  let x : I := ⟨k,⟨.inl q,hq⟩⟩
  let y : I := ⟨k,⟨.inr q,hq⟩⟩
  have hxy : x ≠ y := by
    intro h
    exact Bool.noConfusion (congrArg (fun z : I => z.2.1.isRight) h)
  obtain ⟨H,a,b,c,d,ha,hc,hx,hy,hsel⟩ := cdxAstra25_two_parallel_forced_self_pairs hFull x y hxy
  exact ⟨x,y,H,a,b,c,d,rfl,rfl,rfl,rfl,rfl,rfl,gpt32_actual_core_obstacle_nonempty sep x,
    gpt32_actual_core_obstacle_nonempty sep y,ha,hc,hx,hy,hsel⟩

#print axioms cdxAstra25_parallel_handle_selected_self_pairs
#print axioms cdxAstra25_forced_B_partner_on_one_family
#print axioms cdxAstra25_selected_self_hit_exact
#print axioms cdxAstra25_insert_forced_selected_self_pair
#print axioms cdxAstra25_two_parallel_forced_self_pairs
end Poincare4DModern.Core
