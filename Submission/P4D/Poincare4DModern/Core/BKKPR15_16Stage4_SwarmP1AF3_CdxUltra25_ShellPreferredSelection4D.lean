import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A priority-sensitive puncture selection theorem. When every B-side generic
core is globally injective over the disjoint union of B branches, choose
all retained intersection partners on the A side. This characterization
does not claim such B-side generic-core injectivity for existing inputs.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Sort preferred endpoints before nonpreferred endpoints, even when
each class is infinite. Within either class use the canonical hit order. -/
def cdxUltra25_preferredHitLt {Idx : Type} (bad : Idx → Bool)
    (enum : Idx → ℕ) (a b : Idx × ClosedD2) : Prop :=
  (bad a.1 = false ∧ bad b.1 = true) ∨
  (bad a.1 = bad b.1 ∧ extra05E_hitLt enum a b)

lemma cdxUltra25_preferredHitLt_asymm {Idx : Type} {bad : Idx → Bool}
    {enum : Idx → ℕ} {a b : Idx × ClosedD2}
    (h1 : cdxUltra25_preferredHitLt bad enum a b)
    (h2 : cdxUltra25_preferredHitLt bad enum b a) : False := by
  rcases h1 with ⟨ha,hb⟩ | ⟨he,h1⟩ <;>
    rcases h2 with ⟨hb',ha'⟩ | ⟨he',h2⟩
  · simp [ha] at ha'
  · simp [ha,hb] at he'
  · simp [hb',ha'] at he
  · exact extra05E_hitLt_asymm h1 h2

lemma cdxUltra25_preferredHitLt_trichotomy {Idx : Type} (bad : Idx → Bool)
    {enum : Idx → ℕ} (henum : Function.Injective enum)
    {a b : Idx × ClosedD2} (hne : a ≠ b) :
    cdxUltra25_preferredHitLt bad enum a b ∨ cdxUltra25_preferredHitLt bad enum b a := by
  by_cases h : bad a.1 = bad b.1
  · rcases extra05E_hitLt_trichotomy henum hne with h₁ | h₂
    · exact Or.inl (Or.inr ⟨h,h₁⟩)
    · exact Or.inr (Or.inr ⟨h.symm,h₂⟩)
  · cases h₁ : bad a.1 <;> cases h₂ : bad b.1
    · exact (h (h₁.trans h₂.symm)).elim
    · exact Or.inl (Or.inl ⟨h₁,h₂⟩)
    · exact Or.inr (Or.inl ⟨h₂,h₁⟩)
    · exact (h (h₁.trans h₂.symm)).elim

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1000000 in
/-- Reorient puncture choices to retain preferred partners. -/
theorem cdxUltra25_preferred_puncture_selection_exists
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
    (bad : Idx → Bool) :
    ∃ S : Extra05EPunctureSelection G, ∀ x (u : S.P x),
      bad (S.partner x u).1 = true → bad x = true := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let Pset (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ (y : Idx) (v : ClosedD2),
      cdxUltra25_preferredHitLt bad G.enum (y, v) (x, u) ∧ (G.C x).disc.core u = (G.C y).disc.core v}
  have hNear_fin (x : Idx) :
      {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}.Finite :=
    extra05E_lf_finite_inter_compact G.lf (isCompact_range (G.C x).disc.framing.continuous)
  have hPset_fin (x : Idx) : (Pset x).Finite := by
    let Near := {y : Idx | (Set.range (G.C y).disc.framing ∩ Set.range (G.C x).disc.framing).Nonempty}
    have hSub : Pset x ⊆
        (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C x).disc.core p.1 = (G.C x).disc.core p.2}) ∪
        (⋃ y ∈ Near, if x = y then (∅ : Set ClosedD2) else
          Prod.fst '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
      rintro u ⟨y, v, hlt, hEq⟩
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by
          subst h; exact cdxUltra25_preferredHitLt_asymm hlt hlt
        exact Or.inl ⟨(u, v), ⟨huv, hEq⟩, rfl⟩
      · have hyN : y ∈ Near :=
          ⟨(G.C x).disc.core u,
            (G.C y).disc.range_core_subset ⟨v, hEq.symm⟩,
            (G.C x).disc.range_core_subset ⟨u, rfl⟩⟩
        refine Or.inr (mem_iUnion₂.mpr ⟨y, hyN, ?_⟩)
        simp only [hxy, ↓reduceIte]
        exact ⟨(u, v), hEq, rfl⟩
    refine ((G.self_fin x).image Prod.fst |>.union ((hNear_fin x).biUnion fun y _ => ?_)).subset hSub
    split_ifs with hxy
    · exact Set.finite_empty
    · exact (G.pair_fin x y hxy).image Prod.fst
  let P (x : Idx) : Finset ClosedD2 := (hPset_fin x).toFinset
  have hmemP {x : Idx} {u : ClosedD2} : u ∈ P x ↔ u ∈ Pset x := Set.Finite.mem_toFinset (hPset_fin x)
  have hP_ex (x : Idx) (u : P x) :
      ∃ q : Idx × ClosedD2, cdxUltra25_preferredHitLt bad G.enum q (x, u.1) ∧ (G.C x).disc.core u.1 = (G.C q.1).disc.core q.2 := by
    obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp u.2
    exact ⟨(y, v), hlt, hEq⟩
  let partner (x : Idx) (u : P x) : Idx × ClosedD2 := (hP_ex x u).choose
  have hpart_lt (x : Idx) (u : P x) : cdxUltra25_preferredHitLt bad G.enum (partner x u) (x, u.1) :=
    (hP_ex x u).choose_spec.1
  have hpart_hit (x : Idx) (u : P x) :
      (G.C x).disc.core u.1 = (G.C (partner x u).1).disc.core (partner x u).2 :=
    (hP_ex x u).choose_spec.2
  have hpart_ne (x : Idx) (u : P x) : (x, u.1) ≠ partner x u := fun h => by
    have hlt := hpart_lt x u; rw [← h] at hlt; exact cdxUltra25_preferredHitLt_asymm hlt hlt
  have hpart_unique (x : Idx) (u : P x) (z : Idx) (w : ClosedD2)
      (hEq : (G.C (partner x u).1).disc.core (partner x u).2 = (G.C z).disc.core w) :
      (z, w) = (x, u.1) ∨ (z, w) = partner x u := by
    by_contra h
    push Not at h
    exact G.no_triple x (partner x u).1 z u.1 (partner x u).2 w
      (hpart_ne x u) (Ne.symm h.1) (Ne.symm h.2) (hpart_hit x u) ((hpart_hit x u).trans hEq)
  refine ⟨{
    P := P
    P_lt_rcol := fun x u hu => by
      obtain ⟨y, v, hlt, hEq⟩ := hmemP.mp hu
      by_cases hxy : x = y
      · subst hxy
        have huv : u ≠ v := fun h => by subst h; exact cdxUltra25_preferredHitLt_asymm hlt hlt
        exact (G.hit_lt_rcol_self x u v huv hEq).1
      · exact (G.hit_lt_rcol_pair x y hxy u v hEq).1
    partner := partner
    partner_hit := hpart_hit
    partner_ne := hpart_ne
    partner_not_P := fun x u hmem => by
      obtain ⟨z, w, hlt_zw, hEq_zw⟩ := hmemP.mp hmem
      rcases hpart_unique x u z w hEq_zw with hzx | hzp
      · rw [hzx] at hlt_zw
        exact cdxUltra25_preferredHitLt_asymm hlt_zw (hpart_lt x u)
      · rw [hzp] at hlt_zw
        exact cdxUltra25_preferredHitLt_asymm hlt_zw hlt_zw
    partner_lt_rcol := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        simpa [← hxy] using (G.hit_lt_rcol_self x u.1 (partner x u).2 huv hEq).2
      · exact (G.hit_lt_rcol_pair x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)).2
    partner_transv := fun x u => by
      by_cases hxy : x = (partner x u).1
      · have huv : u.1 ≠ (partner x u).2 := fun h => hpart_ne x u (Prod.ext hxy h)
        have hEq : (G.C x).disc.core u.1 = (G.C x).disc.core (partner x u).2 := by
          have := hpart_hit x u; rwa [← hxy] at this
        have htr := G.self_tr x u.1 (partner x u).2 huv hEq
        have hmap : discCoreMap4D (G.C (partner x u).1).disc = discCoreMap4D (G.C x).disc := by
          rw [← hxy]
        rwa [hmap]
      · exact G.pair_tr x (partner x u).1 hxy u.1 (partner x u).2 (hpart_hit x u)
    partner_unique := hpart_unique
    self_inj_off_P := fun x u v hu hv huv hEq => by
      rcases cdxUltra25_preferredHitLt_trichotomy bad G.enum_inj (show (x, u) ≠ (x, v) from fun h => huv (congrArg Prod.snd h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨x, v, hlt, hEq⟩)
    pair_disj_off_P := fun x y hxy u v hu hv hEq => by
      rcases cdxUltra25_preferredHitLt_trichotomy bad G.enum_inj (show (x, u) ≠ (y, v) from fun h => hxy (congrArg Prod.fst h)) with hlt | hlt
      · exact hv (hmemP.mpr ⟨x, u, hlt, hEq.symm⟩)
      · exact hu (hmemP.mpr ⟨y, v, hlt, hEq⟩)
    partner_set_fin := fun y => by
      let Near := {x : Idx | (Set.range (G.C x).disc.framing ∩ Set.range (G.C y).disc.framing).Nonempty}
      have hSub : {v : ClosedD2 | ∃ (x : Idx) (u : P x), partner x u = (y, v)} ⊆
          (Prod.snd '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (G.C y).disc.core p.1 = (G.C y).disc.core p.2}) ∪
          (⋃ x ∈ Near, if x = y then (∅ : Set ClosedD2) else
            Prod.snd '' {p : ClosedD2 × ClosedD2 | (G.C x).disc.core p.1 = (G.C y).disc.core p.2}) := by
        rintro v ⟨x, u, hpu⟩
        have hEq : (G.C x).disc.core u.1 = (G.C y).disc.core v := by
          have := hpart_hit x u; rwa [hpu] at this
        by_cases hxy : x = y
        · subst hxy
          have huv : u.1 ≠ v := fun h => hpart_ne x u (by rw [hpu, h])
          exact Or.inl ⟨(u.1, v), ⟨huv, hEq⟩, rfl⟩
        · have hxN : x ∈ Near :=
            ⟨(G.C y).disc.core v,
              (G.C x).disc.range_core_subset ⟨u.1, hEq⟩,
              (G.C y).disc.range_core_subset ⟨v, rfl⟩⟩
          refine Or.inr (mem_iUnion₂.mpr ⟨x, hxN, ?_⟩)
          simp only [hxy, ↓reduceIte]
          exact ⟨(u.1, v), hEq, rfl⟩
      refine ((G.self_fin y).image Prod.snd |>.union ((hNear_fin y).biUnion fun x _ => ?_)).subset hSub
      split_ifs with hxy
      · exact Set.finite_empty
      · exact (G.pair_fin x y hxy).image Prod.snd }, ?_⟩
  intro x u hBad
  change bad (partner x u).1 = true at hBad
  rcases hpart_lt x u with ⟨h0, _⟩ | ⟨heq, _⟩
  · exact False.elim (by simp [hBad] at h0)
  · exact heq.symm.trans hBad

/-- The converse: any selection with all retained partners preferred
rules out all nonpreferred/nonpreferred double points. -/
theorem cdxUltra25_preferred_puncture_selection_iff
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
    (bad : Idx → Bool) :
    (∃ S : Extra05EPunctureSelection G, ∀ x (u : S.P x), bad (S.partner x u).1 = false) ↔
      (∀ x y (u v : ClosedD2), bad x = true → bad y = true →
        (G.C x).disc.core u = (G.C y).disc.core v → (x, u) = (y, v)) := by
  constructor
  · rintro ⟨S,hPref⟩ x y u v hx hy hEq
    by_contra hne
    have hNotSel {a b : Idx} {p q : ClosedD2}
        (hb : bad b = true) (hneq : (a,p) ≠ (b,q))
        (heq : (G.C a).disc.core p = (G.C b).disc.core q) :
        p ∉ S.P a := by
      intro hp
      let p' : S.P a := ⟨p,hp⟩
      have hPart : (b,q) = S.partner a p' := by
        rcases S.partner_unique a p' b q ((S.partner_hit a p').symm.trans heq) with h | h
        · exact (hneq h.symm).elim
        · exact h
      have hOff := hPref a p'
      rw [← hPart] at hOff
      simp [hb] at hOff
    have hu := hNotSel hy hne hEq
    have hv := hNotSel hx (fun h => hne h.symm) hEq.symm
    by_cases hxy : x = y
    · subst y
      exact S.self_inj_off_P x u v hu hv (fun h => hne (by rw [h])) hEq
    · exact S.pair_disj_off_P x y hxy u v hu hv hEq
  · intro hNoBadHits
    obtain ⟨S,hS⟩ := cdxUltra25_preferred_puncture_selection_exists G bad
    refine ⟨S,fun x u => ?_⟩
    by_contra h
    have hBad : bad (S.partner x u).1 = true := Bool.eq_true_of_not_eq_false h
    exact S.partner_ne x u (hNoBadHits x (S.partner x u).1 u.1 (S.partner x u).2
      (hS x u hBad) hBad (S.partner_hit x u))

section LiteralSub25
variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- For the literal Sub2.5 generic family, mixed A/B hits never need a
Case-B target shell: puncture the B member and retain the A partner. -/
theorem cdxUltra25_sub25_puncture_selection_priority
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1:=S1) (hG_eq:=sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    ∃ S : Extra05EPunctureSelection G, ∀ x (u : S.P x),
      (S.partner x u).1.2.1.isRight = true → x.2.1.isRight = true :=
  cdxUltra25_preferred_puncture_selection_exists G (fun x => x.2.1.isRight)

/-- Exact characterization of when the case-B target shells can be avoided
for one already generic family, merely by changing the puncture choice.
The right-hand side forbids both cross and self double points on B cores. -/
theorem cdxUltra25_sub25_caseA_targets_iff
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1:=S1) (hG_eq:=sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    (∃ S : Extra05EPunctureSelection G, ∀ x (u : S.P x),
      (S.partner x u).1.2.1.isRight = false) ↔
    (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      (G.C x).disc.core u = (G.C y).disc.core v → (x,u) = (y,v)) :=
  cdxUltra25_preferred_puncture_selection_iff G (fun x => x.2.1.isRight)

end LiteralSub25

#print axioms cdxUltra25_preferredHitLt_asymm
#print axioms cdxUltra25_preferredHitLt_trichotomy
#print axioms cdxUltra25_preferred_puncture_selection_exists
#print axioms cdxUltra25_preferred_puncture_selection_iff
#print axioms cdxUltra25_sub25_puncture_selection_priority
#print axioms cdxUltra25_sub25_caseA_targets_iff

end Poincare4DModern.Core
