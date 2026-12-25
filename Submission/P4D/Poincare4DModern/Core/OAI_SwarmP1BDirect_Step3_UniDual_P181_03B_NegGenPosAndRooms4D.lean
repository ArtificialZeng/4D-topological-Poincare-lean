import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B2_HandleDualFactory4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwist_01_GaugeAndTwist4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_Assemble4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Cap7GenPosHelpers4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3B: Global `G₇⁻` General Position & Private Handle Rooms
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_03B_NegGenPosAndRooms4D`)

Prepares ALL global geometric data needed by the final Prop. 18.1 Step 3 driver (`04`) from
`P2 : P1BStep3Prop181Step2Data D H5`:
1. **Index & Room Plumbing**: `P181NegIdx`, `P181PosIdx`, `P181HandleIdx`, `p181NegHandleOf`,
   `p181PosTermOfH2`, `p181PosEquiv`, `p181MixedRoom`, and `p181OtherMinusH2` (excluding sibling
   `(-)`-side Stage-2 subtrees `h₂(i₁', i₂')` from every other handle's private room `Ω_pkg`).
2. **Untwisted Open-Base Collar Avoidance & Normal Compression**:
   - `p1bStep3_p181_outlet_openBase_disj_baseCarrier`: untwisted Stage-6 `.second` outlet disks exit
     on `Re(out.2) = -(1 - ‖z‖) < 0` avoiding `r₆.surface.image` (`Re = 0`), the paired `.first` cap
     (`Re ≥ 0`), and all other stages / `L` / `collar`.
   - `p1bStep3_p181_outletDisk_compress_openDisjBase`: upgrades `G7_neg_open_own` to literal
     `Disjoint (framing '' OpenD2) T6.baseCarrier` inside any open `V ⊇ range core`.
3. **Global `G₇⁻` General Position (`p1bStep3_p181_neg_global_transverse`)**: perturbs the compressed
   `(-)`-side family inside each cap's open framing interior to achieve global self/pairwise
   transversality, finite intersections, and zero triple points across ALL `P181NegIdx P2`, while
   preserving `open_own`, `foreign_base`, `obs_clear`, `mixed_12_40`, and disjointness from ALL
   handle cores `K_handle_core h`!
4. **Master Setup (`p1bStep3_p181_prepare_negGenPos_and_handleRooms`)**: returns `(G7_pos_sh,
   G7_neg_gp, Ω_pkg, enum, henum_inj, M_h, ePair)` with globally pairwise-disjoint open rooms
   `Ω_pkg h ⊆ p181MixedRoom (P2.T6₂ h.1) 3 10` avoiding `OG.obstacleWExt`, foreign `baseCarrier`,
   `p181OtherMinusH2 P2 h`, and ALL `range (G7_neg_gp a).core`, plus exact per-handle slot counts
   `M_h h` and colliding-pair bijections `ePair h`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Index Types, `(+)`-Bijection, Mixed Rooms, and `p181OtherMinusH2` -/

section P181IndicesAndRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Index type of all `(-)`-side Stage-6 terminal outlets across all `k : OG.κ`. -/
abbrev P181NegIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}

/-- Index type of all `(+)`-side Stage-6 terminal outlets across all `k : OG.κ`. -/
abbrev P181PosIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}

/-- Index type of all `(-)`-side Stage-2 handles `(l, i₁, i₂)` (`isPlus2 i₂ = false`). -/
abbrev P181HandleIdx (P2 : P1BStep3Prop181Step2Data D H5) :=
  P1BStep3UniDualMinusStage3Idx P2

/-- Map a `(-)`-side terminal `a = ⟨k, t⟩` to its owning Stage-2 handle `(k, i₁, i₂)`. -/
def p181NegHandleOf (P2 : P1BStep3Prop181Step2Data D H5) (a : P181NegIdx P2) :
    P181HandleIdx P2 :=
  let σ := (P2.dec₂ a.1).terminalToSigma a.2.1
  ⟨a.1, σ.1.1, ⟨σ.1.2.1, a.2.2⟩⟩

lemma p181_isPlus2_dual_true {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} (hf : dec.isPlus2 i₂ = false) :
    dec.isPlus2 (p1bStep3_dualStage2Outlet dec i₂) = true := by
  dsimp only [SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at hf ⊢
  cases h : i₂.1.2 <;> simp [h] at hf ⊢

/-- Map a per-handle `(+)`-side Stage-6 index `t` under `h` to its `(+)`-terminal in `(P2.T6₂ h.1).tower`. -/
def p181PosTermOfH2 (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2)
    (t : P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) :
    {u : (P2.T6₂ h.1).tower.Terminal // (P2.dec₂ h.1).isPlusTerminal u = true} :=
  let dec := P2.dec₂ h.1
  let i₂d := p1bStep3_dualStage2Outlet dec h.2.2.1
  ⟨dec.terminalToSigma.symm ⟨⟨h.2.1, i₂d, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩, by
    dsimp only [SixLevelTowerDecomp.isPlusTerminal, SixLevelTowerDecomp.isPlus5]
    rw [dec.terminalToSigma.apply_symm_apply]
    exact p181_isPlus2_dual_true dec h.2.2.2⟩

lemma p181PosTermOfH2_handle (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2)
    (t : P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) :
    p1bStep3_uniDual_plusTerm_to_minusStage3 P2 h.1 (p181PosTermOfH2 P2 h t) = h := by
  rcases h with ⟨l, i₁, ⟨i₂, hi₂⟩⟩
  have h1 : (P2.dec₂ l).terminalToSigma (p181PosTermOfH2 P2 ⟨l, i₁, ⟨i₂, hi₂⟩⟩ t).1 =
      ⟨⟨i₁, p1bStep3_dualStage2Outlet (P2.dec₂ l) i₂, t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩ := by
    dsimp only [p181PosTermOfH2]; exact (P2.dec₂ l).terminalToSigma.apply_symm_apply _
  dsimp only [p1bStep3_uniDual_plusTerm_to_minusStage3]
  generalize_proofs hp
  revert hp
  rw [h1]
  intro hp
  congr 1; congr 1; exact Subtype.ext (p1bStep3_uniDual_dualStage2Outlet_invol (P2.dec₂ l) i₂)

private lemma p181_surj_aux {T : Tower} (dec : SixLevelTowerDecomp T)
    (u : T.Terminal) (i₁ : dec.r₁.Outlet) (i₂d i₂' : (dec.r₂ i₁).Outlet)
    (h1 : (dec.terminalToSigma u).1.1 = i₁)
    (h2 : HEq (dec.terminalToSigma u).1.2.1 i₂d)
    (hinv : i₂' = i₂d) :
    ∃ t : P1BStep3P181H2TermIdx dec i₁ i₂',
      dec.terminalToSigma.symm ⟨⟨i₁, i₂', t.1, t.2.1, t.2.2.1⟩, t.2.2.2⟩ = u := by
  subst hinv
  rcases hσ : dec.terminalToSigma u with ⟨⟨j₁, j₂, j₃, j₄, j₅⟩, jo⟩
  rw [hσ] at h1 h2; dsimp only at h1 h2; subst h1; cases eq_of_heq h2
  refine ⟨⟨j₃, j₄, j₅, jo⟩, ?_⟩
  rw [← hσ, dec.terminalToSigma.symm_apply_apply]

private lemma p181_h2TermIdx_inj {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {t₁ t₂ : P1BStep3P181H2TermIdx dec i₁ i₂}
    (h : (⟨⟨i₁, i₂, t₁.1, t₁.2.1, t₁.2.2.1⟩, t₁.2.2.2⟩ :
        Σ j : dec.Stage5Idx, (dec.stage6 j).Outlet) =
      ⟨⟨i₁, i₂, t₂.1, t₂.2.1, t₂.2.2.1⟩, t₂.2.2.2⟩) : t₁ = t₂ := by
  rcases t₁ with ⟨a₃, a₄, a₅, ao⟩; rcases t₂ with ⟨b₃, b₄, b₅, bo⟩
  cases h; rfl

/-- Exact equivalence between handle-grouped `(+)`-indices and global `P181PosIdx P2`. -/
def p181PosEquiv (P2 : P1BStep3Prop181Step2Data D H5) :
    (Σ h : P181HandleIdx P2,
      P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) ≃
    P181PosIdx P2 :=
  Equiv.ofBijective (fun p => ⟨p.1.1, p181PosTermOfH2 P2 p.1 p.2⟩) ⟨by
    rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ hEq
    have hh : h₁ = h₂ := by
      have h2 := congrArg (fun q : P181PosIdx P2 => p1bStep3_uniDual_plusTerm_to_minusStage3 P2 q.1 q.2) hEq
      dsimp only at h2
      rwa [p181PosTermOfH2_handle P2 h₁ t₁, p181PosTermOfH2_handle P2 h₂ t₂] at h2
    subst hh
    have hu : (p181PosTermOfH2 P2 h₁ t₁).1 = (p181PosTermOfH2 P2 h₁ t₂).1 :=
      congrArg Subtype.val (eq_of_heq (Sigma.mk.inj hEq).2)
    have hσ := (P2.dec₂ h₁.1).terminalToSigma.symm.injective hu
    have ht : t₁ = t₂ := p181_h2TermIdx_inj (P2.dec₂ h₁.1) h₁.2.1
      (p1bStep3_dualStage2Outlet (P2.dec₂ h₁.1) h₁.2.2.1) hσ
    subst ht; rfl, by
    rintro ⟨k, ⟨u, hu⟩⟩
    let h : P181HandleIdx P2 := p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k ⟨u, hu⟩
    obtain ⟨t, ht⟩ := p181_surj_aux (P2.dec₂ k) u h.2.1 ((P2.dec₂ k).terminalToSigma u).1.2.1
      (p1bStep3_dualStage2Outlet (P2.dec₂ k) h.2.2.1) rfl HEq.rfl
      (p1bStep3_uniDual_dualStage2Outlet_invol (P2.dec₂ k) ((P2.dec₂ k).terminalToSigma u).1.2.1)
    exact ⟨⟨h, t⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext ht))⟩⟩

/-- Open mixed-chain room `B_{a, b}(anchor T6)`. -/
def p181MixedRoom {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k) (a b : ℕ) : Set M :=
  {x : M | P1BStep3MixedChain r ε a b x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}

lemma p181MixedRoom_isOpen {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    {a b : ℕ} (hpos : 1 ≤ a ∨ 1 ≤ b) : IsOpen (p181MixedRoom T6 a b) :=
  p1bStep3_mixedChain_isOpen_left P.continuous_r hpos _

/-- Closed sibling Stage-1/Stage-2 subtrees on `(P2.T6₂ h.1)` outside handle `h` (both `i₂` and `i₂d`). -/
def p181OtherMinusH2 (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2) : Set M :=
  let T6 := P2.T6₂ h.1
  let dec := P2.dec₂ h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  T6.Φ '' ((⋃ j₁ : {j : dec.r₁.Outlet // j ≠ i₁}, (dec.h₁ j₁.1).support) ∪
           (⋃ j₂ : {j : (dec.r₂ i₁).Outlet // j ≠ i₂ ∧ j ≠ i₂d}, (dec.h₂ i₁ j₂.1).support))

lemma p181OtherMinusH2_isClosed (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2) :
    IsClosed (p181OtherMinusH2 P2 h) := by
  unfold p181OtherMinusH2
  dsimp only
  refine IsCompact.isClosed (IsCompact.image_of_continuousOn ?_ ?_)
  · refine IsCompact.union ?_ ?_
    · have _ : Finite (P2.dec₂ h.1).r₁.Outlet := inferInstance
      exact isCompact_iUnion fun j₁ => ((P2.dec₂ h.1).h₁ j₁.1).compact_support
    · have _ : Finite ((P2.dec₂ h.1).r₂ h.2.1).Outlet := inferInstance
      exact isCompact_iUnion fun j₂ => ((P2.dec₂ h.1).h₂ h.2.1 j₂.1).compact_support
  · refine (P2.T6₂ h.1).smooth.continuousOn.mono (union_subset (iUnion_subset fun j₁ => ?_) (iUnion_subset fun j₂ => ?_))
    · exact ((congrArg Tower.support (P2.dec₂ h.1).eq₁ ▸ Tower.child_subset (P2.dec₂ h.1).h₁ j₁.1).trans subset_union_left).trans (P2.T6₂ h.1).base_sub
    · exact (((congrArg Tower.support ((P2.dec₂ h.1).eq₂ h.2.1) ▸ Tower.child_subset ((P2.dec₂ h.1).h₂ h.2.1) j₂.1).trans
        (congrArg Tower.support (P2.dec₂ h.1).eq₁ ▸ Tower.child_subset (P2.dec₂ h.1).h₁ h.2.1)).trans subset_union_left).trans (P2.T6₂ h.1).base_sub

lemma p181OtherMinusH2_sub_base (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2) :
    p181OtherMinusH2 P2 h ⊆ (P2.T6₂ h.1).baseCarrier := by
  let T6 := P2.T6₂ h.1
  let dec := P2.dec₂ h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  refine (image_mono (union_subset (iUnion_subset fun j₁ => ?_) (iUnion_subset fun j₂ => ?_))).trans
    ((image_mono subset_union_left).trans subset_union_left)
  · exact congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ j₁.1
  · exact (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) j₂.1).trans
      (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁)

lemma p181OtherMinusH2_contains_other_h2 (P2 : P1BStep3Prop181Step2Data D H5)
    {h h' : P181HandleIdx P2} (hk : h'.1 = h.1) (hne : h' ≠ h) :
    (P2.T6₂ h'.1).Φ '' ((P2.dec₂ h'.1).h₂ h'.2.1 h'.2.2.1).support ⊆ p181OtherMinusH2 P2 h := by
  rcases h with ⟨k, i₁, ⟨i₂, hi₂⟩⟩
  rcases h' with ⟨k', j₁, ⟨j₂, hj₂⟩⟩
  dsimp only at hk
  subst hk
  refine image_mono ?_
  by_cases h1 : j₁ = i₁
  · subst h1
    have hj2_ne : j₂ ≠ i₂ := fun heq => hne (by congr 1; congr 1; exact Subtype.ext heq)
    have hj2_ned : j₂ ≠ p1bStep3_dualStage2Outlet (P2.dec₂ k') i₂ := by
      intro heq
      have htrue := p181_isPlus2_dual_true (P2.dec₂ k') hi₂
      rw [← heq, hj₂] at htrue; cases htrue
    exact (subset_iUnion (fun x : {j : ((P2.dec₂ k').r₂ j₁).Outlet //
        j ≠ i₂ ∧ j ≠ p1bStep3_dualStage2Outlet (P2.dec₂ k') i₂} => ((P2.dec₂ k').h₂ j₁ x.1).support)
      ⟨j₂, hj2_ne, hj2_ned⟩).trans subset_union_right
  · exact ((congrArg Tower.support ((P2.dec₂ k').eq₂ j₁) ▸ Tower.child_subset ((P2.dec₂ k').h₂ j₁) j₂).trans
      (subset_iUnion (fun x : {j : (P2.dec₂ k').r₁.Outlet // j ≠ i₁} => ((P2.dec₂ k').h₁ x.1).support)
        ⟨j₁, h1⟩)).trans subset_union_left

lemma p181OtherMinusH2_disj_dualCore (P2 : P1BStep3Prop181Step2Data D H5) (h : P181HandleIdx P2) :
    Disjoint (p181OtherMinusH2 P2 h) (p1bStep3_uniDual_dualCoreCompact P2 h) := by
  let T6 := P2.T6₂ h.1
  let dec := P2.dec₂ h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₂ := dec.r₂ i₁
  let T_tor (p : r₂.surface.sites.sites) : Set complexTwoSpace :=
    r₂.surface.chart '' ((r₂.surface.sites.torusInclusion p.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach r₂ (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hTor_disj : ∀ (p q : r₂.surface.sites.sites), p ≠ q → Disjoint (T_tor p) (T_tor q) := by
    intro p q hpq
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s₁, w₁⟩, ⟨⟨t₁, ht₁, rfl⟩, hw₁⟩, rfl⟩ ⟨⟨s₂, w₂⟩, ⟨⟨t₂, ht₂, rfl⟩, hw₂⟩, hEq⟩
    have h1 : w₁ = 0 := hw₁; have h2 : w₂ = 0 := hw₂; subst h1; subst h2
    have hpl := r₂.surface.embeddingOn_parametrization.injOn
      (r₂.surface.sites.torus_mem_surface q.2 t₂ ht₂)
      (r₂.surface.sites.torus_mem_surface p.2 t₁ ht₁) hEq
    exact hpq (Subtype.ext ((r₂.surface.sites.torusInclusion_eq q.2 p.2
      (puncturedTorus_subset_chart ht₂) (puncturedTorus_subset_chart ht₁) hpl).1.symm))
  have hOut_sub_tor (o : r₂.Outlet) : (dec.h₂ i₁ o).attachingBoundary.support ⊆ T_tor o.1.1 := by
    rw [(ha₂.entry o).framedCircle_image_eq]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
    simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
    refine ⟨(r₂.surface.sites.torusInclusion o.1.1.1 (o.1.2.coordinateCircle (radialDirection w.1)), 0),
      ⟨⟨_, axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, rfl⟩, ?_⟩
    congr 1; apply Prod.ext
    · simp only [Prod.map_apply, TorusFactor.outletCoordinates, TorusFactor.coordinateCircle,
        TorusFactor.permute, hw2, Complex.zero_re, circleParam_zero]
    · simp only [Prod.map_apply, id_eq, TorusFactor.outletCoordinates, hw2, Complex.zero_im, hw1, sub_self]
      cases o.1.2 <;> simp [TorusFactor.signedDistance, toComplex] <;> exact (map_zero Complex.equivRealProdCLM.symm).symm
  have hChild_split (o : r₂.Outlet) : (dec.h₂ i₁ o).support ⊆ (dec.h₂ i₁ o).interiorSupport ∪ T_tor o.1.1 :=
    fun x hx => by
      by_cases hb : x ∈ (dec.h₂ i₁ o).attachingBoundary.support
      · exact Or.inr (hOut_sub_tor o hb)
      · exact Or.inl ⟨hx, hb⟩
  have hInt_disj_tor (o : r₂.Outlet) (p : r₂.surface.sites.sites) :
      Disjoint (dec.h₂ i₁ o).interiorSupport (T_tor p) :=
    (ha₂.interior_disjoint o).mono_right fun _ ⟨⟨s, w⟩, ⟨⟨t, ht, hs⟩, hw⟩, hxEq⟩ => by
      have hw0 : w = 0 := hw; subst hw0; subst hs; rw [← hxEq]
      exact r₂.body ⟨_, r₂.surface.sites.torus_mem_surface p.2 t ht, rfl⟩
  have hCore_sub_h1_int :
      ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪ T_tor i₂.1.1) ⊆ (dec.h₁ i₁).interiorSupport := by
    have hChild_h1 (o : r₂.Outlet) : (dec.h₂ i₁ o).support ⊆ (dec.h₁ i₁).interiorSupport := fun x hx => by
      rw [dec.eq₂ i₁]
      refine ⟨Tower.child_subset (dec.h₂ i₁) o hx, fun hb => ?_⟩
      have hc : x ∈ (dec.h₂ i₁ o).attachingBoundary.support :=
        (ha₂.contact o) ▸ ⟨subset_union_left (r₂.surface.attachingBoundary_subset_image hb), hx⟩
      rw [(ha₂.entry o).framedCircle_image_eq] at hc
      exact (r₂.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
    refine union_subset (union_subset
      (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂))).trans (hChild_h1 i₂))
      (hChild_h1 i₂d)) ?_
    rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    rw [dec.eq₂ i₁]
    refine ⟨Tower.stage _ (r₂.body ⟨_, r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩), ?_⟩
    rintro ⟨u, hu, hEq⟩
    rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
    have hEq' : r₂.surface.parametrization (r₂.surface.sites.planeInclusion u.1) =
        r₂.surface.parametrization (r₂.surface.sites.torusInclusion i₂.1.1.1 t) := by
      have h0 : r₂.surface.chart (r₂.surface.sites.planeInclusion u.1, u.2) = _ := hEq
      rwa [hu2] at h0
    have hu_pd : u.1 ∈ r₂.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, r₂.surface.sites.remainingPlane_iff]
        intro q hq hmem
        have hdd : u.1 ∈ q.doubleDisk :=
          ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [mem_ball_zero_iff.mp hmem]))
        linarith [r₂.surface.sites.norm_lt_one_on_doubleDisk hq hdd]⟩
    have hpl := r₂.surface.embeddingOn_parametrization.injOn
      (r₂.surface.sites.plane_mem_surface hu_pd) (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht) hEq'
    obtain ⟨x_c, hxc_c, hxc_eq, _⟩ := r₂.surface.sites.exists_circle_coordinates i₂.1.1.2 hu_pd.2 ht hpl
    have hdd : u.1 ∈ i₂.1.1.1.doubleDisk :=
      ⟨x_c, closedDisk_mem.mpr (by rw [mem_sphere_zero_iff_norm.mp hxc_c]; norm_num), hxc_eq.symm⟩
    linarith [r₂.surface.sites.norm_lt_one_on_doubleDisk i₂.1.1.2 hdd]
  have hSubW_oth : ((⋃ j₁ : {j : dec.r₁.Outlet // j ≠ i₁}, (dec.h₁ j₁.1).support) ∪
      (⋃ j₂ : {j : (dec.r₂ i₁).Outlet // j ≠ i₂ ∧ j ≠ i₂d}, (dec.h₂ i₁ j₂.1).support)) ⊆ T6.W := by
    refine union_subset (iUnion_subset fun j₁ => ?_) (iUnion_subset fun j₂ => ?_)
    · exact ((congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ j₁.1).trans subset_union_left).trans T6.base_sub
    · exact (((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) j₂.1).trans
        (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁)).trans subset_union_left).trans T6.base_sub
  have hSubW_core : ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪ T_tor i₂.1.1) ⊆ T6.W :=
    (hCore_sub_h1_int.trans (fun _ hx => (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁) hx.1)).trans
      (subset_union_left.trans T6.base_sub)
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have hxy : x = y := T6.injective (hSubW_oth hx) (hSubW_core hy) hEq.symm
  subst hxy
  rcases hx with h1 | h2
  · rcases mem_iUnion.mp h1 with ⟨⟨j₁, hj₁⟩, hxj₁⟩
    exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hj₁.symm) (hCore_sub_h1_int hy) hxj₁
  · rcases mem_iUnion.mp h2 with ⟨⟨j₂, hj₂_ne, hj₂_ned⟩, hxj₂⟩
    have hp_ne : j₂.1.1 ≠ i₂.1.1 := by
      intro hp
      have h2f : i₂d.1.2 = p1bStep3_swapFactor i₂.1.2 := rfl
      cases hf1 : j₂.1.2 <;> cases hf2 : i₂.1.2
      · exact hj₂_ne (Subtype.ext (Prod.ext hp (by rw [hf1, hf2])))
      · exact hj₂_ned (Subtype.ext (Prod.ext hp (by rw [hf1, h2f, hf2]; rfl)))
      · exact hj₂_ned (Subtype.ext (Prod.ext hp (by rw [hf1, h2f, hf2]; rfl)))
      · exact hj₂_ne (Subtype.ext (Prod.ext hp (by rw [hf1, hf2])))
    have hy_sub : x ∈ (dec.h₂ i₁ i₂).interiorSupport ∪ (dec.h₂ i₁ i₂d).interiorSupport ∪ T_tor i₂.1.1 := by
      rcases hy with (hr3 | hh2d) | htor
      · rcases hChild_split i₂ ((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂)) hr3) with hi | ht
        · exact Or.inl (Or.inl hi)
        · exact Or.inr ht
      · rcases hChild_split i₂d hh2d with hi | ht
        · exact Or.inl (Or.inr hi)
        · exact Or.inr ht
      · exact Or.inr htor
    rcases hChild_split j₂ hxj₂ with hji | hjt
    · rcases hy_sub with (hi | hid) | htor
      · exact Set.disjoint_left.mp (ha₂.2.2.2 hj₂_ne) hji hi
      · exact Set.disjoint_left.mp (ha₂.2.2.2 hj₂_ned) hji hid
      · exact Set.disjoint_left.mp (hInt_disj_tor j₂ i₂.1.1) hji htor
    · rcases hy_sub with (hi | hid) | htor
      · exact Set.disjoint_left.mp (hInt_disj_tor i₂ j₂.1.1) hi hjt
      · exact Set.disjoint_left.mp (hInt_disj_tor i₂d j₂.1.1) hid hjt
      · exact Set.disjoint_left.mp (hTor_disj j₂.1.1 i₂.1.1 hp_ne) hjt htor

end P181IndicesAndRooms

/-! ## Section 2 — Untwisted Open-Base Collar Avoidance & Normal Compression -/

section UntwistedOutletThin

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma p181_child_int_sub_03B {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
    (ha : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet) :
    (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun x hx => by
  refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
  exact hx.2 ((ha.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hx.1⟩)

set_option maxHeartbeats 1600000 in
/-- **Untwisted Stage-6 Open-Base Collar Avoidance (`p1bStep3_p181_outlet_openBase_disj_baseCarrier`)**:
For any `T6 : P1BDirectRerootedSixLevel D H5.U k` with `dec : SixLevelTowerDecomp T6.tower` and
collar+`L` shrunk, and any terminal outlet `t : T6.tower.Terminal`, there exist `q ∈ (0, 1/2)` and
`s > 0` such that on the open inner half-collar `{1 - q < ‖z‖ < 1 ∧ ‖w‖ < s}`, the untwisted
outlet chart `T6.Φ ((T6.tower.terminalBoundary t).chart (z, w))` NEVER meets `T6.baseCarrier`! -/
theorem p1bStep3_p181_outlet_openBase_disj_baseCarrier
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol : ∀ i₁ : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    (t : T6.tower.Terminal) :
    ∃ (q s : ℝ), 0 < q ∧ q < 1 / 2 ∧ 0 < s ∧
      ∀ (z w : ℂ), 1 - q < ‖z‖ → ‖z‖ < 1 → ‖w‖ < s →
        T6.Φ ((T6.tower.terminalBoundary t).chart (z, w)) ∉ T6.baseCarrier := by
  classical
  let σ := dec.terminalToSigma t
  let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
  let o := σ.2
  let r₆ := dec.stage6 σ.1
  let C := r₆.surface.sites
  let p₆ : C.sites := o.1.1
  have ho_fac : o.1.2 = .second := by
    cases hf : o.1.2
    · exfalso; have h := o.2; rw [hf] at h; simp [IsFreeFactor] at h
    · rfl
  let g := T6.tower.terminalBoundary t
  have ht_eq : dec.terminalToSigma.symm σ = t := dec.terminalToSigma.symm_apply_apply t
  have hg_eq_h6 : g = (dec.h₆ i₁ i₂ i₃ i₄ i₅ o).attachingBoundary := by
    change T6.tower.terminalBoundary t = _; rw [← ht_eq, dec.terminalBoundary_symm]
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
  let oc : complexTwoSpace → C.ambientSurface × ℂ := C.outletChart p₆.1 .second 1
  have hGerm : g.chart =ᶠ[𝓝ˢ attachingCircle] (r₆.surface.chart ∘ oc) := by
    have h1 : g.chart =ᶠ[𝓝ˢ attachingCircle] (r₆.outletCircle o).chart := by
      rw [hg_eq_h6]; exact ha₆.entry o
    have h2 : (r₆.outletCircle o).chart = r₆.surface.chart ∘ oc := by
      rw [TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq o.1, r₆.freeFactorUntwisted o.1 o.2]
      dsimp only [oc, p₆]; rw [ho_fac]
    rwa [h2] at h1
  have hg_supp_eq : g.support = (r₆.surface.outgoingBoundary (p₆, .second)).support := by
    have h1 : g.support = (r₆.outletCircle o).support := by rw [hg_eq_h6]; exact (ha₆.entry o).framedCircle_image_eq
    rw [h1, TowerStage.outletCircle]; congr 2; exact Prod.ext rfl ho_fac
  -- Step 1: Compact decomposition `T6.tower.support ⊆ K_non_r6 ∪ r₆.support`.
  have : Finite dec.r₁.Outlet := inferInstance
  have : Finite (dec.r₂ i₁).Outlet := inferInstance
  have : Finite (dec.r₃ i₁ i₂).Outlet := inferInstance
  have : Finite (dec.r₄ i₁ i₂ i₃).Outlet := inferInstance
  have : Finite (dec.r₅ i₁ i₂ i₃ i₄).Outlet := inferInstance
  let K_non_r6 : Set complexTwoSpace :=
    (dec.r₁.support ∪ ⋃ j₁ : {x : dec.r₁.Outlet // x ≠ i₁}, (dec.h₁ j₁.1).support) ∪
    ((dec.r₂ i₁).support ∪ ⋃ j₂ : {x : (dec.r₂ i₁).Outlet // x ≠ i₂}, (dec.h₂ i₁ j₂.1).support) ∪
    ((dec.r₃ i₁ i₂).support ∪ ⋃ j₃ : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂ j₃.1).support) ∪
    ((dec.r₄ i₁ i₂ i₃).support ∪ ⋃ j₄ : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂ i₃ j₄.1).support) ∪
    ((dec.r₅ i₁ i₂ i₃ i₄).support ∪ ⋃ j₅ : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂ i₃ i₄ j₅.1).support)
  have hKnon_cpt : IsCompact K_non_r6 :=
    ((((dec.r₁.compact_support.union (isCompact_iUnion fun j : {x : dec.r₁.Outlet // x ≠ i₁} => (dec.h₁ j.1).compact_support)).union
      ((dec.r₂ i₁).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₂ i₁).Outlet // x ≠ i₂} => (dec.h₂ i₁ j.1).compact_support))).union
      ((dec.r₃ i₁ i₂).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₃ i₁ i₂).Outlet // x ≠ i₃} => (dec.h₃ i₁ i₂ j.1).compact_support))).union
      ((dec.r₄ i₁ i₂ i₃).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₄ i₁ i₂ i₃).Outlet // x ≠ i₄} => (dec.h₄ i₁ i₂ i₃ j.1).compact_support))).union
      ((dec.r₅ i₁ i₂ i₃ i₄).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₅ i₁ i₂ i₃ i₄).Outlet // x ≠ i₅} => (dec.h₅ i₁ i₂ i₃ i₄ j.1).compact_support))
  have hTow_cover : T6.tower.support ⊆ K_non_r6 ∪ r₆.support := by
    intro x hx; rw [dec.eq₁] at hx
    rcases hx with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
    · rcases mem_iUnion.mp h1 with ⟨j₁, hj₁⟩
      by_cases e1 : j₁ = i₁
      · subst e1; rw [dec.eq₂] at hj₁; rcases hj₁ with h2 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2)))))
        · rcases mem_iUnion.mp h2 with ⟨j₂, hj₂⟩
          by_cases e2 : j₂ = i₂
          · subst e2; rw [dec.eq₃] at hj₂; rcases hj₂ with h3 | h3
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h3))))
            · rcases mem_iUnion.mp h3 with ⟨j₃, hj₃⟩
              by_cases e3 : j₃ = i₃
              · subst e3; rw [dec.eq₄] at hj₃; rcases hj₃ with h4 | h4
                · exact Or.inl (Or.inl (Or.inr (Or.inl h4)))
                · rcases mem_iUnion.mp h4 with ⟨j₄, hj₄⟩
                  by_cases e4 : j₄ = i₄
                  · subst e4; rw [dec.eq₅] at hj₄; rcases hj₄ with h5 | h5
                    · exact Or.inl (Or.inr (Or.inl h5))
                    · rcases mem_iUnion.mp h5 with ⟨j₅, hj₅⟩
                      by_cases e5 : j₅ = i₅
                      · subst e5; rw [dec.eq₆] at hj₅; rcases hj₅ with h6 | h6
                        · exact Or.inr h6
                        · rcases mem_iUnion.mp h6 with ⟨o', ho'⟩
                          have h1' : x ∈ (dec.h₆ i₁ i₂ i₃ i₄ i₅ o').attachingBoundary.support := by
                            have hl := dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o'; rw [hl] at ho' ⊢; exact ho'
                          rw [(ha₆.entry o').framedCircle_image_eq] at h1'
                          exact Or.inr (r₆.body ((r₆.surface.outgoingBoundary_subset_interior o'.1 h1').1))
                      · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₅, e5⟩, hj₅⟩)))
                  · exact Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₄, e4⟩, hj₄⟩))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₃, e3⟩, hj₃⟩)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₂, e2⟩, hj₂⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁, e1⟩, hj₁⟩))))))
  have hr₆_sub_h1 : r₆.support ⊆ (dec.h₁ i₁).support :=
    (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _).trans
      ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅).trans
        ((dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄).trans
          ((dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃).trans
            (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂))))
  have hr₆_W : r₆.support ⊆ T6.W :=
    (hr₆_sub_h1.trans (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁)).trans
      (subset_union_left.trans T6.base_sub)
  have hSurf_W : r₆.surface.image ⊆ T6.W := r₆.body.trans hr₆_W
  have hSec_sub_int : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ r₆.interiorSupport :=
    r₆.direct (p₆, .second)
  have hg_disj_Knon : Disjoint (r₆.surface.outgoingBoundary (p₆, .second)).support K_non_r6 := by
    have h5 : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport := by
      rw [dec.eq₆]; exact hSec_sub_int.trans (Tower.stageInterior_subset _)
    have h4 : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport := by
      rw [dec.eq₅]; exact h5.trans (p181_child_int_sub_03B ha₅ i₅)
    have h3 : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport := by
      rw [dec.eq₄]; exact h4.trans (p181_child_int_sub_03B ha₄ i₄)
    have h2 : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
      rw [dec.eq₃]; exact h3.trans (p181_child_int_sub_03B ha₃ i₃)
    have h1 : (r₆.surface.outgoingBoundary (p₆, .second)).support ⊆ (dec.h₁ i₁).interiorSupport := by
      rw [dec.eq₂]; exact h2.trans (p181_child_int_sub_03B ha₂ i₂)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_
    · exact Disjoint.union_right ((ha₁.interior_disjoint i₁).mono_left h1)
        (disjoint_iUnion_right.mpr fun j => (ha₁.sibling_interior_disjoint j.2.symm).mono_left h1)
    · exact Disjoint.union_right ((ha₂.interior_disjoint i₂).mono_left h2)
        (disjoint_iUnion_right.mpr fun j => (ha₂.sibling_interior_disjoint j.2.symm).mono_left h2)
    · exact Disjoint.union_right ((ha₃.interior_disjoint i₃).mono_left h3)
        (disjoint_iUnion_right.mpr fun j => (ha₃.sibling_interior_disjoint j.2.symm).mono_left h3)
    · exact Disjoint.union_right ((ha₄.interior_disjoint i₄).mono_left h4)
        (disjoint_iUnion_right.mpr fun j => (ha₄.sibling_interior_disjoint j.2.symm).mono_left h4)
    · exact Disjoint.union_right ((ha₅.interior_disjoint i₅).mono_left h5)
        (disjoint_iUnion_right.mpr fun j => (ha₅.sibling_interior_disjoint j.2.symm).mono_left h5)
  let K_other_caps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p₆.1}), (r₆.cap q).image
  have hKoc_cpt : IsCompact K_other_caps :=
    (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (r₆.cap q).isCompact_image
  let K_far : Set complexTwoSpace := T6.L ∪ K_non_r6 ∪ K_other_caps
  have hKfar_cpt : IsCompact K_far := (T6.compactL.union hKnon_cpt).union hKoc_cpt
  have hSec_disj_L : Disjoint (r₆.surface.outgoingBoundary (p₆, .second)).support T6.L := by
    rw [Set.disjoint_left]; intro x hx hxL
    exact Set.disjoint_left.mp (hCol i₁) (Or.inr ⟨x, hxL, rfl⟩)
      ⟨x, hr₆_sub_h1 (r₆.nostrict (hSec_sub_int hx)), rfl⟩
  have hSec_disj_Kfar : Disjoint (r₆.surface.outgoingBoundary (p₆, .second)).support K_far := by
    refine Disjoint.union_right (Disjoint.union_right hSec_disj_L hg_disj_Knon) ?_
    rw [Set.disjoint_left]; intro x hx hcap
    obtain ⟨q, ⟨hqC, hqne⟩, hxcap⟩ := mem_iUnion₂.mp hcap
    have hxs : x ∈ r₆.surface.image := (r₆.surface.outgoingBoundary_subset_interior (p₆, .second) hx).1
    have hxb : x ∈ (r₆.cap q).attachingBoundary.support := by
      rw [← r₆.contact rfl hqC]; exact ⟨hxs, hxcap⟩
    rw [(r₆.boundaryMatches rfl ⟨q, hqC⟩).framedCircle_image_eq,
      FramedCircle.image_eq_range_circle, r₆.surface.circle_outgoingBoundary] at hxb
    rw [FramedCircle.image_eq_range_circle, r₆.surface.circle_outgoingBoundary] at hx
    obtain ⟨u, rfl⟩ := hx; obtain ⟨v, hv⟩ := hxb
    have hg_eq : C.generatingCircle q .first v = C.generatingCircle p₆.1 .second u :=
      r₆.surface.embeddingOn_parametrization.injOn
        (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hqC .first v)).1
        (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1 hv
    exact hqne (C.torusInclusion_eq hqC p₆.2
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first v)))
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))) hg_eq).1
  have hSec_disj_collar : Disjoint (T6.Φ '' (r₆.surface.outgoingBoundary (p₆, .second)).support)
      (range T6.collar.collarMap) :=
    (hCol i₁).symm.mono (image_mono ((hSec_sub_int.trans r₆.nostrict).trans hr₆_sub_h1)) subset_union_left
  -- Step 2: Tubular neighborhood `O_W` of `C.zeroSection` inside `T6.W` + paired `.first` cap collar!
  obtain ⟨O, hOo, hZero_O, hO_diffeo⟩ := r₆.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  let O_W : Set (C.ambientSurface × ℂ) := O ∩ r₆.surface.chart ⁻¹' T6.W
  have hOW_o : IsOpen O_W := hO_diffeo.cont.isOpen_inter_preimage hOo T6.openW
  let cap := r₆.cap p₆.1
  have hCap_no := surface_of_no_sites (r₆.capsHaveNoSites rfl p₆.1 p₆.2)
  have hCap_img_eq : cap.image = cap.attachingBoundary.chart '' zeroSlice closedUnitDisk := by
    rw [FramedSurface.image_eq, HandleSites.zeroSection, hCap_no.2.2]
    ext y; constructor
    · rintro ⟨⟨_, w⟩, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    · rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact ⟨(cap.sites.planeInclusion z, 0), ⟨⟨z, hz, rfl⟩, rfl⟩, rfl⟩
  have hCap_germ : cap.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
      (r₆.surface.chart ∘ C.outletChart p₆.1 .first (r₆.surface.outletRotation (p₆, .first))) :=
    r₆.boundaryMatches rfl p₆
  have hCap_near : (fun z : complexTwoSpace =>
      cap.attachingBoundary.chart z =
        r₆.surface.chart (C.outletChart p₆.1 .first (r₆.surface.outletRotation (p₆, .first)) z) ∧
      C.outletChart p₆.1 .first (r₆.surface.outletRotation (p₆, .first)) z ∈ O_W) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    obtain ⟨H_f, hHf_o, hAtt_Hf, hHf_d⟩ :=
      (C.outletChart_diffeoOn .first p₆.2 (r₆.surface.smoothTwists p₆.1 p₆.2 .first)).extends_to_open isCompact_attachingCircle
    have hInO : attachingCircle ⊆ H_f ∩ C.outletChart p₆.1 .first (r₆.surface.outletRotation (p₆, .first)) ⁻¹' O_W :=
      fun z hz => ⟨hAtt_Hf hz, hZero_O (C.outletChart_maps .first p₆.2 hz),
        hSurf_W (r₆.surface.image_eq ▸ mem_image_of_mem _ (C.outletChart_maps .first p₆.2 hz))⟩
    have hOpen_f : IsOpen (H_f ∩ C.outletChart p₆.1 .first (r₆.surface.outletRotation (p₆, .first)) ⁻¹' O_W) :=
      hHf_d.cont.isOpen_inter_preimage hHf_o hOW_o
    filter_upwards [hCap_germ, hOpen_f.mem_nhdsSet.mpr hInO] with z hz1 hz2
    exact propext ⟨fun _ => trivial, fun _ => ⟨hz1, hz2.2⟩⟩
  obtain ⟨q_cap, s_cap, hqcap_pos, hqcap_lt, hscap_pos, _, hCap_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hCap_near
  let K_cap_in : Set complexTwoSpace :=
    cap.attachingBoundary.chart '' zeroSlice (Metric.closedBall (0 : ℂ) (1 - q_cap / 2))
  have hKcap_in_cpt : IsCompact K_cap_in := by
    have hcd : ContinuousOn cap.attachingBoundary.chart (zeroSlice closedUnitDisk) := by
      have h1 : cap.attachingBoundary.chart = cap.chart ∘ cap.sites.thickenedBase := rfl
      rw [h1]
      exact cap.diffeoOn.cont.comp (cap.sites.thickenedBase_diffeoOn.cont.mono
        (by rw [hCap_no.2.1])) (by rw [← hCap_no.2.1]; exact cap.sites.thickenedBase_maps)
    refine ((isCompact_closedBall (0 : ℂ) (1 - q_cap / 2)).prod isCompact_singleton).image_of_continuousOn
      (hcd.mono fun z hz => ⟨mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz.1).trans (by linarith)), hz.2⟩)
  have hKcap_in_disj : Disjoint K_cap_in r₆.surface.image := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hx_surf
    have hw0 : w = 0 := hw; subst hw0
    have hz_lt1 : ‖z‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) (by linarith)
    have hmem_cap : cap.attachingBoundary.chart (z, 0) ∈ cap.image :=
      hCap_img_eq ▸ ⟨(z, 0), ⟨mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩, rfl⟩
    have hmem_bdy : cap.attachingBoundary.chart (z, 0) ∈ cap.attachingBoundary.support := by
      rw [← r₆.contact rfl p₆.2]; exact ⟨hx_surf, hmem_cap⟩
    obtain ⟨⟨z', w'⟩, hz', hEq⟩ := hmem_bdy
    rcases attachingCircle_iff.mp hz' with ⟨hz'1, rfl⟩
    have hinj := cap.embeddingOn_parametrization.injOn
      (hCap_no.2.2 ▸ ⟨z, mem_closedBall_zero_iff.mpr hz_lt1.le, rfl⟩)
      (hCap_no.2.2 ▸ ⟨z', mem_closedBall_zero_iff.mpr hz'1.le, rfl⟩) hEq.symm
    have hzz' : z = z' := cap.sites.diffeoOn_planeInclusion.injOn
      (hCap_no.1 ▸ trivial) (hCap_no.1 ▸ trivial) hinj
    linarith [hzz' ▸ hz'1]
  -- Step 3: Single-branch `Re < 0` vs `Re ≥ 0` contradiction on `𝓝ˢ attachingCircle`!
  have hCol_cpt : IsCompact (range T6.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact isCompact_range T6.collar.isEmbedding.continuous
  obtain ⟨U_germ, hUg_o, hAtt_Ug, hUg_eq⟩ := mem_nhdsSet_iff_exists.mp hGerm
  obtain ⟨H_oc, hHoc_o, hAtt_Hoc, hHoc_d⟩ :=
    (C.outletChart_diffeoOn .second p₆.2 (fun _ => SmoothAt.const _ _)).extends_to_open isCompact_attachingCircle
  let W_bad : Set complexTwoSpace := K_far ∪ K_cap_in
  have hWbad_cpt : IsCompact W_bad := hKfar_cpt.union hKcap_in_cpt
  have hPointwise : (fun q : complexTwoSpace =>
      ‖q.1‖ < 1 → T6.Φ (g.chart q) ∉ T6.baseCarrier) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    rw [Filter.EventuallyEq, eventually_nhdsSet_iff_forall]
    rintro _ ⟨u, rfl⟩
    have hoc_at : oc (circleInPlane u) = (C.generatingCircle p₆.1 .second u, 0) :=
      C.outletChart_on_circle .second p₆.1 1 u
    have hsurf_at : r₆.surface.chart (oc (circleInPlane u)) =
        r₆.surface.parametrization (C.generatingCircle p₆.1 .second u) := by
      rw [hoc_at]; rfl
    have hmem_sec : r₆.surface.parametrization (C.generatingCircle p₆.1 .second u) ∈
        (r₆.surface.outgoingBoundary (p₆, .second)).support := by
      rw [FramedCircle.image_eq_range_circle, r₆.surface.circle_outgoingBoundary]; exact ⟨u, rfl⟩
    have hnot_bad : r₆.surface.chart (oc (circleInPlane u)) ∉ W_bad := by
      rw [hsurf_at]; rintro (hf | hc)
      · exact disjoint_left.mp hSec_disj_Kfar hmem_sec hf
      · exact disjoint_left.mp hKcap_in_disj hc (r₆.surface.outgoingBoundary_subset_interior _ hmem_sec).1
    have hnot_col : T6.Φ (r₆.surface.chart (oc (circleInPlane u))) ∉ range T6.collar.collarMap := by
      rw [hsurf_at]; exact disjoint_left.mp hSec_disj_collar (mem_image_of_mem _ hmem_sec)
    have hIn_OW : oc (circleInPlane u) ∈ O_W := by
      rw [hoc_at]
      have hz : (C.generatingCircle p₆.1 .second u, (0 : ℂ)) ∈ C.zeroSection :=
        ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p₆.2 .second u)).1, rfl⟩
      exact ⟨hZero_O hz, hSurf_W (r₆.surface.image_eq ▸ mem_image_of_mem _ hz)⟩
    let U₁ := H_oc ∩ oc ⁻¹' O_W
    have hU₁_o : IsOpen U₁ := hHoc_d.cont.isOpen_inter_preimage hHoc_o hOW_o
    have hu_U₁ : circleInPlane u ∈ U₁ := ⟨hAtt_Hoc (circleInPlane_attachingCircle u), hIn_OW⟩
    have hCont_j : ContinuousOn (r₆.surface.chart ∘ oc) U₁ :=
      (hO_diffeo.cont.mono inter_subset_left).comp (hHoc_d.cont.mono inter_subset_left) (fun _ hz => hz.2)
    have hCont_Φ : ContinuousOn (T6.Φ ∘ r₆.surface.chart ∘ oc) U₁ :=
      T6.smooth.continuousOn.comp hCont_j (fun _ hz => hz.2.2)
    have hNh_U₁ : U₁ ∈ 𝓝 (circleInPlane u) := hU₁_o.mem_nhds hu_U₁
    have hNh_bad : U₁ ∩ (r₆.surface.chart ∘ oc) ⁻¹' W_badᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_j.isOpen_inter_preimage hU₁_o hWbad_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_bad⟩
    have hNh_col : U₁ ∩ (T6.Φ ∘ r₆.surface.chart ∘ oc) ⁻¹' (range T6.collar.collarMap)ᶜ ∈ 𝓝 (circleInPlane u) :=
      (hCont_Φ.isOpen_inter_preimage hU₁_o hCol_cpt.isClosed.isOpen_compl).mem_nhds ⟨hu_U₁, hnot_col⟩
    have hNh_ug : U_germ ∈ 𝓝 (circleInPlane u) := hUg_o.mem_nhds (hAtt_Ug (circleInPlane_attachingCircle u))
    filter_upwards [hNh_U₁, hNh_bad, hNh_col, hNh_ug] with q hqU1 hqBad hqCol hqUg
    refine propext ⟨fun _ => trivial, fun _ hq_lt1 hmem => ?_⟩
    rw [hUg_eq hqUg] at hmem
    rcases hmem with ⟨y, hy_base, hy_eq⟩ | hcol
    · have hy_eq' : y = r₆.surface.chart (oc q) := T6.injective (T6.base_sub hy_base) hqU1.2.2 hy_eq
      subst hy_eq'
      have hnot_Kfar : r₆.surface.chart (oc q) ∉ K_far := fun h => hqBad.2 (Or.inl h)
      have hnot_Kcapin : r₆.surface.chart (oc q) ∉ K_cap_in := fun h => hqBad.2 (Or.inr h)
      have hin_st_or_cap : r₆.surface.chart (oc q) ∈ r₆.surface.image ∨ r₆.surface.chart (oc q) ∈ cap.image := by
        rcases hy_base with hTsupp | hL
        · rcases hTow_cover hTsupp with hNon | hr6
          · exact (hnot_Kfar (Or.inl (Or.inr hNon))).elim
          · rw [r₆.support_eq_caps_union rfl] at hr6
            rcases hr6 with hsf | hc
            · exact Or.inl hsf
            · obtain ⟨q', hq'C, hq'm⟩ := mem_iUnion₂.mp hc
              by_cases hqq : q' = p₆.1
              · subst hqq; exact Or.inr hq'm
              · exact (hnot_Kfar (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq'C, hqq⟩, hq'm⟩))).elim
        · exact (hnot_Kfar (Or.inl (Or.inl hL))).elim
      have hNorm_nonneg : ∃ R : ℝ, 0 ≤ R ∧ (oc q).2 = (R : ℂ) := by
        rcases hin_st_or_cap with hsf | hcap
        · rw [r₆.surface.image_eq] at hsf
          obtain ⟨p₀, hp₀, hp₀_eq⟩ := hsf
          have hEq_p := hO_diffeo.injOn (hZero_O hp₀) hqU1.2.1 hp₀_eq
          exact ⟨0, le_rfl, (congrArg Prod.snd hEq_p).symm.trans hp₀.2⟩
        · rw [hCap_img_eq] at hcap
          obtain ⟨⟨z_c, w_c⟩, ⟨hz_c, hw_c⟩, hzc_eq⟩ := hcap
          have hwc0 : w_c = 0 := hw_c; subst hwc0
          have hzc_gt : 1 - q_cap / 2 < ‖z_c‖ := by
            by_contra hle; push Not at hle
            exact hnot_Kcapin ⟨(z_c, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, hzc_eq⟩
          have hzc_le1 : ‖z_c‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_c
          obtain ⟨hEq_cap, hMem_OW⟩ := (hCap_box (z_c, 0) (by linarith) (by linarith) (by simpa using hscap_pos)).mpr trivial
          rw [hEq_cap] at hzc_eq
          have hEq_p := hO_diffeo.injOn hMem_OW.1 hqU1.2.1 hzc_eq
          have hsnd := congrArg Prod.snd hEq_p
          rw [C.outletChart_base .first p₆.1 _ z_c] at hsnd
          exact ⟨1 - ‖z_c‖, sub_nonneg.mpr hzc_le1, hsnd.symm⟩
      obtain ⟨R, hR0, hR_eq⟩ := hNorm_nonneg
      have hOc_snd : (oc q).2 = toComplex (-(1 - ‖q.1‖)) q.2.im := by
        simp [oc, HandleSites.outletChart, TorusFactor.outletCoordinates, TorusFactor.signedDistance]
      have hRe_eq : -(1 - ‖q.1‖) = R := by
        have := congrArg Complex.re (hOc_snd.symm.trans hR_eq)
        simpa [toComplex_re] using this
      linarith
    · exact hqCol.2 hcol
  obtain ⟨q, s, hq_pos, hq_lt, hs_pos, _, hBox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hPointwise
  exact ⟨q, s, hq_pos, by linarith, hs_pos, fun z w hlo hlt1 hw =>
    ((hBox (z, w) hlo (by linarith) hw).mpr trivial) hlt1⟩

/-- **Untwisted Normal Compression + Literal Open-Base Disjointness (`p1bStep3_p181_outletDisk_compress_openDisjBase`)**:
Compresses any `SwarmLevel4OutletDisk` `F` on `T6` into open `V ⊇ range core` AND upgrades
`open_own` to literal `Disjoint (F'.disc.disc.framing '' OpenD2) T6.baseCarrier` while preserving
`core`, `collar`, `balanced`, `dp_open`, `transverse`, and `no_triple` identically! -/
private lemma p181_outletDisk_squashNormal
    {K_obs : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    {D_o : ambientSelfMap} {U_mod : Set complexTwoSpace}
    (F : SwarmLevel4OutletDisk P.orient K_obs g ψ D_o U_mod)
    {R_w : ℝ} (hRw0 : 0 < R_w) (hRw1 : R_w ≤ 1) :
    ∃ F' : SwarmLevel4OutletDisk P.orient K_obs g ψ D_o U_mod,
      (∀ z : Euc4, F'.disc.disc.extMap z =
        F.disc.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
          complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).2))))) ∧
      (∀ u : Euc2, discCoreMap4D F'.disc.disc u = discCoreMap4D F.disc.disc u) ∧
      range F'.disc.disc.framing ⊆ range F.disc.disc.framing := by
  let sq : Euc2 → Euc2 := fun v => complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm v))
  have hsq_cd : ContDiff ℝ ∞ sq :=
    complexToEuc2CLE_A8.contDiff.comp ((normalSquashMap_ST_contDiff hRw0).comp complexToEuc2CLE_A8.symm.contDiff)
  have hsq_zero : sq 0 = 0 := by
    dsimp only [sq]
    rw [map_zero, normalSquashMap_ST_eq_id hRw0 (by rw [norm_zero]; linarith), map_zero]
  have hsq_id (v : Euc2) (hv : ‖v‖ ≤ R_w / 2) : sq v = v := by
    dsimp only [sq]
    rw [normalSquashMap_ST_eq_id hRw0 (by rw [complexToEuc2CLE_A8_symm_norm]; exact hv),
      complexToEuc2CLE_A8.apply_symm_apply]
  have hsq_norm_le (v : Euc2) (hv : ‖v‖ ≤ 1) : ‖sq v‖ ≤ 1 := by
    dsimp only [sq]
    rw [complexToEuc2CLE_A8_norm, normalSquashMap_ST_norm hRw0 hRw1, complexToEuc2CLE_A8_symm_norm]
    exact (normalSquash_ST_lt_of_le_one hRw0 hRw1 hv).le.trans hRw1
  have hsq_inj : Injective sq :=
    complexToEuc2CLE_A8.injective.comp ((normalSquashMap_ST_injective hRw0 hRw1).comp complexToEuc2CLE_A8.symm.injective)
  have hsq_bij (v : Euc2) : Function.Bijective (fderiv ℝ sq v) := by
    have h1 := ((normalSquashMap_ST_contDiff hRw0).differentiable (by simp) (complexToEuc2CLE_A8.symm v)).hasFDerivAt
    have h2 := (complexToEuc2CLE_A8.hasFDerivAt.comp _ h1).comp v complexToEuc2CLE_A8.symm.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((⇑complexToEuc2CLE_A8 ∘ normalSquashMap_ST R_w) ∘ ⇑complexToEuc2CLE_A8.symm) v)
    rw [h2.fderiv]
    exact complexToEuc2CLE_A8.bijective.comp ((normalSquashMap_ST_bijective_fderiv hRw0 hRw1 _).comp
      complexToEuc2CLE_A8.symm.bijective)
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, sq (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk (hsq_cd.comp euc4SndCLM.contDiff))
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    have hL : HasFDerivAt G (euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ sq (euc4ToEuc2Prod z).2).comp euc4SndCLM))) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z
        (euc4FstCLM.hasFDerivAt.prodMk (((hsq_cd.differentiable (by simp) _).hasFDerivAt).comp z euc4SndCLM.hasFDerivAt))
    rw [hL.fderiv]
    have hbi := hsq_bij (euc4ToEuc2Prod z).2
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · have h1 : ((euc4ToEuc2Prod a).1, fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod a).2) =
          ((euc4ToEuc2Prod b).1, fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod b).2) := by
        have h0 := congrArg euc4ToEuc2Prod hab
        change euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod a).1,
          fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod a).2)) =
          euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod b).1,
          fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod b).2)) at h0
        rwa [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h0
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext (Prod.mk.inj h1).1 (hbi.1 (Prod.mk.inj h1).2))
    · obtain ⟨v, hv⟩ := hbi.2 (euc4ToEuc2Prod y).2
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v), ?_⟩
      change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v))).1,
        fderiv ℝ sq (euc4ToEuc2Prod z).2 (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod y).1, v))).2) = y
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hv, euc2ProdToEuc4_euc4ToEuc2Prod]
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨sq p.2.1, mem_closedBall_zero_iff.mpr (hsq_norm_le p.2.1 (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    simp [G, handleToEuc4, mapH, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E_sq : Euc4 → M := F.disc.disc.extMap ∘ G
  have hEsq_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_sq :=
    F.disc.disc.contMDiff_extMap.comp hG_cd.contMDiff
  have hEsq_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_sq (handleToEuc4 p)) ∘ E_sq) (handleToEuc4 p)) := by
    have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F.disc.disc.extMap (G (handleToEuc4 p))) ∘ F.disc.disc.extMap) (G (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        F.disc.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hF_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) (hG_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F.disc.disc.extMap (G (handleToEuc4 p))) ∘ F.disc.disc.extMap) ∘ G) (handleToEuc4 p))
    rw [hch.fderiv, hG_H]
    exact (F.disc.bij_fderiv (mapH p)).comp (hG_bij (handleToEuc4 p))
  have hEsq_sub : E_sq '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range F.disc.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨mapH p, by change F.disc.disc.framing (mapH p) = F.disc.disc.extMap (G (handleToEuc4 p)); rw [← F.disc.disc.extMap_eq, hG_H]⟩
  have hMapH_bdy : ∀ p : attachingRegion, (mapH p.1) ∈ attachingRegion := fun p => p.2
  have hBdy_inj : Injective (fun p : attachingRegion => E_sq (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : F.b.map ⟨mapH p.1, hMapH_bdy p⟩ = F.b.map ⟨mapH q.1, hMapH_bdy q⟩ := by
      rw [← F.disc.disc.agrees_boundary, ← F.disc.disc.agrees_boundary,
        ← F.disc.disc.extMap_eq, ← F.disc.disc.extMap_eq, ← hG_H, ← hG_H]
      exact hEq
    have h2 := F.b.isEmbedding.injective h1
    have h3 : mapH p.1 = mapH q.1 := congrArg Subtype.val h2
    have hfst : p.1.1 = q.1.1 := by simpa [mapH] using congrArg Prod.fst h3
    have hsnd : p.1.2 = q.1.2 := Subtype.ext (hsq_inj (congrArg (fun x => x.2.1) h3))
    exact Subtype.ext (Prod.ext hfst hsnd)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K_obs :=
    { map := fun p => E_sq (handleToEuc4 p.1)
      isEmbedding := ((hEsq_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (F.disc.disc.disjoint_K.mono_left hEsq_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' E_sq hEsq_cd (fun _ => rfl) (F.disc.disc.disjoint_K.mono_left hEsq_sub) hEsq_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b'.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have h1 : F.disc.disc.framing (mapH p) = F.b.map ⟨mapH q.1, hMapH_bdy q⟩ := by
      rw [← F.disc.disc.agrees_boundary, ← F.disc.disc.extMap_eq, ← F.disc.disc.extMap_eq, ← hG_H, ← hG_H]
      exact hq.symm
    exact disjoint_left.mp F.disc.open_disj_bdy ⟨mapH p, hp, rfl⟩ ⟨⟨mapH q.1, hMapH_bdy q⟩, h1.symm⟩
  let C' : SmoothCap4D b' := ⟨disc', hEsq_bij, hOpen_disj⟩
  have hCore_eq (u : Euc2) : discCoreMap4D C'.disc u = discCoreMap4D F.disc.disc u := by
    change F.disc.disc.extMap (G (euc2ProdToEuc4 (u, 0))) = F.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, hsq_zero]
  obtain ⟨hdp, htr, hnt, hSign⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient F.disc C' (fun u _ => hCore_eq u) F.dp_open F.transverse F.no_triple
  have hCollar' : ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle] (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_w : Set complexTwoSpace := {z | ‖z.2‖ < R_w / 2}
    have hUw_o : IsOpen U_w := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
    have hAtt_Uw : attachingCircle ⊆ U_w := fun z hz => by
      change ‖z.2‖ < R_w / 2; rw [(attachingCircle_iff.mp hz).2, norm_zero]; positivity
    refine F.collar.trans (Filter.eventually_of_mem (hUw_o.mem_nhdsSet.mpr hAtt_Uw) fun z hz => ?_)
    change F.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) = F.disc.disc.extMap (G (complexTwoToEuc4CLE_A8 z))
    congr 1; dsimp only [G]
    rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4,
      hsq_id _ (by rw [complexToEuc2CLE_A8_norm]; exact hz.le)]
  exact ⟨⟨b', C', hdp, htr, hnt, hSign.trans F.balanced, hCollar',
      F.D_diffeo, F.D_germ, F.model_open, F.model_disk⟩,
    fun _ => rfl, hCore_eq,
    fun _ ⟨p, hp⟩ => by subst hp; exact hEsq_sub ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩⟩

theorem p1bStep3_p181_outletDisk_compress_openDisjBase
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (hCol : ∀ i₁ : dec.r₁.Outlet,
      Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    (t : T6.tower.Terminal)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t))
    (hF_open_own : ∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.baseCarrier)
    {V : Set M} (hVo : IsOpen V) (hV : range F.disc.disc.core ⊆ V) :
    ∃ F' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t),
      (∀ u : ClosedD2, F'.disc.disc.core u = F.disc.disc.core u) ∧
      range F'.disc.disc.framing ⊆ V ∧
      Disjoint (F'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) T6.baseCarrier := by
  -- Step 1: Compress full framing into `V`.
  obtain ⟨F₀, hF₀_V, _, _, _, hF₀_core⟩ := p1bStep3_outletDisk_compressNormal_into_open F hVo hV
  -- Step 2: Uniform open-base avoidance radius `(q_b, s_b)` + collar germ box `(q_g, s_g)`.
  obtain ⟨q_b, s_b, hqb0, _, hsb0, hBase_box⟩ :=
    p1bStep3_p181_outlet_openBase_disj_baseCarrier T6 dec hCol t
  have hGerm_near : (fun z : complexTwoSpace =>
      (T6.Φ ∘ (T6.tower.terminalBoundary t).chart) z =
        (F₀.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) z) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [F₀.collar] with z hz; exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q_g, s_g, hqg0, _, hsg0, _, hGerm_box⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hGerm_near
  -- Step 3: Squash normal fibers into `R_w := min 1 (min s_b s_g)`.
  let R_w : ℝ := min 1 (min s_b s_g)
  have hRw0 : 0 < R_w := lt_min zero_lt_one (lt_min hsb0 hsg0)
  have hRw1 : R_w ≤ 1 := min_le_left _ _
  obtain ⟨F₁, hF₁_ext, hF₁_core, hF₁_sub⟩ := p181_outletDisk_squashNormal F₀ hRw0 hRw1
  have hF₁_V : range F₁.disc.disc.framing ⊆ V := hF₁_sub.trans hF₀_V
  -- Step 4: Proper normal thinning into `V_clean := V \ T6.baseCarrier`.
  let V_clean : Set M := V \ T6.baseCarrier
  have hVclean_o : IsOpen V_clean := hVo.sdiff (p1bStep3_t6_baseCarrier_isCompact T6).isClosed
  let r_col : ℝ := max (1 / 2) (1 - min q_b q_g / 2)
  have hrcol_pos : 0 < r_col := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrcol_lt1 : r_col < 1 := max_lt (by norm_num) (by linarith [lt_min hqb0 hqg0])
  have hF₁_core_eq : ∀ u : ClosedD2, F₁.disc.disc.core u = F.disc.disc.core u := fun u => by
    rw [← discCoreMap4D_eq_core F₁.disc.disc u, hF₁_core u.1, discCoreMap4D_eq_core F₀.disc.disc u, hF₀_core u]
  have hCore_V : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → F₁.disc.disc.core u ∈ V_clean := fun u hu => by
    refine ⟨hF₁_V ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩, ?_⟩
    rw [hF₁_core_eq u, ← discCoreMap4D_eq_core F.disc.disc u]
    exact hF_open_own u.1 (mem_ball_zero_iff.mp hu)
  have hCollar_V : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → (p.1 : Euc2) ∈ OpenD2 →
      F₁.disc.disc.framing p ∈ V_clean := fun p hp_ge hp_open => by
    refine ⟨hF₁_V (mem_range_self p), ?_⟩
    let z_c : ℂ := complexToEuc2CLE_A8.symm p.1.1
    let w_c : ℂ := normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm p.2.1)
    have hzc_norm : ‖z_c‖ = ‖(p.1 : Euc2)‖ := complexToEuc2CLE_A8_symm_norm p.1.1
    have hwc_lt : ‖w_c‖ < R_w := by
      rw [normalSquashMap_ST_norm hRw0 hRw1, complexToEuc2CLE_A8_symm_norm]
      exact normalSquash_ST_lt_of_le_one hRw0 hRw1 (mem_closedBall_zero_iff.mp p.2.2)
    have hzc_gt_b : 1 - q_b < ‖z_c‖ := by
      rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_left q_b q_g, hqb0]
    have hzc_gt_g : 1 - q_g < ‖z_c‖ := by
      rw [hzc_norm]; linarith [le_max_right (1 / 2 : ℝ) (1 - min q_b q_g / 2), min_le_right q_b q_g, hqg0]
    have hzc_lt1 : ‖z_c‖ < 1 := by rw [hzc_norm]; exact mem_ball_zero_iff.mp hp_open
    have hEq_pt : F₁.disc.disc.framing p = T6.Φ ((T6.tower.terminalBoundary t).chart (z_c, w_c)) := by
      rw [← F₁.disc.disc.extMap_eq p, hF₁_ext (handleToEuc4 p)]
      have harg : euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
          complexToEuc2CLE_A8 (normalSquashMap_ST R_w (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (handleToEuc4 p)).2))) =
          complexTwoToEuc4CLE_A8 (z_c, w_c) := by
        simp [handleToEuc4, z_c, w_c, complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [harg]
      exact ((hGerm_box (z_c, w_c) hzc_gt_g (by linarith)
        (hwc_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))).mpr trivial).symm
    rw [hEq_pt]
    exact hBase_box z_c w_c hzc_gt_b hzc_lt1 (hwc_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  let L_in : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) r_col ×ˢ {(0 : Euc2)})
  have hLin_cpt : IsCompact L_in :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLin_V : L_in ⊆ F₁.disc.disc.extMap ⁻¹' V_clean := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hnorm : ‖u‖ ≤ r_col := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hnorm.trans hrcol_lt1.le)⟩
    change F₁.disc.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V_clean
    rw [F₁.disc.disc.extMap_eq]
    exact hCore_V a (mem_ball_zero_iff.mpr (hnorm.trans_lt hrcol_lt1))
  obtain ⟨η, hη0, hη_sub⟩ := hLin_cpt.exists_thickening_subset_open
    (hVclean_o.preimage F₁.disc.disc.contMDiff_extMap.continuous) hLin_V
  let ρ : ℝ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C_thin := F₁.disc.thinNormal hρ0 hρ1 hrcol_pos hrcol_lt1
  have hCthin_core : ∀ u : Euc2, discCoreMap4D C_thin.disc u = discCoreMap4D F₁.disc.disc u := fun u => by
    change F₁.disc.disc.extMap (thinNormalMap4D ρ r_col (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  obtain ⟨hdp', htr', hnt', hSign'⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient F₁.disc C_thin (fun u _ => hCthin_core u)
      F₁.dp_open F₁.transverse F₁.no_triple
  have hCollar_thin : (T6.Φ ∘ (T6.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (C_thin.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_out : Set complexTwoSpace := {z | (1 + r_col) / 2 < ‖z.1‖}
    have hUout_o : IsOpen U_out := isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hAtt_Uout : attachingCircle ⊆ U_out := fun z hz => by
      change (1 + r_col) / 2 < ‖z.1‖; rw [(attachingCircle_iff.mp hz).1]; linarith
    refine F₁.collar.trans (Filter.eventually_of_mem (hUout_o.mem_nhdsSet.mpr hAtt_Uout) fun z hz => ?_)
    change F₁.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) =
      F₁.disc.disc.extMap (thinNormalMap4D ρ r_col (complexTwoToEuc4CLE_A8 z))
    congr 1; rw [thinNormalMap4D_eq_id_of_ge hrcol_lt1]
    rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
    exact hz.le
  let F_out : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t) :=
    ⟨F₁.b, C_thin, hdp', htr', hnt', hSign'.trans F₁.balanced, hCollar_thin,
      F₁.D_diffeo, F₁.D_germ, F₁.model_open, F₁.model_disk⟩
  have hOpen_Vclean : F_out.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_clean := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_col
    · change (F₁.disc.thinNormal hρ0 hρ1 hrcol_pos hrcol_lt1).disc.framing p ∈ V_clean
      rw [F₁.disc.thinNormal_framing_of_le hρ0 hρ1 hrcol_pos hrcol_lt1 p hpr]
      apply hη_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      have hρle : ρ ≤ η / 2 := min_le_right _ _
      nlinarith only [h, hρle, hρ0, mem_closedBall_zero_iff.mp p.2.2, hη0]
    · let s : ℝ := thinNormalScale ρ r_col ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCollar_V q (le_of_not_ge hpr) hp
  refine ⟨F_out, fun u => ?_, (F₁.disc.thinNormal_range_subset hρ0 hρ1 hrcol_pos hrcol_lt1).trans hF₁_V,
    Set.disjoint_left.mpr fun _ hx hb => (hOpen_Vclean hx).2 hb⟩
  rw [← discCoreMap4D_eq_core F_out.disc.disc u, hCthin_core u.1, discCoreMap4D_eq_core F₁.disc.disc u, hF₁_core_eq u]

end UntwistedOutletThin

/-! ## Section 3 — Global Transverse General Position for `G₇⁻` (`P181NegIdx`) -/

section GlobalNegGenPos

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p181_lf_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (f i ∩ C).Nonempty}.Finite := by
  have hopen : ∀ x ∈ C, IsOpen (interior (hlf x).choose) := fun _ _ => isOpen_interior
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hC.elim_finite_subcover_image hopen (fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hlf x).choose_spec.1⟩)
  refine (ht_fin.biUnion fun x _ => (hlf x).choose_spec.2).subset ?_
  rintro i ⟨y, hyf, hyC⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyf, interior_subset hyU⟩⟩

private lemma p181_neg_bdyCore_eq {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {t : T6.tower.Terminal}
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t)) :
    F.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ = 1} =
      T6.Φ '' (T6.tower.terminalBoundary t).support := by
  ext y; constructor
  · rintro ⟨u, hu1, rfl⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
    have hp_att : p ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) = F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨p, hp_att, rfl⟩, rfl⟩
    have hp := attachingCircle_iff.mp hp_att
    let u : ClosedD2 := ⟨complexToEuc2CLE_A8 p.1, by rw [mem_closedBall_zero_iff, complexToEuc2CLE_A8_norm, hp.1]⟩
    have hu1 : ‖(u : Euc 2)‖ = 1 := by simp [u, hp.1]
    have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [u, complexTwoToEuc4CLE_A8_apply, handleToEuc4, hp.2]
    have hcol := F.collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) = F.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    rw [hp_euc, F.disc.disc.extMap_eq] at hcol
    exact ⟨u, hu1, hcol.symm⟩

private lemma p181_neg_core_disj_other_bdy (P2 : P1BStep3Prop181Step2Data D H5)
    (G : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (hOpen : ∀ k t, Disjoint ((G k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (P2.T6₂ k).baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (range (G k t).disc.disc.framing) (P2.T6₂ l).baseCarrier)
    {a b : P181NegIdx P2} (hne : a ≠ b) :
    Disjoint (range (G a.1 a.2).disc.disc.core)
      ((P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary b.2.1).support) := by
  have hSb_base : (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary b.2.1).support ⊆ (P2.T6₂ b.1).baseCarrier :=
    (image_mono ((P2.T6₂ b.1).tower.outlet_subset b.2.1 |>.trans subset_union_left)).trans subset_union_left
  by_cases hk : a.1 = b.1
  · rcases a with ⟨k, t₁⟩; rcases b with ⟨l, t₂⟩; dsimp only at hk; subst hk
    have ht : t₁.1 ≠ t₂.1 := fun h => hne (by congr 1; exact Subtype.ext h)
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hSb
    by_cases hu : ‖(u : Euc 2)‖ < 1
    · exact Set.disjoint_left.mp (hOpen k t₁)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩ (hSb_base hSb)
    · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hSa : (G k t₁).disc.disc.core u ∈ (P2.T6₂ k).Φ '' ((P2.T6₂ k).tower.terminalBoundary t₁.1).support := by
        rw [← p181_neg_bdyCore_eq (G k t₁)]; exact ⟨u, hu1, rfl⟩
      rcases hSa with ⟨z₁, hz₁, hEq₁⟩; rcases hSb with ⟨z₂, hz₂, hEq₂⟩
      have hz₁W : z₁ ∈ (P2.T6₂ k).W := (P2.T6₂ k).base_sub (Or.inl ((P2.T6₂ k).tower.outlet_subset t₁.1 hz₁))
      have hz₂W : z₂ ∈ (P2.T6₂ k).W := (P2.T6₂ k).base_sub (Or.inl ((P2.T6₂ k).tower.outlet_subset t₂.1 hz₂))
      have hzEq := (P2.T6₂ k).injective hz₁W hz₂W (hEq₁.trans hEq₂.symm)
      exact Set.disjoint_left.mp
        (p1bStep3_terminalBoundary_pw (P2.T6₂ k).admissible (P2.T6₂ k).levels (P2.T6₂ k).uncapped_nonempty ht)
        hz₁ (hzEq ▸ hz₂)
  · exact (hFor a.1 a.2 b.1 hk).mono (G a.1 a.2).disc.disc.range_core_subset hSb_base

private structure P181NegGPState (P2 : P1BStep3Prop181Step2Data D H5)
    (G : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (R ρ : P181NegIdx P2 → ℝ)
    (hρ0 : ∀ a, 0 < ρ a) (hρ1 : ∀ a, ρ a ≤ 1)
    (enum : P181NegIdx P2 → ℕ) (n : ℕ) where
  disc : ∀ a : P181NegIdx P2, CInfFramedDisc (G a.1 a.2).b
  sub : ∀ a, range (disc a).framing ⊆ range (G a.1 a.2).disc.disc.framing
  thin_sub : ∀ a, range (p1bStep3_thinDisc (disc a) (hρ0 a) (hρ1 a)).framing ⊆
    range (p1bStep3_thinDisc (G a.1 a.2).disc.disc (hρ0 a) (hρ1 a)).framing
  openB_sub : ∀ a, (disc a).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
    (G a.1 a.2).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}
  ext_eq : ∀ a (u v : Euc 2), R a ≤ ‖u‖ →
    (disc a).extMap (euc2ProdToEuc4 (u, v)) = (G a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (u, v))
  bij : ∀ a (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((disc a).extMap (handleToEuc4 p)) ∘ (disc a).extMap) (handleToEuc4 p))
  self_central : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y → ‖x.1‖ < R a ∧ ‖y.1‖ < R a
  self_tr : ∀ a (x y : ClosedD2), x ≠ y → (disc a).core x = (disc a).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc a)) x.1 y.1 ≠ 0
  balanced : ∀ a, discSelfInterSignSum P.orient (disc a) = 0
  self_no3 : ∀ a (x₁ x₂ x₃ : ClosedD2), x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ →
    (disc a).core x₁ = (disc a).core x₂ → (disc a).core x₁ ≠ (disc a).core x₃
  pair_tr : ∀ a b, enum a < n → enum b < n → a ≠ b → ∀ x y : ClosedD2,
    (disc a).core x = (disc b).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (disc a)) (discCoreMap4D (disc b)) x.1 y.1 ≠ 0
  no_triple : ∀ a b c (x y z : ClosedD2),
    enum a < n → enum b < n → enum c < n →
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (disc a).core x = (disc b).core y → (disc a).core x ≠ (disc c).core z
  init_ge : ∀ a, n ≤ enum a → disc a = (G a.1 a.2).disc.disc

set_option maxHeartbeats 2400000 in
/-- **Global Countably Infinite Locally Finite `G₇⁻` General Position (`p1bStep3_p181_neg_global_transverse`)**:
Perturbs a compressed `(-)`-side cap family `G` inside each cap's open framing interior to achieve
global self/pairwise transversality, finite intersections, and zero triple points across ALL
`P181NegIdx P2`, while keeping every framing inside `range (G a).framing` and every open framing
inside `(G a).framing '' OpenD2`! -/
theorem p1bStep3_p181_neg_global_transverse
    (P2 : P1BStep3Prop181Step2Data D H5)
    (G : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (hOpen : ∀ k t, Disjoint ((G k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (P2.T6₂ k).baseCarrier)
    (hFor : ∀ k t l, k ≠ l → Disjoint (range (G k t).disc.disc.framing) (P2.T6₂ l).baseCarrier)
    (hlf : LocallyFinite (fun a : P181NegIdx P2 => range (G a.1 a.2).disc.disc.framing)) :
    ∃ G_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1),
      (∀ k t, range (G_gp k t).disc.disc.framing ⊆ range (G k t).disc.disc.framing) ∧
      (∀ k t, (G_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        (G k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      (∀ (a b : P181NegIdx P2) (x y : ClosedD2),
        (a, x) ≠ (b, y) → (G_gp a.1 a.2).disc.disc.core x = (G_gp b.1 b.2).disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (G_gp a.1 a.2).disc.disc)
          (discCoreMap4D (G_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0 ∧
        IsManifoldTransverseAt 4
          (discCoreMap4D (G_gp a.1 a.2).disc.disc)
          (discCoreMap4D (G_gp b.1 b.2).disc.disc) x.1 y.1) ∧
      (∀ (a b : P181NegIdx P2),
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
          (G_gp a.1 a.2).disc.disc.core p.1 = (G_gp b.1 b.2).disc.disc.core p.2}.Finite) ∧
      (∀ (a b c : P181NegIdx P2) (x y z : ClosedD2),
        (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
        (G_gp a.1 a.2).disc.disc.core x = (G_gp b.1 b.2).disc.disc.core y →
        (G_gp a.1 a.2).disc.disc.core x ≠ (G_gp c.1 c.2).disc.disc.core z) := by
  classical
  let α := P181NegIdx P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : Countable (Σ k : OG.κ, (P2.T6₂ k).tower.Terminal) := p1bStep3_t6_terminals_countable P2.T6₂
  have : Countable α :=
    Function.Injective.countable (f := fun a : α => (⟨a.1, a.2.1⟩ : Σ k : OG.κ, (P2.T6₂ k).tower.Terminal))
      (by rintro ⟨k₁, ⟨t₁, _⟩⟩ ⟨k₂, ⟨t₂, _⟩⟩ h; cases h; rfl)
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat α
  let D₀ (a : α) : CInfFramedDisc (G a.1 a.2).b := (G a.1 a.2).disc.disc
  let S_bdy (a : α) : Set M := (P2.T6₂ a.1).Φ '' ((P2.T6₂ a.1).tower.terminalBoundary a.2.1).support
  have hS_cpt (a : α) : IsCompact (S_bdy a) :=
    ((P2.T6₂ a.1).tower.terminalBoundary a.2.1).isCompact_image.image_of_continuousOn
      ((P2.T6₂ a.1).smooth.continuousOn.mono
        (((P2.T6₂ a.1).tower.outlet_subset a.2.1).trans (subset_union_left.trans (P2.T6₂ a.1).base_sub)))
  have hSelf_sign (a : α) (x y : ClosedD2) (hne : x ≠ y) (hEq : (D₀ a).core x = (D₀ a).core y) :
      manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a)) (discCoreMap4D (D₀ a)) x.1 y.1 ≠ 0 := by
    have htr := (G a.1 a.2).transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
      (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])).mpr htr
  have hSelf_fin (a : α) : (fab2DP (D₀ a)).Finite :=
    (p1bStep3_collar_stability_self P.orient (D₀ a) (G a.1 a.2).disc.bij_fderiv
      (fun x y hne hEq => (G a.1 a.2).dp_open x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]))
      (hSelf_sign a)).1
  -- Step 1: Isolate self-dp and outer core annulus.
  have hR_ex : ∀ a : α, ∃ Ra : ℝ, 1 / 2 < Ra ∧ Ra < 1 ∧
      (∀ x y : ClosedD2, x ≠ y → (D₀ a).core x = (D₀ a).core y → ‖x.1‖ < Ra ∧ ‖y.1‖ < Ra) ∧
      (∀ b : α, b ≠ a → Disjoint ((D₀ a).core '' {x : ClosedD2 | Ra ≤ ‖(x : Euc 2)‖}) (range (D₀ b).core)) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p181_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let B_a : Set ClosedD2 :=
      (Prod.fst '' fab2DP (D₀ a)) ∪ (⋃ b ∈ N_a, (D₀ a).core ⁻¹' range (D₀ b).core)
    have hBa_cpt : IsCompact B_a :=
      ((hSelf_fin a).image Prod.fst).isClosed.union
        (hNa_fin.isClosed_biUnion fun b _ => (isCompact_range (D₀ b).core.continuous).isClosed.preimage (D₀ a).core.continuous) |>.isCompact
    have hBa_lt1 : ∀ x ∈ B_a, ‖x.1‖ < 1 := fun x hx => by
      rcases hx with ⟨p, hp, rfl⟩ | hxN
      · exact ((G a.1 a.2).dp_open p.1.1 p.1.2 p.2.1 p.2.2 (fun h => hp.1 (Subtype.ext h))
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2)).1
      · rcases mem_iUnion₂.mp hxN with ⟨b, hbN, y, hyEq⟩
        by_contra hge
        have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
        have hxSa : (D₀ a).core x ∈ S_bdy a := by dsimp only [S_bdy]; rw [← p181_neg_bdyCore_eq (G a.1 a.2)]; exact ⟨x, h1, rfl⟩
        exact Set.disjoint_left.mp (p181_neg_core_disj_other_bdy P2 G hOpen hFor hbN.1) ⟨y, hyEq⟩ hxSa
    have hr_ex : ∃ rm : ℝ, 1 / 2 ≤ rm ∧ rm < 1 ∧ ∀ x ∈ B_a, ‖x.1‖ ≤ rm := by
      by_cases hne : B_a.Nonempty
      · obtain ⟨xm, hxm, hmax⟩ := hBa_cpt.exists_isMaxOn hne continuous_subtype_val.norm.continuousOn
        exact ⟨max (1 / 2) ‖xm.1‖, le_max_left _ _, max_lt (by norm_num) (hBa_lt1 xm hxm),
          fun x hx => (hmax hx).trans (le_max_right _ _)⟩
      · exact ⟨1 / 2, le_rfl, by norm_num, fun x hx => False.elim (hne ⟨x, hx⟩)⟩
    obtain ⟨rm, hrm_ge, hrm_lt1, hrm_le⟩ := hr_ex
    refine ⟨(1 + rm) / 2, by linarith, by linarith, ?_, ?_⟩
    · intro x y hne hEq
      have hx : ‖x.1‖ ≤ rm := hrm_le x (Or.inl ⟨(x, y), ⟨hne, hEq⟩, rfl⟩)
      have hy : ‖y.1‖ ≤ rm := hrm_le y (Or.inl ⟨(y, x), ⟨hne.symm, hEq.symm⟩, rfl⟩)
      exact ⟨by linarith, by linarith⟩
    · intro b hba
      rw [Set.disjoint_left]; rintro _ ⟨x, hxR, rfl⟩ ⟨y, hyEq⟩
      have hbN : b ∈ N_a := ⟨hba, ⟨(D₀ a).core x, (D₀ b).range_core_subset ⟨y, hyEq⟩, (D₀ a).range_core_subset ⟨x, rfl⟩⟩⟩
      have hx_le : ‖x.1‖ ≤ rm := hrm_le x (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, y, hyEq⟩))
      change (1 + rm) / 2 ≤ ‖x.1‖ at hxR; linarith
  choose R hR_gt hR_lt hR_self hR_core_disj using hR_ex
  -- Step 2: Two-stage normal thinning `0 < ρ a ≤ ρ₁ a ≤ 1`.
  have hρ₁_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (h1 : ρ ≤ 1),
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing) (S_bdy b)) ∧
      (∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinDisc (D₀ a) h0 h1).framing)
        ((D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc 2)‖})) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p181_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let Z_a : Set M := (⋃ b ∈ N_a, S_bdy b) ∪
      (⋃ b ∈ N_a, (D₀ b).core '' {x : ClosedD2 | R b ≤ ‖(x : Euc 2)‖})
    have hZa_cl : IsClosed Z_a :=
      (hNa_fin.isClosed_biUnion fun b _ => (hS_cpt b).isClosed).union
        (hNa_fin.isClosed_biUnion fun b _ =>
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image (D₀ b).core.continuous).isClosed)
    have hcore_disj : ∀ x : ClosedD2, (D₀ a).extMap (euc2ProdToEuc4 (x.1, 0)) ∉ Z_a := fun x hxZ => by
      change (D₀ a).extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ Z_a at hxZ
      rw [(D₀ a).extMap_eq] at hxZ
      rcases hxZ with h1 | h2
      · rcases mem_iUnion₂.mp h1 with ⟨b, hbN, hSb⟩
        exact Set.disjoint_left.mp (p181_neg_core_disj_other_bdy P2 G hOpen hFor hbN.1.symm) ⟨x, rfl⟩ hSb
      · rcases mem_iUnion₂.mp h2 with ⟨b, hbN, hRb⟩
        exact Set.disjoint_left.mp (hR_core_disj b a hbN.1.symm) hRb ⟨x, rfl⟩
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : ClosedD2 × Euc 2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hZa_cl hcore_disj
    let ρ : ℝ := min 1 (η / 2)
    have hρ0 : 0 < ρ := lt_min one_pos (half_pos hη_pos)
    have hρ1 : ρ ≤ 1 := min_le_left _ _
    have hAvoid_Za : Disjoint (range (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing) Z_a := by
      rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
      have hv_lt : ‖ρ • p.2.1‖ < η := by
        rw [norm_smul, Real.norm_of_nonneg hρ0.le]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, min_le_right (1 : ℝ) (η / 2), norm_nonneg p.2.1]
      have hEq : (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).framing p = (D₀ a).extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
        rw [← (p1bStep3_thinDisc (D₀ a) hρ0 hρ1).extMap_eq p]
        change (D₀ a).extMap (scaleV4D ρ (handleToEuc4 p)) = _
        simp [scaleV4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq] at hZ; exact hη_spec p.1 (ρ • p.2.1) hv_lt hZ
    refine ⟨ρ, hρ0, hρ1, fun b hba => ?_, fun b hba => ?_⟩
    · rw [Set.disjoint_left]; intro y hy hySb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        dsimp only [S_bdy] at hySb; rw [← p181_neg_bdyCore_eq (G b.1 b.2)] at hySb
        rcases hySb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inl (mem_iUnion₂.mpr ⟨b, hbN, hySb⟩))
    · rw [Set.disjoint_left]; intro y hy hyRb
      have hbN : b ∈ N_a := by
        refine ⟨hba, ⟨y, ?_, p1bStep3_thinDisc_range_subset (D₀ a) hρ0 hρ1 hy⟩⟩
        rcases hyRb with ⟨u, _, rfl⟩; exact (D₀ b).range_core_subset ⟨u, rfl⟩
      exact Set.disjoint_left.mp hAvoid_Za hy (Or.inr (mem_iUnion₂.mpr ⟨b, hbN, hyRb⟩))
  choose ρ₁ hρ₁0 hρ₁1 hρ₁_bdy hρ₁_outer using hρ₁_ex
  have hρ_ex : ∀ a : α, ∃ ρ : ℝ, ∃ (h0 : 0 < ρ) (hle : ρ ≤ ρ₁ a),
      ∀ b : α, b ≠ a → Disjoint (range (p1bStep3_thinBoundary (G a.1 a.2).b h0 (hle.trans (hρ₁1 a))).map)
        (range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing) := by
    intro a
    let N_a : Set α := {b : α | b ≠ a ∧ (range (D₀ b).framing ∩ range (D₀ a).framing).Nonempty}
    have hNa_fin : N_a.Finite :=
      (p181_lf_inter_compact hlf (isCompact_range (D₀ a).framing.continuous)).subset (fun _ hb => hb.2)
    let W_a : Set M := ⋃ b ∈ N_a, range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing
    have hWa_cl : IsClosed W_a :=
      hNa_fin.isClosed_biUnion fun b _ => (isCompact_range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing.continuous).isClosed
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    have hdisj0 : ∀ u : BoundaryS1, (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) ∉ W_a := fun u huW => by
      have hu_eq : (D₀ a).extMap (euc2ProdToEuc4 (u.1, 0)) = (D₀ a).core (boundaryS1ToD2 u) :=
        (D₀ a).extMap_eq (boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hu_eq] at huW
      have huSa : (D₀ a).core (boundaryS1ToD2 u) ∈ S_bdy a := by
        dsimp only [S_bdy]; rw [← p181_neg_bdyCore_eq (G a.1 a.2)]
        exact ⟨boundaryS1ToD2 u, mem_sphere_zero_iff_norm.mp u.2, rfl⟩
      rcases mem_iUnion₂.mp huW with ⟨b, hbN, hmem⟩
      exact Set.disjoint_left.mp (hρ₁_bdy b a hbN.1.symm) hmem huSa
    obtain ⟨η, hη_pos, hη_spec⟩ := p1bStep3_compact_avoid_closed
      (F := fun zv : BoundaryS1 × Euc 2 => (D₀ a).extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
      ((D₀ a).contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hWa_cl hdisj0
    let ρ : ℝ := min (ρ₁ a) (η / 2)
    have hρ0 : 0 < ρ := lt_min (hρ₁0 a) (half_pos hη_pos)
    have hρ_le : ρ ≤ ρ₁ a := min_le_left _ _
    refine ⟨ρ, hρ0, hρ_le, fun b hba => ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hmem
    have hbN : b ∈ N_a := ⟨hba, ⟨_, p1bStep3_thinDisc_range_subset (D₀ b) (hρ₁0 b) (hρ₁1 b) hmem,
      by change (G a.1 a.2).b.map _ ∈ _; rw [← (D₀ a).agrees_boundary]; exact mem_range_self _⟩⟩
    have hEq : (p1bStep3_thinBoundary (G a.1 a.2).b hρ0 (hρ_le.trans (hρ₁1 a))).map p =
        (D₀ a).extMap (euc2ProdToEuc4 (p.1.1.1, ρ • p.1.2.1)) := by
      change (G a.1 a.2).b.map _ = _; rw [← (D₀ a).agrees_boundary, ← (D₀ a).extMap_eq]; rfl
    rw [hEq] at hmem
    have hv_lt : ‖ρ • p.1.2.1‖ < η := by
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, min_le_right (ρ₁ a) (η / 2), norm_nonneg p.1.2.1]
    exact hη_spec ⟨p.1.1.1, p.2⟩ (ρ • p.1.2.1) hv_lt (mem_iUnion₂.mpr ⟨b, hbN, hmem⟩)
  choose ρ hρ0 hρ_le_ρ₁ hρ_bdy_disj using hρ_ex
  have hρ1 (a : α) : ρ a ≤ 1 := (hρ_le_ρ₁ a).trans (hρ₁1 a)
  have hThin_sub_ρ₁ (a : α) : range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing ⊆
      range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
    rintro _ ⟨p, rfl⟩
    let v' : ClosedD2 := ⟨(ρ a / ρ₁ a) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (hρ0 a).le (hρ₁0 a).le)]
      have hdiv : ρ a / ρ₁ a ≤ 1 := (div_le_one (hρ₁0 a)).mpr (hρ_le_ρ₁ a)
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    refine ⟨(p.1, v'), ?_⟩
    change (D₀ a).framing (p.1, ⟨ρ₁ a • ((ρ a / ρ₁ a) • p.2.1), _⟩) = (D₀ a).framing (p.1, ⟨ρ a • p.2.1, _⟩)
    congr 2; exact Subtype.ext (by dsimp only; rw [smul_smul, mul_div_cancel₀ _ (hρ₁0 a).ne'])
  have hPairCentral : ∀ {a b : α}, a ≠ b → ∀ (Da : CInfFramedDisc (G a.1 a.2).b)
      (Db : CInfFramedDisc (G b.1 b.2).b),
      range (p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).framing ⊆
        range (p1bStep3_thinDisc (D₀ a) (hρ0 a) (hρ1 a)).framing →
      range (p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).framing ⊆
        range (p1bStep3_thinDisc (D₀ b) (hρ0 b) (hρ1 b)).framing →
      (∀ u v, R a ≤ ‖u‖ → Da.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a).extMap (euc2ProdToEuc4 (u, v))) →
      (∀ u v, R b ≤ ‖u‖ → Db.extMap (euc2ProdToEuc4 (u, v)) = (D₀ b).extMap (euc2ProdToEuc4 (u, v))) →
      ∀ x y : ClosedD2, Da.core x = Db.core y → ‖x.1‖ < R a ∧ ‖y.1‖ < R b := by
    intro a b hab Da Db hthinA hthinB hextA hextB x y hEq
    constructor
    · by_contra hge; push Not at hge
      have hx0 : Da.core x = (D₀ a).core x := by
        change Da.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ a).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Da.extMap_eq, ← (D₀ a).extMap_eq]; exact hextA x.1 0 hge
      have hy_mem : Db.core y ∈ range (p1bStep3_thinDisc (D₀ b) (hρ₁0 b) (hρ₁1 b)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Db (hρ0 b) (hρ1 b)]
        exact hThin_sub_ρ₁ b (hthinB ((p1bStep3_thinDisc Db (hρ0 b) (hρ1 b)).range_core_subset ⟨y, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer b a hab) hy_mem ⟨x, hge, hx0.symm.trans hEq⟩
    · by_contra hge; push Not at hge
      have hy0 : Db.core y = (D₀ b).core y := by
        change Db.framing (y, ⟨0, mem_closedBall_self zero_le_one⟩) =
          (D₀ b).framing (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [← Db.extMap_eq, ← (D₀ b).extMap_eq]; exact hextB y.1 0 hge
      have hx_mem : Da.core x ∈ range (p1bStep3_thinDisc (D₀ a) (hρ₁0 a) (hρ₁1 a)).framing := by
        rw [← p1bStep3_thinDisc_core_eq Da (hρ0 a) (hρ1 a)]
        exact hThin_sub_ρ₁ a (hthinA ((p1bStep3_thinDisc Da (hρ0 a) (hρ1 a)).range_core_subset ⟨x, rfl⟩))
      exact Set.disjoint_left.mp (hρ₁_outer a b hab.symm) hx_mem ⟨y, hge, hy0.symm.trans hEq.symm⟩
  -- Step 3: Deterministic `Nat.rec` step preserving all earlier `enum a < n`.
  let st₀ : P181NegGPState P2 G R ρ hρ0 hρ1 enum 0 := {
    disc := D₀, sub := fun _ => Subset.rfl, thin_sub := fun _ => Subset.rfl, openB_sub := fun _ => Subset.rfl,
    ext_eq := fun _ _ _ _ => rfl, bij := fun a => (G a.1 a.2).disc.bij_fderiv,
    self_central := hR_self, self_tr := hSelf_sign,
    balanced := fun a => (G a.1 a.2).balanced,
    self_no3 := fun a x₁ x₂ x₃ h12 h13 h23 hEq12 hEq13 => by
      rcases (G a.1 a.2).no_triple x₁.1 x₁.2 x₂.1 x₂.2 x₃.1 x₃.2
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core])
        (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core]) with h | h | h
      · exact h12 (Subtype.ext h)
      · exact h13 (Subtype.ext h)
      · exact h23 (Subtype.ext h),
    pair_tr := fun _ _ ha => absurd ha (Nat.not_lt_zero _),
    no_triple := fun _ _ _ _ _ _ ha => absurd ha (Nat.not_lt_zero _),
    init_ge := fun _ _ => rfl }
  have hStepEx : ∀ (n : ℕ) (st : P181NegGPState P2 G R ρ hρ0 hρ1 enum n),
      ∃ st' : P181NegGPState P2 G R ρ hρ0 hρ1 enum (n + 1), ∀ a, enum a < n → st'.disc a = st.disc a := by
    intro n st
    by_cases hex : ∃ a : α, enum a = n
    · obtain ⟨a₀, ha₀⟩ := hex
      let NE : Set α := {b : α | enum b < n ∧ (range (D₀ b).framing ∩ range (D₀ a₀).framing).Nonempty}
      have hNE_fin : NE.Finite :=
        (p181_lf_inter_compact hlf (isCompact_range (D₀ a₀).framing.continuous)).subset (fun _ hb => hb.2)
      let : Fintype NE := hNE_fin.fintype
      let mE : ℕ := Fintype.card NE
      let eE : Fin mE ≃ NE := (Fintype.equivFin NE).symm
      have hNE_ne (j : Fin mE) : (eE j).1 ≠ a₀ := fun h => ne_of_lt (eE j).2.1 (by rw [h, ha₀])
      let E_orig (j : Fin mE) : CInfFramedDisc (G (eE j).1.1 (eE j).1.2).b := st.disc (eE j).1
      let E_thin (j : Fin mE) := p1bStep3_thinDisc (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)
      let D_a₀_thin := p1bStep3_thinDisc (D₀ a₀) (hρ0 a₀) (hρ1 a₀)
      have hE_self_fin (j : Fin mE) : (fab2DP (E_orig j)).Finite :=
        (p1bStep3_collar_stability_self P.orient (E_orig j) (st.bij (eE j).1)
          (fun x y hne hEq => ⟨(st.self_central _ x y hne hEq).1.trans (hR_lt _),
            (st.self_central _ x y hne hEq).2.trans (hR_lt _)⟩)
          (st.self_tr (eE j).1)).1
      have hE_pair_fin (j₁ j₂ : Fin mE) (hne : j₁ ≠ j₂) :
          {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2}.Finite := by
        have hab : (eE j₁).1 ≠ (eE j₂).1 := fun h => hne (eE.injective (Subtype.ext h))
        exact (p1bStep3_collar_stability_disc P.orient (E_orig j₁) (st.bij (eE j₁).1) (E_orig j₂)
          (fun x y hEq =>
            have h := hPairCentral hab _ _ (st.thin_sub _) (st.thin_sub _) (st.ext_eq _) (st.ext_eq _) x y hEq
            ⟨h.1.trans (hR_lt _), h.2.trans (hR_lt _)⟩)
          (st.pair_tr _ _ (eE j₁).2.1 (eE j₂).2.1 hab)).1
      let Z_avoid : Set M :=
        (⋃ j : Fin mE, (fun p : ClosedD2 × ClosedD2 => (E_orig j).core p.1) '' fab2DP (E_orig j)) ∪
        (⋃ (j₁ : Fin mE) (j₂ : Fin mE) (_ : j₁ ≠ j₂),
          (fun p : ClosedD2 × ClosedD2 => (E_orig j₁).core p.1) ''
            {p : ClosedD2 × ClosedD2 | (E_orig j₁).core p.1 = (E_orig j₂).core p.2})
      have hZ_fin : Z_avoid.Finite :=
        (Set.finite_iUnion fun j => (hE_self_fin j).image _).union
          (Set.finite_iUnion fun j₁ => Set.finite_iUnion fun j₂ => Set.finite_iUnion fun hne =>
            (hE_pair_fin j₁ j₂ hne).image _)
      have hZ_central : ∀ x : ClosedD2, D_a₀_thin.core x ∈ Z_avoid → ‖x.1‖ < R a₀ := fun x hxZ => by
        rw [p1bStep3_thinDisc_core_eq] at hxZ
        rcases hxZ with h1 | h2
        · rcases mem_iUnion.mp h1 with ⟨j, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
        · rcases mem_iUnion.mp h2 with ⟨j₁, h2⟩
          rcases mem_iUnion.mp h2 with ⟨j₂, h2⟩
          rcases mem_iUnion.mp h2 with ⟨_, p, _, hpEq⟩
          exact (hPairCentral (hNE_ne j₁).symm (D₀ a₀) (E_orig j₁) Subset.rfl (st.thin_sub _)
            (fun _ _ _ => rfl) (st.ext_eq _) x p.1 hpEq.symm).1
      obtain ⟨r₀, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, _,
          hD_tsh_selfC, hD_tsh_EC, _, hD_tsh_Z, ⟨e1_self, he1_self⟩, _, hD_tsh_E_tr⟩ :=
        swarmW09B_disc_make_transverse_to_discs_and_avoid_collar P.orient
          (K_S := (∅ : Set M)) (mS := 0) Fin.elim0 E_thin hZ_fin D_a₀_thin
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (fun l => l.elim0)
          (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G a₀.1 a₀.2).disc.bij_fderiv)
          (fun x y hne hEq => hR_self a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun j x y hEq => by
            rw [p1bStep3_thinDisc_core_eq, p1bStep3_thinDisc_core_eq] at hEq
            have h := hPairCentral (hNE_ne j).symm (D₀ a₀) (E_orig j) Subset.rfl (st.thin_sub _)
              (fun _ _ _ => rfl) (st.ext_eq _) x y hEq
            exact ⟨h.1, h.2.trans (hR_lt _)⟩)
          (fun j => (hρ_bdy_disj (eE j).1 a₀ (hNE_ne j).symm).symm.mono_left (hThin_sub_ρ₁ a₀))
          hZ_central isClosed_empty (fun _ _ h => h)
          (fun x y hne hEq => by
            rw [p1bStep3_thinDisc_discCoreMap4D_eq]
            exact hSelf_sign a₀ x y hne (by rwa [p1bStep3_thinDisc_core_eq] at hEq))
          (fun l => l.elim0) zero_lt_one
      let φ' : Euc 2 → Euc 2 := fun u => ρ a₀ • φ u
      have hφ'_cd : ContDiff ℝ ∞ φ' := hφ_cd.const_smul (ρ a₀)
      have hφ'_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ' u = 0 := fun u hu => by simp [φ', hφ_supp u hu]
      have hφ'_bd : ∀ u : Euc 2, ‖φ' u‖ ≤ 1 / 4 := fun u => by
        dsimp only [φ']; rw [norm_smul, Real.norm_of_nonneg (hρ0 a₀).le]
        nlinarith [hφ_bd u, hρ1 a₀, norm_nonneg (φ u)]
      let D₁ : CInfFramedDisc (G a₀.1 a₀.2).b :=
        collarShearDisc (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd
          (G a₀.1 a₀.2).disc.bij_fderiv
      let D_tsh := collarShearDisc D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
        (p1bStep3_thinDisc_bij_fderiv (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G a₀.1 a₀.2).disc.bij_fderiv)
      obtain ⟨_, hD₁_thin_fr, hD₁_core_eq, hD₁_map_eq⟩ :=
        p1bStep3_thinDisc_collarShear_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀) (G a₀.1 a₀.2).disc.bij_fderiv
          hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd
      have hD₁_sub : range D₁.framing ⊆ range (D₀ a₀).framing :=
        collarShearDisc_range_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_thin_sub : range (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing := by
        rw [hD₁_thin_fr]
        exact collarShearDisc_range_subset D_a₀_thin hr₀_pos hr₀_lt (hR_lt a₀).le φ hφ_cd hφ_supp hφ_bd _
      have hD₁_openB : D₁.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
        collarShearDisc_openBase_subset (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _
      have hD₁_ext : ∀ u v : Euc 2, R a₀ ≤ ‖u‖ →
          D₁.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) := fun _ _ hu =>
        collarShearDisc_extMap_eq_of_norm_ge (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd _ hu
      have hD₁_bij := collarShearDisc_bijective_fderiv (D₀ a₀) hr₀_pos hr₀_lt (hR_lt a₀).le φ' hφ'_cd hφ'_supp hφ'_bd
        (G a₀.1 a₀.2).disc.bij_fderiv
      have hD₁_selfC : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < R a₀ :=
        fun x y hne hEq => hD_tsh_selfC x y hne (by rwa [← hD₁_core_eq])
      have hD₁_EC : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y → ‖x.1‖ < R a₀ ∧ ‖y.1‖ < 1 :=
        fun j x y hEq => hD_tsh_EC j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      have hD₁_avoid_bdyE : ∀ (j : Fin mE) (p : StandardHandle) (y : BoundaryS1),
          (p1bStep3_thinDisc D₁ (hρ0 a₀) (hρ1 a₀)).framing p ≠ (E_orig j).core (boundaryS1ToD2 y) := by
        intro j p y hEq
        have hy_orig : (E_orig j).core (boundaryS1ToD2 y) = (D₀ (eE j).1).core (boundaryS1ToD2 y) := by
          change (E_orig j).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩) =
            (D₀ (eE j).1).framing (boundaryS1ToD2 y, ⟨0, mem_closedBall_self zero_le_one⟩)
          rw [← (E_orig j).extMap_eq, ← (D₀ (eE j).1).extMap_eq]
          exact st.ext_eq (eE j).1 y.1 0 (by rw [mem_sphere_zero_iff_norm.mp y.2]; exact (hR_lt _).le)
        have hy_Sb : (E_orig j).core (boundaryS1ToD2 y) ∈ S_bdy (eE j).1 := by
          dsimp only [S_bdy]; rw [hy_orig, ← p181_neg_bdyCore_eq (G (eE j).1.1 (eE j).1.2)]
          exact ⟨boundaryS1ToD2 y, mem_sphere_zero_iff_norm.mp y.2, rfl⟩
        exact Set.disjoint_left.mp (hρ₁_bdy a₀ (eE j).1 (hNE_ne j))
          (hThin_sub_ρ₁ a₀ (hD₁_thin_sub ⟨p, rfl⟩)) (hEq ▸ hy_Sb)
      have hD₁_Z : Disjoint (range D₁.core) Z_avoid := by rw [hD₁_core_eq]; exact hD_tsh_Z
      let e1_self' : fab2DP (D₀ a₀) ≃ fab2DP D₁ :=
        (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ (D₀ a₀).core p.1 = (D₀ a₀).core p.2) ↔
            (p.1 ≠ p.2 ∧ D_a₀_thin.core p.1 = D_a₀_thin.core p.2)
          dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]).trans
        (e1_self.trans (Equiv.subtypeEquivRight fun p => by
          change (p.1 ≠ p.2 ∧ D_tsh.core p.1 = D_tsh.core p.2) ↔ (p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2)
          rw [hD₁_core_eq]))
      have he1_self' : ∀ p : fab2DP (D₀ a₀),
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) (e1_self' p).1.1.1 (e1_self' p).1.2.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ a₀)) (discCoreMap4D (D₀ a₀)) p.1.1.1 p.1.2.1 := fun p => by
        dsimp only [e1_self', Equiv.trans_apply, Equiv.subtypeEquivRight_apply]
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (D₀ a₀) (hρ0 a₀) (hρ1 a₀)]
        exact he1_self ⟨p.1, p.2.1, by dsimp only [D_a₀_thin]; rw [p1bStep3_thinDisc_core_eq]; exact p.2.2⟩
      have hD₁_self_tr : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₁ := ⟨(x, y), hne, hEq⟩
        have h := he1_self' (e1_self'.symm q)
        rw [e1_self'.apply_symm_apply q] at h; rw [h]
        exact hSelf_sign a₀ _ _ (e1_self'.symm q).2.1 (e1_self'.symm q).2.2
      have hD₁_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₁.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        rw [hD₁_map_eq, ← p1bStep3_thinDisc_discCoreMap4D_eq (E_orig j) (hρ0 (eE j).1) (hρ1 (eE j).1)]
        exact hD_tsh_E_tr j x y (by rw [← hD₁_core_eq, p1bStep3_thinDisc_core_eq]; exact hEq)
      obtain ⟨D₂, hD₂_sub, hD₂_thin_sub, _, hD₂_openB, hD₂_ext, hD₂_bij, hD₂_selfC, _, hD₂_Z,
          ⟨e2_self, he2_self⟩, hD₂_E_eq, hD₂_no3, hD₂_noE⟩ :=
        p1bStep3_eliminate_bad_self_dp_extMap P.orient E_orig hZ_fin D₁
          (by linarith [hR_gt a₀]) (hR_lt a₀).le (hρ0 a₀) (hρ1 a₀)
          hD₁_bij hD₁_selfC hD₁_EC hD₁_avoid_bdyE hD₁_Z hD₁_self_tr hD₁_E_tr
      have hD₂_self_tr : ∀ x y : ClosedD2, x ≠ y → D₂.core x = D₂.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D D₂) x.1 y.1 ≠ 0 := fun x y hne hEq => by
        let q : fab2DP D₂ := ⟨(x, y), hne, hEq⟩
        have h := he2_self (e2_self.symm q)
        rw [e2_self.apply_symm_apply q] at h; rw [h]
        exact hD₁_self_tr _ _ (e2_self.symm q).2.1 (e2_self.symm q).2.2
      have hD₂_self_fin : (fab2DP D₂).Finite :=
        (p1bStep3_collar_stability_self P.orient D₂ hD₂_bij
          (fun x y hne hEq => ⟨(hD₂_selfC x y hne hEq).1.trans (hR_lt a₀), (hD₂_selfC x y hne hEq).2.trans (hR_lt a₀)⟩)
          hD₂_self_tr).1
      have hD₂_bal : discSelfInterSignSum P.orient D₂ = 0 := by
        have hbal := fab2_selfInterSignSum_eq_of_engine_equiv P.orient (hSelf_fin a₀) hD₂_self_fin
          (e1_self'.trans e2_self) (fun p => (he2_self (e1_self' p)).trans (he1_self' p))
        rw [← hbal]; exact (G a₀.1 a₀.2).balanced
      have hD₂_E_tr : ∀ (j : Fin mE) (x y : ClosedD2), D₂.core x = (E_orig j).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D₂) (discCoreMap4D (E_orig j)) x.1 y.1 ≠ 0 := fun j x y hEq => by
        obtain ⟨e2, he2⟩ := hD₂_E_eq j
        let q : {p : ClosedD2 × ClosedD2 | D₂.core p.1 = (E_orig j).core p.2} := ⟨(x, y), hEq⟩
        have h := he2 (e2.symm q)
        rw [e2.apply_symm_apply q] at h; rw [h]
        exact hD₁_E_tr j _ _ (e2.symm q).2
      let disc' : ∀ a : α, CInfFramedDisc (G a.1 a.2).b :=
        fun a => if h : a = a₀ then h.symm ▸ D₂ else st.disc a
      have hda₀ : disc' a₀ = D₂ := by simp only [disc', ↓reduceDIte]
      have hdne (a : α) (hne : a ≠ a₀) : disc' a = st.disc a := by simp only [disc', hne, ↓reduceDIte]
      have hD₂_sub₀ : range D₂.framing ⊆ range (D₀ a₀).framing := hD₂_sub.trans hD₁_sub
      have hD₂_thin₀ : range (p1bStep3_thinDisc D₂ (hρ0 a₀) (hρ1 a₀)).framing ⊆ range D_a₀_thin.framing :=
        hD₂_thin_sub.trans hD₁_thin_sub
      have hD₂_openB₀ : D₂.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
          (D₀ a₀).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := hD₂_openB.trans hD₁_openB
      have hD₂_ext₀ : ∀ u v : Euc 2, R a₀ ≤ ‖u‖ →
          D₂.extMap (euc2ProdToEuc4 (u, v)) = (D₀ a₀).extMap (euc2ProdToEuc4 (u, v)) :=
        fun u v hu => (hD₂_ext u v hu).trans (hD₁_ext u v hu)
      have hHit_in_NE : ∀ b : α, enum b < n → ∀ x y : ClosedD2, D₂.core x = (st.disc b).core y → b ∈ NE := by
        intro b hb x y hEq
        exact ⟨hb, ⟨D₂.core x, st.sub b ((st.disc b).range_core_subset ⟨y, hEq.symm⟩),
          hD₂_sub₀ (D₂.range_core_subset ⟨x, rfl⟩)⟩⟩
      refine ⟨{
        disc := disc',
        sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_sub₀
          · rw [hdne a h]; exact st.sub a,
        thin_sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_thin₀
          · rw [hdne a h]; exact st.thin_sub a,
        openB_sub := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_openB₀
          · rw [hdne a h]; exact st.openB_sub a,
        ext_eq := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_ext₀
          · rw [hdne a h]; exact st.ext_eq a,
        bij := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_bij
          · rw [hdne a h]; exact st.bij a,
        self_central := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_selfC
          · rw [hdne a h]; exact st.self_central a,
        self_tr := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_self_tr
          · rw [hdne a h]; exact st.self_tr a,
        balanced := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_bal
          · rw [hdne a h]; exact st.balanced a,
        self_no3 := fun a => by
          by_cases h : a = a₀
          · subst a; rw [hda₀]; exact hD₂_no3
          · rw [hdne a h]; exact st.self_no3 a,
        pair_tr := fun a b ha hb hab x y hEq => by
          by_cases ha' : a = a₀
          · subst a
            have hb_lt : enum b < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hab.symm (henum_inj (h.trans ha₀.symm)))
            rw [hda₀, hdne b hab.symm] at hEq ⊢
            let j : Fin mE := eE.symm ⟨b, hHit_in_NE b hb_lt x y hEq⟩
            have hj : (eE j).1 = b := by simp [j]
            have htr := hD₂_E_tr j x y (by dsimp [E_orig]; rwa [hj])
            dsimp [E_orig] at htr; rwa [hj] at htr
          · by_cases hb' : b = a₀
            · subst b
              have ha_lt : enum a < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (henum_inj (h.trans ha₀.symm)))
              rw [hdne a ha', hda₀] at hEq ⊢
              let j : Fin mE := eE.symm ⟨a, hHit_in_NE a ha_lt y x hEq.symm⟩
              have hj : (eE j).1 = a := by simp [j]
              have htr := hD₂_E_tr j y x (by dsimp [E_orig]; rw [hj]; exact hEq.symm)
              dsimp [E_orig] at htr; rw [hj] at htr
              rw [manifoldTransverseSign4D_symm P.orient (discCoreMap4D D₂) (discCoreMap4D (st.disc a)) y.1 x.1
                (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm)]
              exact htr
            · have ha_lt : enum a < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (fun h => ha' (henum_inj (h.trans ha₀.symm)))
              have hb_lt : enum b < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (fun h => hb' (henum_inj (h.trans ha₀.symm)))
              rw [hdne a ha', hdne b hb'] at hEq ⊢
              exact st.pair_tr a b ha_lt hb_lt hab x y hEq,
        no_triple := fun a b c x y z ha hb hc h12 h13 h23 hEq12 hEq13 => by
          have hlt_of_ne : ∀ d, enum d < n + 1 → d ≠ a₀ → enum d < n := fun d hd hne =>
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hd) (fun h => hne (henum_inj (h.trans ha₀.symm)))
          have hNo2_1 : ∀ (x₁ x₂ : ClosedD2) (d : α) (w : ClosedD2), x₁ ≠ x₂ → d ≠ a₀ → enum d < n →
              D₂.core x₁ = D₂.core x₂ → D₂.core x₁ ≠ (st.disc d).core w := fun x₁ x₂ d w hx _ hd hE12 hEd => by
            let j : Fin mE := eE.symm ⟨d, hHit_in_NE d hd x₁ w hEd⟩
            have hj : (eE j).1 = d := by simp [j]
            exact hD₂_noE j x₁ x₂ w hx hE12 (by dsimp [E_orig]; rwa [hj])
          have hNo1_2 : ∀ (x₁ : ClosedD2) (d₁ d₂ : α) (w₁ w₂ : ClosedD2),
              d₁ ≠ a₀ → d₂ ≠ a₀ → enum d₁ < n → enum d₂ < n → (d₁, w₁) ≠ (d₂, w₂) →
              D₂.core x₁ = (st.disc d₁).core w₁ → D₂.core x₁ ≠ (st.disc d₂).core w₂ := by
            intro x₁ d₁ d₂ w₁ w₂ _ _ hd1 hd2 hne12 hE1 hE2
            let j₁ : Fin mE := eE.symm ⟨d₁, hHit_in_NE d₁ hd1 x₁ w₁ hE1⟩
            let j₂ : Fin mE := eE.symm ⟨d₂, hHit_in_NE d₂ hd2 x₁ w₂ hE2⟩
            have hj₁ : (eE j₁).1 = d₁ := by simp [j₁]
            have hj₂ : (eE j₂).1 = d₂ := by simp [j₂]
            have hmemZ : D₂.core x₁ ∈ Z_avoid := by
              by_cases hj : j₁ = j₂
              · have hd_eq : d₁ = d₂ := hj₁.symm.trans (hj ▸ hj₂); subst hd_eq
                have hw_ne : w₁ ≠ w₂ := fun h => hne12 (by rw [h])
                refine Or.inl (mem_iUnion.mpr ⟨j₁, (w₁, w₂), ⟨hw_ne, ?_⟩, ?_⟩)
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm.trans hE2
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm
              · refine Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨j₂, mem_iUnion.mpr ⟨hj, (w₁, w₂), ?_, ?_⟩⟩⟩)
                · dsimp [E_orig]; rw [hj₁, hj₂]; exact hE1.symm.trans hE2
                · dsimp [E_orig]; rw [hj₁]; exact hE1.symm
            exact Set.disjoint_left.mp hD₂_Z ⟨x₁, rfl⟩ hmemZ
          by_cases ha' : a = a₀
          · subst a; rw [hda₀] at hEq12 hEq13
            by_cases hb' : b = a₀
            · subst b; rw [hda₀] at hEq12
              have hxy : x ≠ y := fun h => h12 (by rw [h])
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hD₂_no3 x y z hxy (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
              · rw [hdne c hc'] at hEq13
                exact hNo2_1 x y c z hxy hc' (hlt_of_ne c hc hc') hEq12 hEq13
            · rw [hdne b hb'] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo2_1 x z b y (fun h => h13 (by rw [h])) hb' (hlt_of_ne b hb hb') hEq13 hEq12
              · rw [hdne c hc'] at hEq13
                exact hNo1_2 x b c y z hb' hc' (hlt_of_ne b hb hb') (hlt_of_ne c hc hc') h23 hEq12 hEq13
          · rw [hdne a ha'] at hEq12 hEq13
            by_cases hb' : b = a₀
            · subst b; rw [hda₀] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo2_1 y z a x (fun h => h23 (by rw [h])) ha' (hlt_of_ne a ha ha')
                  (hEq12.symm.trans hEq13) hEq12.symm
              · rw [hdne c hc'] at hEq13
                exact hNo1_2 y a c x z ha' hc' (hlt_of_ne a ha ha') (hlt_of_ne c hc hc') h13 hEq12.symm
                  (hEq12.symm.trans hEq13)
            · rw [hdne b hb'] at hEq12
              by_cases hc' : c = a₀
              · subst c; rw [hda₀] at hEq13
                exact hNo1_2 z a b x y ha' hb' (hlt_of_ne a ha ha') (hlt_of_ne b hb hb') h12 hEq13.symm
                  (hEq13.symm.trans hEq12)
              · rw [hdne c hc'] at hEq13
                exact st.no_triple a b c x y z (hlt_of_ne a ha ha') (hlt_of_ne b hb hb') (hlt_of_ne c hc hc')
                  h12 h13 h23 hEq12 hEq13,
        init_ge := fun a ha => by
          have hne : a ≠ a₀ := fun h => by subst h; omega
          rw [hdne a hne]; exact st.init_ge a (Nat.le_of_succ_le ha) },
        fun a ha => hdne a (fun h => by subst h; omega)⟩
    · have hne_n : ∀ a : α, enum a ≠ n := fun a h => hex ⟨a, h⟩
      refine ⟨{
        disc := st.disc, sub := st.sub, thin_sub := st.thin_sub, openB_sub := st.openB_sub,
        ext_eq := st.ext_eq, bij := st.bij, self_central := st.self_central, self_tr := st.self_tr,
        balanced := st.balanced, self_no3 := st.self_no3,
        pair_tr := fun a b ha hb => st.pair_tr a b
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (hne_n a))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (hne_n b)),
        no_triple := fun a b c x y z ha hb hc => st.no_triple a b c x y z
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (hne_n a))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb) (hne_n b))
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) (hne_n c)),
        init_ge := fun a ha => st.init_ge a (Nat.le_of_succ_le ha) }, fun _ _ => rfl⟩
  let step : ∀ n, P181NegGPState P2 G R ρ hρ0 hρ1 enum n → P181NegGPState P2 G R ρ hρ0 hρ1 enum (n + 1) :=
    fun n st => (hStepEx n st).choose
  have hstep_fix : ∀ n st a, enum a < n → (step n st).disc a = st.disc a :=
    fun n st => (hStepEx n st).choose_spec
  let S : ∀ n, P181NegGPState P2 G R ρ hρ0 hρ1 enum n := Nat.rec st₀ step
  have hStab : ∀ m n a, enum a < n → n ≤ m → (S m).disc a = (S n).disc a := by
    intro m n a han hnm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · exact (hstep_fix m (S m) a (lt_of_lt_of_le han (Nat.le_of_lt_succ hlt))).trans (ih (Nat.le_of_lt_succ hlt))
  let D_fin (a : α) : CInfFramedDisc (G a.1 a.2).b := (S (enum a + 1)).disc a
  have hD_fin_eq (N : ℕ) (a : α) (ha : enum a < N) : D_fin a = (S N).disc a :=
    (hStab N (enum a + 1) a (Nat.lt_succ_self _) ha).symm
  let G_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1) :=
    fun k t =>
      let a : α := ⟨k, t⟩
      let st := S (enum a + 1)
      { b := (G k t).b
        disc := {
          disc := D_fin a
          bij_fderiv := st.bij a
          open_disj_bdy := (G k t).disc.open_disj_bdy.mono_left (st.openB_sub a) }
        dp_open := fun u hu v hv hne hEq => by
          have h := st.self_central a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
          exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt a)⟩
        transverse := fun u hu v hv hne hEq =>
          (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
            (st.self_tr a ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
              (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]))
        no_triple := fun u hu v hv w hw h12 h13 => by
          by_contra hnot; push Not at hnot
          exact st.self_no3 a ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
            (fun h => hnot.1 (congrArg Subtype.val h))
            (fun h => hnot.2.1 (congrArg Subtype.val h))
            (fun h => hnot.2.2 (congrArg Subtype.val h))
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
            (by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core])
        balanced := st.balanced a
        collar := (G k t).collar.trans
          (p1bStep3_collar_of_extMap_eq_norm_ge (hR_lt a) (st.ext_eq a)).symm
        D_diffeo := (G k t).D_diffeo
        D_germ := (G k t).D_germ
        model_open := (G k t).model_open
        model_disk := (G k t).model_disk }
  have hGlobal_tr : ∀ (a b : α) (x y : ClosedD2), (a, x) ≠ (b, y) →
      (D_fin a).core x = (D_fin b).core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (D_fin a)) (discCoreMap4D (D_fin b)) x.1 y.1 ≠ 0 ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (D_fin a)) (discCoreMap4D (D_fin b)) x.1 y.1 := by
    intro a b x y hne hEq
    let N := max (enum a) (enum b) + 1
    have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
    have hbN : enum b < N := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq ⊢
    have hxy_lt : ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
      by_cases hab : a = b
      · subst hab
        have h := (S N).self_central a x y (fun h => hne (by rw [h])) hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt a)⟩
      · have h := hPairCentral hab _ _ ((S N).thin_sub a) ((S N).thin_sub b)
          ((S N).ext_eq a) ((S N).ext_eq b) x y hEq
        exact ⟨h.1.trans (hR_lt a), h.2.trans (hR_lt b)⟩
    have hsgn : manifoldTransverseSign4D P.orient (discCoreMap4D ((S N).disc a)) (discCoreMap4D ((S N).disc b)) x.1 y.1 ≠ 0 := by
      by_cases hab : a = b
      · subst hab; exact (S N).self_tr a x y (fun h => hne (by rw [h])) hEq
      · exact (S N).pair_tr a b haN hbN hab x y hEq
    have hEq_map : discCoreMap4D ((S N).disc a) x.1 = discCoreMap4D ((S N).disc b) y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact ⟨hxy_lt.1, hxy_lt.2, hsgn, (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mp hsgn⟩
  refine ⟨G_gp,
    fun k t => (S (enum ⟨k, t⟩ + 1)).sub ⟨k, t⟩,
    fun k t => (S (enum ⟨k, t⟩ + 1)).openB_sub ⟨k, t⟩,
    fun a b x y hne hEq => hGlobal_tr a b x y hne hEq,
    fun a b => by
      by_cases hab : a = b
      · subst hab
        have hfin := (p1bStep3_collar_stability_self P.orient (D_fin a) ((S (enum a + 1)).bij a)
          (fun x y hne hEq => ⟨(hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).1,
            (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.1⟩)
          (fun x y hne hEq => (hGlobal_tr a a x y (fun h => hne (by simpa using h)) hEq).2.2.1)).1
        exact hfin.subset fun p hp => ⟨fun h => hp.1 (by rw [h]), hp.2⟩
      · have hfin := (p1bStep3_collar_stability_disc P.orient (D_fin a) ((S (enum a + 1)).bij a) (D_fin b)
          (fun x y hEq => ⟨(hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).1,
            (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.1⟩)
          (fun x y hEq => (hGlobal_tr a b x y (fun h => hab (congrArg Prod.fst h)) hEq).2.2.1)).1
        exact hfin.subset fun p hp => hp.2,
    fun a b c x y z h12 h13 h23 hEq12 => by
      let N := max (enum a) (max (enum b) (enum c)) + 1
      have haN : enum a < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hbN : enum b < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_right _ _))
      have hcN : enum c < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_right _ _))
      change (D_fin a).core x = (D_fin b).core y at hEq12
      change (D_fin a).core x ≠ (D_fin c).core z
      rw [hD_fin_eq N a haN, hD_fin_eq N b hbN] at hEq12
      rw [hD_fin_eq N a haN, hD_fin_eq N c hcN]
      exact (S N).no_triple a b c x y z haN hbN hcN h12 h13 h23 hEq12⟩

end GlobalNegGenPos

/-! ## Section 4 — Master Setup: Shrunk `Σ₇⁺`, Global Transverse `G₇⁻`, Private Rooms `Ω_pkg`, and Slot Counts -/

section MasterSetup

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Set of ordered colliding `(-)`-cap pairs `(a, b)` with `enum a < enum b` whose target `b` owns handle `h`. -/
def p181HandleCollidingPairs (P2 : P1BStep3Prop181Step2Data D H5)
    (G_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (enum : P181NegIdx P2 → ℕ) (h : P181HandleIdx P2) :
    Set (P181NegIdx P2 × P181NegIdx P2) :=
  {p | p181NegHandleOf P2 p.2 = h ∧ enum p.1 < enum p.2 ∧
    (range (G_gp p.1.1 p.1.2).disc.disc.core ∩ range (G_gp p.2.1 p.2.2).disc.disc.core).Nonempty}

set_option maxHeartbeats 2400000 in
/-- **Master Setup for Prop. 18.1 Step 3 (`p1bStep3_p181_prepare_negGenPos_and_handleRooms`)**:
From `P2 : P1BStep3Prop181Step2Data D H5`, constructs:
1. Boundary-normal-shrunk `(+)`-side height-2 gropes `G7_pos_sh`,
2. Globally transverse, balanced, triple-point-free `(-)`-side caps `G7_neg_gp` inside `B_{12, 40}`,
3. Globally pairwise-disjoint open handle rooms `Ω_pkg h ⊆ B_{3, 10}(anchor h.1)` containing both
   `p1bStep3_uniDual_dualCoreCompact P2 h` and all `(G7_pos_sh ...).grope.carrier` on `h`, while
   avoiding `OG.obstacleWExt`, foreign `baseCarrier`, `p181OtherMinusH2 P2 h`, and ALL `G7_neg_gp.core`,
4. An injective enumeration `enum : P181NegIdx P2 → ℕ` and exact finite slot counts `M_h h` with
   equivalences `ePair h : p181HandleCollidingPairs P2 G7_neg_gp enum h ≃ Fin (M_h h)`. -/
theorem p1bStep3_p181_prepare_negGenPos_and_handleRooms
    (P2 : P1BStep3Prop181Step2Data D H5) :
    ∃ (G7_pos_sh : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
        P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ)
      (G7_neg_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
      (Ω_pkg : P181HandleIdx P2 → Set M)
      (enum : P181NegIdx P2 → ℕ)
      (M_h : P181HandleIdx P2 → ℕ)
      (_ : ∀ h, p181HandleCollidingPairs P2 G7_neg_gp enum h ≃ Fin (M_h h)),
      -- `G7_pos_sh` properties:
      (∀ k, Pairwise fun t₁ t₂ => Disjoint (G7_pos_sh k t₁).grope.carrier (G7_pos_sh k t₂).grope.carrier) ∧
      (∀ k l, k ≠ l → ∀ t₁ t₂, Disjoint (G7_pos_sh k t₁).grope.carrier (G7_pos_sh l t₂).grope.carrier) ∧
      (∀ k t, Disjoint ((G7_pos_sh k t).grope.carrier \ range (G7_pos_sh k t).b.map) (P2.T6₂ k).baseCarrier) ∧
      (∀ h t, (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t)).grope.carrier ⊆ Ω_pkg h) ∧
      -- `G7_neg_gp` properties:
      (∀ k t (u : Euc2), ‖u‖ < 1 →
        (G7_neg_gp k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (G7_neg_gp k t).disc.disc.core) (P2.T6₂ l).baseCarrier) ∧
      (∀ k t, Disjoint (range (G7_neg_gp k t).disc.disc.core) OG.obstacleWExt) ∧
      (∀ k t, range (G7_neg_gp k t).disc.disc.core ⊆ p181MixedRoom (P2.T6₂ k) 12 40) ∧
      (∀ (a b : P181NegIdx P2) (x y : ClosedD2),
        (a, x) ≠ (b, y) → (G7_neg_gp a.1 a.2).disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
        ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc)
          (discCoreMap4D (G7_neg_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0 ∧
        IsManifoldTransverseAt 4
          (discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc)
          (discCoreMap4D (G7_neg_gp b.1 b.2).disc.disc) x.1 y.1) ∧
      (∀ (a b : P181NegIdx P2),
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
          (G7_neg_gp a.1 a.2).disc.disc.core p.1 = (G7_neg_gp b.1 b.2).disc.disc.core p.2}.Finite) ∧
      (∀ (a b c : P181NegIdx P2) (x y z : ClosedD2),
        (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
        (G7_neg_gp a.1 a.2).disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
        (G7_neg_gp a.1 a.2).disc.disc.core x ≠ (G7_neg_gp c.1 c.2).disc.disc.core z) ∧
      -- `Ω_pkg` properties:
      (∀ h, IsOpen (Ω_pkg h)) ∧
      (∀ h, Disjoint (Ω_pkg h) OG.obstacleWExt) ∧
      Pairwise (fun h₁ h₂ : P181HandleIdx P2 => Disjoint (Ω_pkg h₁) (Ω_pkg h₂)) ∧
      (∀ h, Ω_pkg h ⊆ p181MixedRoom (P2.T6₂ h.1) 3 10) ∧
      (∀ h m, m ≠ h.1 → Disjoint (Ω_pkg h) (P2.T6₂ m).baseCarrier) ∧
      (∀ h, Disjoint (Ω_pkg h) (p181OtherMinusH2 P2 h)) ∧
      (∀ (h : P181HandleIdx P2) (a : P181NegIdx P2), Disjoint (Ω_pkg h) (range (G7_neg_gp a.1 a.2).disc.disc.core)) ∧
      (∀ h, p1bStep3_uniDual_dualCoreCompact P2 h ⊆ Ω_pkg h) ∧
      -- Enumeration injectivity:
      Function.Injective enum := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Obtain baseline pairwise-disjoint open handle rooms `R_dual` from compiled `03B1`!
  obtain ⟨R_dual⟩ := p1bStep3_uniDual_half2_dualRooms P2
  -- Verify `T6.Φ '' g.support ⊆ p1bStep3_uniDual_dualCoreCompact P2 (s(k, t))` for every `(+)`-terminal `(k, t)`:
  have hPos_g_sub_core : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
      (P2.T6₂ k).Φ '' ((P2.T6₂ k).tower.terminalBoundary t.1).support ⊆
        p1bStep3_uniDual_dualCoreCompact P2 (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := by
    intro k t
    let T6 := P2.T6₂ k; let dec := P2.dec₂ k
    let σ := dec.terminalToSigma t.1
    let i₁ := σ.1.1; let i₂d := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
    let o := σ.2; let r₆ := dec.stage6 σ.1
    have ht_eq : dec.terminalToSigma.symm σ = t.1 := dec.terminalToSigma.symm_apply_apply t.1
    have hg_eq : T6.tower.terminalBoundary t.1 = (dec.h₆ i₁ i₂d i₃ i₄ i₅ o).attachingBoundary := by
      rw [← ht_eq, dec.terminalBoundary_symm]
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
    have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂d i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ ha₅.sub i₅
    have hg_h2 : (T6.tower.terminalBoundary t.1).support ⊆ (dec.h₂ i₁ i₂d).support := by
      rw [hg_eq, (ha₆.entry o).framedCircle_image_eq]
      have hr6 : (r₆.outletCircle o).support ⊆ r₆.support :=
        fun _ hx => r₆.body (r₆.surface.outgoingBoundary_subset_interior o.1 hx).1
      exact hr6.trans ((dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _).trans
        ((dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.child_subset _ i₅).trans
          ((dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄).trans
            (dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃))))
    refine image_mono ?_
    have hinv : p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d) = i₂d :=
      p1bStep3_uniDual_dualStage2Outlet_invol dec i₂d
    change (T6.tower.terminalBoundary t.1).support ⊆
      _ ∪ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d))).support ∪ _
    rw [hinv]
    exact hg_h2.trans (subset_union_right.trans subset_union_left)
  -- Step 2: Shrink boundary normal of every `P2.G7_pos₂ k t` into `R_dual.U_dual s \ p181OtherMinusH2 P2 s`!
  have hPos_sh_ex : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
      let s := p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t
      ∃ G' : P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ,
        range G'.b.map ⊆ R_dual.U_dual s \ p181OtherMinusH2 P2 s ∧
        G'.grope.carrier ⊆ (P2.G7_pos₂ k t).grope.carrier ∧
        G'.grope.carrier \ range G'.b.map ⊆ (P2.G7_pos₂ k t).grope.carrier \ range (P2.G7_pos₂ k t).b.map := by
    intro k t s
    obtain ⟨G', hb_sub, _, _, _, hcar_sub, hopen_sub, _⟩ :=
      p1bStep3_p181_grope2_shrinkBdyNormal P.orient (P2.G7_pos₂ k t)
        ((R_dual.U_dual_open s).sdiff (p181OtherMinusH2_isClosed P2 s))
        (fun y hy => ⟨R_dual.U_dual_core s (hPos_g_sub_core k t hy),
          Set.disjoint_right.mp (p181OtherMinusH2_disj_dualCore P2 s) (hPos_g_sub_core k t hy)⟩)
    exact ⟨G', hb_sub, hcar_sub, hopen_sub⟩
  choose G7_pos_sh hGsh_bdy hGsh_car hGsh_open using hPos_sh_ex
  have hGsh_pw_same : ∀ k, Pairwise fun t₁ t₂ =>
      Disjoint (G7_pos_sh k t₁).grope.carrier (G7_pos_sh k t₂).grope.carrier :=
    fun k _ _ hne => (P2.G7_pos_pw_same k hne).mono (hGsh_car k _) (hGsh_car k _)
  have hGsh_pw_cross : ∀ k l, k ≠ l → ∀ t₁ t₂,
      Disjoint (G7_pos_sh k t₁).grope.carrier (G7_pos_sh l t₂).grope.carrier :=
    fun k l hne t₁ t₂ => (P2.G7_pos_pw_cross k l hne t₁ t₂).mono (hGsh_car k t₁) (hGsh_car l t₂)
  have hGsh_open_own : ∀ k t,
      Disjoint ((G7_pos_sh k t).grope.carrier \ range (G7_pos_sh k t).b.map) (P2.T6₂ k).baseCarrier :=
    fun k t => (P2.G7_pos_open_own k t).mono_left (hGsh_open k t)
  -- Step 3: Compact handle cores `K_handle_core h` (globally pairwise disjoint, locally finite, inside `B_{3, 10}`)!
  let K_handle_core (h : P181HandleIdx P2) : Set M :=
    p1bStep3_uniDual_dualCoreCompact P2 h ∪
      ⋃ t : P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1),
        (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t)).grope.carrier
  have hKcore_cpt : ∀ h : P181HandleIdx P2, IsCompact (p1bStep3_uniDual_dualCoreCompact P2 h) := fun h => by
    let T6 := P2.T6₂ h.1; let dec := P2.dec₂ h.1
    let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let r₂ := dec.r₂ i₁
    have hKtor : IsCompact (r₂.surface.chart ''
        ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
      have h1 : IsCompact (r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) :=
        isCompact_puncturedTorus.image_of_continuousOn
          ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
      exact (h1.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun ⟨a, w⟩ ⟨⟨t, ht, ha⟩, hw⟩ =>
          ⟨ha ▸ r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, hw⟩)
    have hSub : ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪
        (r₂.surface.chart '' ((r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) ⊆ T6.W := by
      have h1 : (dec.h₁ i₁).support ⊆ T6.W :=
        ((congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁).trans subset_union_left).trans T6.base_sub
      refine union_subset (union_subset ?_ ?_) ?_
      · exact (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)).trans
          (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂)).trans h1
      · exact (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d).trans h1
      · rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
        exact h1 (dec.eq₂ i₁ ▸ Tower.stage _ (r₂.body ⟨_, r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩))
    exact ((((dec.r₃ i₁ i₂).surface.isCompact_image).union (dec.h₂ i₁ i₂d).compact_support).union hKtor).image_of_continuousOn
      (T6.smooth.continuousOn.mono hSub)
  have hKcore_sub_base : ∀ h : P181HandleIdx P2, p1bStep3_uniDual_dualCoreCompact P2 h ⊆ (P2.T6₂ h.1).baseCarrier := fun h => by
    let T6 := P2.T6₂ h.1; let dec := P2.dec₂ h.1
    let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let r₂ := dec.r₂ i₁
    have h1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
    refine (image_mono (union_subset (union_subset ?_ ?_) ?_)).trans ((image_mono subset_union_left).trans subset_union_left)
    · exact (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)).trans
        (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂)).trans h1
    · exact (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂d).trans h1
    · rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact h1 (dec.eq₂ i₁ ▸ Tower.stage _ (r₂.body ⟨_, r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩))
  have hKh_cpt : ∀ h : P181HandleIdx P2, IsCompact (K_handle_core h) := fun h => by
    have : Finite (P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) := inferInstance
    exact (hKcore_cpt h).union (isCompact_iUnion fun t =>
      (SmoothModelGrope4D.isCompact_bodyCarrier _).union (SmoothModelGrope4D.isCompact_capsCarrier _))
  have hKh_mix : ∀ h : P181HandleIdx P2, K_handle_core h ⊆ p181MixedRoom (P2.T6₂ h.1) 3 10 := by
    intro h x hx
    rcases hx with hc | hg
    · exact R_dual.U_dual_mixed h x (R_dual.U_dual_core h hc)
    · rcases mem_iUnion.mp hg with ⟨t, hxt⟩
      exact P2.G7_pos_mixed h.1 (p181PosTermOfH2 P2 h t) x (hGsh_car _ _ hxt)
  have hKh_pw : Pairwise fun h₁ h₂ : P181HandleIdx P2 => Disjoint (K_handle_core h₁) (K_handle_core h₂) := by
    intro h₁ h₂ hne
    have hG_disj_core : ∀ (ha hb : P181HandleIdx P2) (hab : ha ≠ hb)
        (t : P1BStep3P181H2TermIdx (P2.dec₂ ha.1) ha.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ ha.1) ha.2.2.1)),
        Disjoint (G7_pos_sh ha.1 (p181PosTermOfH2 P2 ha t)).grope.carrier (p1bStep3_uniDual_dualCoreCompact P2 hb) := by
      intro ha hb hab t
      rw [Set.disjoint_left]; intro y hyG hyC
      by_cases hyb : y ∈ range (G7_pos_sh ha.1 (p181PosTermOfH2 P2 ha t)).b.map
      · have hU := (hGsh_bdy ha.1 (p181PosTermOfH2 P2 ha t) hyb).1
        rw [p181PosTermOfH2_handle P2 ha t] at hU
        exact Set.disjoint_left.mp (R_dual.U_dual_pw hab) hU (R_dual.U_dual_core hb hyC)
      · by_cases hk : ha.1 = hb.1
        · exact Set.disjoint_left.mp (hGsh_open_own ha.1 (p181PosTermOfH2 P2 ha t)) ⟨hyG, hyb⟩
            (hk ▸ hKcore_sub_base hb hyC)
        · exact Set.disjoint_left.mp (P2.G7_pos_foreign_base ha.1 (p181PosTermOfH2 P2 ha t) hb.1 hk)
            (hGsh_car _ _ hyG) (hKcore_sub_base hb hyC)
    refine Disjoint.union_left (Disjoint.union_right
      ((R_dual.U_dual_pw hne).mono (R_dual.U_dual_core h₁) (R_dual.U_dual_core h₂))
      (disjoint_iUnion_right.mpr fun t₂ => (hG_disj_core h₂ h₁ hne.symm t₂).symm))
      (Disjoint.union_right (disjoint_iUnion_left.mpr fun t₁ => hG_disj_core h₁ h₂ hne t₁)
        (disjoint_iUnion_left.mpr fun t₁ => disjoint_iUnion_right.mpr fun t₂ => ?_))
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, i₁, i₂⟩; rcases h₂ with ⟨k₂, j₁, j₂⟩; dsimp only at hk; subst hk
      refine hGsh_pw_same k₁ fun hEq => hne ?_
      have h1 := p181PosTermOfH2_handle P2 ⟨k₁, i₁, i₂⟩ t₁
      have h2 := p181PosTermOfH2_handle P2 ⟨k₁, j₁, j₂⟩ t₂
      rw [← h1, ← h2, hEq]
    · exact hGsh_pw_cross h₁.1 h₂.1 hk _ _
  have hKh_lf : LocallyFinite K_handle_core := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by norm_num) (by norm_num) (fun l j => K_handle_core ⟨l, j.1, j.2⟩) (fun l j x hx => hKh_mix ⟨l, j.1, j.2⟩ hx)
  have hKh_obs : ∀ h, Disjoint (K_handle_core h) OG.obstacleWExt := fun h =>
    Disjoint.union_left ((R_dual.U_dual_obs h).mono_left (R_dual.U_dual_core h))
      (disjoint_iUnion_left.mpr fun t => (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t)).obs_clear)
  have hKh_foreign : ∀ h m, m ≠ h.1 → Disjoint (K_handle_core h) (P2.T6₂ m).baseCarrier := fun h m hm =>
    Disjoint.union_left ((R_dual.U_dual_foreign_base h m hm.symm).mono_left (R_dual.U_dual_core h))
      (disjoint_iUnion_left.mpr fun t =>
        (P2.G7_pos_foreign_base h.1 (p181PosTermOfH2 P2 h t) m hm.symm).mono_left (hGsh_car _ _))
  have hKh_other_h2 : ∀ h, Disjoint (K_handle_core h) (p181OtherMinusH2 P2 h) := fun h =>
    Disjoint.union_left (p181OtherMinusH2_disj_dualCore P2 h).symm
      (disjoint_iUnion_left.mpr fun t => by
        rw [Set.disjoint_left]; intro y hyG hyO
        by_cases hyb : y ∈ range (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t)).b.map
        · have hO := (hGsh_bdy h.1 (p181PosTermOfH2 P2 h t) hyb).2
          rw [p181PosTermOfH2_handle P2 h t] at hO; exact hO hyO
        · exact Set.disjoint_left.mp (hGsh_open_own h.1 (p181PosTermOfH2 P2 h t)) ⟨hyG, hyb⟩
            (p181OtherMinusH2_sub_base P2 h hyO))
  have hKh_disj_neg0 : ∀ h k u, Disjoint (K_handle_core h) (range (P2.G7_neg k u).disc.disc.core) := fun h k u =>
    Disjoint.union_left ((R_dual.U_dual_neg h k u).mono_left (R_dual.U_dual_core h))
      (disjoint_iUnion_left.mpr fun t => (P2.G7_neg_disj_G7_pos k u h.1 (p181PosTermOfH2 P2 h t)).symm.mono_left (hGsh_car _ _))
  -- Step 4: Compress EVERY `P2.G7_neg k t` into `V_neg k` with literal `open_disj_base`!
  let K_handle_all : Set M := ⋃ h : P181HandleIdx P2, K_handle_core h
  have hKhall_cl : IsClosed K_handle_all := hKh_lf.isClosed_iUnion fun h => (hKh_cpt h).isClosed
  have hFor_cl (k : OG.κ) : IsClosed (⋃ l : {l : OG.κ // l ≠ k}, (P2.T6₂ l.1).baseCarrier) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (p1bStep3_t6_baseCarrier_isCompact (P2.T6₂ l.1)).isClosed
  let V_neg (k : OG.κ) : Set M :=
    p181MixedRoom (P2.T6₂ k) 12 40 \
      (OG.obstacleWExt ∪ (⋃ l : {l : OG.κ // l ≠ k}, (P2.T6₂ l.1).baseCarrier) ∪ K_handle_all)
  have hVneg_o (k : OG.κ) : IsOpen (V_neg k) :=
    (p181MixedRoom_isOpen (P2.T6₂ k) (Or.inl (by norm_num))).sdiff
      ((OG.isClosed_obstacleWExt.union (hFor_cl k)).union hKhall_cl)
  have hNeg_comp_ex : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      ∃ F' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1),
        range F'.disc.disc.framing ⊆ V_neg k ∧
        Disjoint (F'.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (P2.T6₂ k).baseCarrier := by
    intro k t
    have hCore_V : range (P2.G7_neg k t).disc.disc.core ⊆ V_neg k := fun x hx => by
      refine ⟨P2.G7_neg_mixed k t x hx, ?_⟩
      rintro ((hO | hF) | hH)
      · exact Set.disjoint_left.mp (P2.G7_neg_obs k t) hx hO
      · rcases mem_iUnion.mp hF with ⟨⟨l, hlk⟩, hxl⟩
        exact Set.disjoint_left.mp (P2.G7_neg_foreign_base k t l hlk.symm) hx hxl
      · rcases mem_iUnion.mp hH with ⟨h, hxh⟩
        exact Set.disjoint_left.mp (hKh_disj_neg0 h k t) hxh hx
    obtain ⟨F', _, hFr_V, hOpen_base⟩ :=
      p1bStep3_p181_outletDisk_compress_openDisjBase (P2.T6₂ k) (P2.dec₂ k)
        (P2.collar_L_shrunk₂ k (P2.dec₂ k)) t.1 (P2.G7_neg k t) (P2.G7_neg_open_own k t) (hVneg_o k) hCore_V
    exact ⟨F', hFr_V, hOpen_base⟩
  choose G7_neg₁ hGn1_V hGn1_open using hNeg_comp_ex
  have hGn1_for : ∀ k t l, k ≠ l → Disjoint (range (G7_neg₁ k t).disc.disc.framing) (P2.T6₂ l).baseCarrier :=
    fun k t l hkl => Set.disjoint_left.mpr fun _ hx hl =>
      (hGn1_V k t hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hl⟩)))
  have hGn1_lf : LocallyFinite (fun a : P181NegIdx P2 => range (G7_neg₁ a.1 a.2).disc.disc.framing) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
      (fun k t => range (G7_neg₁ k t).disc.disc.framing) (fun k t _ hx => (hGn1_V k t hx).1)
  -- Step 5: Global transverse general position `G7_neg_gp`!
  obtain ⟨G7_neg_gp, hGgp_sub, hGgp_openB, hGgp_tr, hGgp_fin, hGgp_no3⟩ :=
    p1bStep3_p181_neg_global_transverse P2 G7_neg₁ hGn1_open hGn1_for hGn1_lf
  have hGgp_V : ∀ k t, range (G7_neg_gp k t).disc.disc.core ⊆ V_neg k := fun k t =>
    ((G7_neg_gp k t).disc.disc.range_core_subset.trans (hGgp_sub k t)).trans (hGn1_V k t)
  have hGgp_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
      (G7_neg_gp k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier := fun k t u hu => by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    change (G7_neg_gp k t).disc.disc.extMap (handleToEuc4 p) ∉ (P2.T6₂ k).baseCarrier
    rw [(G7_neg_gp k t).disc.disc.extMap_eq p]
    exact Set.disjoint_left.mp (hGn1_open k t) (hGgp_openB k t ⟨p, mem_ball_zero_iff.mpr hu, rfl⟩)
  have hGgp_lf : LocallyFinite (fun a : P181NegIdx P2 => range (G7_neg_gp a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
      (fun k t => range (G7_neg_gp k t).disc.disc.core) (fun k t _ hx => (hGgp_V k t hx).1)
  have hGgpU_cl : IsClosed (⋃ a : P181NegIdx P2, range (G7_neg_gp a.1 a.2).disc.disc.core) :=
    hGgp_lf.isClosed_iUnion fun a => (isCompact_range (G7_neg_gp a.1 a.2).disc.disc.core.continuous).isClosed
  -- Step 6: Build globally pairwise-disjoint private open rooms `Ω_pkg h`!
  obtain ⟨U_sep, hUsep_o, hKh_Usep, hUsep_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds K_handle_core hKh_cpt hKh_pw hKh_lf
  let Ω_pkg (h : P181HandleIdx P2) : Set M :=
    (U_sep h ∩ p181MixedRoom (P2.T6₂ h.1) 3 10) \
      (OG.obstacleWExt ∪ (⋃ m : {m : OG.κ // m ≠ h.1}, (P2.T6₂ m.1).baseCarrier) ∪
        p181OtherMinusH2 P2 h ∪ (⋃ a : P181NegIdx P2, range (G7_neg_gp a.1 a.2).disc.disc.core))
  have hKh_sub_Ω : ∀ h, K_handle_core h ⊆ Ω_pkg h := fun h x hx => by
    refine ⟨⟨hKh_Usep h hx, hKh_mix h hx⟩, ?_⟩
    rintro (((hO | hF) | hO2) | hN)
    · exact Set.disjoint_left.mp (hKh_obs h) hx hO
    · rcases mem_iUnion.mp hF with ⟨⟨m, hmh⟩, hxm⟩
      exact Set.disjoint_left.mp (hKh_foreign h m hmh) hx hxm
    · exact Set.disjoint_left.mp (hKh_other_h2 h) hx hO2
    · rcases mem_iUnion.mp hN with ⟨a, hxa⟩
      exact (hGgp_V a.1 a.2 hxa).2 (Or.inr (mem_iUnion.mpr ⟨h, hx⟩))
  -- Step 7: Enumerate `P181NegIdx P2` and count colliding pairs per handle `h`!
  have : Countable (Σ k : OG.κ, (P2.T6₂ k).tower.Terminal) := p1bStep3_t6_terminals_countable P2.T6₂
  have : Countable (P181NegIdx P2) :=
    Function.Injective.countable (f := fun a : P181NegIdx P2 => (⟨a.1, a.2.1⟩ : Σ k : OG.κ, (P2.T6₂ k).tower.Terminal))
      (by rintro ⟨k₁, ⟨t₁, _⟩⟩ ⟨k₂, ⟨t₂, _⟩⟩ h; cases h; rfl)
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat (P181NegIdx P2)
  have hPair_fin : ∀ h : P181HandleIdx P2, (p181HandleCollidingPairs P2 G7_neg_gp enum h).Finite := fun h => by
    let B_h : Set (P181NegIdx P2) :=
      (fun t : {t : (P2.T6₂ h.1).tower.Terminal // (P2.dec₂ h.1).isPlusTerminal t = false} =>
        (⟨h.1, t⟩ : P181NegIdx P2)) '' univ
    have hBh_fin : B_h.Finite := Set.finite_univ.image _
    have hA_fin (b : P181NegIdx P2) :
        {a : P181NegIdx P2 | (range (G7_neg_gp a.1 a.2).disc.disc.core ∩
          range (G7_neg_gp b.1 b.2).disc.disc.core).Nonempty}.Finite :=
      p181_lf_inter_compact hGgp_lf (isCompact_range (G7_neg_gp b.1 b.2).disc.disc.core.continuous)
    refine (hBh_fin.biUnion fun b _ => (hA_fin b).prod (Set.finite_singleton b)).subset ?_
    rintro ⟨a, b⟩ ⟨hb_h, _, hne_int⟩
    have hb_mem : b ∈ B_h := by
      rcases b with ⟨kb, tb⟩
      have hkb : kb = h.1 := congrArg Sigma.fst hb_h
      subst hkb
      exact ⟨tb, mem_univ _, rfl⟩
    exact mem_iUnion₂.mpr ⟨b, hb_mem, hne_int, rfl⟩
  let M_h (h : P181HandleIdx P2) : ℕ :=
    letI : Fintype (p181HandleCollidingPairs P2 G7_neg_gp enum h) := (hPair_fin h).fintype
    Fintype.card (p181HandleCollidingPairs P2 G7_neg_gp enum h)
  let ePair (h : P181HandleIdx P2) : p181HandleCollidingPairs P2 G7_neg_gp enum h ≃ Fin (M_h h) :=
    letI : Fintype (p181HandleCollidingPairs P2 G7_neg_gp enum h) := (hPair_fin h).fintype
    Fintype.equivFin (p181HandleCollidingPairs P2 G7_neg_gp enum h)
  exact ⟨G7_pos_sh, G7_neg_gp, Ω_pkg, enum, M_h, ePair,
    hGsh_pw_same, hGsh_pw_cross, hGsh_open_own,
    fun h t => ((subset_iUnion (fun t' => (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t')).grope.carrier) t).trans
      subset_union_right).trans (hKh_sub_Ω h),
    hGgp_open_own,
    fun k t l hkl => Set.disjoint_left.mpr fun _ hx hl =>
      (hGgp_V k t hx).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hl⟩))),
    fun k t => Set.disjoint_left.mpr fun _ hx hO => (hGgp_V k t hx).2 (Or.inl (Or.inl hO)),
    fun k t _ hx => (hGgp_V k t hx).1,
    hGgp_tr, hGgp_fin, hGgp_no3,
    fun h => ((hUsep_o h).inter (p181MixedRoom_isOpen (P2.T6₂ h.1) (Or.inl (by norm_num)))).sdiff
      (((OG.isClosed_obstacleWExt.union (hFor_cl h.1)).union (p181OtherMinusH2_isClosed P2 h)).union hGgpU_cl),
    fun h => Set.disjoint_left.mpr fun _ hx hO => hx.2 (Or.inl (Or.inl (Or.inl hO))),
    fun h₁ h₂ hne => (hUsep_pw hne).mono (sdiff_subset.trans inter_subset_left) (sdiff_subset.trans inter_subset_left),
    fun h => sdiff_subset.trans inter_subset_right,
    fun h m hmh => Set.disjoint_left.mpr fun _ hx hm => hx.2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hmh⟩, hm⟩)))),
    fun h => Set.disjoint_left.mpr fun _ hx hO2 => hx.2 (Or.inl (Or.inr hO2)),
    fun h a => Set.disjoint_left.mpr fun _ hx ha => hx.2 (Or.inr (mem_iUnion.mpr ⟨a, ha⟩)),
    fun h => subset_union_left.trans (hKh_sub_Ω h),
    henum_inj⟩

end MasterSetup

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181_outlet_openBase_disj_baseCarrier
#print axioms Poincare4DModern.Core.p1bStep3_p181_outletDisk_compress_openDisjBase
#print axioms Poincare4DModern.Core.p1bStep3_p181_neg_global_transverse
#print axioms Poincare4DModern.Core.p1bStep3_p181_prepare_negGenPos_and_handleRooms
