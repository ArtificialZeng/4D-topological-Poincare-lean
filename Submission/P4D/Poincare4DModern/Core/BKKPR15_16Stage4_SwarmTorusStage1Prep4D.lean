import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusNeckGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusAmbientCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusLocalFill4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusGuide4D_FreshDualHGeom

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage-1 Torus Neck Insertion Preparation (`SwarmTorusStage1Prep4D`)

Modular, 0-`sorry` geometric building blocks for unconditional Stage-1 ambient neck insertion
(`BKKPR15_16Stage4_SwarmTorusStage1Necks4D.lean`):

1. `SwarmS1PuncturePlan`, `exists_swarmS1PuncturePlan`, `SwarmS1PuncturePlan.tubed_fiber_finite`:
   Well-ordered selection partitioning all Stage-1 Whitney punctures `(k, j)` into **kept**
   (`.localFill`) and **tubed** (`.parallelTorus`) via `Qv.crossGeneric_v4.2`
   (triple-point-freeness), ensuring every kept core union is globally injective across all labels
   and every guide sheet `l` has only finitely many incoming tubed necks.
2. `swarmS1_whitney_hits_parTorus_transverse`:
   Local inverse-function-theorem curve `z_of : ℝ → ClosedD2` on `W_l.core` hitting
   `swarmLiftParTorus Qv hLift l false α ρ (torusChordMap 0)` **transversely** for all small
   `α ∈ (0, α_max]`, staying strictly inside `ball 0 (bandStart l)` and avoiding `x_l` and all
   puncture centers `(C l).u j`.
3. `swarmS1_guide_strip_chart`:
   Thickens any smooth 2D strip diffeomorphism `Φ : Euc 2 ≃ₜ Euc 2` whose core arc on `W_l.core`
   is injective into a regular, globally injective 4D ambient guide chart
   `Ψ (y, s) := W_l.extMap (euc2ProdToEuc4 (Φ s, y))`.
4. `swarmS1_seam_open_of_outer_collar`:
   Converts `SwarmGluedNeckFamily.houter_collar` into exact open-seam membership
   `P1ATorusChartPieces_piece.hseam_open` via the inverse function theorem on `torusMap`.
5. `swarmS1_control_diameter_neck_union`:
   5-link chain bound yielding `HasControlDiameter r (stage4LoopFillRadius_A3 η)` for
   `K_neck ∪ T_end '' swarmFullThickTorus4D`.
6. `swarmS1_separatedBaseFamilies_with_kept`:
   Upgrades `P1ASeparatedBaseFamilies_piece` with prescribed lower band threshold `a_min k`,
   upper normal thinning cap `ρ_cap k`, AND global injectivity + `interior (B.N k)` containment
   on the FULL kept handle domain (retained base PLUS all `.localFill` puncture balls!).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section PuncturePlan

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Canonical Stage-1 puncture choice shorthand. -/
abbrev swarmS1Choice (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    P1APunctureChoice_piece Qv.Q k :=
  Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k

/-- Canonical Stage-1 puncture index type `Σ k, Fin (C k).g`. -/
abbrev SwarmS1PIdx (Qv : P1APreparedStage3Output_v4 η P) : Type :=
  Σ k : Qv.Q.S.κ, Fin (swarmS1Choice Qv k).g

/-- Center of puncture `i` as a point in `ClosedD2`. -/
def swarmS1PuncPt (Qv : P1APreparedStage3Output_v4 η P) (i : SwarmS1PIdx Qv) : ClosedD2 :=
  ⟨(swarmS1Choice Qv i.1).u i.2, by
    rw [mem_closedBall_zero_iff]
    have h := (swarmS1Choice Qv i.1).half i.2
    have hp := (swarmS1Choice Qv i.1).radiusMax_pos i.2
    linarith⟩

lemma swarmS1PuncPt_norm_lt_half (Qv : P1APreparedStage3Output_v4 η P) (i : SwarmS1PIdx Qv) :
    ‖(swarmS1PuncPt Qv i : Euc 2)‖ < 1 / 2 := by
  have h := (swarmS1Choice Qv i.1).half i.2
  have hp := (swarmS1Choice Qv i.1).radiusMax_pos i.2
  change ‖(swarmS1Choice Qv i.1).u i.2‖ < 1 / 2
  linarith

lemma swarmS1_u_injective (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    Function.Injective (swarmS1Choice Qv k).u := by
  intro j₁ j₂ hEq
  by_contra hne
  have hgap := (swarmS1Choice Qv k).gap hne
  dsimp only at hgap
  have h1 := (swarmS1Choice Qv k).radiusMax_pos j₁
  have h2 := (swarmS1Choice Qv k).radiusMax_pos j₂
  rw [hEq, sub_self, norm_zero] at hgap
  linarith

/-- Partition of all Stage-1 punctures into **kept** (`isTubed = false`, to be filled locally)
and **tubed** (`isTubed = true`, to be connected along their unique kept partner sheet). -/
structure SwarmS1PuncturePlan (Qv : P1APreparedStage3Output_v4 η P) where
  isTubed : SwarmS1PIdx Qv → Bool
  partner : ∀ i : SwarmS1PIdx Qv, isTubed i = true → SwarmS1PIdx Qv
  partner_kept : ∀ i hi, isTubed (partner i hi) = false
  partner_ne : ∀ i hi, partner i hi ≠ i
  partner_hit : ∀ i hi,
    (Qv.Q.S.whitney i.1).core (swarmS1PuncPt Qv i) =
      (Qv.Q.S.whitney (partner i hi).1).core (swarmS1PuncPt Qv (partner i hi))
  partner_inj : ∀ i₁ hi₁ i₂ hi₂, partner i₁ hi₁ = partner i₂ hi₂ → i₁ = i₂
  kept_core_inj : ∀ (k l : Qv.Q.S.κ) (x y : ClosedD2),
    (∀ j : Fin (swarmS1Choice Qv k).g, isTubed ⟨k, j⟩ = true → (x : Euc 2) ≠ (swarmS1Choice Qv k).u j) →
    (∀ j : Fin (swarmS1Choice Qv l).g, isTubed ⟨l, j⟩ = true → (y : Euc 2) ≠ (swarmS1Choice Qv l).u j) →
    (Qv.Q.S.whitney k).core x = (Qv.Q.S.whitney l).core y → (k, x) = (l, y)

/-- Subtype of all tubed punctures in a `SwarmS1PuncturePlan`. -/
abbrev SwarmS1TubedIdx {Qv : P1APreparedStage3Output_v4 η P}
    (plan : SwarmS1PuncturePlan Qv) : Type :=
  {i : SwarmS1PIdx Qv // plan.isTubed i = true}

/-- Target guide-sheet label of a tubed puncture `t`. -/
def SwarmS1PuncturePlan.targetLabel {Qv : P1APreparedStage3Output_v4 η P}
    (plan : SwarmS1PuncturePlan Qv) (t : SwarmS1TubedIdx plan) : Qv.Q.S.κ :=
  (plan.partner t.1 t.2).1

/-- Every guide sheet `l` receives only **finitely many** incoming tubed punctures
(injection into `Fin (swarmS1Choice Qv l).g` via `partner_inj`!). -/
theorem SwarmS1PuncturePlan.tubed_fiber_finite {Qv : P1APreparedStage3Output_v4 η P}
    (plan : SwarmS1PuncturePlan Qv) (l : Qv.Q.S.κ) :
    {t : SwarmS1TubedIdx plan | plan.targetLabel t = l}.Finite := by
  let f : {t : SwarmS1TubedIdx plan // plan.targetLabel t = l} → Fin (swarmS1Choice Qv l).g :=
    fun s => s.2 ▸ (plan.partner s.1.1 s.1.2).2
  have hf : Function.Injective f := by
    rintro ⟨⟨i₁, hi₁⟩, hl₁⟩ ⟨⟨i₂, hi₂⟩, hl₂⟩ hEq
    have hfst : (plan.partner i₁ hi₁).1 = (plan.partner i₂ hi₂).1 := hl₁.trans hl₂.symm
    have hcast : ∀ {a b : Qv.Q.S.κ} (h : a = b) (x : Fin (swarmS1Choice Qv a).g),
        HEq (h ▸ x : Fin (swarmS1Choice Qv b).g) x := by
      rintro a _ rfl x; exact HEq.rfl
    have hsnd : HEq (plan.partner i₁ hi₁).2 (plan.partner i₂ hi₂).2 :=
      (hcast hl₁ (plan.partner i₁ hi₁).2).symm.trans
        ((heq_of_eq hEq).trans (hcast hl₂ (plan.partner i₂ hi₂).2))
    exact Subtype.ext (Subtype.ext (plan.partner_inj i₁ hi₁ i₂ hi₂ (Sigma.ext hfst hsnd)))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- Existence of a valid `SwarmS1PuncturePlan` via `WellOrderingRel` and `Qv.crossGeneric_v4.2`
(triple-point-freeness of Whitney core discs). -/
theorem exists_swarmS1PuncturePlan (Qv : P1APreparedStage3Output_v4 η P) :
    Nonempty (SwarmS1PuncturePlan Qv) := by
  classical
  let R : SwarmS1PIdx Qv → SwarmS1PIdx Qv → Prop := WellOrderingRel
  have htrich : ∀ a b : SwarmS1PIdx Qv, R a b ∨ a = b ∨ R b a := fun a b =>
    trichotomous a b
  have hirr : ∀ a : SwarmS1PIdx Qv, ¬ R a a := irrefl
  have htrans : ∀ {a b c : SwarmS1PIdx Qv}, R a b → R b c → R a c := fun hab hbc =>
    _root_.trans hab hbc
  have htriple : ∀ {a b c : SwarmS1PIdx Qv}, a ≠ b → a ≠ c → b ≠ c →
      (Qv.Q.S.whitney a.1).core (swarmS1PuncPt Qv a) =
        (Qv.Q.S.whitney b.1).core (swarmS1PuncPt Qv b) →
      (Qv.Q.S.whitney a.1).core (swarmS1PuncPt Qv a) ≠
        (Qv.Q.S.whitney c.1).core (swarmS1PuncPt Qv c) := by
    intro a b c hab hac hbc hEq
    have hpt_ne : ∀ {x y : SwarmS1PIdx Qv}, x ≠ y →
        (x.1, swarmS1PuncPt Qv x) ≠ (y.1, swarmS1PuncPt Qv y) := by
      intro x y hxy hp
      rcases x with ⟨kx, jx⟩; rcases y with ⟨ky, jy⟩
      have hk : kx = ky := congrArg Prod.fst hp
      subst hk
      have hju : (swarmS1Choice Qv kx).u jx = (swarmS1Choice Qv kx).u jy :=
        congrArg Subtype.val (congrArg Prod.snd hp)
      exact hxy (by rw [swarmS1_u_injective Qv kx hju])
    exact Qv.crossGeneric_v4.2 a.1 b.1 c.1
      (swarmS1PuncPt Qv a) (swarmS1PuncPt Qv b) (swarmS1PuncPt Qv c)
      (hpt_ne hab) (hpt_ne hac) (hpt_ne hbc) hEq
  let hasSmaller (i : SwarmS1PIdx Qv) : Prop :=
    ∃ p : SwarmS1PIdx Qv, R p i ∧
      (Qv.Q.S.whitney i.1).core (swarmS1PuncPt Qv i) =
        (Qv.Q.S.whitney p.1).core (swarmS1PuncPt Qv p)
  let isT (i : SwarmS1PIdx Qv) : Bool := decide (hasSmaller i)
  have hisT_iff : ∀ i, isT i = true ↔ hasSmaller i := fun i => decide_eq_true_iff
  have hisF_iff : ∀ i, isT i = false ↔ ¬ hasSmaller i := fun i => decide_eq_false_iff_not
  let part (i : SwarmS1PIdx Qv) (hi : isT i = true) : SwarmS1PIdx Qv :=
    Classical.choose ((hisT_iff i).mp hi)
  have hpart_spec : ∀ i hi, R (part i hi) i ∧
      (Qv.Q.S.whitney i.1).core (swarmS1PuncPt Qv i) =
        (Qv.Q.S.whitney (part i hi).1).core (swarmS1PuncPt Qv (part i hi)) :=
    fun i hi => Classical.choose_spec ((hisT_iff i).mp hi)
  refine ⟨{
    isTubed := isT
    partner := part
    partner_kept := fun i hi => by
      rw [hisF_iff]
      rintro ⟨q, hqp, hEq_pq⟩
      have ⟨hpi, hEq_ip⟩ := hpart_spec i hi
      have hne_pi : part i hi ≠ i := fun h => by rw [h] at hpi; exact hirr i hpi
      have hne_pq : part i hi ≠ q := fun h => by rw [h] at hqp; exact hirr q hqp
      have hne_iq : i ≠ q := fun h => by have hqi := htrans hqp hpi; rw [h] at hqi; exact hirr q hqi
      exact htriple hne_pi hne_pq hne_iq hEq_ip.symm hEq_pq
    partner_ne := fun i hi h => by
      have hp := (hpart_spec i hi).1
      rw [h] at hp
      exact hirr i hp
    partner_hit := fun i hi => (hpart_spec i hi).2
    partner_inj := fun i₁ hi₁ i₂ hi₂ hEq => by
      by_contra hne
      have ⟨hp1, he1⟩ := hpart_spec i₁ hi₁
      have ⟨hp2, he2⟩ := hpart_spec i₂ hi₂
      rw [← hEq] at hp2 he2
      have hne1 : part i₁ hi₁ ≠ i₁ := fun h => by rw [h] at hp1; exact hirr i₁ hp1
      have hne2 : part i₁ hi₁ ≠ i₂ := fun h => by rw [h] at hp2; exact hirr i₂ hp2
      exact htriple hne1 hne2 hne he1.symm he2.symm
    kept_core_inj := fun k l x y hx hy hEq => by
      by_contra hne
      obtain ⟨j₁, hj₁⟩ := (swarmS1Choice Qv k).hits x ⟨l, y, hne, hEq⟩
      obtain ⟨j₂, hj₂⟩ := (swarmS1Choice Qv l).hits y ⟨k, x, Ne.symm hne, hEq.symm⟩
      let i₁ : SwarmS1PIdx Qv := ⟨k, j₁⟩
      let i₂ : SwarmS1PIdx Qv := ⟨l, j₂⟩
      have hx_eq : swarmS1PuncPt Qv i₁ = x := Subtype.ext hj₁
      have hy_eq : swarmS1PuncPt Qv i₂ = y := Subtype.ext hj₂
      have hne_idx : i₁ ≠ i₂ := fun h =>
        hne (Prod.ext (congrArg Sigma.fst h) (by rw [← hx_eq, ← hy_eq, h]))
      have hcore_eq : (Qv.Q.S.whitney i₁.1).core (swarmS1PuncPt Qv i₁) =
          (Qv.Q.S.whitney i₂.1).core (swarmS1PuncPt Qv i₂) := by
        rw [hx_eq, hy_eq]; exact hEq
      rcases htrich i₁ i₂ with h12 | hEq_i | h21
      · have ht2 : isT i₂ = true := (hisT_iff i₂).mpr ⟨i₁, h12, hcore_eq.symm⟩
        exact hy j₂ ht2 hj₂.symm
      · exact hne_idx hEq_i
      · have ht1 : isT i₁ = true := (hisT_iff i₁).mpr ⟨i₂, h21, hcore_eq⟩
        exact hx j₁ ht1 hj₁.symm
  }⟩

end PuncturePlan

/-! ## Section 2: Transverse Parallel-Torus Hit Curve `z_of α` on `W_l.core` -/

section ParTorusHitCurve

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private def s1Proj02 : Euc4 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![z 0, z 2]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }

private lemma s1Proj02_apply (z : Euc4) : s1Proj02 z = WithLp.toLp 2 ![z 0, z 2] := rfl

private lemma s1_torusChordMap_zero :
    torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
  unfold torusChordMap
  have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  rw [h0]
  have hc0 : chordS1 (0 : ℝ) = torusBaseE0 := by
    ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
  change torusThickMap (chordS1 0) (chordS1 0) 0 = _
  rw [hc0]

private lemma s1_open_bij_fderiv_euc2 {f : Euc 2 → Euc 2} {U : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {z : Euc 2} (hz : z ∈ U)
    (hb : Function.Bijective (fderiv ℝ f z)) :
    ∃ W : Set (Euc 2), IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ ∀ w ∈ W, Function.Bijective (fderiv ℝ f w) := by
  let e : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hnp : 0 < ‖(e.symm : Euc 2 →L[ℝ] Euc 2)‖ := by
    by_contra hle; push Not at hle
    have h0 : (e.symm : Euc 2 →L[ℝ] Euc 2) = 0 := norm_le_zero_iff.mp hle
    have hv : (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) = 0 := by
      have := e.symm_apply_apply (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)
      rw [show e.symm (e _) = (e.symm : Euc 2 →L[ℝ] Euc 2) (e _) from rfl, h0] at this
      simpa using this.symm
    have h10 : (1 : ℝ) = 0 := congrArg (fun x : Euc 2 => x 0) hv
    norm_num at h10
  let δ : ℝ := (2 * ‖(e.symm : Euc 2 →L[ℝ] Euc 2)‖)⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU (by simp)
  let W : Set (Euc 2) := U ∩ (fderiv ℝ f) ⁻¹' Metric.ball (fderiv ℝ f z) δ
  refine ⟨W, hcont.isOpen_inter_preimage hU Metric.isOpen_ball, ⟨hz, Metric.mem_ball_self hδ⟩,
    inter_subset_left, fun w hw => ?_⟩
  have hdist : ‖fderiv ℝ f w - fderiv ℝ f z‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw.2
  have hinj : Function.Injective (fderiv ℝ f w) := by
    rw [injective_iff_map_eq_zero]
    intro v hv; by_contra hv0
    have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hev : e v = -((fderiv ℝ f w - fderiv ℝ f z) v) := by simp [e, hv]
    have h1 : ‖v‖ ≤ ‖(e.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖e v‖ := by
      conv_lhs => rw [← e.symm_apply_apply v]
      exact (e.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (e v)
    have h2 : ‖e v‖ ≤ ‖fderiv ℝ f w - fderiv ℝ f z‖ * ‖v‖ := by
      rw [hev, norm_neg]; exact (fderiv ℝ f w - fderiv ℝ f z).le_opNorm v
    have hmul : ‖(e.symm : Euc 2 →L[ℝ] Euc 2)‖ * δ = 1 / 2 := by
      dsimp only [δ]; field_simp [hnp.ne']
    have hlt : ‖(e.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖fderiv ℝ f w - fderiv ℝ f z‖ < 1 / 2 := by
      rw [← hmul]; exact mul_lt_mul_of_pos_left hdist hnp
    nlinarith [h1, h2, hlt, hvp, norm_nonneg (e v)]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma s1_q_mem_interior_closedTorusCarrier
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv) (l : Qv.Q.S.κ) :
    Qv.Q.q l ∈ interior ((Qv.Q.transverseSurface l).body.thickening ∪
      Set.range (Qv.Q.torusPuncture l).framing) := by
  have hα0 : |(0 : ℝ)| ≤ 1 / 16 := by norm_num
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hρ32 : (1 / 32 : ℝ) ≤ 1 / 32 := le_rfl
  let T0 := swarmLiftParTorus Qv hLift l false hα0 hρ0 hρ32
  let f : Euc4 → M := T0.torusMap ∘ torusChordMap
  have hq_eq : f 0 = Qv.Q.q l := by
    dsimp only [f, Function.comp_apply]
    rw [s1_torusChordMap_zero, T0.puncture_center_eq]
    obtain ⟨_, _, hq_cl, _⟩ := Qv.Q.body_transverse l
    rw [hq_cl]; congr 1
    ext i; fin_cases i <;> simp [DiffTop.cliffordParam]
  let ch := chartAt Euc4 (Qv.Q.q l)
  let U0 : Set Euc4 := {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have h0_U0 : (0 : Euc4) ∈ U0 := by
    have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
      apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
    change ‖(euc4ToEuc2Prod 0).1‖ < 1 ∧ ‖(euc4ToEuc2Prod 0).2‖ < 1
    rw [h0]; simp
  have hU0_full : ∀ w ∈ U0, torusChordMap w ∈ swarmFullThickTorus4D := by
    intro w ⟨h1, h2⟩
    unfold torusChordMap
    refine ⟨_, _, _,
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0).trans h1.le).trans (by norm_num)),
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1).trans h1.le).trans (by norm_num)),
      h2.le, rfl⟩
  have htc_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
    contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (h0_U0.1.trans (by norm_num)))
  have hf_cd0 : ContDiffAt ℝ ∞ (ch ∘ f) 0 := by
    have hT_cd0 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T0.torusMap (torusChordMap 0) :=
      T0.htor_cd.contMDiffAt (T0.htor_open.mem_nhds (T0.htor_dom_full (hU0_full 0 h0_U0)))
    have hch_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (f 0) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
        (by rw [hq_eq]; exact ch.open_source.mem_nhds (mem_chart_source Euc4 _))
    exact contMDiffAt_iff_contDiffAt.mp (hch_cd.comp (0 : Euc4) (hT_cd0.comp (0 : Euc4) htc_cd0.contMDiffAt))
  have hf_bij0 : Function.Bijective (fderiv ℝ (ch ∘ f) 0) := by
    have hT_bij := T0.htor_bij (torusChordMap 0) (T0.htor_dom_full (hU0_full 0 h0_U0))
    have hT_bij' : Function.Bijective (fderiv ℝ (ch ∘ T0.torusMap) (torusChordMap 0)) := by
      simpa [ch, ← hq_eq, f] using hT_bij
    have hT_euc_cd : ContDiffAt ℝ ∞ (ch ∘ T0.torusMap) (torusChordMap 0) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
            (by rw [show T0.torusMap (torusChordMap 0) = Qv.Q.q l from hq_eq]
                exact ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (T0.htor_cd.contMDiffAt (T0.htor_open.mem_nhds (T0.htor_dom_full (hU0_full 0 h0_U0)))))
    change Function.Bijective (fderiv ℝ ((ch ∘ T0.torusMap) ∘ torusChordMap) 0)
    rw [fderiv_comp (0 : Euc4) (hT_euc_cd.differentiableAt (by simp)) (htc_cd0.differentiableAt (by simp))]
    exact hT_bij'.comp (swarmNeckGlue_torusChordMap_bijective_fderiv (h0_U0.1.trans (by norm_num)) (h0_U0.2.trans (by norm_num)))
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ f) 0)
    (LinearMap.ker_eq_bot.mpr hf_bij0.1) (LinearMap.range_eq_top.mpr hf_bij0.2)
  have hstr : HasStrictFDerivAt (ch ∘ f) (L : Euc4 →L[ℝ] Euc4) 0 := hf_cd0.hasStrictFDerivAt_fderiv (by simp)
  let loc := hstr.toOpenPartialHomeomorph (ch ∘ f)
  have hsrc : (0 : Euc4) ∈ loc.source := hstr.mem_toOpenPartialHomeomorph_source
  have htgt : (ch ∘ f) 0 ∈ loc.target := loc.map_source hsrc
  have hf_cont0 : ContinuousAt f 0 :=
    (T0.htor_cd.continuousOn.continuousAt
      (T0.htor_open.mem_nhds (T0.htor_dom_full (hU0_full 0 h0_U0)))).comp htc_cd0.continuousAt
  have hV_open : IsOpen (U0 ∩ f ⁻¹' ch.source ∩ loc.source) :=
    ((T0.htor_cd.continuousOn.comp
        (contDiffOn_torusChordMap.continuousOn.mono (by exact fun w hw => (by exact hw.1.trans (by norm_num))))
        fun w hw => T0.htor_dom_full (hU0_full w hw)).isOpen_inter_preimage
      hU0_open ch.open_source).inter loc.open_source
  let W_euc : Set Euc4 := loc.target ∩ loc.symm ⁻¹' (U0 ∩ f ⁻¹' ch.source ∩ loc.source)
  have hWe_open : IsOpen W_euc :=
    loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hV_open
  let W : Set M := ch.source ∩ ch ⁻¹' W_euc
  have hW_open : IsOpen W := ch.continuousOn.isOpen_inter_preimage ch.open_source hWe_open
  refine mem_interior.mpr ⟨W, ?_, hW_open, ?_⟩
  · intro y hy
    set w := loc.symm (ch y)
    have hw_U0 : w ∈ U0 := hy.2.2.1.1
    have hfw_src : f w ∈ ch.source := hy.2.2.1.2
    have hch_eq : ch (f w) = ch y := loc.right_inv hy.2.1
    have hy_eq : y = f w := (ch.injOn hfw_src hy.1 hch_eq).symm
    rw [hy_eq]
    exact T0.subset_body_union_puncture ⟨torusChordMap w, hU0_full w hw_U0, rfl⟩
  · refine ⟨mem_chart_source Euc4 _, ?_, ?_⟩
    · rw [← hq_eq]; exact htgt
    · change loc.symm (ch (Qv.Q.q l)) ∈ U0 ∩ f ⁻¹' ch.source ∩ loc.source
      rw [← hq_eq, show loc.symm (ch (f 0)) = loc.symm (loc 0) from rfl, loc.left_inv hsrc]
      exact ⟨⟨h0_U0, by change f 0 ∈ ch.source; rw [hq_eq]; exact mem_chart_source Euc4 _⟩, hsrc⟩

private lemma s1_comp_fderiv_inj_generic {F G : Euc4 → Euc4}
    (hF_cd : ContDiffAt ℝ ∞ F (G 0)) (hG_cd : ContDiffAt ℝ ∞ G 0)
    (hF_inj : Function.Injective (fderiv ℝ F (G 0)))
    (hG_inj : Function.Injective (fderiv ℝ G 0)) :
    Function.Injective (fderiv ℝ (fun q : Euc 2 => F (G (euc2ProdToEuc4 (q, 0)))) 0) ∧
    DifferentiableAt ℝ (fun q : Euc 2 => F (G (euc2ProdToEuc4 (q, 0)))) 0 := by
  let ι₁ : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
  have hι₁_inj : Function.Injective ι₁ := fun a b hab => by
    have := congrArg euc4FstCLM hab
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, 0))).1 =
      (euc4ToEuc2Prod (euc2ProdToEuc4 (b, 0))).1 at this
    simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
  have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have h1 : HasFDerivAt (fun w : Euc4 => F (G w))
      ((fderiv ℝ F (G 0)).comp (fderiv ℝ G 0)) 0 :=
    (hF_cd.differentiableAt (by simp)).hasFDerivAt.comp (0 : Euc4)
      (hG_cd.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : Euc 2 => F (G (euc2ProdToEuc4 (q, 0))))
      (((fderiv ℝ F (G 0)).comp (fderiv ℝ G 0)).comp ι₁) 0 :=
    HasFDerivAt.comp (0 : Euc 2) (g := fun w : Euc4 => F (G w))
      (f := fun q : Euc 2 => euc2ProdToEuc4 (q, 0))
      (h00.symm ▸ h1) ι₁.hasFDerivAt
  exact ⟨by rw [h2.fderiv]; exact (hF_inj.comp hG_inj).comp hι₁_inj, h2.differentiableAt⟩

private lemma s1_fderiv_comp_generic {f : Euc 2 → Euc4} {h : Euc4 → Euc4} {y : Euc4}
    (hf0 : f 0 = y) (hh : DifferentiableAt ℝ h y) (hf : DifferentiableAt ℝ f 0) :
    fderiv ℝ (fun q : Euc 2 => h (f q)) 0 = (fderiv ℝ h y).comp (fderiv ℝ f 0) :=
  (HasFDerivAt.comp (0 : Euc 2) (hf0.symm ▸ hh.hasFDerivAt) hf.hasFDerivAt).fderiv

private lemma s1_parTorus_core_fderiv_inj {α ρ : ℝ}
    (hα16 : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) :
    Function.Injective (fderiv ℝ
      (fun q : Euc 2 => swarmParTorusMap false α ρ (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0) ∧
    DifferentiableAt ℝ
      (fun q : Euc 2 => swarmParTorusMap false α ρ (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0 := by
  have h0_pair : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
    apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
  have htc_cd0 : ContDiffAt ℝ ∞ torusChordMap 0 :=
    contDiffOn_torusChordMap.contDiffAt
      ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (by change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ < 2; rw [h0_pair, norm_zero]; norm_num))
  have htc0_dom : torusChordMap 0 ∈ swarmParTorusOpenDom := by
    rw [s1_torusChordMap_zero]
    exact swarmFullThickTorus4D_subset_openDom
      ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
  have hsp_cd0 : ContDiffAt ℝ ∞ (swarmParTorusMap false α ρ) (torusChordMap 0) :=
    (contDiffOn_swarmParTorusMap false hα16 hρ0 hρ).contDiffAt
      (isOpen_swarmParTorusOpenDom.mem_nhds htc0_dom)
  have htc_bij := swarmNeckGlue_torusChordMap_bijective_fderiv (w := (0 : Euc4))
    (by rw [h0_pair, norm_zero]; norm_num) (by rw [h0_pair, norm_zero]; norm_num)
  exact s1_comp_fderiv_inj_generic hsp_cd0 htc_cd0
    (swarmParTorusMap_bijective_fderiv false hα16 hρ0 hρ htc0_dom).1 htc_bij.1

private lemma s1_parTorus_core_fderiv_coords
    {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (h0_val : swarmParTorusMap false α ρ (torusChordMap 0) =
      WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])
    (u : Euc 2) :
    let g : Euc 2 → Euc4 := fun q => swarmParTorusMap false α ρ (torusChordMap (euc2ProdToEuc4 (q, 0)))
    (fderiv ℝ g 0 u) 0 = 0 ∧ (fderiv ℝ g 0 u) 2 = 0 := by
  intro g
  have hg_diff : DifferentiableAt ℝ g 0 := (s1_parTorus_core_fderiv_inj hα hρ0 hρ).2
  have hg0 : g 0 = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    dsimp only [g]; rw [h00]; exact h0_val
  have hnorms : ∀ q ∈ Metric.ball (0 : Euc 2) 1,
      ‖euc4FstCLM (g q)‖ ^ 2 = ‖euc4FstCLM (g 0)‖ ^ 2 ∧
      ‖euc4SndCLM (g q)‖ ^ 2 = ‖euc4SndCLM (g 0)‖ ^ 2 := by
    intro q hq
    have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    have hθ : ‖chordS1 (q 0)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hqn.le).trans (by norm_num))
    have hφ : ‖chordS1 (q 1)‖ = 1 :=
      norm_chordS1 (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hqn.le).trans (by norm_num))
    have hq_eq : g q = swarmParTorusMap false α ρ (torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) 0) := by
      dsimp only [g]; unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0_eq : g 0 = swarmParTorusMap false α ρ (torusThickMap torusBaseE0 torusBaseE0 0) := by
      have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      dsimp only [g]; rw [h00, s1_torusChordMap_zero]
    have hnq := swarmParTorusMap_norms false hα hρ0 hρ hθ hφ (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
    have hn0 := swarmParTorusMap_norms false hα hρ0 hρ norm_torusBaseE0 norm_torusBaseE0
      (show ‖(0 : Euc 2)‖ ≤ 1 by simp)
    rw [hq_eq, h0_eq]; exact ⟨by rw [hnq.1, hn0.1], by rw [hnq.2, hn0.2]⟩
  have hsin_bd : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hp1 : (1 : ℝ) + Real.sin α / 64 ≠ 0 := by linarith [(abs_le.mp hsin_bd).1]
  have hp2 : (1 : ℝ) - Real.sin α / 64 ≠ 0 := by linarith [(abs_le.mp hsin_bd).2]
  have hderiv_proj : ∀ (π : Euc4 →L[ℝ] Euc 2),
      (∀ q ∈ Metric.ball (0 : Euc 2) 1, ‖π (g q)‖ ^ 2 = ‖π (g 0)‖ ^ 2) →
      ⟪π (g 0), π (fderiv ℝ g 0 u)⟫ = 0 := by
    intro π hconst
    have hfg : HasFDerivAt (fun q => π (g q)) (π.comp (fderiv ℝ g 0)) 0 :=
      π.hasFDerivAt.comp (0 : Euc 2) hg_diff.hasFDerivAt
    have hsq : HasFDerivAt (fun q => ‖π (g q)‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ (π (g 0))).comp (π.comp (fderiv ℝ g 0))) 0 := by
      convert hfg.inner ℝ hfg using 1
      · funext q; exact (real_inner_self_eq_norm_sq _).symm
      · apply ContinuousLinearMap.ext; intro v
        simp [fderivInnerCLM_apply, real_inner_comm]; ring
    have hev : (fun q => ‖π (g q)‖ ^ 2) =ᶠ[𝓝 (0 : Euc 2)] (fun _ => ‖π (g 0)‖ ^ 2) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with q hq
      exact hconst q hq
    have h0 := hsq.fderiv.symm.trans (hev.fderiv_eq.trans (fderiv_const_apply _))
    have hval := congrArg (fun M : Euc 2 →L[ℝ] ℝ => M u) h0
    simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      zero_apply, smul_eq_mul] at hval
    linarith
  have h1 := hderiv_proj euc4FstCLM (fun q hq => (hnorms q hq).1)
  have h2 := hderiv_proj euc4SndCLM (fun q hq => (hnorms q hq).2)
  rw [hg0] at h1 h2
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1 h2
  simp only [star_trivial, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod, mkEuc2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, add_zero] at h1 h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right hp1, (mul_eq_zero.mp h2).resolve_right hp2⟩

omit [SecondCountableTopology M] in
private lemma s1_chart_conj_bij_euc4_gen {f : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    {p₁ p₂ : M} {z : Euc4} (hz : z ∈ U)
    (hfz1 : f z ∈ (chartAt Euc4 p₁).source) (hfz2 : f z ∈ (chartAt Euc4 p₂).source)
    (hb : Function.Bijective (fderiv ℝ (chartAt Euc4 p₁ ∘ f) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 p₂ ∘ f) z) := by
  let chM := chartAt Euc4 p₂
  let cz := chartAt Euc4 p₁
  let tr : Euc4 → Euc4 := chM ∘ cz.symm
  let tri : Euc4 → Euc4 := cz ∘ chM.symm
  have htr_cd : ContDiffAt ℝ ∞ tr (cz (f z)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₂)).contMDiffAt
          (by rw [cz.left_inv hfz1]; exact chM.open_source.mem_nhds hfz2)).comp _
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p₁)).contMDiffAt
          (cz.open_target.mem_nhds (cz.map_source hfz1))))
  have htri_cd : ContDiffAt ℝ ∞ tri (chM (f z)) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₁)).contMDiffAt
          (by rw [chM.left_inv hfz2]; exact cz.open_source.mem_nhds hfz1)).comp _
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := p₂)).contMDiffAt
          (chM.open_target.mem_nhds (chM.map_source hfz2))))
  have htr_bij : Function.Bijective (fderiv ℝ tr (cz (f z))) := by
    have hev : tri ∘ tr =ᶠ[𝓝 (cz (f z))] id := by
      have hO : IsOpen (cz.target ∩ cz.symm ⁻¹' chM.source) :=
        cz.continuousOn_symm.isOpen_inter_preimage cz.open_target chM.open_source
      filter_upwards [hO.mem_nhds ⟨cz.map_source hfz1, by
        change cz.symm (cz (f z)) ∈ chM.source; rw [cz.left_inv hfz1]; exact hfz2⟩] with y hy
      change cz (chM.symm (chM (cz.symm y))) = y
      rw [chM.left_inv hy.2, cz.right_inv hy.1]
    have hcomp : (fderiv ℝ tri (tr (cz (f z)))).comp
        (fderiv ℝ tr (cz (f z))) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp _
        (by change DifferentiableAt ℝ tri (chM (cz.symm (cz (f z))))
            rw [cz.left_inv hfz1]; exact htri_cd.differentiableAt (by simp))
        (htr_cd.differentiableAt (by simp)), hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ tr (cz (f z))) := fun a b hab => by
      calc a = fderiv ℝ tri (tr (cz (f z))) (fderiv ℝ tr (cz (f z)) a) := by
              simpa using (congrArg (fun M : Euc4 →L[ℝ] Euc4 => M a) hcomp).symm
        _ = fderiv ℝ tri (tr (cz (f z))) (fderiv ℝ tr (cz (f z)) b) := by rw [hab]
        _ = b := by simpa using congrArg (fun M : Euc4 →L[ℝ] Euc4 => M b) hcomp
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev : chM ∘ f =ᶠ[𝓝 z] tr ∘ (cz ∘ f) := by
    have hO : IsOpen (U ∩ f ⁻¹' cz.source) := hf.continuousOn.isOpen_inter_preimage hU cz.open_source
    filter_upwards [hO.mem_nhds ⟨hz, hfz1⟩] with y hy
    change chM (f y) = chM (cz.symm (cz (f y))); rw [cz.left_inv hy.2]
  have hcz_cd : ContDiffAt ℝ ∞ (cz ∘ f) z :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := p₁)).contMDiffAt
          (cz.open_source.mem_nhds hfz1)).comp z (hf.contMDiffAt (hU.mem_nhds hz)))
  rw [hev.fderiv_eq, fderiv_comp z (htr_cd.differentiableAt (by simp)) (hcz_cd.differentiableAt (by simp))]
  exact htr_bij.comp hb

omit [SecondCountableTopology M] in
private lemma s1_chart_conj_bij_euc4 {f : Euc4 → M} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f U)
    {p₀ : M} {z : Euc4} (hz : z ∈ U) (hfz : f z ∈ (chartAt Euc4 p₀).source)
    (hb : Function.Bijective (fderiv ℝ (chartAt Euc4 (f z) ∘ f) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 p₀ ∘ f) z) :=
  s1_chart_conj_bij_euc4_gen hU hf hz (mem_chart_source Euc4 _) hfz hb

private lemma s1_parTorus_transverse_at_point
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v4 η P) (l : Qv.Q.S.κ)
    {α ρ : ℝ} (hα16 : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (Tα : SwarmLiftedParallelTorus Qv l false α ρ hα16 hρ0 hρ)
    {φ : Euc 2 → Euc4} {x₀ : Euc 2}
    (hφ_ball : φ x₀ ∈ Metric.ball (0 : Euc4) 4)
    (hφ_eq : φ x₀ = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0])
    (hφ_diff : DifferentiableAt ℝ φ x₀)
    (hφ_13 : ∀ w : Euc 2, (fderiv ℝ φ x₀ w) 1 = 0 ∧ (fderiv ℝ φ x₀ w) 3 = 0)
    (hψ_surj : Function.Surjective (s1Proj02.comp (fderiv ℝ φ x₀)))
    (hφ_ev : ∀ᶠ x in 𝓝 x₀, (Qv.Q.cornerChart l).chart.scaledEmbed (φ x) =
      discCoreMap4D (Qv.Q.S.whitney l) x) :
    IsManifoldTransverseAt 4
      (fun q : Euc 2 => Tα.torusMap (torusChordMap (euc2ProdToEuc4 (q, 0))))
      (discCoreMap4D (Qv.Q.S.whitney l)) 0 x₀ := by
  intro _
  let chC := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * chC.scale < chC.radius := (Qv.Q.cornerChart l).scale_four
  let oc := OpenChart4D_A4.ofSmoothChart4D chC hR4
  let g : Euc 2 → Euc4 := fun q =>
    swarmParTorusMap false α ρ (torusChordMap (euc2ProdToEuc4 (q, 0)))
  have h0_val : swarmParTorusMap false α ρ (torusChordMap 0) =
      WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := by
    have hInj4 := chC.scaledEmbed_injOn hR4.le
    have hm1 : swarmParTorusMap false α ρ (torusChordMap 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (swarmParTorusMap_mem_ball4 false hα16 hρ0 hρ
        (by rw [s1_torusChordMap_zero]; exact ⟨torusBaseE0, torusBaseE0, 0,
          norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩))
    have hm2 : WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] ∈
        Metric.closedBall (0 : Euc4) 4 := by
      rw [← hφ_eq]; exact Metric.ball_subset_closedBall hφ_ball
    exact hInj4 hm1 hm2 ((Tα.torusMap_eq _).symm.trans (by
      rw [s1_torusChordMap_zero]; exact Tα.puncture_center_eq))
  have hg0 : g 0 = φ x₀ := by
    have h00 : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = 0 := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    dsimp only [g]; rw [h00, h0_val, hφ_eq]
  have ⟨hg_inj, hg_diff0⟩ := s1_parTorus_core_fderiv_inj hα16 hρ0 hρ
  let p13 : Euc4 →L[ℝ] Euc 2 :=
    LinearMap.toContinuousLinearMap
      ({ toFun := fun z => WithLp.toLp 2 ![z 1, z 3]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc4 →ₗ[ℝ] Euc 2)
  have hp13g_inj : Function.Injective (p13.comp (fderiv ℝ g 0)) := by
    rw [injective_iff_map_eq_zero]; intro u hu
    have h02 := s1_parTorus_core_fderiv_coords hα16 hρ0 hρ h0_val u
    have h1 : (fderiv ℝ g 0 u) 1 = 0 := congrArg (fun v : Euc 2 => v 0) hu
    have h3 : (fderiv ℝ g 0 u) 3 = 0 := congrArg (fun v : Euc 2 => v 1) hu
    have hv0 : fderiv ℝ g 0 u = 0 := by
      ext i; fin_cases i
      · exact h02.1
      · exact h1
      · exact h02.2
      · exact h3
    exact (injective_iff_map_eq_zero _).mp hg_inj u hv0
  have hp13g_surj : Function.Surjective (p13.comp (fderiv ℝ g 0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hp13g_inj
  have heuc_tr : LinearMap.range (fderiv ℝ g 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ φ x₀).toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro v _
    obtain ⟨u, hu⟩ := hp13g_surj (p13 v)
    obtain ⟨w, hw⟩ := hψ_surj (s1Proj02 v)
    have hsum : fderiv ℝ g 0 u + fderiv ℝ φ x₀ w = v := by
      have hg02 := s1_parTorus_core_fderiv_coords hα16 hρ0 hρ h0_val u
      have hφ13 := hφ_13 w
      ext i; fin_cases i
      · change (fderiv ℝ g 0 u) 0 + (fderiv ℝ φ x₀ w) 0 = v 0
        rw [hg02.1, zero_add]; exact congrArg (fun x : Euc 2 => x 0) hw
      · change (fderiv ℝ g 0 u) 1 + (fderiv ℝ φ x₀ w) 1 = v 1
        rw [hφ13.1, add_zero]; exact congrArg (fun x : Euc 2 => x 0) hu
      · change (fderiv ℝ g 0 u) 2 + (fderiv ℝ φ x₀ w) 2 = v 2
        rw [hg02.2, zero_add]; exact congrArg (fun x : Euc 2 => x 1) hw
      · change (fderiv ℝ g 0 u) 3 + (fderiv ℝ φ x₀ w) 3 = v 3
        rw [hφ13.2, add_zero]; exact congrArg (fun x : Euc 2 => x 1) hu
    exact Submodule.mem_sup.mpr ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, hsum⟩
  set pM : M := Tα.torusMap (torusChordMap (euc2ProdToEuc4 (0, 0)))
  let ep := chartAt Euc4 pM
  have hpM_eq : pM = chC.scaledEmbed (φ x₀) := (Tα.torusMap_eq _).trans (congrArg chC.scaledEmbed hg0)
  have hsc_bij_p : Function.Bijective (fderiv ℝ (ep ∘ chC.scaledEmbed) (φ x₀)) := by
    have h := oc.comp_regular contDiffAt_id hφ_ball (by rw [fderiv_id]; exact Function.bijective_id)
    dsimp only [ep]; rw [hpM_eq]; exact h
  have hsc_cd_p : ContDiffAt ℝ ∞ (ep ∘ chC.scaledEmbed) (φ x₀) :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := pM)).contMDiffAt
          (by rw [← hpM_eq]; exact ep.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hφ_ball)))
  have hfd1 : fderiv ℝ (ep ∘ fun q : Euc 2 => Tα.torusMap (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0 =
      (fderiv ℝ (ep ∘ chC.scaledEmbed) (φ x₀)).comp (fderiv ℝ g 0) := by
    have hfun : (ep ∘ fun q : Euc 2 => Tα.torusMap (torusChordMap (euc2ProdToEuc4 (q, 0)))) =
        fun q : Euc 2 => (ep ∘ chC.scaledEmbed) (g q) :=
      funext fun q => congrArg ep (Tα.torusMap_eq _)
    rw [hfun]
    exact s1_fderiv_comp_generic hg0 (hsc_cd_p.differentiableAt (by simp)) hg_diff0
  have hfd2 : fderiv ℝ (ep ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀ =
      (fderiv ℝ (ep ∘ chC.scaledEmbed) (φ x₀)).comp (fderiv ℝ φ x₀) := by
    have hev : ep ∘ discCoreMap4D (Qv.Q.S.whitney l) =ᶠ[𝓝 x₀] (ep ∘ chC.scaledEmbed) ∘ φ :=
      hφ_ev.mono fun x hx => congrArg ep hx.symm
    rw [hev.fderiv_eq, fderiv_comp x₀ (hsc_cd_p.differentiableAt (by simp)) hφ_diff]
  change LinearMap.range (fderiv ℝ (ep ∘ fun q : Euc 2 => Tα.torusMap
      (torusChordMap (euc2ProdToEuc4 (q, 0)))) 0).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (ep ∘ discCoreMap4D (Qv.Q.S.whitney l)) x₀).toLinearMap = ⊤
  rw [hfd1, hfd2, eq_top_iff]
  intro y _
  obtain ⟨v, hv⟩ := hsc_bij_p.2 y
  have hmv : v ∈ LinearMap.range (fderiv ℝ g 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ φ x₀).toLinearMap := by
    rw [heuc_tr]; exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmv with ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, hsum⟩
  refine Submodule.mem_sup.mpr ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, ?_⟩
  change fderiv ℝ g 0 u + fderiv ℝ φ x₀ w = v at hsum
  change fderiv ℝ (ep ∘ chC.scaledEmbed) (φ x₀) (fderiv ℝ g 0 u) +
    fderiv ℝ (ep ∘ chC.scaledEmbed) (φ x₀) (fderiv ℝ φ x₀ w) = y
  rw [← map_add, hsum, hv]

private lemma s1_localInverse_contDiffAt_euc4 {f : Euc4 → Euc4} {U : Set Euc4}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ f z))
    (loc : OpenPartialHomeomorph Euc4 Euc4)
    (hright : ∀ y ∈ loc.target, f (loc.symm y) = y)
    {y : Euc4} (hy : y ∈ loc.target) (hz : loc.symm y ∈ U) :
    ContDiffAt ℝ ∞ loc.symm y := by
  set z := loc.symm y
  have hψ_z : ContDiffAt ℝ ∞ f z := hf.contDiffAt (hU.mem_nhds hz)
  have hbz := hbij z hz
  let Lz : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ f z)
    (LinearMap.ker_eq_bot.mpr hbz.1) (LinearMap.range_eq_top.mpr hbz.2)
  have hstrz : HasStrictFDerivAt f (Lz : Euc4 →L[ℝ] Euc4) z := hψ_z.hasStrictFDerivAt_fderiv (by simp)
  let locz := hstrz.toOpenPartialHomeomorph f
  have hzy : f z = y := hright y hy
  have hinvz : ContDiffAt ℝ ∞ locz.symm y := by
    rw [← hzy]; exact hψ_z.to_localInverse hstrz.hasFDerivAt (by simp)
  refine hinvz.congr_of_eventuallyEq ?_
  have hsz : z ∈ locz.source := hstrz.mem_toOpenPartialHomeomorph_source
  have htz : y ∈ locz.target := hzy ▸ locz.map_source hsz
  have hO : IsOpen (loc.target ∩ locz.target ∩ loc.symm ⁻¹' locz.source) :=
    (loc.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
      (loc.open_target.inter locz.open_target) locz.open_source
  filter_upwards [hO.mem_nhds ⟨⟨hy, htz⟩, hsz⟩] with y' hy'
  have h1 : locz (loc.symm y') = y' := hright y' hy'.1.1
  calc loc.symm y' = locz.symm (locz (loc.symm y')) := (locz.left_inv hy'.2).symm
    _ = locz.symm y' := by rw [h1]

private lemma s1_open_curve_of_euc2_submersion
    {ψ : Euc 2 → Euc 2} {W_x : Set (Euc 2)} {x₀ : Euc 2}
    (hWx_open : IsOpen W_x) (hx₀_Wx : x₀ ∈ W_x)
    (hψ_cd : ContDiffAt ℝ ∞ ψ x₀) (hψ_bij : Function.Bijective (fderiv ℝ ψ x₀))
    (hψ0 : ψ x₀ = WithLp.toLp 2 ![(1 : ℝ), 1])
    {U_avoid : Set (Euc 2)} (hUa_open : IsOpen U_avoid) (hx₀_Ua : x₀ ∈ U_avoid) :
    ∃ (α_max : ℝ) (z : ℝ → Euc 2),
      0 < α_max ∧ α_max ≤ 1 / 200 ∧
      z 0 = x₀ ∧
      ∀ α ∈ Set.Icc 0 α_max,
        z α ∈ W_x ∧ z α ∈ U_avoid ∧
        ψ (z α) = WithLp.toLp 2 ![1 + Real.sin α / 64, 1 - Real.sin α / 64] := by
  let Lψ : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ x₀)
    (LinearMap.ker_eq_bot.mpr hψ_bij.1) (LinearMap.range_eq_top.mpr hψ_bij.2)
  have hψ_str : HasStrictFDerivAt ψ (Lψ : Euc 2 →L[ℝ] Euc 2) x₀ :=
    hψ_cd.hasStrictFDerivAt_fderiv (by simp)
  let locψ := hψ_str.toOpenPartialHomeomorph ψ
  have hlocψ_src : x₀ ∈ locψ.source := hψ_str.mem_toOpenPartialHomeomorph_source
  have hlocψ_tgt : WithLp.toLp 2 ![(1 : ℝ), 1] ∈ locψ.target := hψ0 ▸ locψ.map_source hlocψ_src
  let pt : ℝ → Euc 2 := fun α => WithLp.toLp 2 ![1 + Real.sin α / 64, 1 - Real.sin α / 64]
  have hpt_cont : Continuous pt := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.add (Real.continuous_sin.div_const 64)
    · exact continuous_const.sub (Real.continuous_sin.div_const 64)
  have hpt0 : pt 0 = WithLp.toLp 2 ![(1 : ℝ), 1] := by ext i; fin_cases i <;> simp [pt]
  have hinv0 : locψ.symm (pt 0) = x₀ := by
    rw [hpt0, ← hψ0]
    change locψ.symm (locψ x₀) = x₀
    exact locψ.left_inv hlocψ_src
  let O_tgt : Set (Euc 2) := locψ.target ∩ locψ.symm ⁻¹' (W_x ∩ U_avoid)
  have hOt_open : IsOpen O_tgt :=
    locψ.continuousOn_symm.isOpen_inter_preimage locψ.open_target (hWx_open.inter hUa_open)
  have h0_Ot : pt 0 ∈ O_tgt := ⟨hpt0 ▸ hlocψ_tgt, by
    change locψ.symm (pt 0) ∈ W_x ∩ U_avoid; rw [hinv0]; exact ⟨hx₀_Wx, hx₀_Ua⟩⟩
  obtain ⟨α₁, hα₁, hα₁_sub⟩ := Metric.isOpen_iff.mp (hOt_open.preimage hpt_cont) 0 h0_Ot
  let α_max : ℝ := min (α₁ / 2) (1 / 200)
  refine ⟨α_max, fun α => locψ.symm (pt α), lt_min (half_pos hα₁) (by norm_num),
    min_le_right _ _, hinv0, fun α ⟨hα0, hαle⟩ => ?_⟩
  have hm : pt α ∈ O_tgt := hα₁_sub (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hα0]
    have := hαle.trans (min_le_left _ _); linarith)
  exact ⟨hm.2.1, hm.2.2, locψ.right_inv hm.1⟩

set_option maxHeartbeats 400000 in
/-- **Transverse Parallel-Torus Hit Curve (`swarmS1_whitney_hits_parTorus_transverse`)**:
For each label `l`, yields the unique private hit `x_l ∈ ball 0 (bandStart l)`, a positive
threshold `α_max ≤ 1 / 200`, and a continuous curve `z_of : ℝ → ClosedD2` such that for every
`α ∈ (0, α_max]` and `ρ ∈ (0, 1 / 32]`:
- `z_of α` stays strictly inside `ball 0 (bandStart l)` and misses `x_l` and all `(C l).u j`;
- `W_l.core (z_of α) = (swarmLiftParTorus Qv hLift l false hα hρ0 hρ).torusMap (torusChordMap 0)`;
- `swarmLiftParTorus l false α ρ (torusChordMap (·, 0))` intersects `W_l.core` **transversely**
  at `(0, (z_of α).1)`! -/
theorem swarmS1_whitney_hits_parTorus_transverse
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv) (l : Qv.Q.S.κ) :
    ∃ (x_l : ClosedD2) (α_max : ℝ) (z_of : ℝ → ClosedD2),
      0 < α_max ∧ α_max ≤ 1 / 200 ∧
      (Qv.Q.S.whitney l).core x_l = Qv.Q.q l ∧
      0 < ‖(x_l : Euc 2)‖ ∧ ‖(x_l : Euc 2)‖ < Qv.Q.bandStart l ∧
      (∀ m y, (Qv.Q.S.whitney m).core y = Qv.Q.q l → (m, y) = (l, x_l)) ∧
      z_of 0 = x_l ∧
      (∀ (α : ℝ), α ∈ Set.Ioc 0 α_max →
        ‖(z_of α : Euc 2)‖ < Qv.Q.bandStart l ∧
        z_of α ≠ x_l ∧
        (∀ j : Fin (swarmS1Choice Qv l).g, (z_of α : Euc 2) ≠ (swarmS1Choice Qv l).u j) ∧
        ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hα16 : |α| ≤ 1 / 16),
          (Qv.Q.S.whitney l).core (z_of α) =
            (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ).torusMap (torusChordMap 0) ∧
          IsManifoldTransverseAt 4
            (fun q : Euc 2 => (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ).torusMap
              (torusChordMap (euc2ProdToEuc4 (q, 0))))
            (discCoreMap4D (Qv.Q.S.whitney l)) 0 (z_of α).1) := by
  classical
  obtain ⟨x_l, hxl_hit, hxl_pos, hxl_band, hxl_uniq⟩ := Qv.Q.private_hit_room l
  obtain ⟨x_tr, hxtr_hit, hq_cl, htr_cl⟩ := Qv.Q.body_transverse l
  have hxtr_eq : x_tr = x_l := congrArg Prod.snd (hxl_uniq l x_tr hxtr_hit)
  subst x_tr
  let chC := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * chC.scale < chC.radius := (Qv.Q.cornerChart l).scale_four
  let oc := OpenChart4D_A4.ofSmoothChart4D chC hR4
  let p0 : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hp0_eq : p0 = WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] := by
    ext i; fin_cases i <;> simp [p0, DiffTop.cliffordParam]
  have hp0_ball : p0 ∈ Metric.ball (0 : Euc4) 4 := by
    rw [mem_ball_zero_iff, hp0_eq]
    have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] : Euc4)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0, 1, 0] : Euc4)]
  -- Invert `chM ∘ chC.scaledEmbed` near `p0` to obtain Euclidean pullback `φ : Euc 2 → Euc4`
  let chM := chartAt Euc4 (Qv.Q.q l)
  have hsc_cd0 : ContDiffAt ℝ ∞ (chM ∘ chC.scaledEmbed) p0 :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (by rw [← hq_cl]; exact chM.open_source.mem_nhds (mem_chart_source Euc4 _))).comp p0
        (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hp0_ball)))
  have hsc_bij_ball : ∀ z ∈ Metric.ball (0 : Euc4) 4,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (chC.scaledEmbed z) ∘ chC.scaledEmbed) z) := fun z hz => by
    have h := oc.comp_regular contDiffAt_id hz (by rw [fderiv_id]; exact Function.bijective_id)
    exact h
  have hsc_bij0 : Function.Bijective (fderiv ℝ (chM ∘ chC.scaledEmbed) p0) := by
    have h := hsc_bij_ball p0 hp0_ball
    dsimp only [chM]; rw [hq_cl]; exact h
  let Lsc : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (chM ∘ chC.scaledEmbed) p0)
    (LinearMap.ker_eq_bot.mpr hsc_bij0.1) (LinearMap.range_eq_top.mpr hsc_bij0.2)
  have hsc_str : HasStrictFDerivAt (chM ∘ chC.scaledEmbed) (Lsc : Euc4 →L[ℝ] Euc4) p0 :=
    hsc_cd0.hasStrictFDerivAt_fderiv (by simp)
  let locS := hsc_str.toOpenPartialHomeomorph (chM ∘ chC.scaledEmbed)
  have hlocS_src : p0 ∈ locS.source := hsc_str.mem_toOpenPartialHomeomorph_source
  have hlocS_tgt : (chM ∘ chC.scaledEmbed) p0 ∈ locS.target := locS.map_source hlocS_src
  let wCore : Euc 2 → M := discCoreMap4D (Qv.Q.S.whitney l)
  have hwCore_eq : ∀ x : ClosedD2, wCore x.1 = (Qv.Q.S.whitney l).core x := fun x =>
    (Qv.Q.S.whitney l).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hwCore_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ wCore :=
    (Qv.Q.S.whitney l).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let φ : Euc 2 → Euc4 := fun x => locS.symm (chM (wCore x))
  have hw0 : wCore x_l.1 = Qv.Q.q l := by rw [hwCore_eq, hxl_hit]
  have hφ0 : φ x_l.1 = p0 := by
    dsimp only [φ]; rw [hw0, hq_cl]
    change locS.symm (locS p0) = p0; exact locS.left_inv hlocS_src
  -- Open neighborhood `U_x ⊆ ball 0 (bandStart l)` where `φ` is `C^∞`, `chC.scaledEmbed (φ x) = wCore x`,
  -- `φ x ∈ ball 0 4`, AND `wCore x ∈ interior (body ∪ puncture)` (hence `φ x ∈ ModelWhitneyQuarter`!)
  let U_sc : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ chC.scaledEmbed ⁻¹' chM.source
  have hUsc_open : IsOpen U_sc :=
    oc.smooth_on.continuousOn.isOpen_inter_preimage Metric.isOpen_ball chM.open_source
  have hsc_on : ContDiffOn ℝ ∞ (chM ∘ chC.scaledEmbed) U_sc := fun z hz =>
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
          (chM.open_source.mem_nhds hz.2)).comp z
        (oc.smooth_on.contMDiffAt (Metric.isOpen_ball.mem_nhds hz.1)))).contDiffWithinAt
  have hsc_bij_U : ∀ z ∈ U_sc, Function.Bijective (fderiv ℝ (chM ∘ chC.scaledEmbed) z) :=
    fun z hz => s1_chart_conj_bij_euc4 Metric.isOpen_ball oc.smooth_on hz.1 hz.2 (hsc_bij_ball z hz.1)
  have hq_int := s1_q_mem_interior_closedTorusCarrier Qv hLift l
  let V_tgt : Set Euc4 := locS.target ∩ locS.symm ⁻¹' U_sc
  have hVtgt_open : IsOpen V_tgt := locS.continuousOn_symm.isOpen_inter_preimage locS.open_target hUsc_open
  let U_x : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) (Qv.Q.bandStart l) ∩
    (wCore ⁻¹' interior ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)) ∩
    (wCore ⁻¹' chM.source) ∩ ((chM ∘ wCore) ⁻¹' V_tgt)
  have hUx_open : IsOpen U_x := by
    have h1 : IsOpen (Metric.ball (0 : Euc 2) (Qv.Q.bandStart l) ∩
        (wCore ⁻¹' interior ((Qv.Q.transverseSurface l).body.thickening ∪
          Set.range (Qv.Q.torusPuncture l).framing))) :=
      Metric.isOpen_ball.inter (isOpen_interior.preimage hwCore_cd.continuous)
    have h2 : IsOpen (Metric.ball (0 : Euc 2) (Qv.Q.bandStart l) ∩
        (wCore ⁻¹' interior ((Qv.Q.transverseSurface l).body.thickening ∪
          Set.range (Qv.Q.torusPuncture l).framing)) ∩ (wCore ⁻¹' chM.source)) :=
      h1.inter (chM.open_source.preimage hwCore_cd.continuous)
    have hcw_cont : ContinuousOn (chM ∘ wCore) (wCore ⁻¹' chM.source) :=
      chM.continuousOn.comp hwCore_cd.continuous.continuousOn (fun _ hx => hx)
    exact (hcw_cont.mono (by exact fun _ hx => (by exact hx.2))).isOpen_inter_preimage h2 hVtgt_open
  have hxl_Ux : x_l.1 ∈ U_x := by
    refine ⟨⟨⟨mem_ball_zero_iff.mpr hxl_band,
      show wCore x_l.1 ∈ interior _ from hw0 ▸ hq_int⟩,
      show wCore x_l.1 ∈ chM.source from hw0 ▸ mem_chart_source Euc4 _⟩, ?_, ?_⟩
    · change chM (wCore x_l.1) ∈ locS.target; rw [hw0, hq_cl]; exact hlocS_tgt
    · change φ x_l.1 ∈ U_sc; rw [hφ0]
      exact ⟨hp0_ball, by change chC.scaledEmbed p0 ∈ chM.source; rw [← hq_cl]; exact mem_chart_source Euc4 _⟩
  have hφ_lift : ∀ x ∈ U_x, φ x ∈ Metric.ball (0 : Euc4) 4 ∧ chC.scaledEmbed (φ x) = wCore x := by
    intro x hx
    refine ⟨hx.2.2.1, chM.injOn hx.2.2.2 hx.1.2 (locS.right_inv hx.2.1)⟩
  have hφ_mq : ∀ x ∈ U_x, φ x ∈ DiffTop.ModelWhitneyQuarter := by
    intro x hx
    have hxd : ‖x‖ ≤ 1 := by
      have hlt : ‖x‖ < Qv.Q.bandStart l := mem_ball_zero_iff.mp hx.1.1.1
      linarith [Qv.Q.bandStart_lt_half l]
    let xD : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr hxd⟩
    have hmem : wCore x ∈ Set.range (Qv.Q.S.whitney l).core ∩
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) :=
      ⟨⟨xD, (hwCore_eq xD).symm⟩, interior_subset hx.1.1.2⟩
    obtain ⟨q, ⟨hqM, hq4⟩, hq_eq⟩ := Qv.body_own_whitney_model l hmem
    have hInj4 := chC.scaledEmbed_injOn hR4.le
    have hpeq : φ x = q := hInj4 (Metric.ball_subset_closedBall (hφ_lift x hx).1) hq4
      ((hφ_lift x hx).2.trans hq_eq.symm)
    rwa [hpeq]
  have hφ_cd : ContDiffOn ℝ ∞ φ U_x := by
    intro x hx
    have hcw_cd : ContDiffAt ℝ ∞ (chM ∘ wCore) x :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Qv.Q.q l)).contMDiffAt
            (chM.open_source.mem_nhds hx.1.2)).comp x hwCore_cd.contMDiffAt)
    have hloc_cd : ContDiffAt ℝ ∞ locS.symm (chM (wCore x)) :=
      s1_localInverse_contDiffAt_euc4 hUsc_open hsc_on hsc_bij_U locS
        (fun y hy => locS.right_inv hy) hx.2.1 hx.2.2
    exact (hloc_cd.comp x hcw_cd).contDiffWithinAt
  -- Coordinate derivative vanishes on coords 1 and 3 on all of `U_x`
  have hdφ_13 : ∀ x ∈ U_x, ∀ v : Euc 2, (fderiv ℝ φ x v) 1 = 0 ∧ (fderiv ℝ φ x v) 3 = 0 := by
    intro x hx v
    have hdiff : DifferentiableAt ℝ φ x := (hφ_cd.contDiffAt (hUx_open.mem_nhds hx)).differentiableAt (by simp)
    have hzero : ∀ (j : Fin 4), (∀ y ∈ U_x, φ y j = 0) → (fderiv ℝ φ x v) j = 0 := by
      intro j hj
      let pj : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
      have hev : (pj ∘ φ) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hUx_open.mem_nhds hx] with y hy; exact hj y hy
      have hc : fderiv ℝ (pj ∘ φ) x = 0 := hev.fderiv_eq.trans (fderiv_const_apply _)
      rw [fderiv_comp x pj.differentiableAt hdiff, pj.fderiv] at hc
      exact congrArg (fun M : Euc 2 →L[ℝ] ℝ => M v) hc
    exact ⟨hzero 1 (fun y hy => (hφ_mq y hy).2.1), hzero 3 (fun y hy => (hφ_mq y hy).2.2.2)⟩
  -- `s1Proj02 ∘ φ` has bijective `fderiv` at `x_l.1` from `htr_cl`!
  let ψ : Euc 2 → Euc 2 := s1Proj02 ∘ φ
  have hψ_cd : ContDiffOn ℝ ∞ ψ U_x := s1Proj02.contDiff.comp_contDiffOn hφ_cd
  have hψ_bij0 : Function.Bijective (fderiv ℝ ψ x_l.1) := by
    have htr := htr_cl (by change wCore x_l.1 = chC.scaledEmbed p0; rw [hw0, hq_cl])
    have hch_eq : chartAt Euc4 (wCore x_l.1) = chM := by rw [hw0]
    have hfd_w : fderiv ℝ (chM ∘ wCore) x_l.1 = (Lsc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ φ x_l.1) := by
      have hev : chM ∘ wCore =ᶠ[𝓝 x_l.1] (chM ∘ chC.scaledEmbed) ∘ φ := by
        filter_upwards [hUx_open.mem_nhds hxl_Ux] with x hx
        exact congrArg chM (hφ_lift x hx).2.symm
      rw [hev.fderiv_eq, fderiv_comp x_l.1
        (by rw [hφ0]; exact hsc_cd0.differentiableAt (by simp))
        ((hφ_cd.contDiffAt (hUx_open.mem_nhds hxl_Ux)).differentiableAt (by simp)), hφ0]
      rfl
    let clMap : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
    have hcl_fd : HasFDerivAt clMap
        (LinearMap.toContinuousLinearMap
          ({ toFun := fun u => WithLp.toLp 2 ![0, u 0, 0, u 1]
             map_add' := fun a b => by ext i; fin_cases i <;> simp
             map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc4)) 0 := by
      let e4 : (Fin 4 → ℝ) ≃L[ℝ] Euc4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm
      let Lpi : Euc 2 →L[ℝ] (Fin 4 → ℝ) := ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => 0
        | 1 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 2 => 0
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
      have hpi : HasFDerivAt (fun u : Euc 2 => (clMap u).ofLp) Lpi 0 := by
        rw [hasFDerivAt_pi]
        intro i; fin_cases i
        · have h := (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          convert h using 1
          · funext u; simp [clMap, DiffTop.cliffordParam]
          · apply ContinuousLinearMap.ext; intro u; simp
        · have h := (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
          convert h using 1
          · funext u; simp [clMap, DiffTop.cliffordParam]
          · apply ContinuousLinearMap.ext; intro u; simp
        · have h := (Real.hasDerivAt_cos 0).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          convert h using 1
          · funext u; simp [clMap, DiffTop.cliffordParam]
          · apply ContinuousLinearMap.ext; intro u; simp
        · have h := (Real.hasDerivAt_sin 0).comp_hasFDerivAt (0 : Euc 2)
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
          convert h using 1
          · funext u; simp [clMap, DiffTop.cliffordParam]
          · apply ContinuousLinearMap.ext; intro u; simp
      convert e4.hasFDerivAt.comp (0 : Euc 2) hpi using 1
      · funext u; rfl
      · apply ContinuousLinearMap.ext; intro u; ext i; fin_cases i <;> simp [e4, Lpi]
    have hfd_cl : fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0 =
        (Lsc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ clMap 0) := by
      change fderiv ℝ ((chM ∘ chC.scaledEmbed) ∘ clMap) 0 = _
      rw [fderiv_comp (0 : Euc 2)
        (show DifferentiableAt ℝ (chM ∘ chC.scaledEmbed) (clMap 0) from hsc_cd0.differentiableAt (by simp))
        hcl_fd.differentiableAt]; rfl
    have hsurj : Function.Surjective (fderiv ℝ ψ x_l.1) := by
      intro y
      let target4 : Euc4 := WithLp.toLp 2 ![y 0, 0, y 1, 0]
      have hmem : Lsc target4 ∈
          LinearMap.range (fderiv ℝ (chM ∘ wCore) x_l.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (chM ∘ fun u : Euc 2 => chC.scaledEmbed (clMap u)) 0).toLinearMap := by
        have htr' := htr; dsimp only at htr'; rw [hch_eq] at htr'; rw [htr']; exact Submodule.mem_top
      rw [Submodule.mem_sup] at hmem
      rcases hmem with ⟨_, ⟨v, rfl⟩, _, ⟨u, rfl⟩, hsum⟩
      rw [hfd_w, hfd_cl] at hsum
      change Lsc (fderiv ℝ φ x_l.1 v) + Lsc (fderiv ℝ clMap 0 u) = Lsc target4 at hsum
      rw [← map_add] at hsum
      have heq4 := Lsc.injective hsum
      refine ⟨v, ?_⟩
      have hfd_ψ : fderiv ℝ ψ x_l.1 = s1Proj02.comp (fderiv ℝ φ x_l.1) := by
        rw [fderiv_comp x_l.1 s1Proj02.differentiableAt
          ((hφ_cd.contDiffAt (hUx_open.mem_nhds hxl_Ux)).differentiableAt (by simp)), s1Proj02.fderiv]
      rw [hfd_ψ, ContinuousLinearMap.comp_apply]
      have h02 := congrArg s1Proj02 heq4
      rw [map_add, hcl_fd.fderiv] at h02
      have hcl0 : s1Proj02 (WithLp.toLp 2 ![0, u 0, 0, u 1]) = 0 := by
        ext i; fin_cases i <;> simp [s1Proj02_apply]
      have ht02 : s1Proj02 target4 = y := by
        ext i; fin_cases i <;> simp [s1Proj02_apply, target4]
      simpa [hcl0, ht02] using h02
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
  -- Shrink `U_x` to open `W_x ⊆ U_x` where `fderiv ℝ ψ` is bijective, and invert `ψ` locally
  obtain ⟨W_x, hWx_open, hxl_Wx, hWx_sub, hWx_bij⟩ :=
    s1_open_bij_fderiv_euc2 hUx_open hψ_cd hxl_Ux hψ_bij0
  have hψ0 : ψ x_l.1 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
    dsimp only [ψ, Function.comp_apply]; rw [hφ0, hp0_eq]
    ext i; fin_cases i <;> simp [s1Proj02_apply]
  let U_noU : Set (Euc 2) := (Set.range (swarmS1Choice Qv l).u)ᶜ
  have hUnoU_open : IsOpen U_noU := (Set.finite_range _).isClosed.isOpen_compl
  have hxl_noU : x_l.1 ∈ U_noU := by
    rintro ⟨j, hj⟩
    have hcl := (swarmS1Choice Qv l).private_hit_clear x_l hxl_hit j
    rw [hj, sub_self, norm_zero] at hcl
    linarith [(swarmS1Choice Qv l).radiusMax_pos j]
  obtain ⟨α_max, zRaw, hαmax_pos, hαmax_le, hzRaw0, hzRaw_prop⟩ :=
    s1_open_curve_of_euc2_submersion hWx_open hxl_Wx
      (hψ_cd.contDiffAt (hUx_open.mem_nhds hxl_Ux)) hψ_bij0 hψ0 hUnoU_open hxl_noU
  let z_of (α : ℝ) : ClosedD2 :=
    if h : α ∈ Set.Icc 0 α_max then
      ⟨zRaw α, by
        have hband : ‖zRaw α‖ < Qv.Q.bandStart l :=
          mem_ball_zero_iff.mp (hWx_sub (hzRaw_prop α h).1).1.1.1
        rw [mem_closedBall_zero_iff]; linarith [Qv.Q.bandStart_lt_half l]⟩
    else x_l
  refine ⟨x_l, α_max, z_of, hαmax_pos, hαmax_le, hxl_hit, hxl_pos, hxl_band, hxl_uniq, ?_, ?_⟩
  · apply Subtype.ext
    dsimp only [z_of]
    rw [dite_eq_left ⟨le_rfl, hαmax_pos.le⟩]
    exact hzRaw0
  · intro α ⟨hα0, hαle⟩
    have hzp := hzRaw_prop α ⟨hα0.le, hαle⟩
    have hz_val : (z_of α : Euc 2) = zRaw α := by
      dsimp only [z_of]; rw [dite_eq_left ⟨hα0.le, hαle⟩]
    have hz_Wx : (z_of α : Euc 2) ∈ W_x := hz_val ▸ hzp.1
    have hz_Ux : (z_of α : Euc 2) ∈ U_x := hWx_sub hz_Wx
    have hψz : ψ (z_of α).1 = WithLp.toLp 2 ![1 + Real.sin α / 64, 1 - Real.sin α / 64] :=
      hz_val ▸ hzp.2.2
    have hφz : φ (z_of α).1 = WithLp.toLp 2 ![1 + Real.sin α / 64, 0, 1 - Real.sin α / 64, 0] := by
      have hmq := hφ_mq _ hz_Ux
      have hc0 := congrArg (fun u : Euc 2 => u 0) hψz
      have hc2 := congrArg (fun u : Euc 2 => u 1) hψz
      ext i; fin_cases i
      · exact hc0
      · exact hmq.2.1
      · exact hc2
      · exact hmq.2.2.2
    have hsin_pos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [hαle, hαmax_le, Real.pi_gt_three])
    refine ⟨mem_ball_zero_iff.mp hz_Ux.1.1.1, ?_, ?_, ?_⟩
    · intro hEq
      have := congrArg (fun x : ClosedD2 => (φ x.1) 0) hEq
      rw [hφz, hφ0, hp0_eq] at this
      simp only [Matrix.cons_val_zero] at this; linarith
    · intro j hj; exact hzp.2.1 ⟨j, by rw [← hz_val, hj]⟩
    · intro ρ hρ0 hρ hα16
      have hhit : (Qv.Q.S.whitney l).core (z_of α) =
          (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ).torusMap (torusChordMap 0) := by
        rw [s1_torusChordMap_zero, (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ).puncture_center_eq,
          ← hwCore_eq, ← (hφ_lift _ hz_Ux).2, hφz]
      refine ⟨hhit, ?_⟩
      have hφ_diff : DifferentiableAt ℝ φ (z_of α).1 :=
        (hφ_cd.contDiffAt (hUx_open.mem_nhds hz_Ux)).differentiableAt (by simp)
      have hfd_ψ : fderiv ℝ ψ (z_of α).1 = s1Proj02.comp (fderiv ℝ φ (z_of α).1) := by
        rw [fderiv_comp (z_of α).1 s1Proj02.differentiableAt hφ_diff, s1Proj02.fderiv]
      exact s1_parTorus_transverse_at_point Qv l hα16 hρ0 hρ
        (swarmLiftParTorus Qv hLift l false hα16 hρ0 hρ)
        (hφ_lift _ hz_Ux).1 hφz hφ_diff (hdφ_13 _ hz_Ux)
        (hfd_ψ ▸ (hWx_bij _ hz_Wx).2)
        (Filter.eventually_of_mem (hUx_open.mem_nhds hz_Ux) fun x hx => (hφ_lift x hx).2)

end ParTorusHitCurve

/-! ## Section 3: Ambient 4D Guide Strip Chart, Seam Openness, & Chain Diameter -/

section GuideAndSeamHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma s1_norm_swarmNeckU (b_q : Bool) {q : Euc 2} (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 3 / 8) :
    ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ := by
  unfold swarmNeckU
  rw [tgReflX2D_norm, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hq0.le)),
    mul_assoc, inv_mul_cancel₀ hq0.ne', mul_one]

omit [SecondCountableTopology M] in
/-- Thickens a smooth 2D diffeomorphism `Φ : Euc 2 ≃ₜ Euc 2` whose core arc `W.core ∘ Φ` on
`[0, 1] × {0}` stays inside `OpenD2` and is injective into a regular, globally injective 4D ambient
guide chart `Ψ (y, s) := W.extMap (euc2ProdToEuc4 (Φ s, y))`. -/
theorem swarmS1_guide_strip_chart
    {K : Set M} {b : FramedDiskBoundary M K} (W : CInfFramedDisc b)
    (hW_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p)))
    (Φ : Euc 2 ≃ₜ Euc 2) (hΦ_cd : ContDiff ℝ ∞ Φ)
    (hΦ_bij : ∀ s : Euc 2, Function.Bijective (fderiv ℝ Φ s))
    {ε_strip : ℝ} (hεs : 0 < ε_strip)
    (hStrip_in : ∀ s : Euc 2, s 0 ∈ Set.Icc (-ε_strip) (1 + ε_strip) → |s 1| ≤ ε_strip →
      Φ s ∈ OpenD2)
    (hCore_inj : Set.InjOn (fun t : ℝ => W.extMap (euc2ProdToEuc4 (Φ (WithLp.toLp 2 ![t, 0]), 0)))
      (Set.Icc 0 1)) :
    let Ψ : Euc4 → M := fun p =>
      W.extMap (euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1))
    ∃ (R_i ε_i : ℝ), 0 < R_i ∧ R_i < 1 / 2 ∧ 0 < ε_i ∧ ε_i ≤ ε_strip / 2 ∧
      let U_i : Set Euc4 := {p : Euc4 |
        ‖(euc4ToEuc2Prod p).1‖ < 2 * R_i ∧
        (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * ε_i)) (1 + 2 * ε_i) ∧
        |(euc4ToEuc2Prod p).2 1| < 2 * ε_i}
      IsOpen U_i ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_i ∧
      (∀ p ∈ U_i, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ p) ∘ Ψ) p)) ∧
      Set.InjOn Ψ U_i := by
  classical
  intro Ψ
  let gMap : Euc4 → Euc4 := fun p =>
    euc2ProdToEuc4 (Φ (euc4ToEuc2Prod p).2, (euc4ToEuc2Prod p).1)
  have hg_cd : ContDiff ℝ ∞ gMap :=
    euc2ProdToEuc4CLM.contDiff.comp ((hΦ_cd.comp euc4SndCLM.contDiff).prodMk euc4FstCLM.contDiff)
  have hg_bij : ∀ p : Euc4, Function.Bijective (fderiv ℝ gMap p) := by
    intro p
    have hinv : Function.Injective (fderiv ℝ gMap p) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hfd : HasFDerivAt gMap
          (euc2ProdToEuc4CLM.comp
            (((fderiv ℝ Φ (euc4SndCLM p)).comp euc4SndCLM).prod euc4FstCLM)) p :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp p
          (((hΦ_cd.differentiable (by simp) _).hasFDerivAt.comp p euc4SndCLM.hasFDerivAt).prodMk
            euc4FstCLM.hasFDerivAt)
      rw [hfd.fderiv] at hv
      have hp := congrArg euc4ToEuc2Prod hv
      change euc4ToEuc2Prod (euc2ProdToEuc4 (fderiv ℝ Φ (euc4SndCLM p) (euc4SndCLM v),
        euc4FstCLM v)) = euc4ToEuc2Prod 0 at hp
      have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by
        apply Prod.ext <;> (ext i; fin_cases i <;> simp [euc4ToEuc2Prod, mkEuc2])
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, h0, Prod.mk.injEq] at hp
      have hv2 : (euc4ToEuc2Prod v).2 = 0 :=
        (injective_iff_map_eq_zero _).mp (hΦ_bij _).1 _ hp.1
      have hv1 : (euc4ToEuc2Prod v).1 = 0 := hp.2
      have hvp : euc4ToEuc2Prod v = (0, 0) := Prod.ext hv1 hv2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v, hvp]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    exact ⟨hinv, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinv⟩
  let U0 : Set Euc4 := {p : Euc4 |
    ‖(euc4ToEuc2Prod p).1‖ < 1 ∧
    (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-ε_strip) (1 + ε_strip) ∧
    |(euc4ToEuc2Prod p).2 1| < ε_strip}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          euc4SndCLM.continuous)).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          euc4SndCLM.continuous).abs continuous_const))
  have hΨ_cd_all : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ :=
    W.contMDiff_extMap.comp hg_cd.contMDiff
  have hΨ_bij_U0 : ∀ p ∈ U0, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ p) ∘ Ψ) p) := by
    intro p ⟨hy, hs0, hs1⟩
    have hΦ_mem : Φ (euc4ToEuc2Prod p).2 ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (hStrip_in _ ⟨hs0.1.le, hs0.2.le⟩ hs1.le)
    let pH : StandardHandle := (⟨Φ (euc4ToEuc2Prod p).2, hΦ_mem⟩,
      ⟨(euc4ToEuc2Prod p).1, mem_closedBall_zero_iff.mpr hy.le⟩)
    have hcd_W : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap (gMap p)) ∘ W.extMap) (gMap p) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := W.extMap (gMap p))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          W.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.extMap (gMap p)) ∘ W.extMap) ∘ gMap) p)
    rw [fderiv_comp p (hcd_W.differentiableAt (by simp))
      (hg_cd.contDiffAt.differentiableAt (by simp))]
    exact (hW_bij pH).comp (hg_bij p)
  let seg : ℝ → Euc4 := fun t => euc2ProdToEuc4 (0, WithLp.toLp 2 ![t, 0])
  have hseg_cont : Continuous seg :=
    euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const)))
  let K_c : Set Euc4 := seg '' Set.Icc 0 1
  have hKc_cpt : IsCompact K_c := isCompact_Icc.image hseg_cont
  have hKc_sub : K_c ⊆ U0 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by simp; linarith, by simp; linarith⟩
    · dsimp only [seg]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp [hεs]
  have hKc_inj : Set.InjOn Ψ K_c := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩ hEq
    have ht : t₁ = t₂ := hCore_inj ht₁ ht₂ (by
      simpa [Ψ, seg, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq)
    rw [ht]
  obtain ⟨ρ, hρ, hρ_sub, hρ_inj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    hU0_open hKc_cpt hKc_sub hΨ_cd_all.contMDiffOn hΨ_bij_U0 hKc_inj
  let δ : ℝ := min (min (ρ / 6) (1 / 4)) (ε_strip / 2)
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (half_pos hεs)
  have hsub_th : ∀ p : Euc4,
      (‖(euc4ToEuc2Prod p).1‖ < 2 * δ ∧
       (euc4ToEuc2Prod p).2 0 ∈ Set.Ioo (-(2 * δ)) (1 + 2 * δ) ∧
       |(euc4ToEuc2Prod p).2 1| < 2 * δ) →
      p ∈ Metric.thickening ρ K_c := by
    intro p ⟨hy, hs0, hs1⟩
    let t : ℝ := max 0 (min 1 ((euc4ToEuc2Prod p).2 0))
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    refine Metric.mem_thickening_iff.mpr ⟨seg t, ⟨t, ht, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdt : |(euc4ToEuc2Prod p).2 0 - t| < 2 * δ := by
      dsimp only [t]; rw [abs_lt]
      rcases le_total ((euc4ToEuc2Prod p).2 0) 0 with h0 | h0
      · rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]; constructor <;> linarith [hs0.1]
      · rcases le_total ((euc4ToEuc2Prod p).2 0) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right h0]; constructor <;> linarith
        · rw [min_eq_left h1, max_eq_right zero_le_one]; constructor <;> linarith [hs0.2]
    have hsq : ‖p - seg t‖ ^ 2 =
        ‖(euc4ToEuc2Prod p).1‖ ^ 2 +
          ((euc4ToEuc2Prod p).2 0 - t) ^ 2 + ((euc4ToEuc2Prod p).2 1) ^ 2 := by
      have hs0' : (seg t) 0 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs1' : (seg t) 1 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs2' : (seg t) 2 = t := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hs3' : (seg t) 3 = 0 := by simp [seg, euc2ProdToEuc4, mkEuc4]
      have hp0 : (euc4ToEuc2Prod p).1 0 = p 0 := rfl
      have hp1 : (euc4ToEuc2Prod p).1 1 = p 1 := rfl
      have hp2 : (euc4ToEuc2Prod p).2 0 = p 2 := rfl
      have hp3 : (euc4ToEuc2Prod p).2 1 = p 3 := rfl
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hs0', hs1', hs2', hs3',
        hp0, hp1, hp2, hp3]
      ring
    have hδρ : 2 * δ ≤ ρ / 3 := by
      have := (min_le_left _ _ : δ ≤ min (ρ / 6) (1 / 4)).trans (min_le_left _ _); linarith
    have ha1 : ‖(euc4ToEuc2Prod p).1‖ ^ 2 ≤ (ρ / 3) ^ 2 := by
      nlinarith [norm_nonneg (euc4ToEuc2Prod p).1, hy, hδρ]
    have ha2 : ((euc4ToEuc2Prod p).2 0 - t) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 0 - t), hdt, hδρ]
    have ha3 : ((euc4ToEuc2Prod p).2 1) ^ 2 ≤ (ρ / 3) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod p).2 1), hs1, hδρ]
    nlinarith [norm_nonneg (p - seg t), hsq, ha1, ha2, ha3, hρ]
  refine ⟨δ, δ, hδ, by
      have := (min_le_left _ _ : δ ≤ min (ρ / 6) (1 / 4)).trans (min_le_right _ _); linarith,
    hδ, min_le_right _ _, ?_, hΨ_cd_all.contMDiffOn,
    fun p hp => hΨ_bij_U0 p (hρ_sub (hsub_th p hp)),
    hρ_inj.mono hsub_th⟩
  exact (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    ((isOpen_Ioo.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        euc4SndCLM.continuous)).inter
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        euc4SndCLM.continuous).abs continuous_const))

omit [SecondCountableTopology M] in
/-- Converts `SwarmGluedNeckFamily.houter_collar` into exact `P1ATorusChartPieces_piece.hseam_open`
using the inverse function theorem on `torusMap` around the seam point `z₀`! -/
theorem swarmS1_seam_open_of_outer_collar
    {g : ℕ} {u : Fin g → Euc 2} {δ : Fin g → ℝ}
    (hδ_pos : ∀ l, 0 < δ l) (hu_in : ∀ l, ‖u l‖ + δ l < 1)
    (hu_gap : Pairwise fun i l => δ i + δ l < ‖u i - u l‖)
    {F : Euc4 → M} {torusMap : Euc4 → M} {torusOpenDom : Set Euc4}
    (htor_open : IsOpen torusOpenDom)
    (htor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ torusMap torusOpenDom)
    (htor_bij : ∀ z ∈ torusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap z) ∘ torusMap) z))
    {b_q : Bool} {j : Fin g} {a_thr : ℝ} (ha_in : ‖u j‖ + δ j < a_thr)
    (hcollar : ∀ (q v : Euc 2),
      1 / 4 - 1 / 1024 < ‖q‖ → ‖q‖ < 1 / 4 + 1 / 1024 → ‖v‖ < 1 →
      torusChordMap (euc2ProdToEuc4 (q, v)) ∈ torusOpenDom ∧
      (‖u j + δ j • swarmNeckU b_q q‖ < a_thr →
        torusMap (torusChordMap (euc2ProdToEuc4 (q, v))) =
          F (euc2ProdToEuc4 (u j + δ j • swarmNeckU b_q q, v))))
    (p : StandardHandle) (hp_r : ‖(p.1 : Euc 2) - u j‖ = δ j) (hp_v : (p.2 : Euc 2) ∈ OpenD2) :
    ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
      W ⊆ F '' (handleToEuc4 '' (handleInterior ∩
        {q : StandardHandle | ∀ l, δ l < ‖(q.1 : Euc 2) - u l‖})) ∪
        (torusMap '' modelPuncturedTorus4DInt) ∪
        F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - u j‖ = δ j} ∩
          {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2})) := by
  classical
  let s₀ : Euc 2 := (δ j)⁻¹ • ((p.1 : Euc 2) - u j)
  have hs₀ : ‖s₀‖ = 1 := by
    dsimp only [s₀]; rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (hδ_pos j)).le, hp_r,
      inv_mul_cancel₀ (hδ_pos j).ne']
  let q₀ : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q s₀
  have hq₀ : ‖q₀‖ = 1 / 4 := by
    dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, hs₀, mul_one]
  have hv₀ : ‖(p.2 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hp_v
  let z₀ : Euc4 := torusChordMap (euc2ProdToEuc4 (q₀, p.2.1))
  have hnu₀ : swarmNeckU b_q q₀ = s₀ := by
    unfold swarmNeckU; rw [hq₀]; dsimp only [q₀]
    rw [map_smul, map_smul, tgReflX2D_invol, smul_smul]; norm_num
  have hpx : u j + δ j • s₀ = p.1.1 := by
    dsimp only [s₀]; rw [smul_smul, mul_inv_cancel₀ (hδ_pos j).ne', one_smul, add_sub_cancel]
  have hcol0 := hcollar q₀ p.2.1 (by linarith [hq₀]) (by linarith [hq₀]) hv₀
  have hz₀_dom : z₀ ∈ torusOpenDom := hcol0.1
  have hz₀_eq : torusMap z₀ = F (handleToEuc4 p) := by
    dsimp only [z₀]; rw [hcol0.2 (by rw [hnu₀, hpx]; exact (by
      calc ‖(p.1 : Euc 2)‖ = ‖u j + ((p.1 : Euc 2) - u j)‖ := by rw [add_sub_cancel]
        _ ≤ ‖u j‖ + ‖(p.1 : Euc 2) - u j‖ := norm_add_le _ _
        _ = ‖u j‖ + δ j := by rw [hp_r]
        _ < a_thr := ha_in)), hnu₀, hpx]; rfl
  -- Choose tight radial collar margin `ε_q` so `u j + δ j • swarmNeckU b_q q` stays inside `OpenD2 ∩ ball 0 a_thr`
  -- and strictly outside all other puncture discs `closedBall (u l) (δ l)` (`l ≠ j`).
  have hmargin : ∃ m : ℝ, 0 < m ∧ ‖u j‖ + (1 + m) * δ j < min 1 a_thr ∧
      ∀ l : Fin g, l ≠ j → (1 + m) * δ j + δ l < ‖u j - u l‖ := by
    let gapL : Fin g → ℝ := fun l =>
      if h : l = j then (min 1 a_thr - (‖u j‖ + δ j)) / (2 * δ j)
      else (‖u j - u l‖ - (δ j + δ l)) / (2 * δ j)
    have hgap_pos : ∀ l : Fin g, 0 < gapL l := fun l => by
      dsimp only [gapL]; split_ifs with h
      · exact div_pos (by linarith [lt_min (hu_in j) ha_in]) (by positivity [hδ_pos j])
      · exact div_pos (by linarith [hu_gap (Ne.symm h)]) (by positivity [hδ_pos j])
    let m : ℝ := Finset.univ.inf' ⟨j, Finset.mem_univ j⟩ gapL
    have hm_pos : 0 < m := (Finset.lt_inf'_iff _).mpr fun l _ => hgap_pos l
    refine ⟨m, hm_pos, ?_, ?_⟩
    · have hmj : m ≤ gapL j := Finset.inf'_le gapL (Finset.mem_univ j)
      dsimp only [gapL] at hmj; rw [dite_eq_left rfl, le_div_iff₀ (by positivity [hδ_pos j])] at hmj
      nlinarith [hδ_pos j, lt_min (hu_in j) ha_in]
    · intro l hlj
      have hml : m ≤ gapL l := Finset.inf'_le gapL (Finset.mem_univ l)
      dsimp only [gapL] at hml; rw [dite_eq_right hlj, le_div_iff₀ (by positivity [hδ_pos j])] at hml
      nlinarith [hδ_pos j, hu_gap (Ne.symm hlj)]
  obtain ⟨m, hm_pos, hm_in, hm_gap⟩ := hmargin
  let ε_q : ℝ := min (1 / 1024) (m / 8)
  have hεq : 0 < ε_q := lt_min (by norm_num) (by positivity)
  let U_col : Set Euc4 := torusChordOpenDom ∩
    {z | 1 / 4 - ε_q < ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 1 / 4 + ε_q ∧
         ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ < 1}
  have hUcol_open : IsOpen U_col :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
        ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
  have hz₀_cd := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q₀, p.2.1))
    (by rw [euc4ToEuc2Prod_euc2ProdToEuc4, hq₀]; norm_num)
    (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)
  have hz₀_Ucol : z₀ ∈ U_col := by
    refine ⟨hz₀_cd.1, ?_, ?_, ?_⟩ <;> dsimp only [z₀] <;>
      rw [hz₀_cd.2, euc4ToEuc2Prod_euc2ProdToEuc4]
    · linarith [hq₀, hεq]
    · linarith [hq₀, hεq]
    · exact hv₀
  let ch := chartAt Euc4 (torusMap z₀)
  have htf_cd : ContDiffAt ℝ ∞ (ch ∘ torusMap) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := torusMap z₀)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
        (htor_cd.contMDiffAt (htor_open.mem_nhds hz₀_dom)))
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ torusMap) z₀)
    (LinearMap.ker_eq_bot.mpr (htor_bij z₀ hz₀_dom).1)
    (LinearMap.range_eq_top.mpr (htor_bij z₀ hz₀_dom).2)
  have hstr : HasStrictFDerivAt (ch ∘ torusMap) (L : Euc4 →L[ℝ] Euc4) z₀ :=
    htf_cd.hasStrictFDerivAt_fderiv (by simp)
  let loc := hstr.toOpenPartialHomeomorph (ch ∘ torusMap)
  have hsrc : z₀ ∈ loc.source := hstr.mem_toOpenPartialHomeomorph_source
  have hVz_open : IsOpen (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source) :=
    ((htor_cd.continuousOn.mono inter_subset_right).isOpen_inter_preimage
      (hUcol_open.inter htor_open) ch.open_source).inter loc.open_source
  let W_euc : Set Euc4 := loc.target ∩ loc.symm ⁻¹'
    (U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source)
  let W : Set M := ch.source ∩ ch ⁻¹' W_euc
  have hW_open : IsOpen W :=
    ch.continuousOn.isOpen_inter_preimage ch.open_source
      (loc.continuousOn_symm.isOpen_inter_preimage loc.open_target hVz_open)
  refine ⟨W, hW_open, ?_, ?_⟩
  · rw [← hz₀_eq]
    refine ⟨mem_chart_source Euc4 _, loc.map_source hsrc, ?_⟩
    change loc.symm (loc z₀) ∈ U_col ∩ torusOpenDom ∩ torusMap ⁻¹' ch.source ∩ loc.source
    rw [loc.left_inv hsrc]
    exact ⟨⟨⟨hz₀_Ucol, hz₀_dom⟩, mem_chart_source Euc4 _⟩, hsrc⟩
  · intro y hy
    set z := loc.symm (ch y)
    have hzU : z ∈ U_col := hy.2.2.1.1.1
    have hy_eq : y = torusMap z := (ch.injOn hy.2.2.1.2 hy.1 (loc.right_inv hy.2.1)).symm
    rw [hy_eq]
    set q := (euc4ToEuc2Prod (torusChordInv z)).1
    set v := (euc4ToEuc2Prod (torusChordInv z)).2
    have hq_lo : 1 / 4 - ε_q < ‖q‖ := hzU.2.1
    have hq_hi : ‖q‖ < 1 / 4 + ε_q := hzU.2.2.1
    have hv_lt : ‖v‖ < 1 := hzU.2.2.2
    have hz_rec : z = torusChordMap (euc2ProdToEuc4 (q, v)) := by
      dsimp only [q, v]; rw [euc2ProdToEuc4_euc4ToEuc2Prod, torusChordMap_torusChordInv hzU.1]
    rcases lt_trichotomy (1 / 4 : ℝ) ‖q‖ with hgt | heq | hlt
    · -- `‖q‖ > 1/4` ⇒ `z ∈ modelPuncturedTorus4DInt`!
      left; right
      refine ⟨z, ?_, rfl⟩
      rw [hz_rec]; unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have hε_le : ε_q ≤ 1 / 1024 := min_le_left _ _
      have hq_le2 : ‖q‖ ≤ 2 := by linarith [hq_hi, hε_le]
      have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans hq_le2
      have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans hq_le2
      refine ⟨((⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq0)⟩,
        ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq1)⟩),
        ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩), ⟨?_, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩
      change (1 / 16 : ℝ) < ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
      have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hsq]; nlinarith [hgt]
    · -- `‖q‖ = 1/4` ⇒ seam point `‖x' - u j‖ = δ j` with `v ∈ OpenD2`!
      right
      have hε_le : ε_q ≤ 1 / 1024 := min_le_left _ _
      have hun : ‖swarmNeckU b_q q‖ = 1 := by
        rw [s1_norm_swarmNeckU b_q (by linarith) (by linarith), ← heq]; norm_num
      let x' : Euc 2 := u j + δ j • swarmNeckU b_q q
      have hxn : ‖x'‖ < min 1 a_thr := by
        calc ‖x'‖ ≤ ‖u j‖ + ‖δ j • swarmNeckU b_q q‖ := norm_add_le _ _
          _ = ‖u j‖ + δ j := by rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le, hun, mul_one]
          _ < min 1 a_thr := lt_min (hu_in j) ha_in
      let qH : StandardHandle :=
        (⟨x', mem_closedBall_zero_iff.mpr (hxn.trans_le (min_le_left _ _)).le⟩,
         ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩)
      refine ⟨handleToEuc4 qH, ⟨qH, ⟨?_, mem_ball_zero_iff.mpr hv_lt⟩, rfl⟩, ?_⟩
      · change ‖u j + δ j • swarmNeckU b_q q - u j‖ = δ j
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ_pos j).le, hun, mul_one]
      · rw [hz_rec]
        exact ((hcollar q v (by linarith) (by linarith) hv_lt).2
          (hxn.trans_le (min_le_right _ _))).symm
    · -- `‖q‖ < 1/4` ⇒ retained open interior `handleInterior ∩ {∀ l, δ l < ‖x' - u l‖}`!
      left; left
      have hε_le : ε_q ≤ 1 / 1024 := min_le_left _ _
      have hε_m : 8 * ε_q ≤ m := by linarith [min_le_right (1 / 1024) (m / 8)]
      have hun : ‖swarmNeckU b_q q‖ = 3 - 8 * ‖q‖ :=
        s1_norm_swarmNeckU b_q (by linarith) (by linarith)
      have hun_gt : 1 < ‖swarmNeckU b_q q‖ := by linarith
      have hun_lt : ‖swarmNeckU b_q q‖ < 1 + m := by linarith
      let x' : Euc 2 := u j + δ j • swarmNeckU b_q q
      have hdist_j : ‖x' - u j‖ = δ j * ‖swarmNeckU b_q q‖ := by
        dsimp only [x']; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hδ_pos j).le]
      have hxn : ‖x'‖ < min 1 a_thr := by
        calc ‖x'‖ ≤ ‖u j‖ + ‖δ j • swarmNeckU b_q q‖ := norm_add_le _ _
          _ = ‖u j‖ + ‖swarmNeckU b_q q‖ * δ j := by
                rw [norm_smul, Real.norm_of_nonneg (hδ_pos j).le, mul_comm]
          _ ≤ ‖u j‖ + (1 + m) * δ j := by nlinarith [hδ_pos j, hun_lt]
          _ < min 1 a_thr := hm_in
      let qH : StandardHandle :=
        (⟨x', mem_closedBall_zero_iff.mpr (hxn.trans_le (min_le_left _ _)).le⟩,
         ⟨v, mem_closedBall_zero_iff.mpr hv_lt.le⟩)
      refine ⟨handleToEuc4 qH, ⟨qH, ⟨⟨mem_ball_zero_iff.mpr (hxn.trans_le (min_le_left _ _)),
        mem_ball_zero_iff.mpr hv_lt⟩, ?_⟩, rfl⟩, ?_⟩
      · intro l
        by_cases hlj : l = j
        · subst hlj; change δ l < ‖x' - u l‖; rw [hdist_j]; nlinarith [hδ_pos l, hun_gt]
        · change δ l < ‖x' - u l‖
          have htri : ‖u j - u l‖ ≤ ‖x' - u j‖ + ‖x' - u l‖ := by
            calc ‖u j - u l‖ = ‖(u j - x') + (x' - u l)‖ := by abel_nf
              _ ≤ ‖u j - x'‖ + ‖x' - u l‖ := norm_add_le _ _
              _ = ‖x' - u j‖ + ‖x' - u l‖ := by rw [norm_sub_rev]
          have hgap := hm_gap l hlj
          rw [hdist_j] at htri
          nlinarith [hδ_pos j, hun_lt, htri, hgap]
      · rw [hz_rec]
        exact ((hcollar q v (by linarith) (by linarith) hv_lt).2
          (hxn.trans_le (min_le_right _ _))).symm

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- 5-link control-diameter bound for a neck + parallel torus union: whenever every point of `K_neck`
is within `stage4PieceRadius_A3 η` (symmetrically) of some point on a guide arc `γ ⊆ W_l.core`, and
`γ` meets `T_set` (which also has `stage4PieceRadius_A3 η` diameter), the union `K_neck ∪ T_set`
has `HasControlDiameter r (stage4LoopFillRadius_A3 η)`! -/
theorem swarmS1_control_diameter_neck_union
    {r : M → HalfLine} {η : ControlRadius}
    {K_neck γ T_set : Set M}
    (hγ_small : HasControlDiameter r (stage4PieceRadius_A3 η) γ)
    (hT_small : HasControlDiameter r (stage4PieceRadius_A3 η) T_set)
    (hmeet : (γ ∩ T_set).Nonempty)
    (hK_near : ∀ x ∈ K_neck, ∃ a ∈ γ,
      dist (r x) (r a) < stage4PieceRadius_A3 η (r x) ∧
      dist (r a) (r x) < stage4PieceRadius_A3 η (r a)) :
    HasControlDiameter r (stage4LoopFillRadius_A3 η) (K_neck ∪ T_set) := by
  let δ := stage4PieceRadius_A3 η
  have hhop : ∀ x ∈ K_neck ∪ T_set, ∃ a ∈ γ,
      dist (r x) (r a) < δ (r x) ∧ dist (r a) (r x) < δ (r a) := by
    intro x hx
    rcases hx with hxK | hxT
    · exact hK_near x hxK
    · obtain ⟨q, hqγ, hqT⟩ := hmeet
      exact ⟨q, hqγ, hT_small x hxT q hqT, hT_small q hqT x hxT⟩
  refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
  obtain ⟨ax, hax, hxa, _⟩ := hhop x hx
  obtain ⟨ay, hay, _, hay_y⟩ := hhop y hy
  refine ⟨fun i => if i.1 = 0 then x else if i.1 = 1 then ax else if i.1 = 2 then ay else y,
    rfl, rfl, fun i => ?_⟩
  change dist _ _ < δ _
  fin_cases i
  · exact hxa
  · exact hγ_small ax hax ay hay
  · exact hay_y
  · simp [δ.pos]
  · simp [δ.pos]

end GuideAndSeamHelpers

/-! ## Section 4: Separated Base Families Controlling Both Retained Bases and Kept Local-Fill Balls -/

section KeptSeparatedBases

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Full kept handle domain of Whitney disc `k`: excludes ONLY the open tubed puncture discs,
keeping the entire retained base AND every closed `.localFill` puncture disc! -/
def swarmS1KeptDom (Qv : P1APreparedStage3Output_v4 η P)
    (plan : SwarmS1PuncturePlan Qv)
    (δ : ∀ k : Qv.Q.S.κ, (swarmS1Choice Qv k).Sizes) (k : Qv.Q.S.κ) : Set StandardHandle :=
  {p : StandardHandle | ∀ j : Fin (swarmS1Choice Qv k).g,
    plan.isTubed ⟨k, j⟩ = true → (δ k).1 j ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖}

private lemma s1_preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private lemma s1_preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) := by
  have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
      affDisc4D_leftInv _ (by norm_num)).injective
  have h1 : Function.Injective (thinNormalMap4D ρ (2 * a)) :=
    (show Function.LeftInverse (thinNormalInv4D ρ (2 * a)) (thinNormalMap4D ρ (2 * a)) from
      thinNormalMap4D_leftInv hρ hρ').injective
  have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
      affDisc4D_rightInv _ (by norm_num)).injective
  exact h2.comp (h1.comp h0)

private lemma s1_preparedThinMap_bijective_fderiv {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1 / 2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a)
    (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))

omit [SecondCountableTopology M] in
private lemma s1_disc_exists_open_bij_fderiv
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ U : Set Euc4, IsOpen U ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := by
  have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
      ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (D.extMap z₀)
    let V₀ : Set Euc4 := D.extMap ⁻¹' e.source
    have hV₀_open : IsOpen V₀ := e.open_source.preimage D.contMDiff_extMap.continuous
    have hcd : ContDiffOn ℝ ∞ (e ∘ D.extMap) V₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          D.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) V₀ := by
      have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ D.extMap)) V₀ :=
        hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ D.extMap)) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
    · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap (hD p)
      have hunit : IsUnit (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap :=
        ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
          LinearMap.ext fun x => eqv.apply_symm_apply x,
          LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have hinj_e : Function.Injective (fderiv ℝ (e ∘ D.extMap) z) := fun a b hab => by
        have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
        change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) a =
            ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) b at h1
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        simpa [hinv] using h1
      have hbij_e : Function.Bijective (fderiv ℝ (e ∘ D.extMap) z) :=
        ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
      exact s1_chart_conj_bij_euc4_gen isOpen_univ D.contMDiff_extMap.contMDiffOn
        (Set.mem_univ z) hz.1 (mem_chart_source Euc4 _) hbij_e
  choose V hV_open hV_mem hV_bij using hpt
  refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
  · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
    have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    exact Set.mem_iUnion.mpr ⟨p, hpz ▸ hV_mem p⟩
  · rcases Set.mem_iUnion.mp hz with ⟨p, hp⟩
    exact hV_bij p z hp

/-- **Upgraded Separated Base Families (`swarmS1_separatedBaseFamilies_with_kept`)**:
Given ANY puncture sizes `δ`, ANY lower band threshold `a_min k < 1 / 2` such that every outer band
`W_k.framing '' {a_min k ≤ ‖p.1‖}` avoids all foreign `W_m.core` (`m ≠ k`), and ANY positive
thinning cap `ρ_cap k`, builds `B : P1ASeparatedBaseFamilies_piece Qv.Q C δ` together with
`a_min k ≤ B.a k`, `(B.base k).ρmax ≤ ρ_cap k`, AND global injectivity + `interior (B.N k)`
containment on an open regular injective chart `V` covering ALL of `swarmS1KeptDom Qv plan δ k`
(retained base + all kept local-fill balls!) for every `ρ : (B.base k).Thinning`! -/
theorem swarmS1_separatedBaseFamilies_with_kept
    (Qv : P1APreparedStage3Output_v4 η P) (plan : SwarmS1PuncturePlan Qv)
    (δ : ∀ k : Qv.Q.S.κ, (swarmS1Choice Qv k).Sizes)
    (a_min : Qv.Q.S.κ → ℝ)
    (ha_lo : ∀ k, Qv.Q.bandStart k < a_min k)
    (ha_hi : ∀ k, a_min k < 1 / 2)
    (hBand_foreign : ∀ k l, k ≠ l →
      Disjoint ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_min k ≤ ‖(p.1 : Euc 2)‖})
        (Set.range (Qv.Q.S.whitney l).core))
    (hBand_pw : Pairwise fun k l : Qv.Q.S.κ =>
      Disjoint ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_min k ≤ ‖(p.1 : Euc 2)‖})
        ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_min l ≤ ‖(p.1 : Euc 2)‖}))
    (ρ_cap : Qv.Q.S.κ → ℝ) (hρ_cap : ∀ k, 0 < ρ_cap k) :
    ∃ B : P1ASeparatedBaseFamilies_piece Qv.Q (swarmS1Choice Qv) δ,
      (∀ k, a_min k ≤ B.a k) ∧
      (∀ k, (B.base k).ρmax ≤ ρ_cap k) ∧
      (∀ k (ρ : (B.base k).Thinning),
        Set.InjOn ((B.base k).F ρ) (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ∧
        (B.base k).F ρ '' (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ⊆ interior (B.N k) ∧
        ∃ V : Set Euc4, IsOpen V ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((B.base k).F ρ) V ∧
          (∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 ((B.base k).F ρ z) ∘ (B.base k).F ρ) z)) ∧
          Set.InjOn ((B.base k).F ρ) V ∧
          (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ⊆ V) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let K_dom (k : Qv.Q.S.κ) : Set StandardHandle :=
    swarmS1KeptDom Qv plan δ k ∩ {p : StandardHandle | (p.2 : Euc 2) = 0 ∨ a_min k ≤ ‖(p.1 : Euc 2)‖}
  have hKept_cl : ∀ k, IsClosed (swarmS1KeptDom Qv plan δ k) := fun k => by
    have hEq : swarmS1KeptDom Qv plan δ k =
        ⋂ j : {j : Fin (swarmS1Choice Qv k).g // plan.isTubed ⟨k, j⟩ = true},
          {p : StandardHandle | (δ k).1 j.1 ≤ ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j.1‖} := by
      ext p; simp [swarmS1KeptDom]
    rw [hEq]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hKdom_cl : ∀ k, IsClosed (K_dom k) := fun k =>
    (hKept_cl k).inter
      ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm))
  let A_set (k : Qv.Q.S.κ) : Set M := (Qv.Q.S.whitney k).framing '' K_dom k
  have hA_cpt : ∀ k, IsCompact (A_set k) := fun k =>
    (hKdom_cl k).isCompact.image (Qv.Q.S.whitney k).framing.continuous
  have hA_sub_fr : ∀ k, A_set k ⊆ Set.range (Qv.Q.S.whitney k).framing := fun k =>
    image_subset_range _ _
  have hA_obs : ∀ k, Disjoint (A_set k) (stage3WhitneyObstacle P Qv.Q.S.F') := fun k =>
    (Qv.Q.S.whitney k).disjoint_K.mono_left (hA_sub_fr k)
  have hA_lf : LocallyFinite A_set := Qv.Q.S.whitney_lf.subset hA_sub_fr
  have hA_small : ∀ k, HasControlDiameter r
      (chainControlRadius (stage4LoopFillRadius_A3 η) 3 (by omega)) (A_set k) := fun k =>
    (hasControlDiameter_mono_radius
      (fun t => chainControlRadius_antitone_N (stage4LoopFillRadius_A3 η)
        (N₁ := 3) (N₂ := 5) (by omega) (by omega) (by omega) t)
      (Qv.Q.S.whitney_small k)).mono (hA_sub_fr k)
  have hA_pw : Pairwise (Disjoint on A_set) := by
    intro k l hkl
    change Disjoint (A_set k) (A_set l)
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hpK, hpB⟩, rfl⟩ ⟨q, ⟨hqK, hqB⟩, hEq⟩
    rcases hpB with hp0 | hpa
    · have hp_core : (Qv.Q.S.whitney k).framing p = (Qv.Q.S.whitney k).core p.1 := by
        change (Qv.Q.S.whitney k).framing p = (Qv.Q.S.whitney k).framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact congrArg _ (Prod.ext rfl (Subtype.ext hp0))
      rcases hqB with hq0 | hqa
      · have hq_core : (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).core q.1 := by
          change (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact congrArg _ (Prod.ext rfl (Subtype.ext hq0))
        have hkl_eq := plan.kept_core_inj k l p.1 q.1
          (fun j hj hju => by
            have := hpK j hj; rw [hju, sub_self, norm_zero] at this
            linarith [(swarmS1Choice Qv k).size_pos (δ k) j])
          (fun j hj hju => by
            have := hqK j hj; rw [hju, sub_self, norm_zero] at this
            linarith [(swarmS1Choice Qv l).size_pos (δ l) j])
          (hp_core.symm.trans (hEq.symm.trans hq_core))
        exact hkl (congrArg Prod.fst hkl_eq)
      · exact Set.disjoint_left.mp (hBand_foreign l k hkl.symm) ⟨q, hqa, rfl⟩
          ⟨p.1, hp_core.symm.trans hEq.symm⟩
    · rcases hqB with hq0 | hqa
      · have hq_core : (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).core q.1 := by
          change (Qv.Q.S.whitney l).framing q = (Qv.Q.S.whitney l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact congrArg _ (Prod.ext rfl (Subtype.ext hq0))
        exact Set.disjoint_left.mp (hBand_foreign k l hkl) ⟨p, hpa, rfl⟩
          ⟨q.1, hq_core.symm.trans hEq⟩
      · exact Set.disjoint_left.mp (hBand_pw hkl) ⟨p, hpa, rfl⟩ ⟨q, hqa, hEq⟩
  obtain ⟨N, hNcpt, hAN, hNK, hNPW, hNLF, hNsmall⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r
      Qv.Q.S.isClosed_obstacleW hA_cpt hA_obs hA_pw hA_lf hA_small
  -- Per-label thinning bound `R k ≤ ρ_cap k` ensuring injectivity on `swarmS1KeptDom` AND `⊆ interior (N k)`
  have hper (k : Qv.Q.S.κ) : ∃ (Rk : ℝ), 0 < Rk ∧ Rk ≤ ρ_cap k ∧ Rk ≤ 1 ∧
      ∃ (Uk : Set Euc4), IsOpen Uk ∧
        (∀ z ∈ Uk, Function.Bijective (fderiv ℝ (chartAt Euc4 ((Qv.Q.S.whitney k).extMap z) ∘
          (Qv.Q.S.whitney k).extMap) z)) ∧
        Set.InjOn (Qv.Q.S.whitney k).extMap Uk ∧
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ Rk →
          let F := (Qv.Q.S.whitney k).extMap ∘ preparedThinMap ρ (a_min k)
          Set.InjOn F (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ∧
          F '' (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ⊆ interior (N k) ∧
          preparedThinMap ρ (a_min k) '' (handleToEuc4 '' swarmS1KeptDom Qv plan δ k) ⊆ Uk := by
    let W := Qv.Q.S.whitney k
    obtain ⟨U, hUopen, hUcont, hUbij⟩ := s1_disc_exists_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv k)
    let U' : Set Euc4 := U ∩ W.extMap ⁻¹' interior (N k)
    have hU'_open : IsOpen U' := hUopen.inter (isOpen_interior.preimage W.contMDiff_extMap.continuous)
    have hK_cpt : IsCompact (handleToEuc4 '' K_dom k) :=
      (hKdom_cl k).isCompact.image isEmbedding_handleToEuc4.continuous
    have hK_sub : handleToEuc4 '' K_dom k ⊆ U' := by
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨hUcont ?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
        rw [euc4ToEuc2Prod_handleToEuc4]
        exact ⟨mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2⟩
      · change W.extMap (handleToEuc4 p) ∈ interior (N k)
        rw [W.extMap_eq]; exact hAN k ⟨p, hp, rfl⟩
    have hK_inj : Set.InjOn W.extMap (handleToEuc4 '' K_dom k) := by
      rintro _ ⟨p, ⟨hpK, hpB⟩, rfl⟩ _ ⟨q, ⟨hqK, hqB⟩, rfl⟩ hEq
      have hfr : W.framing p = W.framing q := (W.extMap_eq p).symm.trans (hEq.trans (W.extMap_eq q))
      apply congrArg handleToEuc4
      by_cases hp0 : (p.2 : Euc 2) = 0
      · by_cases hq0 : (q.2 : Euc 2) = 0
        · have hpc : W.framing p = W.core p.1 :=
            congrArg W.framing (Prod.ext rfl (Subtype.ext hp0))
          have hqc : W.framing q = W.core q.1 :=
            congrArg W.framing (Prod.ext rfl (Subtype.ext hq0))
          have hx := plan.kept_core_inj k k p.1 q.1
            (fun j hj hju => by
              have := hpK j hj; rw [hju, sub_self, norm_zero] at this
              linarith [(swarmS1Choice Qv k).size_pos (δ k) j])
            (fun j hj hju => by
              have := hqK j hj; rw [hju, sub_self, norm_zero] at this
              linarith [(swarmS1Choice Qv k).size_pos (δ k) j])
            (hpc.symm.trans (hfr.trans hqc))
          exact Prod.ext (congrArg Prod.snd hx) (Subtype.ext (hp0.trans hq0.symm))
        · exact Qv.Q.band_regular_injective k p q
            (hpB.imp id (fun h => (ha_lo k).le.trans h))
            (hqB.imp id (fun h => (ha_lo k).le.trans h)) (Or.inr hq0) hfr
      · exact Qv.Q.band_regular_injective k p q
          (hpB.imp id (fun h => (ha_lo k).le.trans h))
          (hqB.imp id (fun h => (ha_lo k).le.trans h)) (Or.inl hp0) hfr
    obtain ⟨ε, hε, hε_sub, hε_inj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
      hU'_open hK_cpt hK_sub W.contMDiff_extMap.contMDiffOn (fun z hz => hUbij z hz.1) hK_inj
    let Rk : ℝ := min (min (ρ_cap k) 1) (ε / 2)
    have hRk_pos : 0 < Rk := lt_min (lt_min (hρ_cap k) zero_lt_one) (half_pos hε)
    refine ⟨Rk, hRk_pos, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), Metric.thickening ε (handleToEuc4 '' K_dom k),
      Metric.isOpen_thickening, fun z hz => hUbij z (hε_sub hz).1, hε_inj, fun ρ hρ0 hρle => ?_⟩
    have hρ1 : ρ ≤ 1 := hρle.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hρε : ρ < ε := hρle.trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hnear : ∀ p ∈ swarmS1KeptDom Qv plan δ k,
        preparedThinMap ρ (a_min k) (handleToEuc4 p) ∈ Metric.thickening ε (handleToEuc4 '' K_dom k) := by
      intro p hp
      have hsc_bd := thinNormalScale_bounds (r₀ := 2 * a_min k) hρ1 (2 * ‖(p.1 : Euc 2)‖)
      let mapH : StandardHandle :=
        (p.1, ⟨thinNormalScale ρ (2 * a_min k) (2 * ‖(p.1 : Euc 2)‖) • (p.2 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hsc_bd.1)]
          nlinarith [hsc_bd.1, hsc_bd.2, hρ0, norm_nonneg (p.2 : Euc 2),
            mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hm : preparedThinMap ρ (a_min k) (handleToEuc4 p) = handleToEuc4 mapH :=
        preparedThinMap_product_eq_v3 ρ (a_min k) p.1 p.2
      by_cases hge : a_min k ≤ ‖(p.1 : Euc 2)‖
      · rw [hm]; exact Metric.self_subset_thickening hε _ ⟨mapH, ⟨hp, Or.inr hge⟩, rfl⟩
      · push Not at hge
        let p0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p0, ⟨p0, ⟨hp, Or.inl rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        change ‖preparedThinMap ρ (a_min k) (euc2ProdToEuc4 (p.1.1, p.2.1)) -
          euc2ProdToEuc4 (p.1.1, 0)‖ < ε
        rw [preparedThinMap_product_eq_v3,
          thinNormalScale_eq_rho (by linarith [ha_hi k] : 2 * a_min k < 1) (by linarith)]
        have hs := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hs
        exact (hs.trans (mul_le_of_le_one_right hρ0.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
      exact s1_preparedThinMap_injective hρ0 hρ1 (hε_inj (hnear p₁ hp₁) (hnear p₂ hp₂) hEq)
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact (hε_sub (hnear p hp)).2
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hnear p hp
  choose R hR_pos hR_cap hR_one U hU_open hU_bij hU_inj hR_prop using hper
  let baseSub (k : Qv.Q.S.κ) :=
    (swarmS1Choice Qv k).baseFamilyBoundedAt_v3 (δ k) (a_min k) (ha_lo k).le (ha_hi k) (R k) (hR_pos k)
  let B : P1ASeparatedBaseFamilies_piece Qv.Q (swarmS1Choice Qv) δ :=
    { a := a_min
      a_room := fun k => ⟨ha_lo k, ha_hi k⟩
      base := fun k => (baseSub k).1
      N := N
      N_compact := hNcpt
      N_separated := hNPW
      N_lf := hNLF
      N_clear := hNK
      N_small := hNsmall
      base_sub := fun k ρ => by
        have hle : ρ.1 ≤ R k := ρ.2.2.trans (baseSub k).2
        have hp := (hR_prop k ρ.1 ρ.2.1 hle).2.1
        refine subset_trans (image_mono (image_mono ?_)) hp
        exact fun p hret j _ => hret j }
  refine ⟨B, fun _ => le_rfl, fun k => (baseSub k).2.trans (hR_cap k), fun k ρ => ?_⟩
  have hle : ρ.1 ≤ R k := ρ.2.2.trans (baseSub k).2
  have hp := hR_prop k ρ.1 ρ.2.1 hle
  have ha0 : 0 < a_min k := (Qv.Q.bandStart_pos k).trans (ha_lo k)
  have hT_cd : ContDiff ℝ ∞ (preparedThinMap ρ.1 (a_min k)) :=
    s1_preparedThinMap_smooth ha0 (ha_hi k)
  have hT_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ (preparedThinMap ρ.1 (a_min k)) z) :=
    fun z => s1_preparedThinMap_bijective_fderiv ρ.2.1 (ρ.2.2.trans (baseSub k).1.ρmax_le) ha0 (ha_hi k) z
  refine ⟨hp.1, hp.2.1, preparedThinMap ρ.1 (a_min k) ⁻¹' U k,
    (hU_open k).preimage hT_cd.continuous,
    ((Qv.Q.S.whitney k).contMDiff_extMap.comp hT_cd.contMDiff).contMDiffOn,
    fun z hz => ?_,
    fun x hx y hy hEq => s1_preparedThinMap_injective ρ.2.1 (ρ.2.2.trans (baseSub k).1.ρmax_le)
      (hU_inj k hx hy hEq),
    fun z hz => hp.2.2 ⟨z, hz, rfl⟩⟩
  let W := Qv.Q.S.whitney k
  let y := preparedThinMap ρ.1 (a_min k) z
  have hWy_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (W.extMap y) ∘ W.extMap) y :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := W.extMap y)).contMDiffAt
          ((chartAt Euc4 (W.extMap y)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp y
        W.contMDiff_extMap.contMDiffAt)
  change Function.Bijective (fderiv ℝ ((chartAt Euc4 (W.extMap y) ∘ W.extMap) ∘
    preparedThinMap ρ.1 (a_min k)) z)
  rw [fderiv_comp z (hWy_cd.differentiableAt (by simp)) (hT_cd.contDiffAt.differentiableAt (by simp))]
  exact (hU_bij k y hz).comp (hT_bij z)

end KeptSeparatedBases

#print axioms exists_swarmS1PuncturePlan
#print axioms SwarmS1PuncturePlan.tubed_fiber_finite
#print axioms swarmS1_whitney_hits_parTorus_transverse
#print axioms swarmS1_guide_strip_chart
#print axioms swarmS1_seam_open_of_outer_collar
#print axioms swarmS1_control_diameter_neck_union
#print axioms swarmS1_separatedBaseFamilies_with_kept

end Poincare4DModern.Core
