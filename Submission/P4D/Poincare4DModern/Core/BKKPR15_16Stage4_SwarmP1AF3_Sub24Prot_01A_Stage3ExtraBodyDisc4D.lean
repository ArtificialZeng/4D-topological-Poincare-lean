import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_02_FullCleanExtra4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2b_BodyDiscCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Prep4D_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Protected Narrow-Shell Track — Module 01A: Unconditional Stage-3 `QNF + D_body` Extra Export
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_01A_Stage3ExtraBodyDisc4D`)

Zero-edit extension of `SwarmP1AExtra_02_FullCleanExtra4D` exporting the native embedded body-disc
and quarter-normal-form injectivity properties already constructed inside closed Frontier #2
(`SwarmV5Seal_03B2b_BodyDiscCore4D.swarmV5Seal_exists_body_embeddedDisc_core` + `fb.hQNF_own_inj`),
wired directly into untouched frozen `Poincare4DModern.Core.hP1A_v3` via `swarmP1AExtra_hP1A_v3_of_extra`:

1. `Sub24ProtStage3Extra η_fill P Qv hLift`:
   - `toFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift`,
   - `bandStart_eq : ∀ l, Qv.Q.bandStart l = 7 / 16`,
   - `body_disc_core`: for every corner `l`, an embedded smooth 2-disc `D_body : EmbeddedDisc2D`
     contained in `ball 0 (7 / 16)` covering EVERY `x : ClosedD2` with
     `(Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l`, mapping into
     `(Qv.Q.cornerChart l).chart.scaledEmbed '' (ModelWhitneyQuarter ∩ closedBall 0 4)`,
     on which `(Qv.Q.S.whitney l).core` is injective,
   - `body_own_core_inj`: if `(Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l` and
     `(Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y`, then `x = y`.
2. `sub24Prot_no_real_dp_in_torusCarrier`: NO genuine double point of any Whitney core
   (`(l, x) ≠ (m, y)`, `W_l.core x = W_m.core y`) can lie in ANY `Qv.swarmClosedTorusCarrier k`.
   In particular, EVERY tubed puncture AND EVERY kept partner puncture of `SwarmS1PuncturePlan`
   lies strictly outside `⋃ k, Qv.swarmClosedTorusCarrier k` (hence strictly outside `s24cParTorusShellUnion Qv`
   and `sub24NarrowClosedShellUnion Qv`).
3. `sub24Prot_exists_v5_and_extraBodyDisc`: unconditionally inhabits
   `P1AWhitneyCompletionWithExtraHyp Sub24ProtStage3ExtraPred` (zero frozen-file edits!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Stage-3 `QNF + D_body` Extra Predicate -/

section ExtraDef

/-- Extended Stage-3 clean extra bundle combining `SwarmP1AStage3ExtraFull` with the native
embedded body-disc `D_body` (`⊆ ball 0 (7 / 16)`) and own-carrier injectivity from closed
Frontier #2 (`SwarmV5Seal_03B2b_BodyDiscCore4D` + `fb.hQNF_own_inj`). -/
structure Sub24ProtStage3Extra
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (Qv : P1APreparedStage3Output_v5 η_fill P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv) : Prop where
  toFull : SwarmP1AStage3ExtraFull η_fill P Qv hLift
  bandStart_eq : ∀ l : Qv.Q.S.κ, Qv.Q.bandStart l = 7 / 16
  body_disc_core : ∀ l : Qv.Q.S.κ,
    ∃ D_body : EmbeddedDisc2D,
      D_body.disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
        x.1 ∈ D_body.disc) ∧
      (∀ x : ClosedD2, x.1 ∈ D_body.disc →
        (Qv.Q.S.whitney l).core x ∈
          (Qv.Q.cornerChart l).chart.scaledEmbed ''
            (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
      (∀ x y : ClosedD2, x.1 ∈ D_body.disc → y.1 ∈ D_body.disc →
        (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y → x = y)
  body_own_core_inj : ∀ (l : Qv.Q.S.κ) (x y : ClosedD2),
    (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
    (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney l).core y →
    x = y
  body_quarter_chart : ∀ l : Qv.Q.S.κ,
    ∃ D_q : EmbeddedDisc2D,
      D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (0 : Euc 2) ∉ D_q.openImg ∧
      (∀ x : ClosedD2, (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier l →
        x.1 ∈ D_q.openImg ∧ ‖D_q.φ_inv x.1‖ ^ 2 ≤ 25 / 128) ∧
      (∀ u : Euc 2, u ∈ Metric.ball (0 : Euc 2) 2 →
        discCoreMap4D (Qv.Q.S.whitney l) (D_q.φ u) =
          (Qv.Q.cornerChart l).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0]))

/-- `ExtraPred` wrapper for `P1AWhitneyCompletionWithExtraHyp` / `swarmP1AExtra_hP1A_v3_of_extra`. -/
def Sub24ProtStage3ExtraPred :
    ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (Qv : P1APreparedStage3Output_v5 η_fill P),
      SwarmCliffordModelLiftEq_v5 Qv → Prop :=
  fun η_fill _ _ _ _ _ _ _ _ P Qv hLift => Sub24ProtStage3Extra η_fill P Qv hLift

/-- **No Genuine Double Point in Any Clifford Torus Carrier (`sub24Prot_no_real_dp_in_torusCarrier`)**:
Every genuine double point `(l, x) ≠ (m, y)` with `W_l.core x = W_m.core y` avoids
`Qv.swarmClosedTorusCarrier k` for ALL corners `k` (own and foreign!). -/
theorem sub24Prot_no_real_dp_in_torusCarrier
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η_fill P Qv hLift)
    {l m : Qv.Q.S.κ} {x y : ClosedD2}
    (hne : (l, x) ≠ (m, y))
    (hEq : (Qv.Q.S.whitney l).core x = (Qv.Q.S.whitney m).core y)
    (k : Qv.Q.S.κ) :
    (Qv.Q.S.whitney l).core x ∉ Qv.swarmClosedTorusCarrier k := by
  intro hCar
  by_cases hkl : k = l
  · subst hkl
    by_cases hkm : k = m
    · subst hkm
      exact hne (Prod.ext rfl (hEx.body_own_core_inj k x y hCar hEq))
    · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k m hkm)
        hCar ⟨y, hEq.symm⟩
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l hkl)
      hCar ⟨x, rfl⟩

/-- The origin `0 : ClosedD2` of every Whitney disc lies strictly outside ALL `Qv.swarmClosedTorusCarrier k`. -/
theorem sub24Prot_zero_not_mem_torusCarrier
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η_fill P Qv hLift)
    (l k : Qv.Q.S.κ) :
    (Qv.Q.S.whitney l).core ⟨0, mem_closedBall_self zero_le_one⟩ ∉ Qv.swarmClosedTorusCarrier k := by
  intro hCar
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨D_q, _, h0_not, hCov, _⟩ := hEx.body_quarter_chart k
    exact h0_not (hCov ⟨0, mem_closedBall_self zero_le_one⟩ hCar).1
  · exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l hkl)
      hCar ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩

/-- Every tubed puncture of a `SwarmS1PuncturePlan` lies strictly outside ALL `Qv.swarmClosedTorusCarrier k`. -/
theorem sub24Prot_tubed_puncture_not_mem_torusCarrier
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η_fill P Qv hLift)
    (plan : SwarmV5.SwarmS1PuncturePlan Qv)
    (i : SwarmV5.SwarmS1PIdx Qv) (hi : plan.isTubed i = true)
    (k : Qv.Q.S.κ) :
    (Qv.Q.S.whitney i.1).core (SwarmV5.swarmS1PuncPt Qv i) ∉ Qv.swarmClosedTorusCarrier k := by
  have hne : (i.1, SwarmV5.swarmS1PuncPt Qv i) ≠
      ((plan.partner i hi).1, SwarmV5.swarmS1PuncPt Qv (plan.partner i hi)) := by
    intro hEq
    have h1 : i.1 = (plan.partner i hi).1 := congrArg Prod.fst hEq
    have h2 : SwarmV5.swarmS1PuncPt Qv i = SwarmV5.swarmS1PuncPt Qv (plan.partner i hi) :=
      congrArg Prod.snd hEq
    apply plan.partner_ne i hi
    rcases i with ⟨li, ji⟩
    cases hp : plan.partner ⟨li, ji⟩ hi with
    | mk lp jp =>
      dsimp only at h1 h2
      rw [hp] at h1 h2
      subst h1
      have hju : (SwarmV5.swarmS1Choice Qv li).u ji = (SwarmV5.swarmS1Choice Qv li).u jp :=
        congrArg Subtype.val h2
      have hj : ji = jp := SwarmV5.swarmS1_u_injective Qv li hju
      subst hj; rfl
  exact sub24Prot_no_real_dp_in_torusCarrier hEx hne (plan.partner_hit i hi) k

/-- Every kept partner puncture of a `SwarmS1PuncturePlan` lies strictly outside ALL `Qv.swarmClosedTorusCarrier k`. -/
theorem sub24Prot_partner_puncture_not_mem_torusCarrier
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {Qv : P1APreparedStage3Output_v5 η_fill P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hEx : Sub24ProtStage3Extra η_fill P Qv hLift)
    (plan : SwarmV5.SwarmS1PuncturePlan Qv)
    (i : SwarmV5.SwarmS1PIdx Qv) (hi : plan.isTubed i = true)
    (k : Qv.Q.S.κ) :
    (Qv.Q.S.whitney (plan.partner i hi).1).core (SwarmV5.swarmS1PuncPt Qv (plan.partner i hi)) ∉
      Qv.swarmClosedTorusCarrier k := by
  rw [← plan.partner_hit i hi]
  exact sub24Prot_tubed_puncture_not_mem_torusCarrier hEx plan i hi k

end ExtraDef

/-! ## Section 2: Unconditional Construction from Closed Frontier #2 -/

section UncondExport

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma sub24Prot_transport_pair_fill_U_reflect
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {K₁ K₂ : Set M} {S₁ S₂ : CInfFramedSphere M K₁}
    {b : FramedDiskBoundary M K₂} {D_U : CInfFramedDisc b}
    (hcore : S₁.core = S₂.core)
    (hcoreAt : ∀ u, swarmV5SphereCoreAt S₁ u = swarmV5SphereCoreAt S₂ u)
    (h : ∃ inv : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} →
        {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ (inv p).1.1)
          (discCoreMap4D D_U) 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ p.1.1)
          (discCoreMap4D D_U) 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁.core (γS (swarmV5FinalBdyParam z))
          else D_U.core (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} →
        {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₂ (inv p).1.1)
          (discCoreMap4D D_U) 0 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₂ p.1.1)
          (discCoreMap4D D_U) 0 p.1.2.1))) ∧
      (∀ p : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2},
        ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γS ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γS ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        (∀ t, γS t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₂.core (γS (swarmV5FinalBdyParam z))
          else D_U.core (closedD2SegPath p.1.2 (inv p).1.2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  have hcp : ∀ u, S₁.core u = S₂.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hcore
  obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h
  let to1 : {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} →
      {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} :=
    fun p => ⟨p.1, (hcp p.1.1).trans p.2⟩
  let to2 : {p : SphereS2 × ClosedD2 | S₁.core p.1 = D_U.core p.2} →
      {p : SphereS2 × ClosedD2 | S₂.core p.1 = D_U.core p.2} :=
    fun p => ⟨p.1, (hcp p.1.1).symm.trans p.2⟩
  refine ⟨fun p => to2 (inv (to1 p)),
    fun p => Subtype.ext (congrArg (fun q => q.1) (hi (to1 p))),
    fun p hEq => hnf (to1 p) (Subtype.ext (congrArg (fun q => q.1) hEq)),
    fun p => by dsimp only [to1, to2]; rw [← hcoreAt, ← hcoreAt]; exact hsgn (to1 p),
    fun p => by
      obtain ⟨γS, D, h0, h1, hne, hbdy, hobs, hsm⟩ := hfill (to1 p)
      refine ⟨γS, D, h0, h1, hne, fun z => ?_, hobs, hsm⟩
      dsimp only [to1, to2]; rw [hbdy z]; split_ifs with hz
      · exact hcp _
      · rfl⟩

omit [SecondCountableTopology M] in
private lemma sub24Prot_transport_pair_fill_sym_reflect
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (bodyObs : Set M)
    {κ : Type*} (k l : κ)
    {K₁ K₂ : Set M} {S₁ S₁' : CInfFramedSphere M K₁} {S₂ S₂' : CInfFramedSphere M K₂}
    (hc1 : S₁.core = S₁'.core) (hc2 : S₂.core = S₂'.core)
    (ha1 : ∀ u, swarmV5SphereCoreAt S₁ u = swarmV5SphereCoreAt S₁' u)
    (ha2 : ∀ u, swarmV5SphereCoreAt S₂ u = swarmV5SphereCoreAt S₂' u)
    (h : ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ (inv p).1.1)
          (swarmV5SphereCoreAt S₂ (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁ p.1.1)
          (swarmV5SphereCoreAt S₂ p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁.core (γ1 (swarmV5FinalBdyParam z))
          else S₂.core (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D))) :
    ∃ inv : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} →
        {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁' (inv p).1.1)
          (swarmV5SphereCoreAt S₂' (inv p).1.2) 0 0) =
        !(decide (0 < manifoldTransverseSign4D orient (swarmV5SphereCoreAt S₁' p.1.1)
          (swarmV5SphereCoreAt S₂' p.1.2) 0 0))) ∧
      (∀ p : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2},
        ∃ (γ1 γ2 : C(Set.Icc (0 : ℝ) 1, SphereS2)) (D : C(ClosedD2, M)),
        γ1 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.1 ∧
        γ1 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.1 ∧
        γ2 ⟨0, left_mem_Icc.mpr zero_le_one⟩ = p.1.2 ∧
        γ2 ⟨1, right_mem_Icc.mpr zero_le_one⟩ = (inv p).1.2 ∧
        (∀ t, γ1 t ≠ symHitPole) ∧ (∀ t, γ2 t ≠ symHitPole) ∧
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          if 0 ≤ z.1 1 then S₁'.core (γ1 (swarmV5FinalBdyParam z))
          else S₂'.core (γ2 (swarmV5FinalBdyParam z))) ∧
        Disjoint (Set.range D) bodyObs ∧ HasControlDiameter r η_fill (Set.range D)) := by
  have h1 : ∀ u, S₁.core u = S₁'.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hc1
  have h2 : ∀ u, S₂.core u = S₂'.core u := fun u => congrArg (fun f : C(SphereS2, M) => f u) hc2
  obtain ⟨inv, hi, hnf, hsgn, hfill⟩ := h
  let to1 : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} →
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} :=
    fun p => ⟨p.1, p.2.1, ((h1 p.1.1).trans p.2.2).trans (h2 p.1.2).symm⟩
  let to2 : {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁.core p.1 = S₂.core p.2} →
      {p : SphereS2 × SphereS2 | (k, p.1) ≠ (l, p.2) ∧ S₁'.core p.1 = S₂'.core p.2} :=
    fun p => ⟨p.1, p.2.1, ((h1 p.1.1).symm.trans p.2.2).trans (h2 p.1.2)⟩
  refine ⟨fun p => to2 (inv (to1 p)),
    fun p => Subtype.ext (congrArg (fun q => q.1) (hi (to1 p))),
    fun p hEq => hnf (to1 p) (Subtype.ext (congrArg (fun q => q.1) hEq)),
    fun p => by dsimp only [to1, to2]; rw [← ha1, ← ha2, ← ha1, ← ha2]; exact hsgn (to1 p),
    fun p => by
      obtain ⟨γ1, γ2, D, h10, h11, h20, h21, hne1, hne2, hbdy, hobs, hsm⟩ := hfill (to1 p)
      refine ⟨γ1, γ2, D, h10, h11, h20, h21, hne1, hne2, fun z => ?_, hobs, hsm⟩
      dsimp only [to1, to2]; rw [hbdy z]; split_ifs with hz
      · exact h1 _
      · exact h2 _⟩

private theorem sub24Prot_exists_m2_repaired_of_base
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hEx : SwarmW09CFinalM1Extra fb pre) :
    ∃ (pre' : SwarmV5FinalM1Pre fb) (m2 : SwarmV5FinalM2 fb pre'),
      Nonempty (SwarmV5FinalM2SymFillRepaired fb pre' m2) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨pre', _, hNP, hM_n', hW_n', hM_r'⟩ := swarmV5FinalM2_reparam_MB_northPoleClear fb pre
    hEx.M_int_avoid_neck0 hEx.W_avoid_neck0
    (fun k l hkl => (hEx.M_par_avoid_foreign_ribBox k l hkl).mono_right
      (Set.image_mono swarmV5FinalM2_symRibBoxes_subset_univBox))
  obtain ⟨ε_A1, hε_A1, hStab_A1⟩ := swarmV5FinalM2_A1_exists_epsMax_stability fb pre'
  obtain ⟨ε_NP, hε_NP, hStab_NP⟩ := swarmW13_part2C_exists_epsMax_for_sym_transverse_and_fill fb pre'
  let ε_max : fb.B.S3.S.κ → ℝ := fun k => min (ε_A1 k) (ε_NP k)
  have hε_max_pos : ∀ k, 0 < ε_max k := fun k => lt_min (hε_A1 k).1 (hε_NP k).1
  obtain ⟨st0⟩ := swarmV5FinalM2_exists_step0CleanW fb pre' hW_n'
  obtain ⟨st1⟩ := swarmV5FinalM2_exists_stage1Push fb pre' st0 hM_n' hW_n' hM_r' ε_max hε_max_pos
  obtain ⟨st2⟩ := swarmV5FinalM2_exists_stage2W fb pre' st1
  have out_A1 := hStab_A1 st1.ε_sym st1.hε_pos
    (fun k => (st1.hε_le_max k).trans (min_le_left _ _)) st1.symFam
  have out_NP := hStab_NP st1.ε_sym st1.hε_pos
    (fun k => (st1.hε_le_max k).trans (min_le_right _ _)) st1.symFam
  have hThin_ex : ∀ k : fb.B.S3.S.κ,
      ∃ S' : SwarmW13SymContractionSphere (pre'.C_par k) (pre'.MA_par k) (pre'.MB_par k)
          (st1.ε_sym k) (pre'.ηM_sym k),
        S'.sphere.core = (st1.symFam.sph k).sphere.core ∧
        (∀ q w, ∃ w', S'.sphere.framing (q, w) = (st1.symFam.sph k).sphere.framing (q, w')) ∧
        Set.range S'.sphere.framing ⊆ Set.range (st1.symFam.sph k).sphere.framing ∧
        Disjoint (Set.range S'.sphere.framing)
          (⋃ l : fb.B.S3.S.κ, if l = k then (∅ : Set M) else Set.range (st2.W' l).core) := fun k => by
    let F : fb.B.S3.S.κ → Set M := fun l => if l = k then ∅ else Set.range (st2.W' l).core
    have hF_lf : LocallyFinite F := st2.hW'_lf.subset fun l => by
      dsimp only [F]; split_ifs
      · exact empty_subset _
      · exact (st2.W' l).range_core_subset
    have hZ_cl : IsClosed (⋃ l, F l) := hF_lf.isClosed_iUnion fun l => by
      dsimp only [F]; split_ifs
      · exact isClosed_empty
      · exact (isCompact_range (st2.W' l).core.continuous).isClosed
    have hZ_disj : Disjoint (Set.range (st1.symFam.sph k).sphere.core) (⋃ l, F l) := by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmem
      obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hmem
      dsimp only [F] at hl; split_ifs at hl with hlk
      · exact hl
      · obtain ⟨x, hx⟩ := hl
        exact hlk (st2.hW'_sym_clear l k x u hx.symm).1
    exact swarmV5FinalM2_thin_sym_avoid_closed (pre'.hR_par k) (st1.hε_pos k)
      ((st1.hε_le k).trans (by norm_num)) (pre'.hηM_pos k)
      (fun p hp => pre'.hMA_col k p (by linarith))
      (fun p hp => pre'.hMB_col k p (by linarith))
      (st1.symFam.sph k) hZ_cl hZ_disj
  choose sym' hsym_core hsym_fib hsym_sub hsym_disj using hThin_ex
  have hcoreAt_eq : ∀ k u, swarmV5SphereCoreAt (sym' k).sphere u =
      swarmV5SphereCoreAt (st1.symFam.sph k).sphere u :=
    fun k u => swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) u
  have hdp_open : ∀ k (x y : ClosedD2), x ≠ y → (st2.W' k).core x = (st2.W' k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    have hc := st2.hW'_self_central k x y hne hEq
    have hlt : fb.B.S3.bandStart k < 1 := (fb.B.S3.bandStart_lt_half k).trans (by norm_num)
    exact ⟨mem_ball_zero_iff.mpr (hc.1.trans hlt), mem_ball_zero_iff.mpr (hc.2.trans hlt)⟩
  let m2 : SwarmV5FinalM2 fb pre' := {
    ε_sym := st1.ε_sym, hε_pos := st1.hε_pos, hε_le := st1.hε_le, hε_le_ηM := st1.hε_le_ηM
    sym := sym'
    sym_framing_sub_env := fun k => (hsym_sub k).trans (st1.symFam.framing_sub_env k)
    sym_avoid_bodyObs := fun k => (st1.symFam.framing_disj_bodyObs k).mono_left (hsym_sub k)
    sym_avoid_collar := fun k l => (st1.symFam.framing_disj_outerCollar k l).mono_left (hsym_sub k)
    sym_avoid_outer_meridian := fun k l b =>
      (st1.symFam.framing_disj_outer_rawMer k l b).mono_left (hsym_sub k)
    W' := st2.W', hW'_bij := st2.hW'_bij, hW'_band_eq := st2.hW'_band_eq
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      st2.hW'_band_self_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := hdp_open
    hW'_finite_dp := fun k =>
      (swarmV5M2_collar_stability_self P.orient (st2.W' k) (st2.hW'_bij k)
        (fun x y hne hEq => let h := hdp_open k x y hne hEq; ⟨mem_ball_zero_iff.mp h.1, mem_ball_zero_iff.mp h.2⟩)
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (st2.hW'_transverse k k x y (fun h => hne (by cases h; rfl))))).1
    hW'_small := fun k =>
      (hasControlDiameter_mono_radius
        (chainControlRadius_le_self (stage4PieceRadius_A3 η_fill) (by omega))
        (st2.hW'_env_small_fine k)).mono Set.subset_union_left
    hW'_lf := st2.hW'_lf, hW'_central_collar := st2.hW'_central_collar
    hW'_foreign_collar := st2.hW'_foreign_collar, hW'_q_ev := st2.hW'_q_ev
    hW'_own_bodyPunc := st2.hW'_own_bodyPunc, hW'_foreign_bodyPunc := st2.hW'_foreign_bodyPunc
    hW'_transverse := st2.hW'_transverse, hW'_no_triple := st2.hW'_no_triple
    hW'_outer_meridian_disj := st2.hW'_outer_meridian_disj
    sym_hit_unique := fun k => ⟨pre'.x_sym k, st2.hW'_sym_hit k,
      by rw [hcoreAt_eq]; exact st2.hW'_sym_tr k,
      fun u y hEq => by
        rw [hsym_core k] at hEq
        obtain ⟨_, hy, hu⟩ := st2.hW'_sym_clear k k y u hEq; exact ⟨hu, hy⟩⟩
    sym_off_diag := fun k l hkl => (hsym_disj k).mono_right fun y hy =>
      Set.mem_iUnion.mpr ⟨l, by simp [Ne.symm hkl, hy]⟩
    cap_whitney_transverse := st2.cap_whitney_transverse
    hW'_env_small_fine := st2.hW'_env_small_fine
    hW'_band_self_avoid := st2.hW'_band_self_avoid
    hW'_bodyDisc_eq := st2.hW'_bodyDisc_eq
    cap_avoid_W'_dp := st2.cap_avoid_W'_dp
    W'_avoid_U_segs := st2.W'_avoid_U_segs
    W'_avoid_U_M_par_hits := st2.W'_avoid_U_M_par_hits
    sym_model_disj_own_caps := fun l q q' w w' hB hA hcap hEq => by
      obtain ⟨w₁, hw₁⟩ := hsym_fib l q w
      obtain ⟨w₂, hw₂⟩ := hsym_fib l q' w'
      rw [hw₁, hw₂] at hEq
      exact st1.symFam.model_disj_own_caps l q q' w₁ w₂ hB hA hcap hEq
    sym_transverse_U_caps := fun k l b u x => by
      rw [hcoreAt_eq]; exact out_NP.sym_transverse_U_caps k l b u x
    sym_transverse_sym := fun k l u v hne => by
      rw [hcoreAt_eq, hcoreAt_eq]; exact out_NP.sym_transverse_sym k l u v hne
    sym_pair_fill_U := fun k l b => by
      cases b
      · exact sub24Prot_transport_pair_fill_U_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
          (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (out_NP.sym_pair_fill_U_reflect hNP k l false)
      · exact sub24Prot_transport_pair_fill_U_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4
          (hsym_core k).symm (fun u => (hcoreAt_eq k u).symm) (out_NP.sym_pair_fill_U_reflect hNP k l true)
    sym_pair_fill_sym := fun k l =>
      sub24Prot_transport_pair_fill_sym_reflect (r := r) P.orient η_fill fb.B.S3.pkg.bodyObstacle_v4 k l
        (hsym_core k).symm (hsym_core l).symm
        (fun u => (hcoreAt_eq k u).symm) (fun u => (hcoreAt_eq l u).symm)
        (out_NP.sym_pair_fill_sym_reflect hNP k l)
  }
  have out_A1' := out_A1.ofCoreEq hsym_core
  exact ⟨pre', m2, ⟨{
    sym_pair_fill_U_repaired := out_A1'.sym_pair_fill_U
    sym_pair_fill_sym_repaired := out_A1'.sym_pair_fill_sym
  }⟩⟩

/-- Every point `x : ClosedD2` with `(m2.W' l).core x ∈ body ∪ puncture` automatically satisfies
`‖x‖ < 7 / 16` via `m2.hW'_own_bodyPunc`, `fb.Q.hQNF_own_surj`, and `fb.hQNF_own_inj`. -/
private lemma sub24Prot_W'_carrier_norm_lt_716
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) (x : ClosedD2)
    (hCar : (m2.W' l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :
    ‖(x : Euc 2)‖ < 7 / 16 := by
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  have hWeq : (m2.W' l).core x = (fb.B.S3.S.whitney l).core x := m2.hW'_own_bodyPunc l x hCar
  rw [hWeq] at hCar
  have h1010_mem : DiffTop.cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening := by
    have hq_th : fb.B.S3.pkg.q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
      have hbi := (fb.B.S3.pkg.lift l).body_core_inter_whitney
      have hmem : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
          (fb.B.S3.pkg.lift l).model.toThickened.coreSurface := by
        have : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
            {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := Set.mem_singleton _
        rw [← hbi] at this; exact this.1
      rw [fb.B.S3.pkg.q_eq l]
      exact (fb.B.S3.pkg.lift l).model.toThickened.coreSurface_subset hmem
    rw [fb.B.S3.pkg.q_eq l] at hq_th
    have hB_eq : (fb.B.S3.pkg.lift l).model.toThickened.thickening =
        C.scaledEmbed '' swarmModelStage.toThickened.thickening := by
      rw [fb.B.S3.pkg.lift_eq_canonical l]; rfl
    rw [hB_eq] at hq_th
    obtain ⟨w, hw, hEq⟩ := hq_th
    have h1010_4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hw_eq : w = DiffTop.cliffordParam 1 (0, 0) :=
      hC_inj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelStage_thickening_subset_ball2 hw))) h1010_4 hEq
    exact hw_eq ▸ hw
  obtain ⟨z, hz_bp, hze⟩ : ∃ z ∈ swarmModelStage.toThickened.thickening ∪
      Set.range swarmModelPuncture.framing, C.scaledEmbed z = (fb.B.S3.S.whitney l).core x := by
    rcases hCar with hB | ⟨p, hpe⟩
    · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
      obtain ⟨z, hz, hze⟩ := hB; exact ⟨z, Or.inl hz, hze⟩
    · rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
      exact ⟨swarmModelPuncture.framing p, Or.inr ⟨p, rfl⟩, hpe⟩
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
    rcases hz_bp with hB | ⟨p, rfl⟩
    · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelStage_thickening_subset_ball2 hB))
    · exact swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩
  have hzQ : z ∈ DiffTop.ModelWhitneyQuarter := fb.Q.hQNF_own_sub l x z hz4 hze.symm
  have hz_sq : (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 :=
    (swarmV5Seal_modelBody_inter_quarter_iff hzQ h1010_mem).mp hz_bp
  have h0lo : 1 / 2 ≤ z 0 := by nlinarith only [hz_sq, sq_nonneg (z 2 - 1)]
  have h0hi : z 0 ≤ 3 / 2 := by nlinarith only [hz_sq, sq_nonneg (z 2 - 1)]
  have h2lo : 1 / 2 ≤ z 2 := by nlinarith only [hz_sq, sq_nonneg (z 0 - 1)]
  have h2hi : z 2 ≤ 3 / 2 := by nlinarith only [hz_sq, sq_nonneg (z 0 - 1)]
  have hnot_th : close2CornerEmbedUnit true ((fb.B.setup.itemC (fb.B.eκ l)).ε_c • z) ∉
      Metric.thickening ((fb.B.setup.itemR (fb.B.eκ l)).r_e) parabLensBdry4D :=
    swarmV5Seal_quarter_disc_not_thick
      (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos
      (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
      (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hzQ h0lo h0hi h2lo h2hi
  obtain ⟨x₀, _, hx₀_lt, hx₀_eq, _⟩ := fb.Q.hQNF_own_surj l z ⟨hzQ, hz4⟩ hnot_th
  have hxx₀ : x = x₀ := fb.hQNF_own_inj l x x₀ z hz4 hze.symm hx₀_eq
  exact hxx₀ ▸ hx₀_lt

set_option maxHeartbeats 1200000 in
/-- Fixed-radius (`r_eff = 1 / 20`) smooth quarter chart `D_q : EmbeddedDisc2D` on `(m2.W' l).core`
mapping `ball (0 : Euc 2) 2` onto `C_l.scaledEmbed '' {![1 + u₀/20, 0, 1 + u₁/20, 0] | ‖u‖ < 2}`
inside `ball (0 : Euc 2) (7 / 16)`. -/
private lemma sub24Prot_exists_fixedQuarterChart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
    ∃ D_q : EmbeddedDisc2D,
      D_q.openImg ⊆ Metric.ball (0 : Euc 2) (7 / 16) ∧
      (0 : Euc 2) ∉ D_q.openImg ∧
      (∀ x : ClosedD2,
        (m2.W' l).core x ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing →
        x.1 ∈ D_q.openImg ∧ ‖D_q.φ_inv x.1‖ ^ 2 ≤ 25 / 128) ∧
      (∀ u : Euc 2, u ∈ Metric.ball (0 : Euc 2) 2 →
        discCoreMap4D (m2.W' l) (D_q.φ u) =
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed
            (WithLp.toLp 2 ![1 + (1 / 20 : ℝ) * u 0, 0, 1 + (1 / 20 : ℝ) * u 1, 0])) := by
  classical
  let C := (fb.B.S3.pkg.CC.chart l).chart
  have hR4 : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart l).scale_four
  let W₀ := fb.B.S3.S.whitney l
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
    C.scaledEmbed_injOn hR4.le
  have h1010_mem : DiffTop.cliffordParam 1 (0, 0) ∈ swarmModelStage.toThickened.thickening := by
    have hq_th : fb.B.S3.pkg.q l ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
      have hbi := (fb.B.S3.pkg.lift l).body_core_inter_whitney
      have hmem : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
          (fb.B.S3.pkg.lift l).model.toThickened.coreSurface := by
        have : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
            {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := Set.mem_singleton _
        rw [← hbi] at this; exact this.1
      rw [fb.B.S3.pkg.q_eq l]
      exact (fb.B.S3.pkg.lift l).model.toThickened.coreSurface_subset hmem
    rw [fb.B.S3.pkg.q_eq l] at hq_th
    have hB_eq : (fb.B.S3.pkg.lift l).model.toThickened.thickening =
        C.scaledEmbed '' swarmModelStage.toThickened.thickening := by
      rw [fb.B.S3.pkg.lift_eq_canonical l]; rfl
    rw [hB_eq] at hq_th
    obtain ⟨w, hw, hEq⟩ := hq_th
    have h1010_4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
      nlinarith only [hsq, norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
    have hw_eq : w = DiffTop.cliffordParam 1 (0, 0) :=
      hC_inj4 (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
        (swarmModelStage_thickening_subset_ball2 hw))) h1010_4 hEq
    exact hw_eq ▸ hw
  let r_eff : ℝ := 1 / 20
  have hreff_pos : (0 : ℝ) < r_eff := by norm_num
  let OC : OpenChart4D_A4 M := OpenChart4D_A4.ofSmoothChart4D C hR4
  let cInv : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hC_src : ∀ z ∈ Metric.ball (0 : Euc4) 4, C.scaledEmbed z ∈ C.e.source := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ Metric.closedBall C.center C.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg C.scale_pos.le]
      nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos]
    exact C.e.map_target (C.closedBall_subset_target hz_r)
  have hcInv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, cInv (C.scaledEmbed z) = z := fun z hz => by
    have hz_r : C.center + C.scale • z ∈ C.e.target :=
      C.closedBall_subset_target (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg C.scale_pos.le]
        nlinarith [mem_ball_zero_iff.mp hz, C.scale_pos])
    dsimp only [cInv, SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine]
    rw [C.e.right_inv hz_r, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ C.scale_pos.ne', one_smul]
  let g : Euc 2 → Euc 2 := fun x =>
    let z := cInv (discCoreMap4D W₀ x)
    WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
  let imgB4 : Set M := C.scaledEmbed '' Metric.ball (0 : Euc4) 4
  have himgB4_open : IsOpen imgB4 := by
    let affInv : Euc4 → Euc4 := fun v => C.scale⁻¹ • (v - C.center)
    have hsub : imgB4 = C.e.source ∩ C.e ⁻¹' (affInv ⁻¹' Metric.ball (0 : Euc4) 4) := by
      ext m; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hC_src z hz, by
          show cInv (C.scaledEmbed z) ∈ Metric.ball (0 : Euc4) 4
          rw [hcInv_left z hz]; exact hz⟩
      · rintro ⟨hms, hmz⟩
        refine ⟨cInv m, hmz, ?_⟩
        dsimp only [SmoothChart4D.scaledEmbed, SmoothChart4D.scaledAffine, cInv]
        rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
        exact C.e.left_inv hms
    rw [hsub]
    exact C.e.isOpen_inter_preimage
      (isOpen_ball.preimage ((continuous_id.sub continuous_const).const_smul C.scale⁻¹))
  have hW₀_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W₀) :=
    swarmW03_contMDiff_discCoreMap4D W₀
  have hcInv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv C.e.source := by
    have hch : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e C.e.source :=
      contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas
    have haff : ContDiff ℝ ∞ (fun v : Euc4 => C.scale⁻¹ • (v - C.center)) :=
      (contDiff_id.sub contDiff_const).const_smul C.scale⁻¹
    exact haff.contMDiff.comp_contMDiffOn hch
  let U₀ : Set (Euc 2) :=
    Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4) ∩ (g ⁻¹' Metric.ball (0 : Euc 2) 2)
  have hU₀_img : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ imgB4 := fun _ hx => hx.1.2
  have hU₀_src : ∀ x ∈ U₀, discCoreMap4D W₀ x ∈ C.e.source := fun x hx => by
    obtain ⟨z, hz, hze⟩ := hU₀_img x hx; rw [← hze]; exact hC_src z hz
  have hW₀_open_pre : IsOpen (discCoreMap4D W₀ ⁻¹' imgB4) := himgB4_open.preimage hW₀_sm.continuous
  have hcomp_cd : ContDiffOn ℝ ∞ (fun x => cInv (discCoreMap4D W₀ x)) (discCoreMap4D W₀ ⁻¹' imgB4) :=
    contMDiffOn_iff_contDiffOn.mp (hcInv_sm.comp hW₀_sm.contMDiffOn fun x hx => by
      obtain ⟨z, hz, hze⟩ := hx; change discCoreMap4D W₀ x ∈ C.e.source; rw [← hze]; exact hC_src z hz)
  have hg_cd_pre : ContDiffOn ℝ ∞ g (discCoreMap4D W₀ ⁻¹' imgB4) := by
    let proj02 : Euc4 → Euc 2 := fun z => WithLp.toLp 2 ![r_eff⁻¹ * (z 0 - 1), r_eff⁻¹ * (z 2 - 1)]
    have hp_cd : ContDiff ℝ ∞ proj02 :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.sub contDiff_const)
        · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.sub contDiff_const))
    exact hp_cd.comp_contDiffOn hcomp_cd
  have hU₀_pre : U₀ ⊆ discCoreMap4D W₀ ⁻¹' imgB4 := fun y hy => hy.1.2
  have hU₀_open : IsOpen U₀ := by
    have h1 : IsOpen (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) :=
      isOpen_ball.inter hW₀_open_pre
    have h2 : U₀ = (Metric.ball (0 : Euc 2) (7 / 16) ∩ (discCoreMap4D W₀ ⁻¹' imgB4)) ∩
        g ⁻¹' Metric.ball (0 : Euc 2) 2 := rfl
    rw [h2]
    exact (hg_cd_pre.continuousOn.mono inter_subset_right).isOpen_inter_preimage h1 isOpen_ball
  let qPt : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![1 + r_eff * u 0, 0, 1 + r_eff * u 1, 0]
  have hqPt_props : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      qPt u ∈ DiffTop.ModelWhitneyQuarter ∧ qPt u ∈ Metric.ball (0 : Euc4) 4 ∧
      1 / 2 ≤ qPt u 0 ∧ qPt u 0 ≤ 3 / 2 ∧ 1 / 2 ≤ qPt u 2 ∧ qPt u 2 ≤ 3 / 2 ∧
      (qPt u 0 - 1) ^ 2 + (qPt u 2 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2 := fun u hu => by
    have hu' : ‖u‖ < 2 := mem_ball_zero_iff.mp hu
    have hu0 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 0).trans_lt hu')
    have hu1 := abs_lt.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le u 1).trans_lt hu')
    have h0lo : 1 / 2 ≤ 1 + r_eff * u 0 := by dsimp only [r_eff]; nlinarith only [hu0.1, hu0.2]
    have h0hi : 1 + r_eff * u 0 ≤ 3 / 2 := by dsimp only [r_eff]; nlinarith only [hu0.1, hu0.2]
    have h2lo : 1 / 2 ≤ 1 + r_eff * u 1 := by dsimp only [r_eff]; nlinarith only [hu1.1, hu1.2]
    have h2hi : 1 + r_eff * u 1 ≤ 3 / 2 := by dsimp only [r_eff]; nlinarith only [hu1.1, hu1.2]
    refine ⟨⟨by change 0 ≤ 1 + r_eff * u 0; dsimp only [r_eff] at h0lo ⊢; linarith only [h0lo], rfl,
      by change 0 ≤ 1 + r_eff * u 1; dsimp only [r_eff] at h2lo ⊢; linarith only [h2lo], rfl⟩,
      ?_, h0lo, h0hi, h2lo, h2hi, ?_⟩
    · rw [mem_ball_zero_iff]
      have hsq : ‖qPt u‖ ^ 2 < 16 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [qPt, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        dsimp only [r_eff] at h0lo h0hi h2lo h2hi ⊢
        nlinarith only [h0lo, h0hi, h2lo, h2hi]
      nlinarith only [hsq, norm_nonneg (qPt u)]
    · have husq : u 0 ^ 2 + u 1 ^ 2 < 4 := by
        have h : ‖u‖ ^ 2 < 4 := by nlinarith only [hu', norm_nonneg u]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      change (1 + r_eff * u 0 - 1) ^ 2 + (1 + r_eff * u 1 - 1) ^ 2 ≤ (9 / 64 : ℝ) ^ 2
      dsimp only [r_eff]; nlinarith only [husq]
  have hU₀_qPt : ∀ x ∈ U₀, cInv (discCoreMap4D W₀ x) = qPt (g x) ∧
      discCoreMap4D W₀ x = C.scaledEmbed (qPt (g x)) := fun x hx => by
    obtain ⟨z, hz4, hze⟩ := hU₀_img x hx
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l ⟨x, hx_cl⟩ z (Metric.ball_subset_closedBall hz4)
        ((discCoreMap4D_eq_core W₀ ⟨x, hx_cl⟩).symm.trans hze.symm)
    have hcz : cInv (discCoreMap4D W₀ x) = z := by rw [← hze]; exact hcInv_left z hz4
    have hzg : z = qPt (g x) := by
      ext i; fin_cases i
      · change z 0 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 0 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.1
      · change z 2 = 1 + r_eff * (r_eff⁻¹ * (cInv (discCoreMap4D W₀ x) 2 - 1))
        rw [hcz]; field_simp [hreff_pos.ne']; ring
      · exact hzQ.2.2.2
    exact ⟨hcz.trans hzg, hze.symm.trans (congrArg C.scaledEmbed hzg)⟩
  have hg_inj : Set.InjOn g U₀ := fun x₁ hx₁ x₂ hx₂ hEq => by
    have h1 := (hU₀_qPt x₁ hx₁).2
    have h2 := (hU₀_qPt x₂ hx₂).2
    rw [hEq] at h1
    have hx₁_cl : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₁.1.1)
    have hx₂_cl : x₂ ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx₂.1.1)
    have hq4 : qPt (g x₂) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (hqPt_props _ hx₂.2).2.1
    have := fb.hQNF_own_inj l ⟨x₁, hx₁_cl⟩ ⟨x₂, hx₂_cl⟩ (qPt (g x₂)) hq4
      ((discCoreMap4D_eq_core W₀ ⟨x₁, hx₁_cl⟩).symm.trans h1)
      ((discCoreMap4D_eq_core W₀ ⟨x₂, hx₂_cl⟩).symm.trans h2)
    exact congrArg Subtype.val this
  have hg_img : g '' U₀ = Metric.ball (0 : Euc 2) 2 := by
    ext u; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.2
    · intro hu
      obtain ⟨hQ, hB4, h0lo, h0hi, h2lo, h2hi, _⟩ := hqPt_props u hu
      have hnot_th : close2CornerEmbedUnit true
          ((fb.B.setup.itemC (fb.B.eκ l)).ε_c • qPt u) ∉
          Metric.thickening ((fb.B.setup.itemR (fb.B.eκ l)).r_e) parabLensBdry4D :=
        swarmV5Seal_quarter_disc_not_thick
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos
          (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
          (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hQ h0lo h0hi h2lo h2hi
      obtain ⟨x, _, hx_lt, hx_eq, _⟩ := fb.Q.hQNF_own_surj l (qPt u) ⟨hQ, Metric.ball_subset_closedBall hB4⟩ hnot_th
      have hdx : discCoreMap4D W₀ x.1 = C.scaledEmbed (qPt u) :=
        (discCoreMap4D_eq_core W₀ x).trans hx_eq
      have hgx : g x.1 = u := by
        have hcz : cInv (discCoreMap4D W₀ x.1) = qPt u := by rw [hdx]; exact hcInv_left _ hB4
        ext i; fin_cases i
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 0 - 1) = u 0
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 0 - 1) = u 0; field_simp [hreff_pos.ne']; ring
        · change r_eff⁻¹ * (cInv (discCoreMap4D W₀ x.1) 2 - 1) = u 1
          rw [hcz]; change r_eff⁻¹ * (1 + r_eff * u 1 - 1) = u 1; field_simp [hreff_pos.ne']; ring
      exact ⟨x.1, ⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨qPt u, hB4, hdx.symm⟩⟩, by rwa [mem_preimage, hgx]⟩, hgx⟩
  have hg_bij : ∀ x ∈ U₀, Function.Bijective (fderiv ℝ g x) := fun x hx => by
    have hqPt_cd : ContDiff ℝ ∞ qPt :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
        fin_cases i
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)
        · exact contDiff_const
        · exact contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
        · exact contDiff_const)
    have hev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x] (fun y => qPt (g y)) :=
      Filter.eventually_of_mem (hU₀_open.mem_nhds hx) fun y hy => (hU₀_qPt y hy).1
    have hg_diff : DifferentiableAt ℝ g x :=
      ((hg_cd_pre.mono (fun y hy => hy.1.2)).contDiffAt (hU₀_open.mem_nhds hx)).differentiableAt (by simp)
    have hq_diff : DifferentiableAt ℝ qPt (g x) := hqPt_cd.differentiable (by simp) (g x)
    have hfd_eq : fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x =
        (fderiv ℝ qPt (g x)).comp (fderiv ℝ g x) := by
      rw [hev.fderiv_eq]; exact (hq_diff.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hx.1.1)
    let p0 : StandardHandle := (⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hW₀_bij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0)) :=
      fb.B.S3.S.whitney_bij_fderiv l p0
    let ι2 : Euc 2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))
    have hι2_inj : Function.Injective ι2 := fun u v huv => by
      have h := congrArg (fun w => (euc4ToEuc2Prod w).1) huv
      simpa [ι2, euc2ProdToEuc4CLM] using h
    have hcore_inj : Function.Injective
        (fderiv ℝ (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) x) := by
      have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0))) (W₀.extMap (handleToEuc4 p0)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))
      have hdW : DifferentiableAt ℝ
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) (handleToEuc4 p0) :=
        (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ W₀.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hcomp_eq : (chartAt Euc4 (discCoreMap4D W₀ x) ∘ discCoreMap4D W₀) =
          (chartAt Euc4 (W₀.extMap (handleToEuc4 p0)) ∘ W₀.extMap) ∘ ι2 := by
        funext u; rfl
      rw [hcomp_eq, (hdW.hasFDerivAt.comp x ι2.hasFDerivAt).fderiv]
      exact hW₀_bij.1.comp hι2_inj
    set m := discCoreMap4D W₀ x
    have hm_src : m ∈ C.e.source := hU₀_src x hx
    let τ : Euc4 → Euc4 := cInv ∘ (chartAt Euc4 m).symm
    let τ_inv : Euc4 → Euc4 := (chartAt Euc4 m) ∘ C.scaledEmbed
    have hτ_ev : (fun y => cInv (discCoreMap4D W₀ y)) =ᶠ[𝓝 x]
        τ ∘ (chartAt Euc4 m ∘ discCoreMap4D W₀) := by
      have hmem : ∀ᶠ y in 𝓝 x, discCoreMap4D W₀ y ∈ (chartAt Euc4 m).source :=
        hW₀_sm.continuous.continuousAt.preimage_mem_nhds
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact hmem.mono fun y hy => by
        change cInv (discCoreMap4D W₀ y) = cInv ((chartAt Euc4 m).symm (chartAt Euc4 m (discCoreMap4D W₀ y)))
        rw [(chartAt Euc4 m).left_inv hy]
    obtain ⟨z0, hz0_4, hz0_eq⟩ := hU₀_img x hx
    have hτ_sm : ContDiffAt ℝ ∞ τ (chartAt Euc4 m m) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m).symm (chartAt Euc4 m m) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_target.mem_nhds (mem_chart_target _ _))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) := by
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
        exact hcInv_sm.contMDiffAt (C.e.open_source.mem_nhds hm_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτinv_sm : ContDiffAt ℝ ∞ τ_inv (cInv m) := by
      have hc0 : cInv m = z0 := by rw [show m = C.scaledEmbed z0 from hz0_eq.symm]; exact hcInv_left z0 hz0_4
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (cInv m) :=
        OC.smooth_on.contMDiffAt (isOpen_ball.mem_nhds (hc0 ▸ hz0_4))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 m) (C.scaledEmbed (cInv m)) := by
        rw [hc0, hz0_eq]
        exact (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 m).open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hτ_linv : τ_inv ∘ τ =ᶠ[𝓝 (chartAt Euc4 m m)] id := by
      have ho : IsOpen ((chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4) :=
        (chartAt Euc4 m).continuousOn_symm.isOpen_inter_preimage (chartAt Euc4 m).open_target himgB4_open
      have hmem : chartAt Euc4 m m ∈ (chartAt Euc4 m).target ∩ (chartAt Euc4 m).symm ⁻¹' imgB4 :=
        ⟨mem_chart_target _ _, by rw [mem_preimage, (chartAt Euc4 m).left_inv (mem_chart_source _ _)]; exact hU₀_img x hx⟩
      exact Filter.eventually_of_mem (ho.mem_nhds hmem) fun v hv => by
        obtain ⟨zv, hzv4, hzv_eq⟩ := hv.2
        change chartAt Euc4 m (C.scaledEmbed (cInv ((chartAt Euc4 m).symm v))) = v
        rw [← hzv_eq, hcInv_left zv hzv4, hzv_eq, (chartAt Euc4 m).right_inv hv.1]
    have hτ_inj : Function.Injective (fderiv ℝ τ (chartAt Euc4 m m)) := by
      have hτpt : τ (chartAt Euc4 m m) = cInv m := by
        change cInv ((chartAt Euc4 m).symm (chartAt Euc4 m m)) = cInv m
        rw [(chartAt Euc4 m).left_inv (mem_chart_source _ _)]
      have hfd := (((hτpt ▸ hτinv_sm.differentiableAt (by simp)).hasFDerivAt.comp _
        (hτ_sm.differentiableAt (by simp)).hasFDerivAt).fderiv)
      rw [hτ_linv.fderiv_eq, fderiv_id] at hfd
      intro u v huv
      have := congrArg (fderiv ℝ τ_inv (τ (chartAt Euc4 m m))) huv
      simpa only [← ContinuousLinearMap.comp_apply, ← hfd, ContinuousLinearMap.id_apply] using this
    have hd_core : DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D W₀) x := by
      have hcmd := (contMDiffAt_iff.mp (hW₀_sm.contMDiffAt (x := x))).2
      exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
    have hcinv_inj : Function.Injective (fderiv ℝ (fun y => cInv (discCoreMap4D W₀ y)) x) := by
      rw [hτ_ev.fderiv_eq, ((hτ_sm.differentiableAt (by simp)).hasFDerivAt.comp x hd_core.hasFDerivAt).fderiv]
      exact hτ_inj.comp hcore_inj
    have hg_fd_inj : Function.Injective (fderiv ℝ g x) := fun u v huv =>
      hcinv_inj (by rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, huv])
    exact ⟨hg_fd_inj, LinearMap.injective_iff_surjective.mp hg_fd_inj⟩
  let G4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (g (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let U4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U₀}
  have hU4_open : IsOpen U4 := hU₀_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)
  have hG4_cd : ContDiffOn ℝ ∞ G4 U4 :=
    euc4ProdCLE.symm.contDiff.comp_contDiffOn
      (((hg_cd_pre.mono hU₀_pre).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff).contDiffOn fun _ hz => hz).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff).contDiffOn)
  have hG4_inj : Set.InjOn G4 U4 := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [G4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext (hg_inj hz₁ hz₂ h1) h2)
  have hG4_bij : ∀ z ∈ U4, Function.Bijective (fderiv ℝ (chartAt Euc4 (G4 z) ∘ G4) z) := fun z hz => by
    have hgd : DifferentiableAt ℝ g (euc4ToEuc2Prod z).1 :=
      ((hg_cd_pre.mono hU₀_pre).contDiffAt (hU₀_open.mem_nhds hz)).differentiableAt (by simp)
    have hfd : HasFDerivAt G4
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp z ((hgd.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt).prodMk euc4SndCLM.hasFDerivAt)
    have hch : chartAt Euc4 (G4 z) ∘ G4 = G4 := rfl
    rw [hch, hfd.fderiv]
    have hinj : Function.Injective
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ g (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := fun a b hab => by
      have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hab
      have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hab
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, euc2ProdToEuc4CLM,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
      exact congrArg euc2ProdToEuc4 (Prod.ext ((hg_bij _ hz).1 h1) h2)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨e4, he4_atlas, _, he4_tgt, he4_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hU4_open hG4_cd.contMDiffOn hG4_inj hG4_bij
  have he4_src : ∀ u ∈ Metric.ball (0 : Euc 2) 2, euc2ProdToEuc4 (u, 0) ∈ e4.source := fun u hu => by
    obtain ⟨x, hxU, hgx⟩ := (hg_img.symm ▸ hu : u ∈ g '' U₀)
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hxU
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (u, 0) := by simp [G4, hgx]
    rw [← hG4x, ← he4_symm _ hzU]; exact e4.map_target (he4_tgt ▸ hzU)
  let e : Euc 2 → Euc 2 := fun u => (euc4ToEuc2Prod (e4 (euc2ProdToEuc4 (u, 0)))).1
  have he_mem_U₀ : ∀ u ∈ Metric.ball (0 : Euc 2) 2, e u ∈ U₀ := fun u hu => by
    change e4 (euc2ProdToEuc4 (u, 0)) ∈ U4
    rw [← he4_tgt]; exact e4.map_source (he4_src u hu)
  have he_left : ∀ u ∈ Metric.ball (0 : Euc 2) 2, g (e u) = u := fun u hu => by
    have hs := he4_src u hu
    have ht : e4 (euc2ProdToEuc4 (u, 0)) ∈ U4 := he4_tgt ▸ e4.map_source hs
    have h := (he4_symm _ ht).symm.trans (e4.left_inv hs)
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [G4, e] using h1
  have he_right : ∀ x ∈ U₀, e (g x) = x := fun x hx => by
    have hzU : euc2ProdToEuc4 (x, 0) ∈ U4 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 (x, 0))).1 ∈ U₀; simpa using hx
    have hG4x : G4 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 (g x, 0) := by simp [G4]
    have h := e4.right_inv (he4_tgt ▸ hzU)
    rw [he4_symm _ hzU, hG4x] at h
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) h
    simpa [e] using h1
  let D_q : EmbeddedDisc2D := {
    φ := e
    φ_inv := g
    openImg := U₀
    isOpen_img := hU₀_open
    cd_φ := by
      have he4_cd : ContDiffOn ℝ ∞ e4 e4.source :=
        contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he4_atlas)
      have hinc : ContDiff ℝ ∞ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
        euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
      exact (contDiff_fst.comp euc4ProdCLE.contDiff).comp_contDiffOn
        (he4_cd.comp hinc.contDiffOn he4_src)
    cd_inv := hg_cd_pre.mono hU₀_pre
    maps_to := by
      ext x; constructor
      · rintro ⟨u, hu, rfl⟩; exact he_mem_U₀ u hu
      · intro hx; exact ⟨g x, hx.2, he_right x hx⟩
    left_inv := he_left
    right_inv := he_right }
  refine ⟨D_q, fun _ hx => hx.1.1, ?_, ?_, ?_⟩
  · intro h0_in
    have hu : g 0 ∈ Metric.ball (0 : Euc 2) 2 := h0_in.2
    obtain ⟨hQ, hB4, h0lo, h0hi, h2lo, h2hi, _⟩ := hqPt_props (g 0) hu
    have hnot_th : close2CornerEmbedUnit true
        ((fb.B.setup.itemC (fb.B.eκ l)).ε_c • qPt (g 0)) ∉
        Metric.thickening ((fb.B.setup.itemR (fb.B.eκ l)).r_e) parabLensBdry4D :=
      swarmV5Seal_quarter_disc_not_thick
        (fb.B.setup.itemC (fb.B.eκ l)).hε_c_pos
        (fb.B.setup.itemC (fb.B.eκ l)).hε_c_le
        (fb.B.setup.hr_e_lt_corner (fb.B.eκ l)) hQ h0lo h0hi h2lo h2hi
    obtain ⟨x, hx_pos, _, hx_eq, hx_uniq⟩ :=
      fb.Q.hQNF_own_surj l (qPt (g 0)) ⟨hQ, Metric.ball_subset_closedBall hB4⟩ hnot_th
    have h0_eq : W₀.core ⟨0, mem_closedBall_self zero_le_one⟩ = C.scaledEmbed (qPt (g 0)) :=
      (discCoreMap4D_eq_core W₀ ⟨0, mem_closedBall_self zero_le_one⟩).symm.trans (hU₀_qPt 0 h0_in).2
    have hEq0 : (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) = x := hx_uniq _ h0_eq
    rw [← hEq0] at hx_pos
    simp at hx_pos
  · intro x hxCar
    have hx_lt : ‖(x : Euc 2)‖ < 7 / 16 := sub24Prot_W'_carrier_norm_lt_716 fb pre m2 l x hxCar
    have hWeq : (m2.W' l).core x = W₀.core x := m2.hW'_own_bodyPunc l x hxCar
    rw [hWeq] at hxCar
    obtain ⟨z, hz_bp, hze⟩ : ∃ z ∈ swarmModelStage.toThickened.thickening ∪
        Set.range swarmModelPuncture.framing, C.scaledEmbed z = W₀.core x := by
      rcases hxCar with hB | ⟨p, hpe⟩
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
        obtain ⟨z, hz, hze⟩ := hB; exact ⟨z, Or.inl hz, hze⟩
      · rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
        exact ⟨swarmModelPuncture.framing p, Or.inr ⟨p, rfl⟩, hpe⟩
    have hz4 : z ∈ Metric.ball (0 : Euc4) 4 := by
      rcases hz_bp with hB | ⟨p, rfl⟩
      · exact Metric.ball_subset_ball (by norm_num) (swarmModelStage_thickening_subset_ball2 hB)
      · have hmem2 : C.scaledEmbed (swarmModelPuncture.framing p) ∈ C.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
          apply (fb.B.S3.pkg.lift l).puncture_in_ball2
          rw [fb.B.S3.pkg.lift_eq_canonical l]; exact ⟨p, rfl⟩
        obtain ⟨z', hz'2, hz'eq⟩ := hmem2
        have hzeq : swarmModelPuncture.framing p = z' :=
          hC_inj4 (swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩)
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hz'2)) hz'eq.symm
        exact hzeq ▸ Metric.ball_subset_ball (by norm_num) hz'2
    have hzQ : z ∈ DiffTop.ModelWhitneyQuarter :=
      fb.Q.hQNF_own_sub l x z (Metric.ball_subset_closedBall hz4) hze.symm
    have hz_sq : (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ 1 / 2048 :=
      (swarmV5Seal_modelBody_inter_quarter_iff hzQ h1010_mem).mp hz_bp
    have hcz : cInv (discCoreMap4D W₀ x.1) = z := by
      rw [discCoreMap4D_eq_core W₀ x, ← hze]; exact hcInv_left z hz4
    have hgsq : ‖g x.1‖ ^ 2 ≤ 25 / 128 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [g, hcz, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, r_eff]
      nlinarith only [hz_sq]
    have hg2 : ‖g x.1‖ < 2 := by nlinarith only [hgsq, norm_nonneg (g x.1)]
    refine ⟨⟨⟨mem_ball_zero_iff.mpr hx_lt, ⟨z, hz4, hze.trans (discCoreMap4D_eq_core W₀ x).symm⟩⟩,
      mem_ball_zero_iff.mpr hg2⟩, hgsq⟩
  · intro u hu
    have heu : e u ∈ U₀ := he_mem_U₀ u hu
    have heu_cl : e u ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) heu.1.1)
    let xu : ClosedD2 := ⟨e u, heu_cl⟩
    have hW0_eq : W₀.core xu = C.scaledEmbed (qPt u) := by
      rw [← discCoreMap4D_eq_core W₀ xu]
      have h := (hU₀_qPt (e u) heu).2
      rwa [he_left u hu] at h
    have hbm : W₀.core xu ∈ C.scaledEmbed '' swarmV5SealBodyModelDisc :=
      ⟨qPt u, ⟨(hqPt_props u hu).1, (hqPt_props u hu).2.2.2.2.2.2⟩, hW0_eq.symm⟩
    have hWeq : (m2.W' l).core xu = W₀.core xu := m2.hW'_bodyDisc_eq l xu hbm
    exact (discCoreMap4D_eq_core (m2.W' l) xu).trans (hWeq.trans hW0_eq)

/-- **Unconditional Stage-3 `QNF + D_body` Extra Export (`sub24Prot_exists_v5_and_extraBodyDisc`)**:
Inhabits `P1AWhitneyCompletionWithExtraHyp Sub24ProtStage3ExtraPred` directly from closed Frontier #2
with ZERO frozen-file edits. -/
theorem sub24Prot_exists_v5_and_extraBodyDisc :
    P1AWhitneyCompletionWithExtraHyp Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, hU_own_body, ⟨hEx⟩⟩ :=
    swarmP1AExtra_exists_finalBase_m1_extra_with_ownBody η_fill P A
  obtain ⟨pre', m2, ⟨rep⟩⟩ := sub24Prot_exists_m2_repaired_of_base fb pre hEx
  obtain ⟨S⟩ := swarmV5FinalM3_exists_clause6Setup fb pre' m2 rep
  let t28 := swarmV5FinalM3_toThinned28 S.sd S.caps
  let caps : SwarmV5TubedCapsPackage m2.S3' :=
    swarmV5FinalM3_build_tubedCapsPackage_thinned t28
      (fun k l b b' hne => by cases b <;> cases b' <;> exact swarmV5FinalM3_distinct_pair_fill S k l _ _ hne)
      (fun k b => by cases b <;> exact swarmV5FinalM3_self_pair_fill S k _)
  have hOwn : ∀ (k : m2.S3'.S.κ) (b : Bool),
      Disjoint
        ((if b then (caps.capB k).disc.framing else (caps.capA k).disc.framing) ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1 / 2})
        (m2.S3'.pkg.lift k).model.toThickened.thickening := by
    intro k b; rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB
    have hB_orig : (S.caps k b).D_cap.framing p ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening := by
      cases b <;> exact hB
    rcases lt_or_eq_of_le (show ‖(p.1 : Euc 2)‖ ≤ 1 / 2 from hp) with hlt | heq
    · rcases (S.caps k b).inner_sub p hlt with (⟨q, hq, hqEq⟩ | hP) | hSym
      · rw [← hqEq] at hB_orig
        have hqle : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 := le_of_lt hq
        cases b
        · exact Set.disjoint_left.mp (hU_own_body k false) ⟨q, hqle, rfl⟩ hB_orig
        · exact Set.disjoint_left.mp (hU_own_body k true) ⟨q, hqle, rfl⟩ hB_orig
      · rcases Set.mem_iUnion.mp hP with ⟨h, hh⟩
        exact Set.disjoint_left.mp ((S.caps k b).imgBall_avoid_bodyPunc h k) hh (Or.inl hB_orig)
      · rcases Set.mem_iUnion.mp hSym with ⟨h, hh⟩
        exact Set.disjoint_left.mp (swarmV5FinalM3_sym_avoid_orig_body_punc m2 h.1.1 k) hh (Or.inl hB_orig)
    · rw [(S.caps k b).outer_eq p (le_of_eq heq.symm)] at hB_orig
      cases b
      · exact Set.disjoint_left.mp (hU_own_body k false) ⟨p, hp, rfl⟩ hB_orig
      · exact Set.disjoint_left.mp (hU_own_body k true) ⟨p, hp, rfl⟩ hB_orig
  let res := swarmV5_assemble_v5_canon m2.S3' caps
  have hFull := swarmP1AExtra_assemble_has_extraFull m2.S3' caps hOwn
  have hExProt : Sub24ProtStage3Extra η_fill P res.1 res.2.2 := {
    toFull := hFull
    bandStart_eq := fun l => fb.bandStart_eq l
    body_disc_core := fun l => by
      obtain ⟨x_sym', hxsym_eq, _, _⟩ := m2.sym_hit_unique l
      obtain ⟨D_body, hDb_sub, hDb_cov, _, hDb_chart⟩ :=
        swarmV5Seal_exists_body_embeddedDisc_core fb pre' m2.toM2Core l hxsym_eq
      refine ⟨D_body, hDb_sub, ?_, ?_, ?_⟩
      · intro x hxCar
        have hxlt : ‖(x : Euc 2)‖ < 7 / 16 :=
          sub24Prot_W'_carrier_norm_lt_716 fb pre' m2 l x hxCar
        exact hDb_cov x hxlt hxCar
      · intro x hxD
        obtain ⟨hW_eq, z, hz4, hzEq⟩ := hDb_chart x hxD
        have hzQ : z ∈ DiffTop.ModelWhitneyQuarter := fb.Q.hQNF_own_sub l x z hz4 hzEq.symm
        exact ⟨z, ⟨hzQ, hz4⟩, hzEq.trans hW_eq.symm⟩
      · intro x y hxD hyD hEq
        obtain ⟨hWx, z, hz4, hzEq⟩ := hDb_chart x hxD
        obtain ⟨hWy, _, _, _⟩ := hDb_chart y hyD
        exact fb.hQNF_own_inj l x y z hz4 hzEq.symm (hWy.symm.trans (hEq.symm.trans (hWx.trans hzEq.symm)))
    body_own_core_inj := fun l x y hxCar hEq => by
      have hWx : (m2.W' l).core x = (fb.B.S3.S.whitney l).core x := m2.hW'_own_bodyPunc l x hxCar
      have hyCar : (m2.W' l).core y ∈ (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := hEq ▸ hxCar
      have hWy : (m2.W' l).core y = (fb.B.S3.S.whitney l).core y := m2.hW'_own_bodyPunc l y hyCar
      have hWx_car : (fb.B.S3.S.whitney l).core x ∈
          (fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
            Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing := hWx ▸ hxCar
      obtain ⟨z, hz4, hzEq⟩ : ∃ z ∈ Metric.closedBall (0 : Euc4) 4,
          (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed z = (fb.B.S3.S.whitney l).core x := by
        rcases hWx_car with hB | ⟨p, hpe⟩
        · rw [fb.B.S3.pkg.lift_eq_canonical l] at hB
          obtain ⟨z, hz, hze⟩ := hB
          exact ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (swarmModelStage_thickening_subset_ball2 hz)), hze⟩
        · rw [fb.B.S3.pkg.lift_eq_canonical l] at hpe
          exact ⟨swarmModelPuncture.framing p, swarmW05_puncture_subset_closedBall4 ⟨p, rfl⟩, hpe⟩
      exact fb.hQNF_own_inj l x y z hz4 hzEq.symm (hWy.symm.trans (hEq.symm.trans (hWx.trans hzEq.symm)))
    body_quarter_chart := fun l => sub24Prot_exists_fixedQuarterChart fb pre' m2 l
  }
  refine ⟨res.1, ?_, ?_, res.2.2, hExProt⟩
  · intro i; have hS := res.2.1; cases hS; exact fb.B.hcoreF i
  · intro i; have hS := res.2.1; cases hS
    change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq]

/-- **Reduction to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`** with full `Sub24ProtStage3Extra`
already unconditionally discharged from closed Frontier #2! -/
theorem sub24Prot_hP1A_v3_of_torusExtraBodyDisc
    (hT : P1AStage4TorusAttachmentsWithExtraHyp Sub24ProtStage3ExtraPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra sub24Prot_exists_v5_and_extraBodyDisc hT

end UncondExport

#print axioms sub24Prot_no_real_dp_in_torusCarrier
#print axioms sub24Prot_zero_not_mem_torusCarrier
#print axioms sub24Prot_tubed_puncture_not_mem_torusCarrier
#print axioms sub24Prot_partner_puncture_not_mem_torusCarrier
#print axioms sub24Prot_exists_v5_and_extraBodyDisc
#print axioms sub24Prot_hP1A_v3_of_torusExtraBodyDisc

end Poincare4DModern.Core
