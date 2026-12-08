import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52B_OutCorTargetNecessity4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_04B_CaseAOutCorBodyCert4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_11_ChildBEnvelopeObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_03_V14WitnessChainBridge4D

/-!
# CaseASep Module 06: Slot #2 Attacker Audit of `sub25SealOutCorSpec`, 3-Factory Compatibility & `Frontier_Swarm_V14`

Formalizes the exact habitability, compatibility, and live-obstruction audit mandated by
`CLAUDE_LEAD_MSG_27 §3.2` (Slot #2 Attacker) and `CLAUDE_LEAD_MSG_28`:

1. **Single-Cap Self-Plumbing Body-Genus Obstruction (`Section 1`)**:
   `caseASep_selfPlumbing_arbitrary_cap_hits` and `caseASep_selfPlumbing_forces_genus` prove that
   any `CaseASepSelfPlumbingCert` on `x` forces `0 < (Body.branch x).genus` in EVERY `Body`
   (zero genericity or `Z_open` needed).
2. **Catch-22 Refutation of All-Case-A `Sub25SealConcreteBodyFactory Spec` (`Section 2`)**:
   `caseASep_no_allCaseA_body_of_A_isolated_crossingSlab`, `_selfPlumbing`,
   `caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf`, and
   `caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf` refute ANY Case-A-only
   `Spec` (including `OutCorCaseABodyCertWithMargin` / `outCorWideConcreteSpec`) on any A-isolated
   crossing slab or self-plumbing, even though `CdxUltra25_53B` gives every B-branch an eligible
   Case-B self-target.
3. **Simultaneous 3-Factory Compatibility & `Sub25SealOutCorBodyCert` Under-Constraint (`Section 3`)**:
   - `caseASep_exists_compatible_spec_iff_jointFactory`: proves
     `(∃ Spec, BodyFactory Spec ∧ ChildAFactory Spec ∧ ChildBFactory Spec) ↔ Cdx25BJointBodyCapsFactory`.
   - `caseASep_childA_implies_target_eligible`, `caseASep_childA_empty_of_linked_obstacle`, and
     `caseASep_no_outCorChildBFactory_of_remote_attachment` prove the exact under-constraint of
     `Sub25SealOutCorBodyCert` (no corridor/unlinking guard for `ChildA`; no `bB` guard for `ChildB`).
4. **RED-ALERT Live Audit of `Frontier_Swarm_V14` / `V0_03D_03` (`Section 4`)**:
   - `caseASep_v14_slot4_vacuously_true : V0D03SelectedCaseAChildBOnWideBody` (**VACUITY DEFECT**,
     NOT a geometric `ChildB` proof — `R2BSub25ChildAShellSpecV2` forces genus `0` everywhere!).
   - `caseASep_v14_slot3_forces_global_core_inj` & `caseASep_no_v14_slot3_of_crossingOrSelf`:
     refutes BOTH `V0D03CaseABodyWithR2BChildASpecV2` (V14 Slot 3) and `V0D03JointCaseAR2BAndChildB`
     (V14 3-Slot) at any `ClosedLoc` all-Case-A input with ANY crossing slab (even A–B!) or
     single-cap self-plumbing.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Single-Cap Self-Plumbing Arbitrary-Cap & Body-Genus Obstructions -/

section SelfPlumbingBodyGenus

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Single-cap self-plumbing forces a self-intersection in ANY smooth cap `Cx` confined inside
`Set.range (C₀ x).disc.framing` — no `Extra05EGenericCapFamily` or `Z_open` is required. -/
theorem caseASep_selfPlumbing_arbitrary_cap_hits
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C₀ : SmoothCap4D b}
    (H : CaseASepSelfPlumbingCert C₀)
    (Cx : SmoothCap4D b)
    (hX : Set.range Cx.disc.framing ⊆ Set.range C₀.disc.framing) :
    ∃ u v : ClosedD2, u ≠ v ∧ Cx.disc.core u = Cx.disc.core v := by
  let _ : TopologicalSpace H.W_cov := H.instTop
  have hSub : Set.range Cx.disc.core ⊆ Set.range C₀.disc.framing :=
    Cx.disc.range_core_subset.trans hX
  have hBdy : ∀ z : BoundaryS1,
      Cx.disc.core (boundaryS1ToD2 z) = C₀.disc.core (boundaryS1ToD2 z) := fun z =>
    (Cx.disc.toFramedImmersedDisc.core_agrees_boundary z).trans
      (C₀.disc.toFramedImmersedDisc.core_agrees_boundary z).symm
  obtain ⟨fhat, hProj, hFhat_bdy⟩ := H.hLift Cx.disc.core hSub hBdy
  let F : C(ClosedD2, Euc2 × Euc2) := H.embed.comp fhat
  let K : C(ClosedD2, Euc2 × Euc2) := H.embed.comp (H.deck.comp fhat)
  have hF_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → F u = (u.1, 0) := fun u hu => by
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.embed (fhat u) = (u.1, 0)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy0 z]; rfl
  have hK_bdy : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → K v = (0, v.1) := fun v hv => by
    let z : BoundaryS1 := ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.embed (H.deck (fhat v)) = (0, v.1)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy1 z]; rfl
  have hOpen_notBdy : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → Cx.disc.core u ∉ Set.range b.map :=
    fun u hu => Set.disjoint_left.mp Cx.open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
  have hF_sm : ∀ u : ClosedD2, ‖(F u).2‖ < 1 := fun u => by
    by_cases hu : ‖(u : Euc 2)‖ = 1
    · rw [hF_bdy u hu]; simp
    · have hu_open : (u : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu)
      exact (H.hEmbed_int (fhat u) (fun hb => hOpen_notBdy u hu_open (hProj u ▸ hb))).2
  have hK_sm : ∀ v : ClosedD2, ‖(K v).1‖ < 1 := fun v => by
    by_cases hv : ‖(v : Euc 2)‖ = 1
    · rw [hK_bdy v hv]; simp
    · have hv_open : (v : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv)
      have hnotBdy : H.proj (H.deck (fhat v)) ∉ Set.range b.map := fun hb => by
        rw [H.hDeck_proj] at hb
        exact hOpen_notBdy v hv_open (hProj v ▸ hb)
      exact (H.hEmbed_int (H.deck (fhat v)) hnotBdy).1
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect F K hF_bdy hK_bdy hF_sm hK_sm
  have hLiftEq : fhat u = H.deck (fhat v) := H.hEmbed_inj hEq
  have hne : u ≠ v := by intro huv; subst huv; exact H.hDeck_free (fhat u) hLiftEq.symm
  exact ⟨u, v, hne, by rw [← hProj u, ← hProj v, hLiftEq, H.hDeck_proj]⟩

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- A single-cap self-plumbing certificate on `x` forces positive genus on branch `x` in EVERY
literal `Body : Extra05ESub25BodyData G` (cannot be replaced by an embedded branch). -/
theorem caseASep_selfPlumbing_forces_genus
    (Body : Extra05ESub25BodyData G)
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (H : CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x)) :
    0 < (Body.branch x).genus := by
  cases hx : Body.branch x with
  | punctured Q => exact Q.hg
  | embedded E =>
    obtain ⟨u, v, huv, hEq⟩ :=
      caseASep_selfPlumbing_arbitrary_cap_hits H E.C (E.hSub_G.trans (G.sub x))
    exact (huv (congrArg Prod.fst (E.hInj hEq))).elim

end SelfPlumbingBodyGenus

/-! ## Section 2: Catch-22 Refutation of Case-A-Only `outCorWideConcreteSpec` (`OutCor_04C`) -/

section WideConcreteSpecObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every positive-genus branch of `Body` has a target `y` whose `G`-framing meets `G.C x`. -/
lemma caseASep_branch_genus_pos_has_hitting_target
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hpos : 0 < (Body.branch x).genus) :
    ∃ j : Fin (Body.branch x).genus,
      (Set.range (G.C x).disc.framing ∩
        Set.range (G.C ((Body.branch x).target j)).disc.framing).Nonempty := by
  cases hx : Body.branch x with
  | embedded E => rw [hx] at hpos; exact (lt_irrefl 0 hpos).elim
  | punctured Q =>
    let j : Fin (Extra05ESub25BodyBranch.punctured Q).genus := ⟨0, Q.hg⟩
    obtain ⟨a, haX, haT⟩ := Q.hCT j
    exact ⟨j, a, haX, Q.hT_sub j haT⟩

section WideConcreteSpecCanon

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- **A-Isolated Crossing-Slab Obstruction Against All-Case-A Bodies**:
If `x ≠ y` carry a crossing slab and neither `G.C x` nor `G.C y` meets any A-side cap framing,
NO `Body : Extra05ESub25BodyData G` can have all-Case-A targets — even though `CdxUltra25_53B`
gives every B-branch an eligible Case-B self-target! -/
theorem caseASep_no_allCaseA_body_of_A_isolated_crossingSlab
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y)
    (hIsoX : ∀ z, z.2.1.isRight = false →
      Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing))
    (hIsoY : ∀ z, z.2.1.isRight = false →
      Disjoint (Set.range (G.C y).disc.framing) (Set.range (G.C z).disc.framing)) :
    ¬ ∃ Body : Extra05ESub25BodyData G,
        ∀ z (j : Fin (Body.branch z).genus), ((Body.branch z).target j).2.1.isRight = false := by
  rintro ⟨Body, hCaseA⟩
  rcases cdxUltra25_crossingSlab_forces_genus sep G Body hne H with hx | hy
  · obtain ⟨j, a, haX, haT⟩ := caseASep_branch_genus_pos_has_hitting_target Body hx
    exact Set.disjoint_left.mp (hIsoX _ (hCaseA x j)) haX haT
  · obtain ⟨j, a, haY, haT⟩ := caseASep_branch_genus_pos_has_hitting_target Body hy
    exact Set.disjoint_left.mp (hIsoY _ (hCaseA y j)) haY haT

/-- **A-Isolated Self-Plumbing Obstruction Against All-Case-A Bodies**. -/
theorem caseASep_no_allCaseA_body_of_A_isolated_selfPlumbing
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (H : CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x))
    (hIsoX : ∀ z, z.2.1.isRight = false →
      Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing)) :
    ¬ ∃ Body : Extra05ESub25BodyData G,
        ∀ z (j : Fin (Body.branch z).genus), ((Body.branch z).target j).2.1.isRight = false := by
  rintro ⟨Body, hCaseA⟩
  obtain ⟨j, a, haX, haT⟩ := caseASep_branch_genus_pos_has_hitting_target Body
    (caseASep_selfPlumbing_forces_genus Body H)
  exact Set.disjoint_left.mp (hIsoX _ (hCaseA x j)) haX haT

/-- **Direct Refutation of ANY All-Case-A `Sub25SealConcreteBodyFactory Spec`** (including
`OutCorCaseAConcreteShellWitness` / `OutCorCaseABodyCertWithMargin` / `outCorWideConcreteSpec`):
any concrete `Spec` enforcing Case-A-only targets makes `Sub25SealConcreteBodyFactory Spec`
uninhabitable at any admissible input carrying an A-isolated crossing slab or self-plumbing. -/
theorem caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf
    (Spec : Sub25SealBodySpecFamily)
    (hSpecCaseA : ∀ Body : Extra05ESub25BodyData G,
      Spec η_fill Qv hLift outCaps S1 sep G Body →
      ∀ z (j : Fin (Body.branch z).genus), ((Body.branch z).target j).2.1.isRight = false)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hObs :
      (∃ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        x ≠ y ∧ Nonempty (CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing)) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C y).disc.framing) (Set.range (G.C z).disc.framing))) ∨
      (∃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Nonempty (CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x)) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing)))) :
    ¬ Sub25SealConcreteBodyFactory Spec := by
  intro hBody
  obtain ⟨Body, ⟨cert⟩⟩ := hBody η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
  have hCaseA := hSpecCaseA Body cert
  rcases hObs with ⟨x, y, hne, ⟨H⟩, hIsoX, hIsoY⟩ | ⟨x, ⟨H⟩, hIsoX⟩
  · exact caseASep_no_allCaseA_body_of_A_isolated_crossingSlab hne H hIsoX hIsoY ⟨Body, hCaseA⟩
  · exact caseASep_no_allCaseA_body_of_A_isolated_selfPlumbing H hIsoX ⟨Body, hCaseA⟩

/-- Concrete specialization: `OutCorCaseABodyCertWithMargin (fun _ => 1)` (`OutCor_04B`) cannot
inhabit `Sub25SealConcreteBodyFactory` on any admissible input with an A-isolated crossing slab or
self-plumbing. -/
theorem caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (hObs :
      (∃ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        x ≠ y ∧ Nonempty (CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing)) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C y).disc.framing) (Set.range (G.C z).disc.framing))) ∨
      (∃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Nonempty (CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x)) ∧
        (∀ z, z.2.1.isRight = false →
          Disjoint (Set.range (G.C x).disc.framing) (Set.range (G.C z).disc.framing)))) :
    ¬ Sub25SealConcreteBodyFactory
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => OutCorCaseABodyCertWithMargin (fun _ => 1) Body) :=
  caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body => OutCorCaseABodyCertWithMargin (fun _ => 1) Body)
    (fun _ cert => cert.shell.hCaseA_target) hFull probe hε hεA hClear Sel hObs

end WideConcreteSpecCanon

end WideConcreteSpecObstruction

/-! ## Section 3: Exact 3-Factory Compatibility Equivalence & `Sub25SealOutCorBodyCert` Under-Constraint -/

section ThreeFactoryCompatibility

/-- Canonical sharpest concrete body certificate: directly packages `(ChildAData × ChildBData)`. -/
def caseASepCanonicalJointSpec : Sub25SealBodySpecFamily :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body =>
    Extra05ESub25ChildAData Body × Extra05ESub25ChildBData Body

/-- **Exact Simultaneous 3-Factory Compatibility Theorem (`CLAUDE_LEAD_MSG_27 §3.2`)**:
There exists a single `Spec : Sub25SealBodySpecFamily` making ALL THREE of `Body`, `ChildA`, and
`ChildB` habitable together IF AND ONLY IF `Cdx25BJointBodyCapsFactory` holds (which STILL
quantifies universally over `∀ S1` without `ClosedLoc` and over `∀ sep G Sel`!). -/
theorem caseASep_exists_compatible_spec_iff_jointFactory :
    (∃ Spec : Sub25SealBodySpecFamily,
      Sub25SealConcreteBodyFactory Spec ∧
      Sub25SealConcreteChildAFactory Spec ∧
      Sub25SealConcreteChildBFactory Spec) ↔
    Cdx25BJointBodyCapsFactory := by
  constructor
  · rintro ⟨_, hBody, hChildA, hChildB⟩
    exact sub25Seal_jointFactory_of_concreteSpec hBody hChildA hChildB
  · intro hJoint
    refine ⟨caseASepCanonicalJointSpec, ?_, ?_, ?_⟩
    · intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε hε hεA S1 hClear sep G Sel
      obtain ⟨Body, ⟨chA⟩, ⟨chB⟩⟩ :=
        hJoint η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
      exact ⟨Body, ⟨(chA, chB)⟩⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cert
      exact ⟨cert.1⟩
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cert
      exact ⟨cert.2⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- Every `Extra05ESub25ChildAData Body` automatically enforces `hBA_sub_Mopp` and therefore
`CdxUltra25OutCorTargetEligible` on every puncture — WITHOUT requiring `Sub25SealOutCorBodyCert`! -/
theorem caseASep_childA_implies_target_eligible
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    CdxUltra25OutCorTargetEligible sep G x ((Body.branch x).target j) := by
  have hmopp0 : Set.range ((Body.branch x).bA j).map ⊆
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
        ((Body.branch x).target j).2.1.isRight).disc.framing := by
    rw [r2bChildAMOppCap_range_eq]
    rintro _ ⟨q, rfl⟩
    exact chA.hSub_Mcap x j ⟨q.1, (chA.CA x j).disc.agrees_boundary q⟩
  revert j hmopp0
  cases hBx : Body.branch x with
  | embedded E => intro j; exact Fin.elim0 j
  | punctured Q =>
    intro j hmopp
    let z := (Q.bA j).map extra05E_baseAttPt
    have hmem : z ∈ Q.torusMap j '' modelPuncturedTorus4D :=
      ⟨torusBasisAMap extra05E_baseAttPt,
        (torusBasis_mem_and_not_bdry.1 extra05E_baseAttPt).1, (Q.hbA_eq j extra05E_baseAttPt).symm⟩
    have hAll : z ∈ ⋃ j'', Q.torusMap j'' '' modelPuncturedTorus4D := mem_iUnion.mpr ⟨j, hmem⟩
    obtain ⟨a, ha, hTa⟩ := Q.hCT j
    refine ⟨⟨a, ha, Q.hT_sub j hTa⟩, z, hmopp ⟨extra05E_baseAttPt, rfl⟩,
      fun h => Set.disjoint_left.mp (Q.htor_lower j) hmem h,
      fun h => Set.disjoint_left.mp Q.hBody_clear_ext (Or.inr hAll) h,
      fun m h => Set.disjoint_left.mp (Q.hOpenBody_clear_bB m) (Or.inr hAll) h,
      fun m h => Set.disjoint_left.mp (Q.hBody_clear_exact m) (Or.inr hAll) h,
      fun m h => Set.disjoint_left.mp (Q.hBody_clear_MA1 m) (Or.inr hAll) h,
      fun m h => Set.disjoint_left.mp (Q.hBody_clear_crescent m) (Or.inr hAll) h, ?_⟩
    rcases Q.htor_sub_armShell j hmem with hT | hS
    · refine ⟨z, Q.hT_sub j hT, ?_, ?_⟩ <;> rw [dist_self] <;>
        exact (stage4TwoRoundEta_v4 η_fill).pos _
    · obtain ⟨w, hwT, hwS⟩ := Q.hTS j
      exact ⟨w, Q.hT_sub j hwT, Q.hS_small j w hwS z hS, Q.hS_small j z hS w hwS⟩

/-- **4D Linked-Obstacle Obstruction Against `Extra05ESub25ChildAData Body` (Unconstrained by
`Sub25SealOutCorBodyCert`)**:
Even when `Body` carries `Sub25SealOutCorBodyCert Body` (so `bA j ⊆ M_opp`), if any 2-disk
`D_obs` inside `Body ∪ Stage1 ∪ Ext` links `(bA j).core` inside a local 4D slab chart on `M_opp`,
then `Extra05ESub25ChildAData Body` is empty! `Sub25SealOutCorBodyCert` places zero corridor or
unlinking constraints preventing this. -/
theorem caseASep_childA_empty_of_linked_obstacle
    (Body : Extra05ESub25BodyData G)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (coords : M → Euc2 × Euc2)
    (D_obs : C(ClosedD2, M))
    (hCont : ContinuousOn coords
      (Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
        ((Body.branch x).target j).2.1.isRight).disc.framing))
    (hInj : Set.InjOn coords
      (Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
        ((Body.branch x).target j).2.1.isRight).disc.framing))
    (hSlabM : ∀ p : StandardHandle,
      ‖(coords ((r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
        ((Body.branch x).target j).2.1.isRight).disc.framing p)).2‖ < 1)
    (hBdyA : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ = 1),
      coords (((Body.branch x).bA j).map
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩) = (u.1, 0))
    (hObs_sub : Set.range D_obs ⊆
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
        ((Body.branch x).target j).2.1.isRight).disc.framing)
    (hObs_in : Set.range D_obs ⊆
      (⋃ z, (Body.branch z).bodyEnv) ∪ (⋃ l, (S1.T l).stage.toThickened.thickening) ∪
        SwarmV5Close.v5cStage1ExtObstacle S1 x.1)
    (hSlabObs : ∀ v : ClosedD2, ‖(coords (D_obs v)).1‖ < 1)
    (hBdyObs : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → coords (D_obs v) = (0, v.1)) :
    IsEmpty (Extra05ESub25ChildAData Body) := by
  refine ⟨fun chA => ?_⟩
  let M_opp := r2bChildAMOppCap sep (r2bChildATargetLabel sep ((Body.branch x).target j))
    ((Body.branch x).target j).2.1.isRight
  let CA := chA.CA x j
  have hSubM : Set.range CA.disc.framing ⊆ Set.range M_opp.disc.framing := by
    rw [r2bChildAMOppCap_range_eq]; exact chA.hSub_Mcap x j
  have hSubC : ∀ u : ClosedD2, CA.disc.core u ∈ Set.range M_opp.disc.framing :=
    fun u => hSubM (CA.disc.range_core_subset ⟨u, rfl⟩)
  let f : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun u => coords (CA.disc.core u), hCont.comp_continuous CA.disc.core.continuous hSubC⟩
  let g : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun v => coords (D_obs v), hCont.comp_continuous D_obs.continuous (fun v => hObs_sub ⟨v, rfl⟩)⟩
  have hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1, 0) := fun u hu => by
    let qa : attachingRegion :=
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    change coords (CA.disc.framing qa.1) = (u.1, 0)
    rw [CA.disc.agrees_boundary qa]
    exact hBdyA u hu
  have hfs : ∀ u : ClosedD2, ‖(f u).2‖ < 1 := fun u => by
    obtain ⟨p, hp⟩ := hSubC u
    change ‖(coords (CA.disc.core u)).2‖ < 1
    rw [← hp]; exact hSlabM p
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect f g hf hBdyObs hfs hSlabObs
  have hu_lt : ‖(u : Euc 2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun hu1 => by
    have h1 := congrArg (fun p : Euc2 × Euc2 => ‖p.1‖) hEq
    rw [hf u hu1] at h1
    exact (ne_of_lt (hSlabObs v)) (h1.symm.trans hu1)
  have hPt : CA.disc.core u = D_obs v := hInj (hSubC u) (hObs_sub ⟨v, rfl⟩) hEq
  have hOpenMem : CA.disc.core u ∈ CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} :=
    ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu_lt, rfl⟩
  have hInObs := hObs_in ⟨v, rfl⟩
  rw [← hPt] at hInObs
  rcases hInObs with (hB | hS) | hE
  · obtain ⟨z, hz⟩ := mem_iUnion.mp hB
    exact Set.disjoint_left.mp (chA.hOpen_disj_body x j z) hOpenMem hz
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hS
    exact Set.disjoint_left.mp (chA.hOpen_disj_stage1 x j l) hOpenMem hl
  · exact Set.disjoint_left.mp (chA.hOpen_disj_ext x j) hOpenMem hE

/-- **`Sub25SealConcreteChildBFactory sub25SealOutCorSpec` Remote-`bB` Obstruction**:
Because `Sub25SealOutCorBodyCert` places ZERO constraints on `bB j` (only on `bA j`), any
`Sub25SealOutCorBodyCert`-certified `Body` with a `bB` attaching point beyond `41/20` native
control radii from every `sep.M_B1 m` directly refutes `Sub25SealConcreteChildBFactory sub25SealOutCorSpec`. -/
theorem caseASep_no_outCorChildBFactory_of_remote_attachment
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Sel : Extra05EPunctureSelection G)
    (Body : Extra05ESub25BodyData G)
    (cert : Sub25SealOutCorBodyCert Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    (p : attachingRegion)
    (hFar : ∀ m (z : M), z ∈ Set.range (sep.M_B1 m).disc.framing →
      (41 / 20 : ℝ) * stage4TwoRoundEta_v4 η_fill (r (((Body.branch x).bB j).map p)) ≤
        dist (r (((Body.branch x).bB j).map p)) (r z)) :
    ¬ Sub25SealConcreteChildBFactory sub25SealOutCorSpec := by
  intro hChildB
  obtain ⟨D⟩ := hChildB η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body cert
  obtain ⟨z, hz, hNear⟩ := cdx25p1_childB_envelope_near_MB1
    (Qv := Qv) (hLift := hLift) (outCaps := outCaps) (S1 := S1) (sep := sep) (G := G) (Body := Body)
    D x j (((Body.branch x).bB j).map p) ⟨p.1, (D.CB x j).disc.agrees_boundary p⟩
  exact (not_lt_of_ge (hFar (D.m_dual x j) z hz)) hNear

end ThreeFactoryCompatibility

/-! ## Section 4: RED-ALERT Live Audit of `Frontier_Swarm_V14` (`V0_03D_03` / `Poincare4DTopological.lean`) -/

section FrontierV14Audit

/-- **VACUITY DEFECT OF `Frontier_Swarm_V14` SLOT 4 (`V0D03SelectedCaseAChildBOnWideBody`)**:
**WARNING — THIS IS A VACUITY PROOF, NOT A GEOMETRIC CLOSURE OF `ChildB`!**
Because `V0D03SelectedCaseAChildBOnWideBody` assumes `Spec : R2BSub25ChildAShellSpecV2 D.Body`, and
`Cdx25P1_33.cdx25p1_childA_specV2_no_positive_genus` proves `R2BSub25ChildAShellSpecV2 D.Body` is
empty whenever `(D.Body.branch x).genus ≥ 1`, `Fin (D.B.branch x).g` is empty and V14 Slot 4 holds
vacuously with zero geometry! -/
theorem caseASep_v14_slot4_vacuously_true : V0D03SelectedCaseAChildBOnWideBody := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D Spec x j
  exact (cdx25p1_childA_specV2_no_positive_genus D.Body Spec x ((D.f x).symm j)).elim

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClearCL : V0Stage1ClearV3_ClosedLoc ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
  (Sel : Extra05EPunctureSelection G)
  (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)

include hFull probe hε hεA hClearCL G Sel hCaseA

/-- **RED-ALERT OBSTRUCTION TO `Frontier_Swarm_V14` SLOT 3 (`V0D03CaseABodyWithR2BChildASpecV2`)
AND 3-SLOT (`V0D03JointCaseAR2BAndChildB`)**:
Either V14 hypothesis forces EVERY admissible `ClosedLoc` all-Case-A `sep` to possess a generic
family `G'` over the SAME `sep` with ZERO punctures (`∀ z, Sel'.P z = ∅`) and GLOBAL collective
core injectivity across ALL A–A, A–B, and B–B pairs! -/
theorem caseASep_v14_slot3_forces_global_core_inj
    (hV14 : V0D03CaseABodyWithR2BChildASpecV2 ∨ V0D03JointCaseAR2BAndChildB) :
    ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel' : Extra05EPunctureSelection G'),
      (∀ z, Sel'.P z = ∅) ∧
      Function.Injective (fun p :
        SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
          (G'.C p.1).disc.core p.2) := by
  have hEx : ∃ (G' : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel' : Extra05EPunctureSelection G')
      (D : CdxUltra25SelectedWideBodyData Sel'),
      Nonempty (R2BSub25ChildAShellSpecV2 D.Body) := by
    rcases hV14 with hSlot3 | hJoint
    · obtain ⟨G', Sel', _, D, hSpec⟩ :=
        hSlot3 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearCL sep G Sel hCaseA
      exact ⟨G', Sel', D, hSpec⟩
    · obtain ⟨G', Sel', D, hSpec, _⟩ :=
        hJoint η_fill Qv hLift hFull outCaps probe hε hεA S1 hClearCL sep G Sel hCaseA
      exact ⟨G', Sel', D, hSpec⟩
  obtain ⟨G', Sel', D, ⟨Spec⟩⟩ := hEx
  have hEmpty : ∀ z, Sel'.P z = ∅ := fun z =>
    Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      cdx25p1_childA_specV2_no_positive_genus D.Body Spec z
        ((D.f z).symm ((D.B.branch z).puncEquiv.symm ⟨u, hu⟩))
  refine ⟨G', Sel', hEmpty, ?_⟩
  rintro ⟨x, u⟩ ⟨y, v⟩ hEq
  have hout (z) (w : ClosedD2) : w ∉ Sel'.P z := hEmpty z ▸ Finset.notMem_empty w
  by_cases hxy : x = y
  · subst y
    by_contra huv
    exact Sel'.self_inj_off_P x u v (hout x u) (hout x v) (fun h => huv (congrArg (Prod.mk x) h)) hEq
  · exact (Sel'.pair_disj_off_P x y hxy u v (hout x u) (hout y v) hEq).elim

/-- **Direct Refutation of BOTH `Frontier_Swarm_V14` Slot 3 (`V0D03CaseABodyWithR2BChildASpecV2`)
AND V14 3-Slot (`V0D03JointCaseAR2BAndChildB`)** at ANY admissible `ClosedLoc` all-Case-A input
carrying ANY crossing slab `x ≠ y` (INCLUDING A–B or A–A crossing slabs!) or ANY single-cap
self-plumbing `x` (INCLUDING A-side self-plumbings!). -/
theorem caseASep_no_v14_slot3_of_crossingOrSelf
    (hObs :
      (∃ x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        x ≠ y ∧ Nonempty (CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y)) ∨
      (∃ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
        Nonempty (CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x)))) :
    ¬ V0D03CaseABodyWithR2BChildASpecV2 ∧ ¬ V0D03JointCaseAR2BAndChildB := by
  have hNot : ¬ (V0D03CaseABodyWithR2BChildASpecV2 ∨ V0D03JointCaseAR2BAndChildB) := by
    intro hV14
    obtain ⟨G', _, _, hInj⟩ :=
      caseASep_v14_slot3_forces_global_core_inj Qv hLift hFull outCaps probe hε hεA S1 hClearCL
        sep G Sel hCaseA hV14
    rcases hObs with ⟨x, y, hne, ⟨H⟩⟩ | ⟨x, ⟨H⟩⟩
    · obtain ⟨u, v, hEq⟩ := caseASep_generic_pair_hits_of_crossingSlab G' H
      exact hne (congrArg Prod.fst (hInj (a₁ := (x, u)) (a₂ := (y, v)) hEq))
    · obtain ⟨u, v, huv, hEq⟩ :=
        caseASep_selfPlumbing_arbitrary_cap_hits H (G'.C x) (G'.sub x)
      exact huv (congrArg Prod.snd (hInj (a₁ := (x, u)) (a₂ := (x, v)) hEq))
  exact ⟨fun h => hNot (Or.inl h), fun h => hNot (Or.inr h)⟩

end FrontierV14Audit

#print axioms caseASep_selfPlumbing_arbitrary_cap_hits
#print axioms caseASep_selfPlumbing_forces_genus
#print axioms caseASep_branch_genus_pos_has_hitting_target
#print axioms caseASep_no_allCaseA_body_of_A_isolated_crossingSlab
#print axioms caseASep_no_allCaseA_body_of_A_isolated_selfPlumbing
#print axioms caseASep_no_caseABodyFactory_of_A_isolated_crossingOrSelf
#print axioms caseASep_no_outCorCaseACertFactory_of_A_isolated_crossingOrSelf
#print axioms caseASepCanonicalJointSpec
#print axioms caseASep_exists_compatible_spec_iff_jointFactory
#print axioms caseASep_childA_implies_target_eligible
#print axioms caseASep_childA_empty_of_linked_obstacle
#print axioms caseASep_no_outCorChildBFactory_of_remote_attachment
#print axioms caseASep_v14_slot4_vacuously_true
#print axioms caseASep_v14_slot3_forces_global_core_inj
#print axioms caseASep_no_v14_slot3_of_crossingOrSelf

end Poincare4DModern.Core
