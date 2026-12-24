import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_01_ConcreteSub25Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_04_BBLinkingObstruction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Shape-independent necessary conditions for the concrete OutCor body factory.
A crossing slab forces at least one positive-genus branch, regardless of
the chosen puncture selection. Every positive-genus branch has a target
whose initial frame meets the parent frame, and whose opposite M1 frame
has a point in the explicitly permitted region within the shell budget.
No torus parametrization or prescribed partner is imposed.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Crossing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {I : Type} {K : Set M} {b : I → FramedDiskBoundary M K}
  {C₀ : ∀ x : I, SmoothCap4D (b x)} {x y : I}

/-- The crossing certificate constrains all cap replacements contained
in its two carriers, without requiring genericity of the replacements. -/
theorem cdxUltra25_crossingSlab_arbitrary_caps_hit
    (H : CaseASepBBCrossingSlabCert C₀ x y)
    (Cx : SmoothCap4D (b x)) (Cy : SmoothCap4D (b y))
    (hX : Set.range Cx.disc.framing ⊆ Set.range (C₀ x).disc.framing)
    (hY : Set.range Cy.disc.framing ⊆ Set.range (C₀ y).disc.framing) :
    ∃ u v : ClosedD2, Cx.disc.core u = Cy.disc.core v := by
  have hSubX : ∀ u : ClosedD2,
      Cx.disc.core u ∈ Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing :=
    fun u => Or.inl (hX (Cx.disc.range_core_subset ⟨u,rfl⟩))
  have hSubY : ∀ v : ClosedD2,
      Cy.disc.core v ∈ Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing :=
    fun v => Or.inr (hY (Cy.disc.range_core_subset ⟨v,rfl⟩))
  let f : C(ClosedD2,Euc2 × Euc2) :=
    ⟨fun u => H.coords (Cx.disc.core u), H.hCont.comp_continuous Cx.disc.core.continuous hSubX⟩
  let g : C(ClosedD2,Euc2 × Euc2) :=
    ⟨fun v => H.coords (Cy.disc.core v), H.hCont.comp_continuous Cy.disc.core.continuous hSubY⟩
  have hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1,0) := by
    intro u hu
    let z : BoundaryS1 := ⟨u.1,mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coords (Cx.disc.core u) = _
    rw [← hz, Cx.disc.core_agrees_boundary, ← (C₀ x).disc.core_agrees_boundary z, hz]
    exact H.hBdyX u hu
  have hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → g v = (0,v.1) := by
    intro v hv
    let z : BoundaryS1 := ⟨v.1,mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.coords (Cy.disc.core v) = _
    rw [← hz, Cy.disc.core_agrees_boundary, ← (C₀ y).disc.core_agrees_boundary z, hz]
    exact H.hBdyY v hv
  have hfs : ∀ u : ClosedD2, ‖(f u).2‖ < 1 := by
    intro u
    obtain ⟨p,hp⟩ := hX (Cx.disc.range_core_subset ⟨u,rfl⟩)
    change ‖(H.coords (Cx.disc.core u)).2‖ < 1
    rw [← hp]
    exact H.hSlabX p
  have hgs : ∀ v : ClosedD2, ‖(g v).1‖ < 1 := by
    intro v
    obtain ⟨q,hq⟩ := hY (Cy.disc.range_core_subset ⟨v,rfl⟩)
    change ‖(H.coords (Cy.disc.core v)).1‖ < 1
    rw [← hq]
    exact H.hSlabY q
  obtain ⟨u,v,hEq⟩ := caseASep_crossing_disks_intersect f g hf hg hfs hgs
  exact ⟨u,v,H.hInj (hSubX u) (hSubY v) hEq⟩

end Crossing

section Necessary
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- An admissible prospective puncture target must have a place for its
longitude boundary collar. This is a necessary condition only, and uses
the exact B attaching wall, not just its central circle. -/
def CdxUltra25OutCorTargetEligible (x y : I) : Prop :=
  (Set.range (G.C x).disc.framing ∩ Set.range (G.C y).disc.framing).Nonempty ∧
  ∃ z ∈ Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight).disc.framing,
    z ∉ (S1.T x.1).stage.toThickened.thickening ∧
    z ∉ SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∧
    (∀ m, z ∉ Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
    (∀ m, z ∉ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    (∀ m, z ∉ Set.range (sep.M_A1 m).disc.core) ∧
    (∀ m, z ∉ (Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) ∧
    ∃ w ∈ Set.range (G.C y).disc.framing,
      dist (r w) (r z) < stage4TwoRoundEta_v4 η_fill (r w) ∧
      dist (r z) (r w) < stage4TwoRoundEta_v4 η_fill (r z)

/-- Every actual genus index supplies a prospective target satisfying
the exact obstacle and metric-control tests above. -/
private theorem cdxUltra25_outCor_target_eligible_branch
    (x : I) (B : Extra05ESub25BodyBranch G x)
    (hBA : ∀ j : Fin B.genus, Set.range (B.bA j).map ⊆
      Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep (B.target j))
        (B.target j).2.1.isRight).disc.framing)
    (j : Fin B.genus) :
    CdxUltra25OutCorTargetEligible sep G x (B.target j) := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q =>
    let j' : Fin Q.g := j
    have hmopp : Set.range (Q.bA j').map ⊆
        Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j'))
          (Q.target j').2.1.isRight).disc.framing := hBA j
    let z := (Q.bA j').map extra05E_baseAttPt
    have hmem : z ∈ Q.torusMap j' '' modelPuncturedTorus4D := by
      exact ⟨torusBasisAMap extra05E_baseAttPt,
        (torusBasis_mem_and_not_bdry.1 extra05E_baseAttPt).1, (Q.hbA_eq j' extra05E_baseAttPt).symm⟩
    have hAll : z ∈ ⋃ j, Q.torusMap j '' modelPuncturedTorus4D := mem_iUnion.mpr ⟨j',hmem⟩
    obtain ⟨a,ha,hTa⟩ := Q.hCT j'
    refine ⟨⟨a,ha,Q.hT_sub j' hTa⟩, z, hmopp ⟨extra05E_baseAttPt,rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h => Set.disjoint_left.mp (Q.htor_lower j') hmem h
    · exact fun h => Set.disjoint_left.mp Q.hBody_clear_ext (Or.inr hAll) h
    · exact fun m h => Set.disjoint_left.mp (Q.hOpenBody_clear_bB m) (Or.inr hAll) h
    · exact fun m h => Set.disjoint_left.mp (Q.hBody_clear_exact m) (Or.inr hAll) h
    · exact fun m h => Set.disjoint_left.mp (Q.hBody_clear_MA1 m) (Or.inr hAll) h
    · exact fun m h => Set.disjoint_left.mp (Q.hBody_clear_crescent m) (Or.inr hAll) h
    · rcases Q.htor_sub_armShell j' hmem with hT | hS
      · refine ⟨z,Q.hT_sub j' hT,?_,?_⟩ <;> rw [dist_self] <;> exact (stage4TwoRoundEta_v4 η_fill).pos _
      · obtain ⟨w,hwT,hwS⟩ := Q.hTS j'
        exact ⟨w,Q.hT_sub j' hwT,Q.hS_small j' w hwS z hS,Q.hS_small j' z hS w hwS⟩

theorem cdxUltra25_outCor_target_eligible
    (Body : Extra05ESub25BodyData G) (cert : Sub25SealOutCorBodyCert Body)
    (x : I) (j : Fin (Body.branch x).genus) :
    CdxUltra25OutCorTargetEligible sep G x ((Body.branch x).target j) :=
  cdxUltra25_outCor_target_eligible_branch sep G x (Body.branch x) (cert.hBA_sub_Mopp x) j

/-- A target-free branch cannot have positive genus, for any certified
concrete OutCor body. In particular, changing the intended selection
cannot bypass this test. -/
theorem cdxUltra25_outCor_targetless_genus_zero
    (Body : Extra05ESub25BodyData G) (cert : Sub25SealOutCorBodyCert Body)
    (x : I) (hNo : ¬ ∃ y : I, CdxUltra25OutCorTargetEligible sep G x y) :
    (Body.branch x).genus = 0 := by
  by_contra hn
  let j : Fin (Body.branch x).genus := ⟨0,Nat.pos_of_ne_zero hn⟩
  exact hNo ⟨_,cdxUltra25_outCor_target_eligible sep G Body cert x j⟩

/-- The pair of crossing-slab vertices must be covered by a positive-
genus branch: the two embedded alternatives cannot both occur. -/
theorem cdxUltra25_crossingSlab_forces_genus
    (Body : Extra05ESub25BodyData G) {x y : I} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y) :
    0 < (Body.branch x).genus ∨ 0 < (Body.branch y).genus := by
  by_cases hgX : 0 < (Body.branch x).genus
  · exact Or.inl hgX
  by_cases hgY : 0 < (Body.branch y).genus
  · exact Or.inr hgY
  exfalso
  have hPw := Body.bodies_pw hne
  change Disjoint (Body.branch x).bodyEnv (Body.branch y).bodyEnv at hPw
  cases hx : Body.branch x with
  | punctured Q =>
    have hp : 0 < (Body.branch x).genus := by rw [hx]; exact Q.hg
    exact hgX hp
  | embedded E =>
    cases hy : Body.branch y with
    | punctured Q =>
      have hp : 0 < (Body.branch y).genus := by rw [hy]; exact Q.hg
      exact hgY hp
    | embedded D =>
      obtain ⟨u,v,he⟩ := cdxUltra25_crossingSlab_arbitrary_caps_hit H E.C D.C
        (E.hSub_G.trans (G.sub x)) (D.hSub_G.trans (G.sub y))
      rw [hx,hy] at hPw
      exact Set.disjoint_left.mp hPw (E.C.disc.range_core_subset ⟨u,rfl⟩)
        (D.C.disc.range_core_subset ⟨v,he.symm⟩)

/-- Any crossing whose two endpoints have no eligible target defeats
the concrete OutCor body certificate on this fixed input, without
any assumption about the shape of possible punctured tori. -/
theorem cdxUltra25_no_outCor_body_of_targetless_crossing
    {x y : I} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y)
    (hX : ¬ ∃ z : I, CdxUltra25OutCorTargetEligible sep G x z)
    (hY : ¬ ∃ z : I, CdxUltra25OutCorTargetEligible sep G y z) :
    ¬ ∃ Body : Extra05ESub25BodyData G, Nonempty (Sub25SealOutCorBodyCert Body) := by
  rintro ⟨Body,⟨cert⟩⟩
  rcases cdxUltra25_crossingSlab_forces_genus sep G Body hne H with h | h
  · rw [cdxUltra25_outCor_targetless_genus_zero sep G Body cert x hX] at h
    exact (lt_irrefl 0 h)
  · rw [cdxUltra25_outCor_targetless_genus_zero sep G Body cert y hY] at h
    exact (lt_irrefl 0 h)

/-- The conclusion of the literal body factory is entirely independent
of the puncture selection. The generic family itself guarantees that a
selection exists. In particular, an obstruction to ONE prescribed set
of partners cannot refute this unrestricted factory. -/
theorem cdxUltra25_outCor_body_selection_independent :
    (Extra05EPunctureSelection G → ∃ Body : Extra05ESub25BodyData G,
      Nonempty (Sub25SealOutCorBodyCert Body)) ↔
    ∃ Body : Extra05ESub25BodyData G, Nonempty (Sub25SealOutCorBodyCert Body) := by
  constructor
  · intro h
    obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
    exact h Sel
  · exact fun h _ => h

/-- A single actual input with the targetless crossing geometry refutes
the universally quantified concrete body factory, not merely the plan
for a particular selection or torus parametrization. The additional
geometric certificate must be realized before using this as an
unconditional obstruction. -/
theorem cdxUltra25_no_universal_outCor_factory_of_targetless_crossing
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1/4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {x y : I} (hne : x ≠ y)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y)
    (hX : ¬ ∃ z : I, CdxUltra25OutCorTargetEligible sep G x z)
    (hY : ¬ ∃ z : I, CdxUltra25OutCorTargetEligible sep G y z) :
    ¬ Sub25SealConcreteBodyFactory sub25SealOutCorSpec := by
  intro hFactory
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
  exact cdxUltra25_no_outCor_body_of_targetless_crossing sep G hne H hX hY
    (hFactory η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel)

end Necessary
#print axioms cdxUltra25_crossingSlab_arbitrary_caps_hit
#print axioms cdxUltra25_outCor_target_eligible
#print axioms cdxUltra25_outCor_targetless_genus_zero
#print axioms cdxUltra25_crossingSlab_forces_genus
#print axioms cdxUltra25_no_outCor_body_of_targetless_crossing
#print axioms cdxUltra25_outCor_body_selection_independent
#print axioms cdxUltra25_no_universal_outCor_factory_of_targetless_crossing

end Poincare4DModern.Core
