import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Sharpens the budget-wide obstruction by using the literal fixed
complement, including all Stage-1 and arched-crescent obstacles.
The allowed set has no dependence on the separated caps. Its pairwise
overlap also supplies an exact independent-component reduction of the
inner-half B candidate construction.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- The maximal permitted set from the fixed control band and fixed
open and exterior obstacles; ignores only the movable M1 obstacles. -/
def cdxUltra25B_fixedAllowedCore
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Set M :=
  cdxUltra25B_controlBand r (extra05_r1WhitRadius η_fill)
    (extra05E_sub25_parBdry x) ∩
  cdxUltra25_relativeCoreComplement (extra05E_sub25_parBdry x)
    (extra05E_sub25_Zopen Qv S1) ∩
  (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)ᶜ

theorem cdxUltra25B_core_in_fixedAllowed
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq)
    (C : SmoothCap4D (extra05E_sub25_parBdry x))
    (hSmall : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C.disc.framing))
    (hOpen : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 →
      C.disc.core u ∉ extra05E_sub25_Zopen Qv S1)
    (hExt : Disjoint (Set.range C.disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)) :
    Set.range C.disc.core ⊆ cdxUltra25B_fixedAllowedCore x := by
  obtain ⟨D,_,hD,_⟩ := cdxUltra25_cap_fills_relativeCoreComplement C hOpen
  rintro _ ⟨u,rfl⟩
  refine ⟨⟨cdxUltra25B_controlled_core_in_band r _ C hSmall ⟨u,rfl⟩,?_⟩,
    fun h => Set.disjoint_left.mp hExt ⟨u,rfl⟩ h⟩
  exact hD u ▸ (D u).2

theorem cdxUltra25B_generic_in_fixedAllowed
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set.range (G.C x).disc.core ⊆ cdxUltra25B_fixedAllowedCore x :=
  cdxUltra25B_core_in_fixedAllowed x (G.C x)
    (cdxUltra25B_generic_controlled sep G x) (G.open_disj x)
    ((G.core_disj x).mono_right subset_union_left)

/-- A budget-wide crossing on the fixed relative complement obstructs
all separated witnesses, regardless of their movable M1 obstacles. -/
theorem cdxUltra25B_fixedAllowed_crossing_no_caseA
    (sep₀ : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep₀.hG_eq)
    (hne : x ≠ y) (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (H : CdxUltra25BBudgetCrossingCert
      (extra05E_sub25_parBdry x) (extra05E_sub25_parBdry y))
    (hAllowed₁ : cdxUltra25B_fixedAllowedCore x ⊆ H.U₁)
    (hAllowed₂ : cdxUltra25B_fixedAllowedCore y ⊆ H.U₂)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    ¬ ∃ Sel : Extra05EPunctureSelection G,
      ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false := by
  obtain ⟨u,v,hEq⟩ := cdxUltra25B_crossing_inside_allowed_sets H (G.C x) (G.C y)
    ((cdxUltra25B_generic_in_fixedAllowed sep G x).trans hAllowed₁)
    ((cdxUltra25B_generic_in_fixedAllowed sep G y).trans hAllowed₂)
  intro hSel
  exact hne (congrArg Prod.fst
    ((cdxUltra25_sub25_caseA_targets_iff G).mp hSel x y u v hx hy hEq))

section SplitCandidate

variable (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "b" => extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq)
local notation "C₀" => extra05E_sub25_initCap sep

/-- A candidate on a single cluster only. No moving obstacle or carrier
changes are required on any other cluster. -/
def CdxUltra25BClusterCandidate (J : Type) (π : I → J) (j : J) : Prop :=
  ∃ C : ∀ x : I, SmoothCap4D (b x),
    (∀ x (p : StandardHandle), x.2.1.isRight = true → π x = j →
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (C x).disc.framing p = (C₀ x).disc.framing p) ∧
    (∀ x, x.2.1.isRight = true → π x = j →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing)) ∧
    (∀ x (u : ClosedD2), x.2.1.isRight = true → π x = j →
      ‖(u : Euc 2)‖ < 1 / 2 → (C x).disc.core u ∉ extra05E_sub25_Zopen Qv S1) ∧
    (∀ x (u : ClosedD2), x.2.1.isRight = true → π x = j →
      ‖(u : Euc 2)‖ < 1 / 2 → (C x).disc.core u ∉ extra05E_sub25_Zcore sep x) ∧
    (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      π x = j → π y = j → ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v)) ∧
    (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      π x = j → π y = j → ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (C x).disc.core u ≠ (C₀ y).disc.core v)

theorem cdxUltra25B_init_in_fixedAllowed (x : I) :
    Set.range (C₀ x).disc.core ⊆ cdxUltra25B_fixedAllowedCore x := by
  apply cdxUltra25B_core_in_fixedAllowed x (C₀ x)
  · rcases x with ⟨k,⟨j|j,h⟩⟩
    · exact (sep.hCpar_small k j h).1
    · exact (sep.hCpar_small k j h).2
  · rintro u hu hmem
    rcases x with ⟨k,⟨j|j,h⟩⟩
    · rcases hmem with (hT|hObs)|hCresc
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hT
        by_cases e : l = k
        · exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).1
            ⟨u,hu,rfl⟩ (e ▸ hl)
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).1 ⟨u,rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,e⟩,hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).1 ⟨u,hu,rfl⟩ hObs
      · obtain ⟨m,hm⟩ := mem_iUnion.mp hCresc
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).1 ⟨u,hu,rfl⟩ hm
    · rcases hmem with (hT|hObs)|hCresc
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hT
        by_cases e : l = k
        · exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j h).2
            ⟨u,hu,rfl⟩ (e ▸ hl)
        · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j h).2 ⟨u,rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,e⟩,hl⟩)))
      · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u,hu,rfl⟩ hObs
      · obtain ⟨m,hm⟩ := mem_iUnion.mp hCresc
        exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j h).2 ⟨u,hu,rfl⟩ hm
  · rcases x with ⟨k,⟨j|j,h⟩⟩
    · exact (sep.hCpar_clear_ext k j h).1
    · exact (sep.hCpar_clear_ext k j h).2

/-! For the patching statement it suffices to localize the strict inner
candidate points, while the outer points are exactly the fixed old cap. -/
theorem cdxUltra25B_cluster_candidates_iff
    {J : Type} (π : I → J)
    (hSplit : ∀ x y : I, x.2.1.isRight = true → y.2.1.isRight = true →
      π x ≠ π y → Disjoint (cdxUltra25B_fixedAllowedCore x) (cdxUltra25B_fixedAllowedCore y)) :
    CdxUltra25BInnerCandidateGeom sep ↔
      ∀ j : J, CdxUltra25BClusterCandidate sep J π j := by
  classical
  constructor
  · rintro ⟨C,hCol,hSmall,hOpen,hCore,hII,hIO⟩ j
    exact ⟨C,fun x p hx _ hp => hCol x p hx hp,fun x hx _ => hSmall x hx,
      fun x u hx _ hu => hOpen x u hx hu,fun x u hx _ hu => hCore x u hx hu,
      fun x y u v hx hy _ _ hu hv he => hII x y u v hx hy hu hv he,
      fun x y u v hx hy _ _ hu hv => hIO x y u v hx hy hu hv⟩
  · intro h
    choose C hCol hSmall hOpen hCore hII hIO using h
    let D (x : I) : SmoothCap4D (b x) := C (π x) x
    have hSub (x : I) (hx : x.2.1.isRight = true) :
        Set.range (D x).disc.core ⊆ cdxUltra25B_fixedAllowedCore x := by
      apply cdxUltra25B_core_in_fixedAllowed x (D x)
        (hSmall (π x) x hx rfl)
      · intro u hu
        by_cases hi : ‖(u : Euc 2)‖ < 1/2
        · exact hOpen (π x) x u hx rfl hi
        · have he : (D x).disc.core u = (C₀ x).disc.core u :=
            hCol (π x) x (u, ⟨0,mem_closedBall_self zero_le_one⟩) hx rfl (not_lt.mp hi)
          have hMem := cdxUltra25B_init_in_fixedAllowed sep x ⟨u,rfl⟩
          have hRel : (C₀ x).disc.core u ∈ cdxUltra25_relativeCoreComplement (b x)
              (extra05E_sub25_Zopen Qv S1) := hMem.1.2
          -- Direct seam-open clearance is supplied by the original cap.
          rw [he]
          rcases x with ⟨k,⟨j|j,hj⟩⟩
          · simp at hx
          · intro hm
            rcases hm with (hT|hObs)|hCresc
            · obtain ⟨l,hl⟩ := mem_iUnion.mp hT
              by_cases e : l = k
              · exact Set.disjoint_left.mp (sep.hCpar_open_disj_ownStage1 k j hj).2
                  ⟨u,hu,rfl⟩ (e ▸ hl)
              · exact Set.disjoint_left.mp (sep.hCpar_clear_ext k j hj).2 ⟨u,rfl⟩
                  (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,e⟩,hl⟩)))
            · exact Set.disjoint_left.mp (sep.hCpar_open_clear_v0Stage4Obs k j hj).2 ⟨u,hu,rfl⟩ hObs
            · obtain ⟨m,hm⟩ := mem_iUnion.mp hCresc
              exact Set.disjoint_left.mp (sep.hCpar_open_clear_crescent m k j hj).2 ⟨u,hu,rfl⟩ hm
      · apply Set.disjoint_left.mpr
        rintro _ ⟨u,rfl⟩ hExt
        by_cases hi : ‖(u : Euc 2)‖ < 1/2
        · exact hCore (π x) x u hx rfl hi (Or.inl hExt)
        · have he : (D x).disc.core u = (C₀ x).disc.core u :=
            hCol (π x) x (u, ⟨0,mem_closedBall_self zero_le_one⟩) hx rfl (not_lt.mp hi)
          exact (cdxUltra25B_init_in_fixedAllowed sep x ⟨u,rfl⟩).2 (he ▸ hExt)
    refine ⟨D,fun x p hx hp => hCol (π x) x p hx rfl hp,
      fun x hx => hSmall (π x) x hx rfl,
      fun x u hx hu => hOpen (π x) x u hx rfl hu,
      fun x u hx hu => hCore (π x) x u hx rfl hu,?_,?_⟩
    · intro x y u v hx hy hu hv he
      by_cases e : π x = π y
      · apply hII (π x) x y u v hx hy rfl e.symm hu hv
        simpa only [D,e] using he
      · exact False.elim (Set.disjoint_left.mp (hSplit x y hx hy e)
          (hSub x hx ⟨u,rfl⟩) (he.symm ▸ hSub y hy ⟨v,rfl⟩))
    · intro x y u v hx hy hu hv he
      by_cases e : π x = π y
      · exact hIO (π x) x y u v hx hy rfl e.symm hu hv he
      · exact Set.disjoint_left.mp (hSplit x y hx hy e)
          (hSub x hx ⟨u,rfl⟩) (he.symm ▸ cdxUltra25B_init_in_fixedAllowed sep y ⟨v,rfl⟩)

end SplitCandidate
#print axioms cdxUltra25B_fixedAllowedCore
#print axioms cdxUltra25B_core_in_fixedAllowed
#print axioms cdxUltra25B_generic_in_fixedAllowed
#print axioms cdxUltra25B_fixedAllowed_crossing_no_caseA
#print axioms CdxUltra25BClusterCandidate
#print axioms cdxUltra25B_init_in_fixedAllowed
#print axioms cdxUltra25B_cluster_candidates_iff
end Poincare4DModern.Core
