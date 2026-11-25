import I4VCloseI4
import I3WConclusion
import I5XCircleClosure
import H345MasterR4
import Lean

#check @Poincare4D.H1.Handle.I4V.i4GeometryWR22_holds
#check @Poincare4D.H1.Handle.I3W.i3GeometryW_holds
#check @Poincare4D.H1.Handle.I5X.i5GeometryW_holds
#check @Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed
#check @Poincare4D.H345.OwnH1LeavesR22
#check @Poincare4D.H345.poincare_of_all_named_leaves_R4

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1A

open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle
open OriginalCountableMorseDecomposition Section10Skeleton
open Poincare4D.H2F Poincare4D.H345 Poincare4D.H345.R4

/-- T1: Unconditional anchored `H1Target` on every Type-0 homotopy 4-sphere `(M, h, p)`. -/
theorem exists_anchored_h1Target
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          H1F.InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧ H1Target R := by
  obtain ⟨c, hc, U, R, init, meets, _, hasm⟩ := I4V.exists_anchored_i4_closed h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, init, meets, hasm (I3W.i3GeometryW_holds R) (I5X.i5GeometryW_holds R)⟩

/-- T2: Unconditional closure of `OwnH1LeavesR22` across all own realizations. -/
theorem ownH1LeavesR22_holds : Poincare4D.H345.OwnH1LeavesR22 := by
  intro N _ _ _ _h p c hc U seed
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
  exact ⟨I3W.i3GeometryW_holds (H1F.anchoredOriginalRealization seed),
    I4V.i4GeometryWR22_holds (H1F.anchoredOriginalRealization seed),
    I5X.i5GeometryW_holds (H1F.anchoredOriginalRealization seed)⟩

universe u

/-- T3: Master frame R4 endpoint with `OwnH1LeavesR22` discharged. -/
theorem poincare_of_named_leaves_R4_h1_closed (LabelsAdmissible : Diagram106Labels → Prop)
    (labels : Diagram106Labels) (_labels : LabelsAdmissible labels)
    (K : H3Policy labels) (h2 : OwnH2LeavesR2 labels)
    (h345 : OwnH345LeavesR4 K) (h67 : OwnH67LeavesR4 K) : H9Target.{u} :=
  poincare_of_all_named_leaves_R4 LabelsAdmissible labels _labels K
    ownH1LeavesR22_holds h2 h345 h67

end Poincare4D.H1A

-- Exact kernel Expr.beq gate-root verification:
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  -- 1. Check T2 exact type == mkConst OwnH1LeavesR22 []
  let some ci2 := env.find? `Poincare4D.H1A.ownH1LeavesR22_holds | throwError "missing T2"
  unless ci2.levelParams.isEmpty && ci2.type == mkConst `Poincare4D.H345.OwnH1LeavesR22 [] do
    throwError s!"T2 type mismatch: {ci2.type}"

  -- 2. Check T3 exact type == poincare_of_all_named_leaves_R4 with 5th binder (OwnH1LeavesR22) removed
  let some cim := env.find? `Poincare4D.H345.poincare_of_all_named_leaves_R4 | throwError "missing master"
  let some ci3 := env.find? `Poincare4D.H1A.poincare_of_named_leaves_R4_h1_closed | throwError "missing T3"
  unless ci3.levelParams == cim.levelParams do
    throwError s!"T3 levelParams mismatch: {ci3.levelParams} vs {cim.levelParams}"
  let .forallE n1 t1 e3 b1 := cim.type | throwError "t3 b1"
  let .forallE n2 t2 e3 b2 := e3 | throwError "t3 b2"
  let .forallE n3 t3 e3 b3 := e3 | throwError "t3 b3"
  let .forallE n4 t4 e3 b4 := e3 | throwError "t3 b4"
  let .forallE _ t5 rest _ := e3 | throwError "t3 b5"
  unless t5 == mkConst `Poincare4D.H345.OwnH1LeavesR22 [] && !rest.hasLooseBVar 0 do
    throwError s!"Unexpected 5th binder in master: {t5}"
  let r3 := Expr.forallE n4 t4 (rest.lowerLooseBVars 1 1) b4
  let r3 := Expr.forallE n3 t3 r3 b3
  let r3 := Expr.forallE n2 t2 r3 b2
  let exp3 := Expr.forallE n1 t1 r3 b1
  unless ci3.type == exp3 do
    throwError s!"T3 type mismatch:\ngot: {ci3.type}\nexp: {exp3}"

  -- 3. Check T1 exact type == exists_anchored_i4_closed with last two conjuncts replaced by H1Target R
  let some cii4 := env.find? `Poincare4D.H1.Handle.I4V.exists_anchored_i4_closed | throwError "missing i4_closed"
  let some ci1 := env.find? `Poincare4D.H1A.exists_anchored_h1Target | throwError "missing T1"
  unless ci1.levelParams == cii4.levelParams do
    throwError s!"T1 levelParams mismatch: {ci1.levelParams} vs {cii4.levelParams}"
  let .forallE m1 tm1 e bi1 := cii4.type | throwError "step m1"
  let .forallE m2 tm2 e bi2 := e | throwError "step m2"
  let .forallE m3 tm3 e bi3 := e | throwError "step m3"
  let .forallE m4 tm4 e bi4 := e | throwError "step m4"
  let .forallE m5 tm5 e bi5 := e | throwError "step m5"
  let .forallE m6 tm6 e bi6 := e | throwError "step m6"
  let .app exC (.lam nc tlc e bic) := e | throwError "step exC"
  let .letE l1 tl1 vl1 e nd1 := e | throwError "step let1"
  let .app exHC (.lam nhc tlhc e bihc) := e | throwError "step exHC"
  let .letE l2 tl2 vl2 e nd2 := e | throwError "step let2"
  let .app exU (.lam nu tlu e biu) := e | throwError "step exU"
  let .app exR (.lam nr tlr e bir) := e | throwError "step exR"
  let .app andInit e := e | throwError "step andInit"
  let .app andMeets e := e | throwError "step andMeets"
  let .app _ (.forallE _ _ (.forallE _ _ h1t _) _) := e | throwError "step tail"
  if h1t.hasLooseBVar 0 || h1t.hasLooseBVar 1 then
    throwError "H1Target depends on i3/i5 proof vars"
  let b := Expr.app andInit (Expr.app andMeets (h1t.lowerLooseBVars 2 2))
  let b := Expr.app exR (.lam nr tlr b bir)
  let b := Expr.app exU (.lam nu tlu b biu)
  let b := Expr.letE l2 tl2 vl2 b nd2
  let b := Expr.app exHC (.lam nhc tlhc b bihc)
  let b := Expr.letE l1 tl1 vl1 b nd1
  let b := Expr.app exC (.lam nc tlc b bic)
  let b := Expr.forallE m6 tm6 b bi6
  let b := Expr.forallE m5 tm5 b bi5
  let b := Expr.forallE m4 tm4 b bi4
  let b := Expr.forallE m3 tm3 b bi3
  let b := Expr.forallE m2 tm2 b bi2
  let exp1 := Expr.forallE m1 tm1 b bi1
  unless ci1.type == exp1 do
    throwError s!"T1 type mismatch:\ngot: {ci1.type}\nexp: {exp1}"

  liftIO <| IO.println "ALL_THREE_EXACT_TYPES_VERIFIED_OK"
