# Executable successor: original repaired cap application

SOURCE-ONLY PROPOSED CONTRACT. No Lean file was written or compiled by this task. The proposed raw below uses existing types only, no placeholder proposition and no successful repaired datum as input. It still requires official elaboration/freeze and a real producer in the new root scope.

Root successor exclusive scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application`.

The strongest raw retains **arbitrary caller > 0**. A later phase theorem can first supply delta and the caller can be chosen below delta before constructing this SAME all-frequency family. Do not replace this quantifier by caller=1.

## Proposed complete typed raw

Put this declaration in the successor's `OriginalRepairedApplicationTarget.lean`, after the imports/opens shown. This text is a proposed definition, not a claimed compiled declaration.

```lean
import OriginalProtectedFieldConsumer
import RepairedNativeMain
import UnitTorusAngularMain
import IntegerFramingConsumers
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalRepairedCapApplication
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalC3TransverseAssembly
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalProtectedFieldEuler
open ActualOriginalSameCapBoundaryFrame ActualIntegerFramingObstruction
open ActualUnitCapSelfPairPreservation ActualRepairedCapNativeLedger
open ActualUnitCapTorusAngularExtension ActualWhitneyBoundaryFraming

def originalRepairedCapApplicationTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (caller : ℝ), 0 < caller →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    let c := ieMarkedChart T v hT j
    let beta := (ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j) : ℂ)
    let C : Set ℂ := OriginalExpandedDisk T w
    ∃ F g : ℂ → ieSet T v,
      OriginalImmersionWitness T hT w F g ∧
      NativeSelfTransverse g C ∧
      selfTriples g C = ∅ ∧
      (selfPairs g C).Finite ∧
      ActualPairInvolution g C ∧
      (doublePointImages g C).Finite ∧
      ∃ hReady : OriginalProtectedFieldEulerReady T hT w g,
        let d0 := Classical.choose hReady
        let hCap := Classical.choose_spec hReady
        let cap := Classical.choose hCap
        let hA := Classical.choose_spec hCap
        let aOld := Classical.choose hA
        let hOld := Classical.choose_spec hA
        let hc : ContMDiff IPlane JFour ∞ cap := hOld.2.2.2.2.2.1
        let theta0 : Circle := 1
        let a : ℝ := aOld / 2
        let U : Set (ieSet T v) := JFour.interior (ieSet T v) \ (g '' C)
        IsOpen U ∧
        (∀ x ∈ U, JFour.IsInteriorPoint x) ∧
        Disjoint U (g '' C) ∧
        cap (theta0 : ℂ) ∈ U ∧
        NativeCapLedger cap g C ∧
        (∀ x ∈ disk, ∀ y ∈ C, cap x = g y →
          x ∈ interior disk ∧ y ∈ interior C) ∧
        ∃ (M : MarkedBoundaryFrame cap c beta)
          (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
          (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
          (∀ m : ℤ, RepairedNativeLedger R m) ∧
          (∀ (m : ℤ) (z : ℂ), z ∈ disk →
            JFour.IsInteriorPoint ((R.repaired.F.L m).capNew z)) ∧
          let FF := R.repaired.F
          let m : ℤ := FF.common.s * Dold.winding.value
          ∃ A : UnitCapTorusAngularData (FF.L m) (FF.Sec m),
            (FF.Match m).integer.winding.value = 0 ∧
            HasNonzeroExtension A.sigmaAngular

end Poincare4D.ActualOriginalRepairedCapApplication
```

`d0`, `cap`, `aOld`, `hOld` are extracted from the **returned same full hReady**; this is deliberate. Merely returning `hReady ∧ ∃ cap, ...` would allow a disconnected cap. `hOld.2.2.2.2.2.1` is exactly the sixth conjunct after the three source existentials: old cap global smoothness. Proof irrelevance allows the existing hc-dependent producers to use that literal proof. Every old nested Ready witness/callback remains in `hReady` and `hOld`; no newcap copy is asserted.

The outer `F` is the old source gluing map in `OriginalImmersionWitness`; it is not the new all-integer family `FF`.

## Bounded producer sequence

1. Call `originalProtectedFieldEulerPairTarget_holds T hT w`, retaining the SAME F/g/full witness/g-ledger/hReady. Preserve hReady, extract its choice witnesses exactly as in the raw, and destruct a copy of hOld to obtain named old fields. For the old boundary-clean field destruct only the first `∃ Q` tail; retain the entire tail before destructing.
2. Read old g smoothness from `OriginalImmersionWitness` (`hFull.2.2.2.1` after its definitional lets), hence global continuity and `ContinuousOn g C`. `C` is definitionally the original closed ball, so use `isCompact_closedBall`.
3. Use `theta0=1`, `a=aOld/2`. From `hmark`, get `hcol z hz := (hmark z hz).2`. Original source membership is
   `incoming_marked_chart_annulus T hT v j (unit_mem_annulus u (betaPt ...))`.
   Anchor avoidance follows from old `hAvoid theta0 (by simp [Circle.norm_coe, half_pos haOld])`; if it lay in g''C, use its actual source witness.
4. Set U to the actual physical manifold interior minus the compact opposing image, as in the raw. Use `JFour.isOpen_interior (by simp)`, `(hC.image hgContinuous.continuousOn).isClosed`, and set-difference topology. The old cap anchor lies in the physical interior by hcapInt and outside g''C by step 3. No BoundarylessManifold assumption or U=univ substitution is needed.
5. Produce M by `markedBoundaryFrameTarget_holds` using old hcap, hcol, original source membership and `half_pos haOld`, or extract the already existing same-cap M from the untouched Ready tail. Produce **actual** Dold with
   `producedFramingData cap hc disk (isCompact_closedBall _ _) (Homeomorph.refl _) hcapRank (fun z _ => hcapInt z) M.sigma`.
6. Build `old : NativeCapLedger cap g C` from the eight old fields. Call
   `actual_repaired_cap_native_ledger_primitive` with that old ledger, hC/hg/hc/rank/interior, c, theta0/beta/a/U/hU, **same caller**, M/Dold, U-open/anchor/clear, hcaller, half_pos haOld, hcol and hsource. Obtain **one R before forall m**.
7. Derive old mixed source interiors by the existing exact call
   `mixed_source_interiors cap g Rradius aOld haOld (fun z hz y hy => hAvoid z hz ⟨y,hy⟩) hBoundary x y hx hy heq`.
   No new successful original source-interior hypothesis is permitted.
8. For each m and z in disk, if newcap z=cap z use old hcapInt. Otherwise use actual `(R.repaired.F.L m).changed_in_U z hne`, then `R.repaired.subset_U`, then `R.room.subset_U`, then caller hU. Do not copy old physical interior without these two inclusions.
9. **Do not call the angular primitive factory again.** It would choose a separate F. Call `actual_unit_family_torus_angular_extension T hT w cap hc theta0 a R.repaired.O R.repaired.E caller M Dold R.repaired.F`. It consumes the literal same R family. Its returned angular A and extension are at exactly `m=FF.common.s*Dold.winding.value`; integer zero is already `R.repaired.repair.repair_integer_zero`.
10. Construct a Main theorem of the exact raw and expanded literal consumer. Audit owned/private/generated/std3/safety, exact raw equality, literal definitional equality, and actual type-and-value closure reachability of the original producer, old M/Dold factories, native primitive and angular **family** supplier. Then bind source/object/successful receipt/current Git. No IFT or global phase proof belongs in this scope.

## Environment and build boundary

Base the successor on the exact native ledger environment. Add only missing original/angular providers without reordering any native parent entry or changing guards/aliases. The exact current missing prefixes are machine-readable in `ENVIRONMENT_PLAN.json`. The angular environment includes an explicitly source-bound `original_missing_objects` cache; retain its `ORIGINAL_MISSING_OBJECTS.json` provenance if consumed. Prefer the actual original provider directories before this fallback, and verify first-object resolution. Do not silently reconstruct or replace inherited modules.

After root creates its own wrapper/environment/source files in the successor scope, the bounded commands are:

```sh
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application/environment/build.py OriginalRepairedApplicationTarget
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application/environment/build.py OriginalRepairedApplicationCore
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application/environment/build.py OriginalRepairedApplicationMain
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application/environment/build.py OriginalRepairedApplicationConsumer
/opt/anaconda3/bin/python3 /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_repaired_cap_application/environment/build.py AuditOriginalRepairedApplication
```

Freeze only after the first real official435 raw compile; root owns Git. These commands were not run here.

## Minimal real missing DAG

```text
existing original T/hT/w producer -> same F/g + full old hReady
  -> exact choice-prefix extraction of old cap/a/hc and old ledger          NEW ADAPTER
  -> original hAvoid + hBoundary -> mixed_source_interiors                 EXISTING
  -> compact g image + physical manifold interior -> honest clear U        SHORT TOPOLOGY ADAPTER
  -> actual original c-source + old annulus -> M -> produced Dold           EXISTING
  -> actual native primitive(same caller) -> one R/F -> ALLm native ledger  EXISTING
  -> changed_in_U + two room inclusions -> ALLm physical interior          SHORT ADAPTER
  -> angular FAMILY supplier(same R.F) -> exact m + angular extension       EXISTING
  -> originalRepairedCapApplicationTarget/Main                             NEW ASSEMBLY PROOF

same returned R + old mixed-source interiors + g smooth/Ccompact/interior
  -> chosen finite plumbing supplier                                     SEPARATE AUTHOR TASK
  -> same newcap finite Q / closed recognition / full self / finite self    NOT CLAIMED HERE

later delta > 0 -> choose caller < delta -> this SAME arbitrary-caller raw
  -> actual torus effect / all required geometric applicability            SEPARATE FOLLOW-UP
```

No unavailable old feed was found. The new missing work is the bounded exact original adapter and its compile/audit, plus the separately assigned finite plumbing supplier. This is a source diagnosis, not a proof of the proposed raw. It does not identify the surgery cap with a cap/g Whitney disk or prove independent Whitney framing, DET, Casson, cancellation or the original theorem.
