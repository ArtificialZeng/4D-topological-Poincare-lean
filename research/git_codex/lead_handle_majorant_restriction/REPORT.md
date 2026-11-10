**LEAD-CX-OB-MAJORANT — REPORT, 2026-11-11**

**Status: PARTIAL.** The frozen `majorantOpenRestrictionTarget` is not proved. Exactly one independent mathematical input remains open: `Poincare4D.HandleMajorantRestriction.OrdinaryManifoldMSP`. All closed planned interfaces, the conditional reduction and their audit passed official compilation. The original theorem remains INCOMPLETE.

**Proved results.**

- `restrictionTopology_holds : RestrictionTopologyStatement`: saturated open restrictions of proper quotients are proper quotients with open image. Auxiliary lemmas supply surjectivity, saturation of the singleton locus and its complement, and forgetting relative control.
- `complementExtension_holds : ComplementExtensionStatement`: a complement homeomorphism whose displacement is bounded by half the distance to every closed fixed singleton fibre extends over the fixed locus. The proof checks bijectivity and both continuity directions; inverse continuity uses the closed-map fibre neighborhood theorem. It assumes no manifold or deformation theorem.
- `relativeRepair_holds : RelativeRepairStatement`: ordinary complement ABH yields relative ABH on the whole map. A positive continuous minorant uses the minimum of the prescribed majorant and half the distance to the closed target fixed locus; an empty locus is handled separately.
- `restrictionReduction_holds : RestrictionReductionStatement` and `Poincare4D.IdealHandleModel.majorantOpenRestriction_of_ordinaryMSP : OrdinaryManifoldMSP → majorantOpenRestrictionTarget`: apply ordinary MSP on U, then on the complement of its closed singleton locus, and repair. The frozen target is retained literally as the conclusion. Open subsets inherit the required four-manifold charts and local compactness.
- `ordinaryMSP_iff_frozen : OrdinaryManifoldMSP ↔ majorantOpenRestrictionTarget`: the remaining non-relative MSP has exactly the deep content left in the requested target. This equivalence does not prove either side.
- `majorant_of_compact_relative` (in namespace `Poincare4D.HandleMajorantRestriction`): compact-source constant-error relative approximation upgrades to source majorants. `majorant_of_supported_shrinkable_core` genuinely consumes the October relative Bing criterion and `MajorantLocalization.majorant_of_supported_core`, with explicit compact support.

**Sole open statement.** Exact compiled definition in `source/MajorantRestrictionPlan.lean`:

```lean
def OrdinaryManifoldMSP : Prop :=
  ∀ {X Y : Type} [MetricSpace X] [MetricSpace Y] [LocallyCompactSpace X]
    (q : X → Y), IsFourManifold X → IsProperMap q → IsQuotientMap q →
    MajorantNearHomeomorphismRel q ∅ →
    ∀ U : Set X, IsOpen U → q ⁻¹' (q '' U) = U →
      MajorantNearHomeomorphismRel (imageRestriction q U) ∅
```

This is ordinary, non-relative Freedman Theorem 7.3. Its truth is supported by the supplied primary source, printed pp.420–421, especially the controlled overlap correction G from Edwards–Kirby Theorem 5.1(1). No supplier for that deformation/fusion argument was found in the supplied shrinking modules. `MajorantLocalization` assumes one compact supported core with fixed frontier; `idealAmbientLocalization_holds` supplies a specific ideal Ambient map conditional on Step 3. Neither has the quantifiers needed for arbitrary q and arbitrary saturated U. The compact injective-chart theorem and (C′) are also not general homeomorphism-group deformation results.

The remaining input is still the **whole ordinary MSP theorem**, including controlled deformation and exhaustion fusion. This package does not claim a formal reduction to a primitive Edwards–Kirby lemma. Expected work: at least 1,500–3,000 new Lean lines once appropriate deformation tools are available, potentially much larger if they must be constructed. No counterexample or defect in the frozen target was found. No ordinary MSP theorem or unconditional `majorantOpenRestriction_holds` was asserted.

**Audit.** `AuditMajorantRestriction` enumerated all 20 constants in all six mathematical modules, including generated/private constants; it also inspected any current audit-module declarations. It rejects owned axioms, unsafe/partial/implementedBy declarations and nonstandard transitive axioms. All passed with only `propext`, `Classical.choice`, `Quot.sound`. It checks exact syntactic proposition types of the four planned interface proofs; the conditional endpoint must have exactly the one ordinary-MSP premise and the literal frozen conclusion. It checks the frozen target originates in `IdealHandleTargets`, its loaded object path and source/object hashes, the exact residual equivalence type, real proof-term consumption of the two compact suppliers, and the absence of any claimed unconditional target/residual proof. This is a **partial-result audit**, not a passing audit of an unconditional frozen-target proof.

**Official receipts.** Every module was officially compiled before proceeding to the next; HANDOFF was updated after each. All exit codes are 0, with no watchdog kills and no failed official builds.

| Module | Receipt | Exit | Seconds | Peak RSS KiB | Source sha256 |
|---|---|---:|---:|---:|---|
| AuditMajorantRestriction | `build/AuditMajorantRestriction-001.json` | 0 | 13.9 | 4146176 | `acc19be99ddb32cd9fe1cfaeca2a755720a294ab30b043edc20fd00f034f8d62` |
| CompactMajorantBridge | `build/CompactMajorantBridge-001.json` | 0 | 11.3 | 3805856 | `9ed3ae94d121879461844c66feefe768af40f6d0908be8d4e84a64bb5b79077d` |
| ComplementExtension | `build/ComplementExtension-001.json` | 0 | 19.2 | 3841584 | `1ac5411bb5176458ba3870e08e3e830e89dd66a22dac9b50265db5d1986dacd2` |
| MajorantRestrictionPlan | `build/MajorantRestrictionPlan-001.json` | 0 | 16.5 | 3797600 | `50d9ca91a7ba58722633b7669f117a071b4647d299bc87cd01fbfec1cec4a7f5` |
| MajorantRestrictionReduction | `build/MajorantRestrictionReduction-001.json` | 0 | 14.4 | 3833584 | `b0f3f4ed55ff98b64aded135f1328c97e132fcab6942118e3e1332f669668804` |
| RelativeRepair | `build/RelativeRepair-001.json` | 0 | 10.8 | 3807984 | `7b9cf1de8dbb9bdd8729c791860f5d912bde4d387337f9c4700d15ca63f5b4e2` |
| RestrictionTopology | `build/RestrictionTopology-001.json` | 0 | 11.8 | 3800752 | `f4c507dbe10ba998f42fa0c119c362b6ecbe0741897cf88bbd46252917991ba9` |

**Failures and caps.** Ten probe runs: seven exit 0 and three exit 1. `002-RestrictionTopology` failed on a dependent subtype rewrite and an implicit rewriting direction; a set-congruence homeomorphism fixed it. `004-ComplementExtension` and `005-ComplementExtension` failed on complement-membership coercions, distance symmetry and a missing nonnegativity fact. Final successful probes supersede these drafts. No module approached the fifteen-failure probe limit; no official build failed, so no three-strikes stop was triggered. Only unused-section-variable and style lints remain in some successful builds. No prohibited proof command, axiom or code attribute was used. All execution used the supplied runners and unchanged 240 s / 8 GiB caps.

**Provenance and scope.** Phase A exact interfaces were officially compiled in `MajorantRestrictionPlan-001` before Phase B. The later compact bridge records precisely what can be reused from the existing stack. Imports were first checked by the mandated `Imp.lean` probe. The frozen model, existing suppliers, environment/configuration and Git state were not modified; no installs or sub-agents were used. All writes are confined to this task directory. No proof of the full ideal Theorem 8.1, actual Casson standardness, or original Poincaré theorem is claimed.

`HANDOFF.md` records status, exact residual, counts, last failure diagnoses and the file-hash ledger. `ARTIFACTS.sha256` lists every artifact except the handoff and the self-referential manifest; their final hashes are printed in the final execution log.
