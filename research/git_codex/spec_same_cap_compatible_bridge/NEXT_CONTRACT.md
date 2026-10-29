# Prospective SAME-cap packet/full-compatible assembly leaf

PROPOSAL ONLY: no mathematical file is created or compiled by this diagnosis.
This contract composes existing theorems and records the result for the chosen
cap; it is not a newly missing packet/pasting/frame theorem.

Prospective file (to be assigned/frozen by root):
`research/git_codex/actual_same_cap_compatible_bridge/source/SameCapCompatibleBridgeTarget.lean`.

Prospective full name:
`Poincare4D.ActualSameCapCompatibleBridge.sameCapCompatibleBridgeTarget`.

With the existing source namespaces open, its exact intended Prop is:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (cap : ℂ → X)
  (hcap : ContMDiff IPlane JFour ∞ cap)
  (hRank : ∀ z ∈ closedBall (0:ℂ) 1,
    Injective (mfderiv IPlane JFour cap z))
  (hInterior : ∀ z ∈ closedBall (0:ℂ) 1, JFour.IsInteriorPoint (cap z))
  (hTrans : NativeSelfTransverse cap (closedBall (0:ℂ) 1))
  (hNoTriple : selfTriples cap (closedBall (0:ℂ) 1) = ∅)
  (hPairs : (selfPairs cap (closedBall (0:ℂ) 1)).Finite)
  (hSwap : ActualPairInvolution cap (closedBall (0:ℂ) 1))
  (hImages : (doublePointImages cap (closedBall (0:ℂ) 1)).Finite)
  (hClean : BoundarySelfClean cap),
  ∃ Pcap : IsolatedDoublePointPacket cap (closedBall (0:ℂ) 1),
    (∀ i : Pcap.representatives,
      i.val.val.1 ∈ interior (closedBall (0:ℂ) 1) ∧
      i.val.val.2 ∈ interior (closedBall (0:ℂ) 1)) ∧
    Nonempty (CompatiblePlumbingData cap (closedBall (0:ℂ) 1) Pcap)
```

The actual first missing stored argument is Pcap. Bundling Gcap and hcenters is
useful because BOTH are direct existing-producer applications. Required supplier
edges are finite_isolated_double_point_packet, boundary_clean_pair_interior,
and ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds. There is no
input successful packet, compatible map, free frame, or successful normalization.
The cap is a fixed function input; the bridge cannot replace it.

The root original wrapper should deconstruct the CURRENT full Ready telescope
ONCE, apply this leaf to its chosen cap and recorded fields, and copy the entire
old telescope with the output Pcap/Gcap appended in that cap's scope. It must not
call a fresh original cap producer and compare two unrelated existential caps.
For explicit Gcap use the witness of the returned Nonempty structure.

No matching with old normal-form charts or D.capFamily.H is included. A stronger
same-chart/same-frame contract would be a different leaf and requires its actual
additional proof. This assembly alone also does not supply ambient orientation,
canonical cut-in-current-U, finite marked block homeomorphism, prescribed framing,
DET/Casson, or full original Poincare.
