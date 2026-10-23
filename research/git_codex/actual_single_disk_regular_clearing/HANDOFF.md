# Single-disk regular clearing handoff

Status: frozen target, Core, Main and literal raw consumer actually compiled; exact-type and ALL 10 std3/safety gates PASS, 71 recorded-evidence checks PASS. See VERIFICATION.json. Proof commit: `5fc3ca1584db2b43d443268e302f8d83ca36eb78` (exact 34-file manifest).

Import `SingleDiskClearingRaw` (or `SingleDiskClearingMain`), namespace `Poincare4D.ActualSingleDiskRegularClearing`.

`actual_single_disk_regular_clearing` is the literal consumer; `singleDiskRegularClearingTarget_holds` proves the frozen specification. Call the raw theorem with the actual working models J and I, dimension equality, smooth Riemannian metric, delta and its closed-disk continuity, finite E and off-E smoothness, closed-disk off-E rank and uniqueness, q with norm one and q outside E, f and its Position, and P contained in f's preimage of the boundary image.

It returns exactly:

```lean
∃ g : C(N,M), Position (I:=I) (J:=J) g δ E q ∧
  Disjoint (Set.range g) (δ '' Metric.ball (0 : ℂ) 1) ∧
  Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
  BoundaryAgreement f g (fun _ : Unit => δ) ∧
  RegularStep (I:=I) (J:=J) P f g
```

No separate initial smoothness, immersion, properness, FamilyPosition, cross-disk condition or endpoint output is requested. They are extracted or proved from the literal input Position and the Unit family. BoundaryAgreement preserves both complete boundary fibers and the original source germs. RegularStep retains jointly smooth proper immersions with common compact support and fixes P throughout.

The ambient model must truly have a Boundaryless instance, real dimension four, IsManifold, T2Space, CompactlyCoherentSpace and the supplied metric. Source T2Space is retained. This theorem makes no claim that the original JFour model is boundaryless; use the actual working-region construction and transport before applying it.

This supplies real generic single-disk regular clearing. It does not yield embedding of g, DET, infinite Casson, actual handle cancellation or the full original theorem.

The environment reuses root's actual_interior_position_transport environment plus the existing read-only `research/manifold_arc_realization/objects_noncompact` directory. The old supplier chain is not rebuilt. Use `python3 environment/build.py MODULE` only for a needed owned module, or `python3 verify_recorded_evidence.py` for the bounded recorded-evidence check.
