# Actual index-three collar geometry and displacement

Only this new directory is writable. Source contract follows Lashof p<n (herep=3,n=4, so a genuine nonzero free direction exists), printedpp312–317; exact proof structure is adapted from frozen actual p2 geometry, with actual types independently changed and compiled.

Namespace `LashofThreeHandleGeometry`:

- Side := EuclideanSpace ℝ(Fin3), Free := EuclideanSpace ℝ(Fin1), Space := Side×Free (finrank4).
- expanded = {normside<2 ∧normfree<2}; core = {normside≤1 ∧normfree≤1}; attaching = {normside=1 ∧normfree≤1}; collar = {.5<normside ∧expanded}.
- Axis is the actual side annulus; Fiber is the genuine open free ball radius2; Direction is sphere0Side1 (S²); Radial is Ioo(.5)2.

Prove true compact core/attaching, attaching nonempty, all-k original RegularFamily inclusion/common-germ witness, literal collarCoordinates:collar≃Axis×Fiber, actual axisPolar:Axis≃Direction×Radial and collarPolar:collar≃Direction×(Radial×Fiber), inverse/physical vector reconstruction, whole free-ball chart Fiber≃Free. No p2 Plane reuse, one-coordinate fake Side, square/sphere identification, omitted zero vector or global inverse certificate.

Actual final producer:

```lean
theorem exists_collar_displacement (K : Set collar) (hK : IsCompact K) :
 ∃ q : (unitInterval × collar) ≃ₜ (unitInterval × collar),
   (∀ t x,(q(t,x)).1=t) ∧
   (∀ t x,(q(t,x)).2.val.1=x.val.1) ∧
   (∀ x,q(0,x)=(0,x)) ∧
   (∀ t x,‖x.val.1‖≤11/16 ∨13/16≤‖x.val.1‖ →q(t,x)=(t,x)) ∧
   (∀ x,‖x.val.1‖=3/4 →‖x.val.2‖≤5/4 →(q(1,x)).2∉K)
```

All THREE physical side coordinates are retained pointwise throughout. Entire closed one-dimensional transverse disk norm≤5/4, including both boundary points, is moved off arbitrary compactK. Only compactK is input; no q/escape/output family supplied. The selected free vector is the actual nonzero EuclideanSpace.single0 1 in Free1. The generic vertical-displacement theorem is applied through actual product/free-ball coordinates and conjugated back to the SAME collar.

Prerequisites: root-accepted internal generic VerticalDisplacement peer and one flat LashofHandleContract; record actual old selected source/object statuses without upgrading to Claude/opposite acceptance. Only new2 official4.35 fresh/all-owned, strict standard3/safety, before/after source/cache hashes, actual loader. Root handles later integration. No fullp3 normalized/sample/global assembly, B/S2/Poincare, smoothness or compact total support of q is asserted.
