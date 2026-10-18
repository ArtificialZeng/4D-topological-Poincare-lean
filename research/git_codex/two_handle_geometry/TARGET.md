# Actual two-handle physical collar geometry

Namespace: `LashofTwoHandleGeometry`.
`Plane=EuclideanSpace ℝ(Fin2)`, `Space=Plane×Plane`, actual real dimension4.
expanded={‖side‖<2,‖free‖<2}, core={‖side‖≤1,‖free‖≤1},
attaching={‖side‖=1,‖free‖≤1}, collar={1/2<‖side‖<2,‖free‖<2}.
All four coordinates are spatial. No square/circle identification is made.

Actual producers:

```lean
axisPolar : Axis ≃ₜ sphere (0 : Plane) 1 × Ioo (1/2 : ℝ) 2
collarPolar : collar ≃ₜ Direction × (Radial × Fiber)
fiberChart : Fiber ≃ₜ Plane
```

`Axis` is the actual two-dimensional side annulus; `Fiber` is the entire open
free ball radius2. The first chart restricts native `homeomorphUnitSphereProd`.
The source point's radial coordinate is its actual side norm; its angular
coordinate and radius reconstruct its side vector. The free vector is
unchanged. The full inverse is `(r • direction,free)`, with both inverse laws
and both continuities. `fiberChart` uses native `univBall`; it is not supplied.
Compact core/attaching and actual nonempty inclusion RegularFamily data on the
original expanded/collar source for every k are also proved.

The real generic displacement consumer is:

```lean
theorem exists_collar_displacement (K : Set collar) (hK : IsCompact K) :
  ∃ q : (unitInterval × collar) ≃ₜ (unitInterval × collar),
    (∀ t x,(q(t,x)).1=t) ∧
    (∀ t x,(q(t,x)).2.val.1=x.val.1) ∧
    (∀ x,q(0,x)=(0,x)) ∧
    (∀ t x,‖x.val.1‖≤11/16 ∨13/16≤‖x.val.1‖ →q(t,x)=(t,x)) ∧
    (∀ x,‖x.val.1‖=3/4 →‖x.val.2‖≤5/4 →(q(1,x)).2∉K)
```

The side law is equality of actual Plane vectors, not just radii or a fake
external Side parameter. Native compact escape constructs a single positive
translation amount, and the actual physical coordinate chart conjugates its
forward/inverse maps. Every angular point at side radius3/4 and the entire
closed free disk, including its5/4 rim, are covered. q has no claimed compact
support; the two full radial protected regions are actually fixed. No desired
isotopy, openness, inverse, displacement or avoidance certificate is an input.

This is precisely the p=2 free-direction geometric input to Lashof p.317.
The two-handle initial J patch/good position, arbitrary-Q factorization,
compression of arbitrary attaching germs, and full p=2 cubical extension are
not claimed. The current flat Contract is reused only for actual generic
RegularFamily/AgreeNear/inclusion vocabulary. Accepted generic VerticalDisplacement
peer objects are reused read-only, with its exact root receipt recorded.
