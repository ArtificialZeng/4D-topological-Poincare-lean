# Actual original Whitney collar tangent planes and boundary quotient

Status on 2026-11-19. Author compiled, exact-type and kernel audits passed, source binding verified.

## Result on the same collar

`Poincare4D.H3.OriginalNativeLens.original_pasted_collar_tangent_quotient` takes the caller's literal `CornerPair`, `OriginalTubes`, map `H`, and actual `FourPatchCollar Q Tubes H`. It retains the two physical strip maps, both original inward jets and their exact pure-end reads, and the common original parameters. On the central jet intervals of both edges it gives the following data.

- The pasted physical collar composed with its actual lens chart is the same open germ as the original strip. The strip derivative is the derivative of the physical collar composed with the actual source change, and their tangent ranges agree. At the lower edge the physical inward direction is `(0,1)`. At the upper parabola it is `(0,-1)`. Native inverse-tube normal reads of these directions are the actual `ν t`, of the opposite directions `-ν t`, and of the boundary tangent zero.
- The inverse-tube normal kernel is the tangent range of the original B-system sphere at the actual source parameter. The proof follows the derivative through the actual puncture inverse chart to the original sphere derivative. The cutoff extension agrees on an open germ, so its use to build the tube does not change the derivative. The exact map formula includes both the arc tangent and its horizontal quarter-turn representative.
- The collar tangent plane meets the selected sphere tangent plane exactly in the boundary tangent line. The projected sphere tangent in the normal quotient is a one-dimensional subspace. The horizontal quarter turn is a genuine sphere tangent with nonzero class in this line. The vertical quarter turn has inverse-chart normal read `I * ν t`; its class lies outside the sphere line in the normal quotient.
- The signed quarter-turn determinant is strictly positive in each actual complex tube coordinate plane. The ascending boundary velocity is exactly the negative of the original increasing ascending arc velocity at the reversed parameter. This is a chart-coordinate sign calculation. Identification with the globally oriented H3 endpoint signs remains to be proved through the actual ambient and source chart transitions.

`original_protected_collar_edge_derivatives` transfers the derivative of that very `H` to a supplied disk `d` by its equality on the open frontier neighborhood. It preserves both original marked source parameters and applies directly to the existing selected-contact collar and the immersed lens consumer. The derivative conclusion uses the full open equality.

## Remaining framing input

For the prescribed transition, compare the corner column with the two central representatives on the overlap where both reads are valid. At the lower edge, the true source transition from the chosen corner chart to the middle puncture chart is `sourceMap` of the literal original descending arc. Its derivative has the prescribed outward-time arc velocity in the real direction and the fixed quarter-turn of the endpoint velocity in the imaginary direction. Positivity at the endpoint is proved by the existing `sourceGerm_det_pos`. The remaining local comparison needs positive determinant throughout the actual admitted overlap and then the exact quotient scalar. At the upper edge, the ambient determinant and the oriented sheet chart changes are needed as well. The older generic signed-boundary supplier uses centered affine source anchors and an independently punctured sphere chart. Those hypotheses cannot be read as equalities of the current nonlinear arc-straightening charts.

Opposite local intersection signs can enter the overlap sign compatibility once the native chart-to-original sign identification is supplied. The actual zero-obstruction result further needs a prescribed boundary section and its winding, followed by the controlled correction of that integer on the same disk. No zero winding, global framing, or embedded Whitney disk is claimed here.

## Build and audit

Lean 4.35.0, 240 seconds, 8 GiB peak RSS, and 8,000,000 heartbeats per module. All final modules returned exit 0 with zero warnings.

| Final receipt | Elapsed | Peak RSS |
|---|---:|---:|
| `build/H3CollarTangentCoordinates-001.json` | 18.49 s | 4.69 GiB |
| `build/H3CollarEdgeQuotient-001.json` | 11.57 s | 4.72 GiB |
| `build/H3OriginalCollarTangentQuotient-001.json` | 10.75 s | 4.70 GiB |
| `build/H3OriginalCollarTangentAudit-001.json` | 23.15 s | 4.98 GiB |

The audit checked each named supplier and the exact original theorem type, verified direct use of the actual native geometry, and traversed 28 owned declarations and 62,742 dependencies. Kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. The listed Lean Init runtime overrides are outside the kernel closure. `VERIFICATION.json` binds all four local builds and ten upstream suppliers to their source, objects, compiler imports, and receipts.
