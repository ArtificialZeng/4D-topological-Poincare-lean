# Actual global exterior collar

This branch constructs a global collar on the exterior of the same actual marked dumbbell ball. No canonical, reference, or configuration source is edited.

`CollarBoundaryTransport.lean` transports the full closure of an actual local boundary patch under the homeomorphism of its original boundary with the literal range of its embedding. The whole time interval is unchanged, the initial-strip image is exactly equal, and the original pointwise zero marking is retained. It then applies the proved compact Connelly theorem.

`DumbbellExteriorGlobalCollar.lean` instantiates this with the actual local exterior collars. Namespace `Poincare4D.DumbbellExteriorGlobalCollar` exports:

- `BoundaryParameters := sphere (0:CocoreBall.E3) 1`, the original ball's S2 parameter type;
- `exteriorTubeInExterior negative : C(BoundaryParameters × I, Exterior negative)`;
- `exteriorTube negative : C(BoundaryParameters × I, S3)` and its actual closed-embedding proof;
- `exteriorTube_zero`, exactly `CutDumbbell.sphereBoundary negative` at time zero;
- `exteriorTube_mem_marked_iff` / `exteriorTube_mem_frontier_iff`, on every closed-cylinder point;
- `exteriorTube_mem_ball_iff`: membership in the entire original closed ball is equivalent to time zero;
- `exteriorTube_positive_outside`: every positive time is strictly outside the closed ball;
- `isOpen_exteriorTube_initial`, for the full initial strip in the actual whole exterior subspace.

The collar is selected only after the actual compact collaring construction proves its existence. No desired global collar, exterior filling, standard position, ambient isotopy, or framing value is input.

The generic transport file has 11 named public declarations and the actual consumer has 21. Final acceptance is controlled by `source-freeze.json` and `evidence/verification.json`, not the earlier development checks. The final proof requires the canonical local-collar modules and canonical Connelly modules; no raw/canonical duplicate namespaces are permitted in the final gate.

## Next actual bicollar application

The original `DumbbellInnerCollar.tube` has the same `BoundaryParameters` but time `Icc 0 (1/2)`. Use the actual homeomorphism `t ↦ t/2` from I to that interval; its initial strip t<1 is exactly the proved original inner initial strip. The two zero sections then agree with the same `sphereBoundary` point by point. Inner positive times lie in the open interior of the original ball, while outer positive times are outside the entire closed ball. This proves every cross-side collision is at time zero. Their one-sided open initial-strip images are relative to the two literal closed sets (the ball and its exterior), whose union is all S3. A separate two-sided gluing proof must establish the full ambient-open strip image. This branch does not declare that final bicollar or an ambient standard-position theorem without that proof.
