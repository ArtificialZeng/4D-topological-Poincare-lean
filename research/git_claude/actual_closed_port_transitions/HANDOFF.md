# HANDOFF — CL-ACTUAL-CLOSED-PORT-TRANSITIONS

Status: **DONE (author-compiled).**
- ACK `83cdb3b69`, freeze `de404b1f2`, proof `5c0cb5b04`; this handoff commit follows.
- Accepted gate: Gate-001, ALL35, std3, `@exactRaw`, zero warnings.

## Consumer API

Module `ClosedPortTransitions`, namespace `Poincare4D.ActualClosedPortTransitionsProof`. For the `LEAN_PATH`, see
`environment/environment.json`.

- Frozen (`ActualClosedPortTransitionsNext`): `portTransition sign k b`, `portTransitionInv`, `portPair`, and
  `closedPortTransitionsTarget`.
- `closedPortTransitionsTarget_holds`.
- Affine: `contDiff_portTransition`, `contDiff_portTransitionInv`, `portTransition_leftInverse`/`_rightInverse`,
  `fderiv_portTransition`, `injective_fderiv_portTransition`.
- Ports:
  - `port_law b p`: every closed port parameter, both sides;
  - `equality_law`: an equality gives a port witness `⟨b, p⟩`;
  - `equality_clause`: an equality gives a `T` law plus the port-circle distance;
  - `side_unique`: the side is unique.
- Seam:
  - `half_law`: `t = 1/2 ↔ b = true`;
  - `zero_one_law`: `t = 0/1 ↔ b = false`;
  - `exists_local_piece`, `seamPoint_zero_eq_one`, `outsideF_fst`, `gamma_one_far`, `gamma_zero_far`.

## For root

`actual_finite_concave_collar_ps` and the Stage PS assembly can use `port_law`/`equality_clause` as the closed-port
transition (normal rim included). The seam pieces then glue across `t = 1/2` and `t = 0 ~ 1` by `half_law` and
`zero_one_law`, with the side forced.

Not done: full Stage PS, generator-disk GP, K4, DET, the theorem. No push. No new agents or models.
