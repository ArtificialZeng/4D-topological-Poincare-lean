# Continuation

The generic compact theorem is complete and author-checked. See `REPORT.md`, `README.md`, the three freeze manifests, and the corresponding verification JSON files. The first two sources have an independent 2/57 PASS; the next six have both author 6/45 PASS and independent FINAL PASS in `../connelly_collaring_push_peer_review/`.

No proof or configuration in canonical has been changed. All eight research proof sources are frozen; use import-only promotion when integrating, followed by a complete main gate. There is no need to change a frozen proof body merely to finish the actual consumer.

## Actual exterior consumer

The separate cell branch `../exterior_local_collar` has a proved generic local-collar construction and an actual exterior consumer draft. Its own status records determine which files are compiled. Its parameterization is an actual closed embedding `j : frontier A → Exterior A`, whereas `exists_compact_collar` uses a literal subset of the collar target.

For the direct connection, take `X := Exterior A`, `B := range j`. Compactness and Hausdorffness are the natural compact actual subspace properties. The closed embedding gives `e : frontier A ≃ₜ B`. For each original open patch U, use `e '' U`; transport the whole `closure U × I` by the homeomorphism induced by e. Homeomorphisms preserve closure, so this retains every closed patch edge. Compose the original local collar with the inverse transported base map and identity time. Its time-zero value becomes literal subtype inclusion; membership in B is exactly membership in range j; the initial-strip image is unchanged. Thus no new global collar assumption is required.

Apply `ConnellyCollaring.exists_compact_collar B` to those actual maps. If the result is `c : C(B×I,X)`, precompose with `e × id` to recover the original frontier parameter. Composing X's subtype inclusion into the same actual S3 gives the desired fixed-frontier exterior one-sided collar.

This application has not been compiled in this branch. It needs the normal canonical cache for the separate actual local-flatness and exterior data. Do not count a draft or an import-resolution failure as a verified actual application.

## Beyond this theorem

A true ambient bicollar still requires joining the exterior collar to the explicit interior radial strip under the original embedded-ball parameterization, proving full cross-side injectivity and the required ambient-open image. The present theorem supplies a one-sided collar with exact product/time data, so that next gluing has the correct strong input. No standard-position, framing, Schoenflies, or Kirby conclusion is included here.
