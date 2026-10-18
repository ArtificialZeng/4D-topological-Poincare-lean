# Independent audit: actual lateral plumbing boundary

Result: pass. Reviewed frozen `LocalPlumbingBoundary.lean`, SHA256 `48ffe4fdeaf69ff86759d41c1e84f1e8236fcf5bff5c084b2ac0246c31189489`. No source edits were made.

For `0 < r < R`, the actual lateral subset has both coordinate norms at least `r`, both strictly below `R`, and at least one norm equal to `r`. Its parametrization uses the signed difference of those norms as the interval coordinate, with radii `r + max(s,0)` and `r + max(-s,0)`. The two angular parameters are actual unit circles. The inverse recovers both phases by dividing by positive norms; continuity is justified by `r > 0`, so it never divides at zero. Both inverse identities are proved, including at the unsmoothed corner where both norms equal `r`.

In the global compact quotient, the local window has both physical coordinate norms strictly below the actual port radius. Every actual gluing port has one norm equal to that radius and thus misses this window. The full adjunction preimage therefore has no outside-piece contribution; the window image is open in the actual global space. The lateral homeomorphism passes through the actual closed-plumbing physical homeomorphism and the actual local inclusion, and lands in the common actual boundary complement.

Conversely, an actual boundary point in this window has both physical norms at least the normal radius, and closed-cross membership forces one norm equal to it. Thus the displayed range is exactly the boundary intersection with the actual open window image. This proves an open embedding into the boundary's existing relative topology, with no boundary-manifold hypothesis.

Scope: these are corner-containing lateral boundary coordinates with source an open interval times two circles. They do not assert a smooth rounding, full boundary atlas, or global attaching framing.

Independent direct-source Lean check: exit 0, zero warnings. Seven central declarations, including the actual homeomorphism, inverse/continuity, boundary predicate, full range reconstruction, exact range, and global relative open embedding, use only `propext`, `Classical.choice`, `Quot.sound`. Three checked source/dependency hashes stayed unchanged. Evidence is in `research/local_plumbing_boundary_semantic/`.
