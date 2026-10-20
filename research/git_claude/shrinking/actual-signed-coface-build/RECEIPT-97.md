# Compile and axiom receipt 97 — CP2.4: the normalized pants map is onto the kept page

- Same task, CL-ACTUAL-BOUNDARY-PSI, CP2. Builds on receipts 52 (`levelNormal`), 53 (`slabPoint`), 77–78
  (`lamN`, `lamNMap`, `gF`, `gK`, `Wsh`) and 96 (`sourceCover`).
- Source: `research/git_claude/shrinking/ActualBoundaryPsiLamOnto.lean`, 182 lines, sha256
  `4d45d0bf68be91fad2e129fda551dfb66e335f31d85a5537de8013d50db53709`.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e3m-LamOnto.txt`).
- Owned audit (`AuditLamOnto.lean.txt`): `AUDIT-LAMONTO owned declarations=8 nonstandard=0` (`audit-psi-e3m.txt`).
  `#print axioms` for `lamN_onto` and `slab_eq_slabPoint`: `[propext, Classical.choice, Quot.sound]`.
- Controls (`ControlPsi-e3m.lean.txt`, `control-psi-e3m.txt`; exit 1). All three fail semantically:
  1. `Λ_n` is claimed onto the whole page. The kept-page hypothesis `ρ ≤ |x|` cannot be produced.
  2. A stretched kept point is claimed distinct from the band edge point at `1/4`. `1/4 < 1/4` is false.
  3. The shear is claimed to carry the corner centre into the floor-chart image. `c₀` is not in `Kpage`.

## Proved

- `mem_levelPants_of`: `levelNormal θ q ∈ refPants → q ∈ levelPants θ`. The normalization fixes `‖q‖ ≥ 4` and moves
  each hole disk rigidly onto its reference hole.
- `pageStr_kept_ne_band`: a stretched kept point is never an interior band point. The band abscissa `xOfX` lies
  strictly between the stretched edges `eL θF` and `eR θF`.
- `kept_eq_gK`: every kept page point is `gK w` with `w ∈ Kpage`. This uses `gF_surj`; the fibre law `gF_fib`
  handles the right band edge.
- `W_kept_mem`: the shear `W` carries `π '' Kpage` into `floorChart '' floorPage = π '' Lpage`. The only possible
  failure would be a lift in the corner disk about `c₀`, which `Kpage` excludes.
- **`lamN_onto`**: every kept page point is `Λ_n q` for some `q ∈ refPants`.
- **`slab_eq_slabPoint`**: every slab point `lower (slabMap θ k)` over a kept page point is
  `slabPoint Λ_n θ q` for some `q ∈ levelPants θ`.

With receipt 96, every small-boundary point is a parent point, a coface point, `slabPoint Λ_n θ q`, or a window column
point.

## Not claimed

None of the following is proved here:
- the target cover, `χ` and injectivity across pieces;
- CP2 and CP3.
