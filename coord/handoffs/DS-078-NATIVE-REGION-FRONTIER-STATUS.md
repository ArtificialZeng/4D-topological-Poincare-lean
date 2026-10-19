# DS-078 STATUS (guided continuation, attempt 2) — CP1 bottom structurally in place, four compiler errors

Guidance-01/02 read and applied: the neighbourhood lives in W with the VARYING height
`{w | w.val.1 ∈ D.χ.target ∧ morseNorm 4 (D.χ.symm w.val.1)^2 + 2*(w.val.2:ℝ) < R₂^2}`.
The file `NativeRegionFrontier.lean` now contains the full CP1-bottom spine:

* `continuous_morseNorm4` (compiled-proven pattern from the reference);
* `openBottomNeighborhood` (the W-neighbourhood);
* `isOpen_openBottomNeighborhood` (via `base`/`hgt` continuity, `χ.open_target.preimage`,
  `ContinuousOn.comp` on `base ⁻¹' target` and `ContinuousOn.isOpen_inter_preimage`);
* `nativeBottomPoint_mem_openBottomNeighborhood` (`map_source` + `left_inv` + strict energy);
* `openBottomNeighborhood_subset_range` (inverse χ yields the region witness `z'`, `right_inv` gives the
  identical basepoint, then `Subtype.ext`).

## Verbatim compiler errors (official 4.35, log committed as build-attempt1.log)

1. `ContinuousOn.isOpen_inter_preimage` argument order: `hs` is expected second —
   `… hG hs isOpen_Iio` (signature `hf hs hu`);
2. `hhgt`'s continuity composition leaves a goal — replace by `fun_prop` on
   `fun w => (w.val.2 : ℝ)`;
3. `simpa [nativeBottomPoint, hleft]` does not fire because `set D := …` introduces `D.χ` while `hleft`
   is stated for `(F.bottom.D p.val).χ` (defeq but not syntactic): drop the `set D` alias and state the
   lemmas with the literal chart, or `rw [show D = F.bottom.D p.val from hD]` first;
4. the final equality `↑(nativeBottomPoint A p z') = ↑w` needs the actual two-layer cylinder structure
   (the `Or.inl` branch selector and the height subtype proof are propositions); use `Subtype.ext` on the
   value pair and `rfl`/`Subtype.ext` for the height, or `congr`/proof irrelevance.

## Next step

Fix 1–4 (all local); then the interior membership follows by
`hOopen.mem_nhds hmem |> Filter.mem_of_superset hsub` and
`mem_interior_iff_mem_nhds.mpr`.  Top is the same construction with `χ` into `U` (open subtype inclusion or
the base∈U open restriction) and normal coordinate `1 − height`; frontier then equals energy by CP1 plus
`endRegion`'s `energy ≤ R²`.

No theorem is claimed; the draft and the compile log are preserved.  No source outside this scope touched.
