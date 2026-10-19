# DS-078 STATUS — ACK + scope + first Lean attempts; four theorems NOT yet compiled

**No checkpoint compiled.**  This round wrote the ACK (packet `f2d43f868`), created the exclusive scope
with the Codex `actual_bounded_end_pair` environment, and invoked official Lean 4.35 twice on the first
helper.  Concrete findings:

1. `endRegion` used by `nativeBottomPoint` is the one from `EndLocalRounding` (the Codex file opens
   `EndLocalRounding EndRoundingSameCut`), not the root `Opens`-indexed one — omitting those opens makes
   `endRegion 4` fail with `OfNat (Opens ?m) 4`;
2. the chart `(F.bottom.D p.val).χ : OpenPartialHomeomorph (MorseModel 4) P` has **`target : Set P`**, so
   the neighbourhood helper must live in `P`:
   ```lean
   chartCoreBottom A p z : Set P :=
     (F.bottom.D p.val).χ.target ∩
       (fun x : P => morseNorm 4 ((F.bottom.D p.val).χ.symm x) ^ 2 + 2 * z.val.2) ⁻¹' Iio ((A.qB p).R₂ ^ 2)
   ```
   and its openness should follow from `χ.open_target` together with
   `ContinuousOn.isOpen_inter_preimage` (the inverse is continuous on the target), which is exactly the
   missing API step in the current draft (`IsOpen.inter` with a whole-space set was the wrong form).

## Exact next steps

1. state `chartCoreBottom/chartCoreTop` in `P` (resp. `U`) as above and prove openness via
   `(F.bottom.D p.val).χ.open_target.inter (ContinuousOn.isOpen_inter_preimage … χ.symm.continuousOn …)`;
2. CP1: the point `nativeBottomPoint A p z` is in this open set (use `χ.right_inv` at the target point and
   the strict energy hypothesis), and every point of the set is in the range (use `χ.left_inv` plus
   `z.1.2 < (e:ℝ)/2 < 1` from `bottomRegion_bounds`, so the bottom `Or.inl` branch applies);
3. CP2: with the energy-shaped `endRegion` (energy ≤ R²) and CP1, a frontier point cannot be interior, so
   the strict inequality is impossible, giving the energy equality; closedness of the range is available
   from `isEmbedding_nativeBottomPoint` + compact domain or from the compactness argument.

The draft keeps the confirmed parts (namespace header, variable header, `chartCoreBottom` shape) and no
theorem is claimed.  No previous proof, Codex file, account/model/permission was touched.
