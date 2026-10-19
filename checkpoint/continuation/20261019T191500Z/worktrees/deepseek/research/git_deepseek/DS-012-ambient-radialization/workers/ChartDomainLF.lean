import ChainFull

/-!
# DS-012 L1–L3: the transported chart-DOMAIN bridge

The DS-012 chain (`ChainFull.original_centers_to_charts_full`) exposes local finiteness and
pairwise disjointness of the transported **tubes**, but the whole-hole push-off consumes the
carrier family `toChart e (T i) '' closedBall 0 2`, and the `hLF` it needs is local finiteness of
the images of the full model balls.  Since `toChart_image_closedBall_subset` only gives
`toChart e r '' closedBall 0 2 ⊆ chartDomain r`, the natural bridge is the chart **domain**, not
the tube.  This file supplies the audit's short missing pieces:

* `transportRegularRayChart_chartDomain` (L1): the range formula
  `(transportRegularRayChart u hu R r hb).chartDomain = punctureMap u hu '' r.chartDomain`,
  proved at the level of `Set.range_comp` (no `RegularRayChart` field is unfolded by hand);
* `chartDomain_transport_locallyFinite` (L2, LF half) and
  `chartDomain_transport_pairwise_disjoint` (L2, disjointness half): the transported chart
  domains are locally finite / pairwise disjoint, given the corresponding model facts;
* `transport_family_chartDomain_geometry` (L2 as stated in the audit): the conjunction;
* `toChart_pairwiseDisjoint_closedBall` / `toChart_locallyFinite_closedBall` (L3): the carrier
  family of closed model balls inherits disjointness / local finiteness through the chart domains.

## The full-range bound is genuinely needed

`PunctureClosedMargin.locallyFinite_transfer` pushes a locally finite family through the puncture
map only inside a common closed ball `{‖x‖ ≤ R}` in `P0`: the puncture map is an open embedding,
not a proper map, so general local finiteness is *not* preserved (a family of chart domains
drifting to the missing point `u 0` or to the boundary of the chart image would fail).  The
transport itself (`transportRegularRayChart`) only requires the bound on the **closed half-space**
(the properness of the half-restriction), but a `chartDomain` is `Set.range r.F`, i.e. the image
of the *whole* model `ℝ × E³`, including the negative-first-coordinate part not covered by that
hypothesis.  Hence the LF half below takes the honest hypothesis

`hfull : ∀ i (x : ℝ × EuclideanSpace ℝ (Fin k)), ‖((r i).F x : E4)‖ ≤ R`.

This is not an extra geometric assumption in the chain: `ChainFull` already proves the full-range
bound `hunit : ∀ i, Set.range (R i).F ⊆ {x : P0 | ‖x‖ < 1}` (from
`GenericPuncturedRayFamily`'s `hrange`), which yields `hfull` for `R = 1` by `le_of_lt`.  The
model-chart-domain inputs `hLF` and `hdisj` are also already available in `ChainFull`: its
`hLF'` is `LocallyFinite (fun i => Set.range (R i).F)` and its `hdisj` is exactly the disjointness
of `Set.range (R i).F` (both are used there only after restricting to the tubes via
`tube ⊆ chartDomain`).

## L4 consumer signature this is meant to feed (not attempted here)

```lean
theorem exists_pushoff_of_chainFull
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M] [T2Space M]
    {u : E4 → M} (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} [Countable ι] (f : ι → M) (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set M)))
    (hbad : {i | f i ∉ cell (u := u)}.Finite)
    (e : E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3))) (he0 : e 0 = ((1 : ℝ), 0)) :
    ∃ (H_M : M ≃ₜ M) (q : ι → P0) (H : P0 ≃ₜ P0)
      (T : ι → RegularRayChart ({u 0}ᶜ : Set M) 3),
      (∀ i, (T i).center = PunctureClosedMargin.punctureMap u hu (H (q i))) ∧
      LocallyFinite (fun i => (T i).tube) ∧
      (∀ i j, i ≠ j → Disjoint (T i).tube (T j).tube) ∧
      ∃ Ψ : C(unitInterval × ({u 0}ᶜ : Set M), ({u 0}ᶜ : Set M)),
        (∀ x, Ψ (0, x) = x) ∧
        (∀ t, Topology.IsOpenEmbedding (fun x => Ψ (t, x))) ∧
        Disjoint (range (fun x => Ψ (1, x)))
          (⋃ i, DSCenterChain.toChart e (T i) '' closedBall (0 : E4) 1)
```
(`E4`/`P0` above are `DSTubeModel.E4`/`DSTubeModel.P0` in the chain's names.)  Proof plan:
`ChainFull.original_centers_to_charts_full` (whose `hunit` supplies `hfull` with `R = 1`, and
whose `hLF'` supplies the model-chart-domain local finiteness), then L1–L3 above to obtain
`hLF`/`hdisj` for `c i := toChart e (T i) '' closedBall 0 2`, then
`WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` with `q' := H ∘ q`.
-/

noncomputable section

set_option autoImplicit false

open Set Topology

namespace PunctureClosedMargin

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **L1 — chart-domain transport.**  The chart domain of the transported regular ray chart is
exactly the image under the puncture map of the original chart domain.

Both sides are ranges of the composition `punctureMap u hu ∘ r.F`.  The transported `F` is
*definitionally* that composition, so `change` unfolds the statement without any rewriting and
the only propositional step is `Set.range_comp`; the half-space bound is not used.  (`rfl` alone
does not close the goal because `Set.range_comp` is not a definitional equality.) -/
theorem transportRegularRayChart_chartDomain {k : ℕ}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ x : ↥(LashofTubeAssembly.HalfSpace k), ‖(r.F x.1 : E4)‖ ≤ R) :
    (transportRegularRayChart u hu R r hbound).chartDomain =
      punctureMap u hu '' r.chartDomain := by
  change Set.range (punctureMap u hu ∘ r.F) = punctureMap u hu '' Set.range r.F
  exact Set.range_comp _ _

/-- **L2 (LF half) — local finiteness of the transported chart domains.**

The half-space bound `hbound` is what is needed to *build* the transported charts; the LF needs
the full-range bound `hfull` on `Set.range (r i).F = (r i).chartDomain`, which is exactly the
hypothesis of `locallyFinite_transfer`. -/
theorem chartDomain_transport_locallyFinite {k : ℕ} {ι : Type*}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace k)), ‖((r i).F x.1 : E4)‖ ≤ R)
    (hfull : ∀ i (x : ℝ × EuclideanSpace ℝ (Fin k)), ‖((r i).F x : E4)‖ ≤ R)
    (hLF : LocallyFinite (fun i => (r i).chartDomain)) :
    LocallyFinite
      (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain) := by
  have he : (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain) =
      fun i => punctureMap u hu '' (r i).chartDomain := by
    funext i
    exact transportRegularRayChart_chartDomain u hu R (r i) (hbound i)
  rw [he]
  refine locallyFinite_transfer u hu R (fun i => (r i).chartDomain) hLF ?_
  rintro i x ⟨y, rfl⟩
  exact hfull i y

/-- **L2 (disjointness half) — pairwise disjointness of the transported chart domains.**

No bound is needed beyond the half-space one that builds the charts: disjointness is injectivity
of the puncture map, exactly as for the tubes. -/
theorem chartDomain_transport_pairwise_disjoint {k : ℕ} {ι : Type*}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace k)), ‖((r i).F x.1 : E4)‖ ≤ R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) :
    ∀ i j, i ≠ j →
      Disjoint (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain
        (transportRegularRayChart u hu R (r j) (hbound j)).chartDomain := by
  intro i j hij
  rw [transportRegularRayChart_chartDomain u hu R (r i) (hbound i),
    transportRegularRayChart_chartDomain u hu R (r j) (hbound j)]
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have hyz : y = z := (isOpenEmbedding_punctureMap u hu).injective (hyx.trans hzx.symm)
  exact Set.disjoint_left.mp (hdisj i j hij) hy (hyz.symm ▸ hz)

/-- **L2 as stated in the audit** — the transported chart-domain family is locally finite and
pairwise disjoint. -/
theorem transport_family_chartDomain_geometry {k : ℕ} {ι : Type*}
    (u : E4 → M) (hu : IsOpenEmbedding u) (R : ℝ)
    (r : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart P0 k)
    (hbound : ∀ i (x : ↥(LashofTubeAssembly.HalfSpace k)), ‖((r i).F x.1 : E4)‖ ≤ R)
    (hfull : ∀ i (x : ℝ × EuclideanSpace ℝ (Fin k)), ‖((r i).F x : E4)‖ ≤ R)
    (hLF : LocallyFinite (fun i => (r i).chartDomain))
    (hdisj : ∀ i j, i ≠ j → Disjoint (r i).chartDomain (r j).chartDomain) :
    LocallyFinite
        (fun i => (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain) ∧
      ∀ i j, i ≠ j →
        Disjoint (transportRegularRayChart u hu R (r i) (hbound i)).chartDomain
          (transportRegularRayChart u hu R (r j) (hbound j)).chartDomain :=
  ⟨chartDomain_transport_locallyFinite u hu R r hbound hfull hLF,
    chartDomain_transport_pairwise_disjoint u hu R r hbound hdisj⟩

end PunctureClosedMargin

namespace DSCenterChain

variable {M : Type*} [TopologicalSpace M]

/-- **L3 (disjointness) — the carrier family of closed model balls is pairwise disjoint.**
`toChart_image_closedBall_subset` puts each carrier inside its chart domain. -/
theorem toChart_pairwiseDisjoint_closedBall
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {ι : Type*} (T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3)
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i).chartDomain (T j).chartDomain) :
    ∀ i j, i ≠ j →
      Disjoint (toChart e (T i) '' Metric.closedBall (0 : DSTubeModel.E4) 2)
        (toChart e (T j) '' Metric.closedBall (0 : DSTubeModel.E4) 2) := by
  intro i j hij
  exact Disjoint.mono (toChart_image_closedBall_subset e (T i))
    (toChart_image_closedBall_subset e (T j)) (hdisj i j hij)

/-- **L3 (local finiteness) — the carrier family of closed model balls is locally finite.**
Each carrier is contained in its chart domain, so `LocallyFinite.subset` applies. -/
theorem toChart_locallyFinite_closedBall
    (e : DSTubeModel.E4 ≃ₜ (ℝ × EuclideanSpace ℝ (Fin 3)))
    {ι : Type*} (T : ι → LashofTubeAssembly.AnchoredFlatChartFamily.RegularRayChart M 3)
    (hLF : LocallyFinite fun i => (T i).chartDomain) :
    LocallyFinite
      fun i => toChart e (T i) '' Metric.closedBall (0 : DSTubeModel.E4) 2 :=
  hLF.subset fun i => toChart_image_closedBall_subset e (T i)

end DSCenterChain
