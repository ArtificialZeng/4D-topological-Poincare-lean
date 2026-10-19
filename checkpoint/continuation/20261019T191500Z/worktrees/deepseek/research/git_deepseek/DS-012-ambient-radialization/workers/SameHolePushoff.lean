/-
DS-012 ambient radialization, worker module `SameHolePushoff`.

L5 assembly from `coord/handoffs/S2-GAP-AUDIT.md` §L5: the SAME-original-hole
push-off.  Given an original compact metric `E4`-charted ambient `M`, an
original point `p`, an actual chart `u` with `u 0 = p`, an original injective
locally finite family `f` of punctured centers together with original hole
charts `c` whose literal closed radius-two carriers are pairwise disjoint,
locally finite and centred at `f`, produce a genuine continuous isotopy `Ψ` of
the original puncture `{p}ᶜ`, initially the identity, with open-embedding
slices, whose time-one range avoids the SAME original closed unit holes
`⋃ i, c i '' closedBall 0 1`.

The route is the audit's steps 1-6 and uses only already compiled producers:

1. `OriginalPointEndData.countable_of_locallyFinite_singletons` (DS-020) gives
   `Countable ι` from original local finiteness;
2. the puncture chart instance of DS-019 is built from the ambient chart (the
   map-subtype chart of the open puncture), and `ContractibleSpace {p}ᶜ` is an
   explicit hypothesis because the original-puncture contractibility is a
   theorem about the original homotopy four-sphere, not a consequence of the
   abstract charted-space hypotheses;
3. `OriginalEndNormalization.exists_end_normalization` (DS-019) gives the
   compactly supported `H : {p}ᶜ ≃ₜ {p}ᶜ` and Euclidean coordinates `q` of the
   shifted centers `H (f i)`, injective, locally finite, inside the bound `R`
   and with finite positive superlevels;
4. `DSOriginalChartCompression` (DS-018) transports the hole charts
   `c' i = (c i).trans H.toOpenPartialHomeomorph`, with the exact full
   closed-ball image identities, the preserved radius-two source inclusion,
   separation and local finiteness, and `c' i 0 = H (c i 0)`;
5. `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff` gives the
   continuous compression family `F` of `{u 0}ᶜ` whose time-one range avoids
   `⋃ i, c' i '' closedBall 0 1`;
6. `PushOffConjugation.conjugate_avoids_original` (DS-016) conjugates `F` by
   `H`; since `H '' B = D` for the original holes `B` and the transported
   holes `D`, the conjugate avoids the ORIGINAL holes.

No `sorry`/`admit`, no new geometric input: every ingredient is one of the five
compiled modules above.
-/
import OriginalEndNormalization
import OriginalChartCompression
import PushOffConjugation
import OriginalPointEndData
import WholeOriginalHolesPushOff

noncomputable section
set_option autoImplicit false

open Set Metric Topology

/-- The ambient Euclidean four-space of the original chart.  A local notation
(not a global `abbrev`) so that importing this module cannot clash with the
root-level `E4` of the sibling worker modules `Split`/`BallChart`. -/
local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- **L5: SAME-original-hole push-off.**

Under the original compact metric charted ambient data, an actual chart `u`
with `u 0 = p`, and original hole charts `c` around an injective locally finite
original center family `f = c · 0` with disjoint, locally finite literal
closed radius-two carriers, every bound `R > 0` yields a continuous isotopy `Ψ`
of the original puncture `{p}ᶜ` that starts at the identity, has open
embeddings as time slices, and whose time-one range is disjoint from the SAME
original closed unit holes `⋃ i, c i '' closedBall 0 1`.

The puncture chart structure is derived from the ambient chart; the original
puncture's contractibility is taken as an explicit hypothesis (it is the
geometric content of the original homotopy four-sphere, not available from the
abstract setup). -/
theorem exists_same_original_holes_pushoff
    {M : Type*} [MetricSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace E4 M] (p : M)
    [ContractibleSpace ({p}ᶜ : Set M)]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u) (hu0 : u 0 = p)
    {ι : Type*} (f : ι → ({p}ᶜ : Set M))
    (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set ({p}ᶜ : Set M))))
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, closedBall (0 : E4) 2 ⊆ (c i).source)
    (hdisj : Pairwise fun i j =>
      Disjoint (c i '' closedBall (0 : E4) 2) (c j '' closedBall (0 : E4) 2))
    (hLFc : LocallyFinite fun i => c i '' closedBall (0 : E4) 2)
    (hcent : ∀ i, c i 0 = f i)
    (R : ℝ) (hR : 0 < R) :
    ∃ Ψ : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding (fun x => Ψ (t, x))) ∧
      Disjoint (range (fun x => Ψ (1, x)))
        (⋃ i, c i '' closedBall (0 : E4) 1) := by
  classical
  -- Replace the original point by the chart origin; `hu0` is then `rfl`.
  subst p
  -- Step 1 (DS-020): the original locally finite family is countable.
  have hCountable : Countable ι :=
    OriginalPointEndData.countable_of_locallyFinite_singletons (u 0) f hLF
  -- Step 2: the open puncture inherits the ambient chart structure.
  have hCharted : ChartedSpace E4 ({u 0}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{u 0}ᶜ, isOpen_compl_singleton⟩)
  -- Step 3 (DS-019): compactly supported normalization `H` and coordinates `q`.
  obtain ⟨H, q, -, hqmap, -, hqLF, hqnorm, -, -⟩ :=
    OriginalEndNormalization.exists_end_normalization u hu f hf hLF R hR
  -- Step 4 (DS-018): transport the original hole charts by `H`.
  let c' : ι → OpenPartialHomeomorph E4 ({u 0}ᶜ : Set M) :=
    fun i => DSOriginalChartCompression.transportedChart c H i
  have hc' : ∀ i, closedBall (0 : E4) 2 ⊆ (c' i).source := by
    intro i
    exact DSOriginalChartCompression.closedBall_subset_transportedChart_source c H hc i
  have hsep' : Pairwise (fun i j =>
      Disjoint (c' i '' closedBall (0 : E4) 2) (c' j '' closedBall (0 : E4) 2)) := by
    exact DSOriginalChartCompression.pairwise_disjoint_transportedCarriers c H hdisj
  have hLF' : LocallyFinite (fun i => c' i '' closedBall (0 : E4) 2) := by
    exact DSOriginalChartCompression.locallyFinite_transportedCarriers c H hLFc
  have hcenter' : ∀ i, c' i 0 = PunctureClosedMargin.punctureMap u hu (q i) := by
    intro i
    have h1 : c' i 0 = H (c i 0) :=
      DSOriginalChartCompression.transportedChart_zero c H i
    have h2 : H (c i 0) = H (f i) := by rw [hcent i]
    have h3 : H (f i) = DSEndCenterControl.punctureMap u hu (q i) := (hqmap i).symm
    have h4 : DSEndCenterControl.punctureMap u hu (q i) =
        PunctureClosedMargin.punctureMap u hu (q i) :=
      Subtype.ext rfl
    exact h1.trans (h2.trans (h3.trans h4))
  -- Step 5: the whole original hole push-off of the transported charts.
  obtain ⟨F, hF0, hFopen, hFD⟩ :=
    WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff
      u hu R hR q hqnorm c' hc' hsep' hLF' hcenter'
  -- Step 6 (DS-016): conjugate back to the original holes.
  have himage : ∀ i, c' i '' closedBall (0 : E4) 1 =
      H '' (c i '' closedBall (0 : E4) 1) := by
    intro i
    exact DSOriginalChartCompression.transportedChart_image_closedBall_one c H i
  have hGB : H '' (⋃ i, c i '' closedBall (0 : E4) 1) ⊆
      (⋃ i, c' i '' closedBall (0 : E4) 1) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i, by
      rw [himage i]
      exact mem_image_of_mem H hi⟩
  have hres := PushOffConjugation.conjugate_avoids_original H F hF0 hFopen
    (⋃ i, c i '' closedBall (0 : E4) 1)
    (⋃ i, c' i '' closedBall (0 : E4) 1) hGB hFD
  exact ⟨PushOffConjugation.conjugate H F,
    fun x => congrFun hres.1 x, hres.2.1, hres.2.2⟩

end
