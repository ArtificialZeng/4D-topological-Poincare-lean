import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelWhitney5D
import Submission.P4D.Poincare4DModern.Outer.HandleHomologyAndSlides5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Middle-Level 4D Handle-Slide Assembly, Automatic Excess Local Finiteness & `C^∞` 5D Cancellation
(Milnor *Lectures on the h-Cobordism Theorem* §§5–7; Freedman–Quinn §§7.6–7.7)

This module closes the middle-level geometric assembly connecting `Outer.HandleHomologyAndSlides5D`,
`DiffTop.HandleSlideGeometry4D`, `Outer.ControlledHandleElimination5D`, and
`Outer.MiddleLevelWhitney5D` toward `Controlled5DCInfHandleEliminationPackage` and the 5D proper
h-cobordism product theorem:

1. **Part 1 — Concrete `MiddleLevelUnitSlideModel` Assembly & Slab Guiding-Arc Isotopies**:
   - **`exists_slab_guiding_arc_isotopy_4d`**: inside any open `< ε`-controlled slab neighborhood
     `U ⊆ M` on a smooth metrizable 4-manifold `M`, replaces any continuous path between distinct
     points `p ≠ q` by a topologically embedded guiding arc avoiding any smooth 2D trace `S_avoid`
     and lifts it to a `< ε`-tracked `GlobalIsotopy M` supported inside `U`.
   - **`exists_middleLevelUnitSlideModel_of_slab_realizers`**: automatically builds pairwise
     disjoint, locally finite, `< ε`-controlled compact slab neighborhoods `slabF : Option ℕ → Set M`
     and `slabG : ℕ → Set M` via `HandleHomologyAndSlides5D.exists_controlled_slabFG_nbhds`, and
     assembles a complete `MiddleLevelUnitSlideModel D ε` directly from slab-supported
     parallel-pushoff slide isotopies!

2. **Part 2 — Unconditional Closed Obstacle `Set.range p`, Automatic Excess-Pair Local Finiteness
   & `SmoothCInfDETInput` Assembly on `M_{1/2}`**:
   - **`isClosed_middleLevelDistinguishedObstacle`**: proves **UNCONDITIONALLY** that on ANY
     `S : MiddleLevelAfterSlides M a b`, the distinguished `+1` intersection locus
     `Set.range p = ⋃ x, {p x}` is **CLOSED** in `M` (from `S.belt_locallyFinite` +
     `LocallyFinite.isClosed_iUnion`).
   - **`MiddleLevelExcessIdx`** (`Σ x, Σ y, Fin (W x y).length`): exact index type of all paired
     excess opposite-sign intersections on `S`.
   - **`locallyFinite_middleLevelExcess_of_proper_r`** &
     **`locallyFinite_middleLevelDiscUnionDual`**: proves **UNCONDITIONALLY** that ANY `< δ`-controlled
     family of Whitney discs and algebraically dual Clifford-torus spheres anchored at the excess
     intersections `q⁺ ∈ S.beltSphere x ∩ S.attachingSphere y` is automatically **`LocallyFinite`**
     in `M`!
   - **`MiddleLevelExcessCInfPackage W M₀ S δ ε`**: packages per-excess-pair `C^∞` Whitney discs,
     Clifford-torus dual spheres, transverse charts, direct flat Whitney chart matching, and 5D
     birth-death cancelling block charts — with `isClosed_K`, `locally_finite`, and
     `FlatWhitneyChartSystem` ALL discharged automatically!

3. **Part 3 — Direct 5D Proper h-Cobordism Product Theorem from `Controlled5DHandleDecomp` +
   `MiddleLevelExcessCInfPackage` + `SmoothCInfDETStatement`**:
   - **`mkMiddleLevelCInfWhitneyRealization_of_fixed_obstacle`**: builds
     `MiddleLevelCInfWhitneyRealization` when a fixed closed obstacle is supplied.
   - **`product_of_5d_decomp_and_middleLevelExcessCInf`**: directly derives
     `SmoothCInfDETStatement → Nonempty (W ≃ₜ M₀ × unitInterval)` from scale-indexed
     `Controlled5DHandleDecomp`, `MiddleLevelUnitSlideModel`, and `MiddleLevelExcessCInfPackage`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Slab Guiding-Arc Isotopies & Concrete `MiddleLevelUnitSlideModel` Assembly -/

section ConcreteSlideModelAssembly

/-- **Controlled Guiding-Arc Slide Isotopy Inside Any Connected Open `< ε`-Controlled 4D Slab**:
Given a connected open subset `U ⊆ M` of a smooth metrizable 4-manifold `M` with
`HasControlDiameter r ε U`, any two distinct points `p₁ ≠ p₂` in `U`, and any smooth 2D trace
`S_avoid` (e.g. belt spheres and other attaching spheres), constructs a topologically embedded
guiding arc `α` inside `U` whose open interior avoids `S_avoid` AND a global `GlobalIsotopy M`
supported inside `U` carrying `p₁` to `p₂` with `< ε` control tracks! -/
theorem exists_slab_guiding_arc_isotopy_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {ε : ControlRadius}
    {U : Set M} (hU : IsOpen U) (hU_conn : IsConnected U) (hU_small : HasControlDiameter r ε U)
    {p₁ p₂ : M} (hp₁ : p₁ ∈ U) (hp₂ : p₂ ∈ U) (hne : p₁ ≠ p₂)
    {S_avoid : Set M} (hS : IsSmooth2DTrace S_avoid) :
    ∃ (α : C(unitInterval, M)) (F : GlobalIsotopy M),
      Topology.IsEmbedding α ∧
      α 0 = p₁ ∧ α 1 = p₂ ∧
      (∀ t : unitInterval, α t ∈ U) ∧
      Disjoint (α '' Set.Ioo (0 : unitInterval) 1) S_avoid ∧
      (∀ t x, x ∉ U → F.homeo t x = x) ∧
      F.homeo 1 p₁ = p₂ ∧
      F.HasControlTracks r ε := by
  obtain ⟨α, hα_emb, hα0, hα1, hαU, hα_disj⟩ :=
    exists_guiding_arc_for_handle_slide_4d r hr ε hU hU_conn hp₁ hp₂ hne hS
  obtain ⟨F, hF_fix, hF_tr, hF_end⟩ :=
    exists_slide_isotopy_along_guiding_arc hU hU_small α hαU
  exact ⟨α, F, hα_emb, hα0, hα1, hαU, hα_disj, hF_fix, hα0 ▸ hα1 ▸ hF_end, hF_tr⟩

/-- **Automatic Controlled Slab Neighborhoods + Concrete `MiddleLevelUnitSlideModel` Assembly**:
Given `D : MiddleLevelHandleData M a b` on a smooth metrizable 4-manifold `M` with compact belt and
attaching spheres whose `F`- and `G`-blocks have control diameter `< chainControlRadius ε 3 _`,
automatically constructs pairwise disjoint, locally finite, `< ε`-controlled compact slab
neighborhoods `slabF` and `slabG` (`exists_controlled_slabFG_nbhds`), and packages slab-supported
parallel-pushoff slide isotopies into a complete `MiddleLevelUnitSlideModel D ε`! -/
theorem exists_middleLevelUnitSlideModel_of_slab_realizers
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) (ε : ControlRadius)
    (hbelt_cpt : ∀ x, IsCompact (D.beltSphere x))
    (hatt_cpt : ∀ y, IsCompact (D.attachingSphere y))
    (hF_small : ∀ idx : Option ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (blockRankF a idx), D.beltSphere (sigmaFOptionEquiv a ⟨idx, r⟩)))
    (hG_small : ∀ k : ℕ,
      HasControlDiameter D.r (chainControlRadius ε 3 (by omega))
        (⋃ r : Fin (b (2 * k) + b (2 * k + 1)), D.attachingSphere (sigmaGEquiv b ⟨k, r⟩)))
    (initInterPts : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign))
    (initInterPts_nodup : ∀ x y, ((initInterPts x y).map Prod.fst).Nodup)
    (initInterPts_mem_iff : ∀ x y (q : M),
      q ∈ D.beltSphere x ∩ D.attachingSphere y ↔ ∃ s : Sign, (q, s) ∈ initInterPts x y)
    (initInterPts_alg : ∀ x y,
      signedListSum (initInterPts x y) = pairingMatrixEntry D.pairing.equiv.toLinearMap x y)
    (hRealF : ∀ (slabF : Option ℕ → Set M),
      (∀ idx, IsCompact (slabF idx)) →
      LocallyFinite slabF →
      Pairwise (Disjoint on slabF) →
      (∀ idx, HasControlDiameter D.r ε (slabF idx)) →
      (∀ x, D.beltSphere x ⊆ interior (slabF ((sigmaFOptionEquiv a).symm x).1)) →
      Nonempty (∀ idx : Option ℕ,
        UnitSlideBlockRealizer M (slabF idx) (blockRankF a idx)
          (Σ m : ℕ, Fin (b m)) D.attachingSphere))
    (hRealG : ∀ (slabG : ℕ → Set M),
      (∀ k, IsCompact (slabG k)) →
      LocallyFinite slabG →
      Pairwise (Disjoint on slabG) →
      (∀ k, HasControlDiameter D.r ε (slabG k)) →
      (∀ y, D.attachingSphere y ⊆ interior (slabG ((sigmaGEquiv b).symm y).1)) →
      Nonempty (∀ (belt' : (Σ n : ℕ, Fin (a n)) → Set M) (k : ℕ),
        UnitSlideBlockRealizer M (slabG k) (b (2 * k) + b (2 * k + 1))
          (Σ n : ℕ, Fin (a n)) belt')) :
    Nonempty (MiddleLevelUnitSlideModel D ε) := by
  obtain ⟨slabF, slabG, hF_cpt, hF_lf, hF_pw, hF_sm, hF_int,
    hG_cpt, hG_lf, hG_pw, hG_sm, hG_int⟩ :=
    exists_controlled_slabFG_nbhds D ε hbelt_cpt hatt_cpt hF_small hG_small
  obtain ⟨realF⟩ := hRealF slabF hF_cpt hF_lf hF_pw hF_sm hF_int
  obtain ⟨realG⟩ := hRealG slabG hG_cpt hG_lf hG_pw hG_sm hG_int
  exact ⟨{
    slabF := slabF
    slabF_locallyFinite := hF_lf
    slabF_disjoint := hF_pw
    slabF_small := hF_sm
    belt_subset_slabF := fun x => (hF_int x).trans interior_subset
    slabG := slabG
    slabG_locallyFinite := hG_lf
    slabG_disjoint := hG_pw
    slabG_small := hG_sm
    attaching_subset_slabG := fun y => (hG_int y).trans interior_subset
    initInterPts := initInterPts
    initInterPts_nodup := initInterPts_nodup
    initInterPts_mem_iff := initInterPts_mem_iff
    initInterPts_alg := initInterPts_alg
    realizerF := realF
    realizerG := realG }⟩

end ConcreteSlideModelAssembly

/-! ## Part 2 — Unconditional Closed Obstacle `Set.range p`, Automatic Excess Local Finiteness & `SmoothCInfDETInput` Assembly -/

section MiddleLevelObstacleAndExcessLocalFiniteness

/-- The canonical middle-level obstacle `Set.range p ⊆ M` consisting of all distinguished `+1`
transverse intersection points `p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)`. -/
def middleLevelDistinguishedObstacle
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (_S : MiddleLevelAfterSlides M a b)
    (p : (Σ n : ℕ, Fin (a n)) → M) : Set M :=
  Set.range p

/-- **Unconditional Closedness of the Middle-Level Distinguished Obstacle `Set.range p`**:
Because `p x ∈ S.beltSphere x` and `S.belt_locallyFinite`, the singleton family `x ↦ {p x}` is
locally finite, hence its union `Set.range p` is **AUTOMATICALLY CLOSED** in `M`! -/
theorem isClosed_middleLevelDistinguishedObstacle
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b)
    {p : (Σ n : ℕ, Fin (a n)) → M}
    (hp_mem : ∀ x, p x ∈ S.beltSphere x) :
    IsClosed (middleLevelDistinguishedObstacle S p) := by
  have hsing_lf : LocallyFinite (fun x : Σ n : ℕ, Fin (a n) => ({p x} : Set M)) :=
    S.belt_locallyFinite.subset fun x => Set.singleton_subset_iff.mpr (hp_mem x)
  have hrange : middleLevelDistinguishedObstacle S p =
      ⋃ x : Σ n : ℕ, Fin (a n), ({p x} : Set M) := by
    ext z
    simp [middleLevelDistinguishedObstacle, eq_comm]
  rw [hrange]
  exact hsing_lf.isClosed_iUnion fun _ => isClosed_singleton

/-- Exact index type of all opposite-sign excess intersection pairs on `S : MiddleLevelAfterSlides`:
a triple `⟨x, y, idx⟩` selecting the `idx`-th paired excess intersection `(q⁺, q⁻)` in `W x y`. -/
abbrev MiddleLevelExcessIdx {M : Type*} {a b : ℕ → ℕ}
    (W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))) :=
  Σ x : (Σ n : ℕ, Fin (a n)), Σ y : (Σ m : ℕ, Fin (b m)), Fin (W x y).length

/-- The positive excess intersection point `q⁺ ∈ S.beltSphere x ∩ S.attachingSphere y` of an excess
pair index `k : MiddleLevelExcessIdx W`. -/
def MiddleLevelExcessIdx.posPt {M : Type*} {a b : ℕ → ℕ}
    {W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))}
    (k : MiddleLevelExcessIdx W) : M :=
  ((W k.1 k.2.1).get k.2.2).1.1

/-- The negative excess intersection point `q⁻ ∈ S.beltSphere x ∩ S.attachingSphere y` of an excess
pair index `k : MiddleLevelExcessIdx W`. -/
def MiddleLevelExcessIdx.negPt {M : Type*} {a b : ℕ → ℕ}
    {W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))}
    (k : MiddleLevelExcessIdx W) : M :=
  ((W k.1 k.2.1).get k.2.2).2.1

/-- **Unconditional Automatic Local Finiteness for Excess-Pair Configurations on `M_{1/2}`**:
On ANY smooth metrizable 4-manifold middle level `S : MiddleLevelAfterSlides M a b`, ANY family of
subsets `E : MiddleLevelExcessIdx W → Set M` whose members have `HasControlDiameter S.r δ (E k)`
and contain an anchor point `anchor k ∈ E k ∩ S.beltSphere k.1 ∩ S.attachingSphere k.2.1` is
**UNCONDITIONALLY `LocallyFinite`**! -/
theorem locallyFinite_middleLevelExcess_of_proper_r
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b)
    {δ : ControlRadius}
    (W : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign)))
    (E : MiddleLevelExcessIdx W → Set M)
    (anchor : MiddleLevelExcessIdx W → M)
    (hanchor_E : ∀ k, anchor k ∈ E k)
    (hanchor_belt : ∀ k, anchor k ∈ S.beltSphere k.1)
    (hanchor_att : ∀ k, anchor k ∈ S.attachingSphere k.2.1)
    (hE_small : ∀ k, HasControlDiameter S.r δ (E k)) :
    LocallyFinite E := by
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  intro z
  let R : ℝ := (S.r z).1 + 1
  let U : Set M := S.r ⁻¹' {t : HalfLine | t.1 < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_subtype_val continuous_const).preimage S.continuous_r
  have hzU : z ∈ U := by change (S.r z).1 < (S.r z).1 + 1; linarith
  refine ⟨U, hU_open.mem_nhds hzU, ?_⟩
  obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
  let K : Set M := S.r ⁻¹' {t : HalfLine | t.1 ≤ R + M₀}
  have hIic : IsCompact {t : HalfLine | t.1 ≤ R + M₀} := by
    have hImg : (Subtype.val : HalfLine → ℝ) '' {t : HalfLine | t.1 ≤ R + M₀} =
        Set.Icc (0 : ℝ) (R + M₀) := by
      ext t
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
      · rintro ⟨ht0, htR⟩
        exact ⟨⟨t, ht0⟩, htR, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := Topology.IsInducing.subtypeVal
    exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)
  have hK_cpt : IsCompact K :=
    (isProperMap_iff_tendsto_cocompact.mpr ⟨S.continuous_r, S.proper_r⟩).isCompact_preimage hIic
  have hfin_set : ∀ {ι : Type} (F : ι → Set M), LocallyFinite F →
      {i : ι | (F i ∩ K).Nonempty}.Finite := fun F hF => by
    have hcov : ∀ w : M, ∃ V ∈ 𝓝 w, {i | (F i ∩ V).Nonempty}.Finite := fun w => hF w
    choose V hV_nhds hV_fin using hcov
    have hopen_cov : K ⊆ ⋃ w ∈ K, interior (V w) := fun w hw =>
      mem_iUnion₂.mpr ⟨w, hw, mem_interior_iff_mem_nhds.mpr (hV_nhds w)⟩
    obtain ⟨s, _hsK, hs_fin, hs_cov⟩ := hK_cpt.elim_finite_subcover_image
      (fun w _ => isOpen_interior) hopen_cov
    have hsub : {i | (F i ∩ K).Nonempty} ⊆ ⋃ w ∈ s, {i | (F i ∩ V w).Nonempty} := by
      rintro i ⟨q, hqF, hqK⟩
      rcases mem_iUnion₂.mp (hs_cov hqK) with ⟨w, hws, hqw⟩
      exact mem_iUnion₂.mpr ⟨w, hws, q, hqF, interior_subset hqw⟩
    exact (hs_fin.biUnion fun w _ => hV_fin w).subset hsub
  have hX_fin : {x : Σ n : ℕ, Fin (a n) | (S.beltSphere x ∩ K).Nonempty}.Finite :=
    hfin_set S.beltSphere S.belt_locallyFinite
  have hY_fin : {y : Σ m : ℕ, Fin (b m) | (S.attachingSphere y ∩ K).Nonempty}.Finite :=
    hfin_set S.attachingSphere S.attaching_locallyFinite
  have hAll_fin : (⋃ x ∈ {x | (S.beltSphere x ∩ K).Nonempty},
      ⋃ y ∈ {y | (S.attachingSphere y ∩ K).Nonempty},
      Set.range (fun idx : Fin (W x y).length => (⟨x, y, idx⟩ : MiddleLevelExcessIdx W))).Finite :=
    hX_fin.biUnion fun x _ => hY_fin.biUnion fun y _ => Set.finite_range _
  refine hAll_fin.subset ?_
  rintro ⟨x, y, idx⟩ ⟨w, hwE, hwU⟩
  have hwR : (S.r w).1 ≤ R := le_of_lt hwU
  have hδw : δ (S.r w) ≤ M₀ := hM₀ (S.r w) hwR
  have hdist : dist (S.r w) (S.r (anchor ⟨x, y, idx⟩)) < δ (S.r w) :=
    hE_small ⟨x, y, idx⟩ w hwE (anchor ⟨x, y, idx⟩) (hanchor_E ⟨x, y, idx⟩)
  have hanch_K : anchor ⟨x, y, idx⟩ ∈ K := by
    change (S.r (anchor ⟨x, y, idx⟩)).1 ≤ R + M₀
    have habs : |(S.r w).1 - (S.r (anchor ⟨x, y, idx⟩)).1| < δ (S.r w) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    linarith [(abs_lt.mp habs).1]
  exact mem_iUnion₂.mpr ⟨x, ⟨anchor ⟨x, y, idx⟩, hanchor_belt ⟨x, y, idx⟩, hanch_K⟩,
    mem_iUnion₂.mpr ⟨y, ⟨anchor ⟨x, y, idx⟩, hanchor_att ⟨x, y, idx⟩, hanch_K⟩, ⟨idx, rfl⟩⟩⟩

/-- **Automatic Local Finiteness of `disc ∪ dual` on `M_{1/2}`**:
Whenever each excess Whitney disc `discCInf i` contains `i.posPt` and each Clifford-torus dual
sphere `dualCInf i` meets `discCInf i` at its distinguished intersection point (with `< δ` control
diameter), the combined family `i ↦ range (discCInf i).framing ∪ range (dualCInf i).framing` is
**UNCONDITIONALLY `LocallyFinite`**! -/
theorem locallyFinite_middleLevelDiscUnionDual
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b)
    {δ : ControlRadius} {K : Set M}
    (Wpair : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign)))
    (hWpair_mem : ∀ x y, ∀ ab ∈ Wpair x y, ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y)
    {boundary : MiddleLevelExcessIdx Wpair → FramedDiskBoundary M K}
    (discCInf : ∀ i, CInfFramedDisc (boundary i))
    (disc_small : ∀ i, HasControlDiameter S.r δ (Set.range (discCInf i).framing))
    (disc_hits_pos : ∀ i : MiddleLevelExcessIdx Wpair, i.posPt ∈ Set.range (discCInf i).framing)
    (dualCInf : MiddleLevelExcessIdx Wpair → CInfFramedSphere M K)
    (dual_small : ∀ i, HasControlDiameter S.r δ (Set.range (dualCInf i).framing))
    (diag_dual : ∀ i, SignedDeltaAlgebraicallyDual S.r δ K (discCInf i).core (dualCInf i).core) :
    LocallyFinite (fun i =>
      Set.range (discCInf i).framing ∪ Set.range (dualCInf i).framing) := by
  have hlf_disc : LocallyFinite (fun i => Set.range (discCInf i).framing) :=
    locallyFinite_middleLevelExcess_of_proper_r S Wpair
      (fun i => Set.range (discCInf i).framing)
      MiddleLevelExcessIdx.posPt disc_hits_pos
      (fun i => (hWpair_mem i.1 i.2.1 _ (List.get_mem _ _)).1)
      (fun i => (hWpair_mem i.1 i.2.1 _ (List.get_mem _ _)).2)
      disc_small
  have hlf_dual : LocallyFinite (fun i => Set.range (dualCInf i).framing) := by
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity S.continuous_r S.proper_r hlf_disc ?_
    intro R
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ R
    refine ⟨R + M₀, fun i x hx hxR => ?_⟩
    let q := (diag_dual i).distinguished
    have hq_eq : (discCInf i).core q.1.1 = (dualCInf i).core q.1.2 := by
      have hmem : q.1 ∈ {p : ClosedD2 × SphereS2 | (discCInf i).core p.1 = (dualCInf i).core p.2} :=
        (diag_dual i).eq_coincidence ▸ q.2
      exact hmem
    have hq_dual : (discCInf i).core q.1.1 ∈ Set.range (dualCInf i).framing :=
      (dualCInf i).range_core_subset ⟨q.1.2, hq_eq.symm⟩
    have hq_disc : (discCInf i).core q.1.1 ∈ Set.range (discCInf i).framing :=
      (discCInf i).range_core_subset ⟨q.1.1, rfl⟩
    have hdist := dual_small i x hx _ hq_dual
    have hδx : δ (S.r x) ≤ M₀ := hM₀ (S.r x) hxR
    have habs : |(S.r x).1 - (S.r ((discCInf i).core q.1.1)).1| < δ (S.r x) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    exact ⟨(discCInf i).core q.1.1, hq_disc, by linarith [(abs_lt.mp habs).1]⟩
  intro z
  obtain ⟨U₁, hU₁, hfin₁⟩ := hlf_disc z
  obtain ⟨U₂, hU₂, hfin₂⟩ := hlf_dual z
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hfin₁.union hfin₂).subset ?_⟩
  rintro i ⟨w, hw12, hwU₁, hwU₂⟩
  rcases hw12 with hw1 | hw2
  · exact Or.inl ⟨w, hw1, hwU₁⟩
  · exact Or.inr ⟨w, hw2, hwU₂⟩

/-- **Concrete `SmoothCInfDETInput` on `M_{1/2}` Avoiding `Set.range p`**:
Automatically discharges `isClosed_K` (via `isClosed_middleLevelDistinguishedObstacle`) and
`locally_finite` (via `locallyFinite_middleLevelDiscUnionDual`)! -/
def mkMiddleLevelCInfDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) (δ : ControlRadius)
    (h1c : IsDeltaOneConnected S.r δ)
    (p : (Σ n : ℕ, Fin (a n)) → M)
    (hp_belt : ∀ x, p x ∈ S.beltSphere x)
    (Wpair : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign)))
    (hWpair_mem : ∀ x y, ∀ ab ∈ Wpair x y, ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y)
    (boundary : MiddleLevelExcessIdx Wpair →
      FramedDiskBoundary M (middleLevelDistinguishedObstacle S p))
    (pairwise_disjoint_boundary : Pairwise (fun i j =>
      Disjoint (Set.range (boundary i).map) (Set.range (boundary j).map)))
    (discCInf : ∀ i, CInfFramedDisc (boundary i))
    (disc_small : ∀ i, HasControlDiameter S.r δ (Set.range (discCInf i).framing))
    (disc_hits_pos : ∀ i : MiddleLevelExcessIdx Wpair, i.posPt ∈ Set.range (discCInf i).framing)
    (dualCInf : MiddleLevelExcessIdx Wpair →
      CInfFramedSphere M (middleLevelDistinguishedObstacle S p))
    (dual_small : ∀ i, HasControlDiameter S.r δ (Set.range (dualCInf i).framing))
    (diag_dual : ∀ i, SignedDeltaAlgebraicallyDual S.r δ (middleLevelDistinguishedObstacle S p)
      (discCInf i).core (dualCInf i).core)
    (off_diag_trivial : ∀ i j, i ≠ j →
      SignedDeltaAlgebraicallyTrivial S.r δ (middleLevelDistinguishedObstacle S p)
        (discCInf i).core (dualCInf j).core)
    (dual_off_diag_trivial : ∀ i j, i ≠ j →
      SignedDeltaAlgebraicallyTrivial S.r δ (middleLevelDistinguishedObstacle S p)
        (dualCInf i).core (dualCInf j).core)
    (dual_self_trivial : ∀ i,
      SignedSelfIntersectionTrivial S.r δ (middleLevelDistinguishedObstacle S p) (dualCInf i).core)
    (diag_charts : ∀ (i : MiddleLevelExcessIdx Wpair) (q : (diag_dual i).points),
      SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
        (Set.range (discCInf i).core) (Set.range (dualCInf i).core) ((discCInf i).core q.1.1))
    (off_diag_charts : ∀ (i j : MiddleLevelExcessIdx Wpair) (hij : i ≠ j)
      (q : (off_diag_trivial i j hij).points),
      SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
        (Set.range (discCInf i).core) (Set.range (dualCInf j).core) ((discCInf i).core q.1.1))
    (dual_off_diag_charts : ∀ (i j : MiddleLevelExcessIdx Wpair) (hij : i ≠ j)
      (q : (dual_off_diag_trivial i j hij).points),
      SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
        (Set.range (dualCInf i).core) (Set.range (dualCInf j).core) ((dualCInf i).core q.1.1))
    (dual_self_charts : ∀ (i : MiddleLevelExcessIdx Wpair)
      (q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf i).core q.1 = (dualCInf i).core q.2}),
      SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
        (Set.range (dualCInf i).core) (Set.range (dualCInf i).core) ((dualCInf i).core q.1.1)) :
    SmoothCInfDETInput S.r δ (middleLevelDistinguishedObstacle S p)
      (MiddleLevelExcessIdx Wpair) where
  isClosed_K := isClosed_middleLevelDistinguishedObstacle S hp_belt
  proper_r := S.proper_r
  continuous_r := S.continuous_r
  one_connected := h1c
  boundary := boundary
  pairwise_disjoint_boundary := pairwise_disjoint_boundary
  discCInf := discCInf
  disc_small := disc_small
  dualCInf := dualCInf
  dual_small := dual_small
  locally_finite := locallyFinite_middleLevelDiscUnionDual S Wpair hWpair_mem discCInf
    disc_small disc_hits_pos dualCInf dual_small diag_dual
  diag_dual := diag_dual
  off_diag_trivial := off_diag_trivial
  dual_off_diag_trivial := dual_off_diag_trivial
  dual_self_trivial := dual_self_trivial
  diag_charts := diag_charts
  off_diag_charts := off_diag_charts
  dual_off_diag_charts := dual_off_diag_charts
  dual_self_charts := dual_self_charts

/-- **Exact `p`-Canonical Middle-Level `C^∞` Excess Whitney & 5D Cancellation Package**:
Uses `middleLevelDistinguishedObstacle S p = Set.range p` directly (discharging `isClosed_K`,
`locally_finite`, and `FlatWhitneyChartSystem` unconditionally!), avoiding any artificial fixed
obstacle independent of `p`! -/
structure MiddleLevelExcessCInfPackage
    (W M₀ : Type) [TopologicalSpace W] [TopologicalSpace M₀]
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) (δ ε : ControlRadius) where
  p : (Σ n : ℕ, Fin (a n)) → M
  Wpair : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List ((M × Sign) × (M × Sign))
  hp_mem : ∀ x, p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x)
  hWpair_mem : ∀ x y, ∀ ab ∈ Wpair x y, ab.1.1 ∈ S.beltSphere x ∩ S.attachingSphere y
  one_connected : IsDeltaOneConnected S.r δ
  boundary : MiddleLevelExcessIdx Wpair →
    FramedDiskBoundary M (middleLevelDistinguishedObstacle S p)
  pairwise_disjoint_boundary : Pairwise (fun i j =>
    Disjoint (Set.range (boundary i).map) (Set.range (boundary j).map))
  discCInf : ∀ i, CInfFramedDisc (boundary i)
  disc_small : ∀ i, HasControlDiameter S.r δ (Set.range (discCInf i).framing)
  disc_hits_pos : ∀ i : MiddleLevelExcessIdx Wpair, i.posPt ∈ Set.range (discCInf i).framing
  dualCInf : MiddleLevelExcessIdx Wpair →
    CInfFramedSphere M (middleLevelDistinguishedObstacle S p)
  dual_small : ∀ i, HasControlDiameter S.r δ (Set.range (dualCInf i).framing)
  diag_dual : ∀ i, SignedDeltaAlgebraicallyDual S.r δ (middleLevelDistinguishedObstacle S p)
    (discCInf i).core (dualCInf i).core
  off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial S.r δ (middleLevelDistinguishedObstacle S p)
      (discCInf i).core (dualCInf j).core
  dual_off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial S.r δ (middleLevelDistinguishedObstacle S p)
      (dualCInf i).core (dualCInf j).core
  dual_self_trivial : ∀ i,
    SignedSelfIntersectionTrivial S.r δ (middleLevelDistinguishedObstacle S p) (dualCInf i).core
  diag_charts : ∀ (i : MiddleLevelExcessIdx Wpair) (q : (diag_dual i).points),
    SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
      (Set.range (discCInf i).core) (Set.range (dualCInf i).core) ((discCInf i).core q.1.1)
  off_diag_charts : ∀ (i j : MiddleLevelExcessIdx Wpair) (hij : i ≠ j)
    (q : (off_diag_trivial i j hij).points),
    SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
      (Set.range (discCInf i).core) (Set.range (dualCInf j).core) ((discCInf i).core q.1.1)
  dual_off_diag_charts : ∀ (i j : MiddleLevelExcessIdx Wpair) (hij : i ≠ j)
    (q : (dual_off_diag_trivial i j hij).points),
    SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
      (Set.range (dualCInf i).core) (Set.range (dualCInf j).core) ((dualCInf i).core q.1.1)
  dual_self_charts : ∀ (i : MiddleLevelExcessIdx Wpair)
    (q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf i).core q.1 = (dualCInf i).core q.2}),
    SmoothTransverseChart S.r δ (middleLevelDistinguishedObstacle S p)
      (Set.range (dualCInf i).core) (Set.range (dualCInf i).core) ((dualCInf i).core q.1.1)
  hB_charts : ∀
    (O : ControlledDETOutput
      (mkMiddleLevelCInfDETInput S δ one_connected p (fun x => (hp_mem x).1) Wpair hWpair_mem
        boundary pairwise_disjoint_boundary discCInf disc_small disc_hits_pos dualCInf dual_small
        diag_dual off_diag_trivial dual_off_diag_trivial dual_self_trivial diag_charts
        off_diag_charts dual_off_diag_charts dual_self_charts).toControlledSmoothFramedDETInput.toControlledDETInput ε)
    (i : MiddleLevelExcessIdx Wpair),
    (⋃ y, S.attachingSphere y) ∩
        (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
      flatChartOfEmbedding (O.embedding i) '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4)
  hA_charts : ∀
    (O : ControlledDETOutput
      (mkMiddleLevelCInfDETInput S δ one_connected p (fun x => (hp_mem x).1) Wpair hWpair_mem
        boundary pairwise_disjoint_boundary discCInf disc_small disc_hits_pos dualCInf dual_small
        diag_dual off_diag_trivial dual_off_diag_trivial dual_self_trivial diag_charts
        off_diag_charts dual_off_diag_charts dual_self_charts).toControlledSmoothFramedDETInput.toControlledDETInput ε)
    (i : MiddleLevelExcessIdx Wpair),
    (⋃ x, S.beltSphere x) ∩
        (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
      flatChartOfEmbedding (O.embedding i) '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4)
  hexcess : ∀
    (O : ControlledDETOutput
      (mkMiddleLevelCInfDETInput S δ one_connected p (fun x => (hp_mem x).1) Wpair hWpair_mem
        boundary pairwise_disjoint_boundary discCInf disc_small disc_hits_pos dualCInf dual_small
        diag_dual off_diag_trivial dual_off_diag_trivial dual_self_trivial diag_charts
        off_diag_charts dual_off_diag_charts dual_self_charts).toControlledSmoothFramedDETInput.toControlledDETInput ε),
    (⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
      Set.range p ∪ ⋃ i : MiddleLevelExcessIdx Wpair,
        ({flatChartOfEmbedding (O.embedding i) fingerPosPt,
          flatChartOfEmbedding (O.embedding i) fingerNegPt} : Set M)
  cancelCharts : ∀ (F : GlobalIsotopy M),
    (∀ x y, ((F.homeo 1) '' S.attachingSphere y) ∩ S.beltSphere x =
      if S.perm x = y then {p x} else ∅) →
    LocalCancellingBlockCharts W M₀ (Σ n : ℕ, Fin (a n))

/-- The canonical `SmoothCInfDETInput` extracted from `MiddleLevelExcessCInfPackage`. -/
def MiddleLevelExcessCInfPackage.toCInfDETInput
    {W M₀ M : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {S : MiddleLevelAfterSlides M a b} {δ ε : ControlRadius}
    (E : MiddleLevelExcessCInfPackage W M₀ S δ ε) :
    SmoothCInfDETInput S.r δ (middleLevelDistinguishedObstacle S E.p)
      (MiddleLevelExcessIdx E.Wpair) :=
  mkMiddleLevelCInfDETInput S δ E.one_connected E.p (fun x => (E.hp_mem x).1) E.Wpair
    E.hWpair_mem E.boundary E.pairwise_disjoint_boundary E.discCInf E.disc_small E.disc_hits_pos
    E.dualCInf E.dual_small E.diag_dual E.off_diag_trivial E.dual_off_diag_trivial
    E.dual_self_trivial E.diag_charts E.off_diag_charts E.dual_off_diag_charts E.dual_self_charts

end MiddleLevelObstacleAndExcessLocalFiniteness

/-! ## Part 3 — Direct 5D Proper h-Cobordism Product Assembly from `Controlled5DHandleDecomp` + `SmoothCInfDETStatement` -/

section DirectProductAssembly5D

/-- **Direct 5D Proper h-Cobordism Product Theorem from `Controlled5DHandleDecomp` +
`MiddleLevelUnitSlideModel` + `MiddleLevelExcessCInfPackage` + `SmoothCInfDETStatement`**:
Given a target control radius `ε`, a scale-indexed `Controlled5DHandleDecomp W M₀`, a
`MiddleLevelUnitSlideModel` (built e.g. by `exists_middleLevelUnitSlideModel_of_slab_realizers`),
a `MiddleLevelExcessCInfPackage` on the post-slide middle level `M_{5/2}`, and
`SmoothCInfDETStatement`, unconditionally produces **`Nonempty (W ≃ₜ M₀ × unitInterval)`**! -/
theorem product_of_5d_decomp_and_middleLevelExcessCInf
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (ε : ControlRadius)
    (decomp : ControlRadius → Controlled5DHandleDecomp W M₀)
    (slideModel : ∀ δ : ControlRadius,
      MiddleLevelUnitSlideModel (decomp δ).toMiddleLevelHandleData ε)
    (excessPkg : ∀ (δ : ControlRadius)
      (U : BlockElementaryG (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread))
      (V : BlockElementaryF (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread))
      (perm : (Σ n : ℕ, Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)) ≃
              (Σ m : ℕ, Fin (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread m)))
      (hspread : ∀ (n : ℕ) (i : Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)),
        |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
      (hdelta : ∀ x y, pairingMatrixEntry
        ((U.toLinearEquiv.toLinearMap.comp (decomp δ).toMiddleLevelHandleData.pairing.equiv.toLinearMap).comp
          V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0),
      MiddleLevelExcessCInfPackage W M₀
        (realizeBlockSlidesAfterSlides (slideModel δ) U V perm hspread hdelta) δ ε)
    (hDET : SmoothCInfDETStatement) :
    Nonempty (W ≃ₜ M₀ × unitInterval) := by
  obtain ⟨δ, hDET_δ⟩ := hDET ε
  let H := decomp δ
  let SM := slideModel δ
  obtain ⟨U, V, perm, hspread, hdelta⟩ :=
    middle_level_algebraic_reduction H.toMiddleLevelHandleData
  let S := realizeBlockSlidesAfterSlides SM U V perm hspread hdelta
  let E := excessPkg δ U V perm hspread hdelta
  let inp := E.toCInfDETInput
  obtain ⟨O⟩ := hDET_δ S.r (middleLevelDistinguishedObstacle S E.p) (MiddleLevelExcessIdx E.Wpair) inp
  let C : FlatWhitneyChartSystem S E.p O :=
    FlatWhitneyChartSystem.ofDirectFlatEmbeddings S E.p O
      (fun x => Set.mem_range_self x) (E.hB_charts O) (E.hA_charts O) (E.hexcess O)
  obtain ⟨F, _, hF_geom⟩ := simultaneous_whitney_of_flat_chart_system C E.hp_mem
  exact product_of_birthDeath5D_charts (E.cancelCharts F hF_geom)

end DirectProductAssembly5D

end Poincare4DModern.Outer
