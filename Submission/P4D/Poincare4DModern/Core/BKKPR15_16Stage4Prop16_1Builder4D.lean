import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4Prop16Assembly4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step34_CliffordDualsAndDET5D
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 assembly for Proposition 16.1

The clean dual family, the Whitney discs and collars, and the selected moving patches
are data for the construction. Compatibility with a glued topological chart and
control in the complement are stated separately at the points where they are used.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- The obstacle for the interior part of a Whitney disc. -/
abbrev stage3WhitneyObstacle (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (F : ∀ i, CInfFramedDisc (P.boundary i)) : Set M :=
  K ∪ (⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (F i).core

/-- The positive and negative intersections paired by a Whitney disc, with both
preimages and their two sheet indices. -/
structure Stage3WhitneyDoublePointPair
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (F : ∀ i, CInfFramedDisc (P.boundary i)) where
  firstDisc : ι
  secondDisc : ι
  firstPoint : Bool → ClosedD2
  secondPoint : Bool → ClosedD2
  distinct : ∀ s, (firstDisc, firstPoint s) ≠ (secondDisc, secondPoint s)
  same_image : ∀ s, (F firstDisc).core (firstPoint s) = (F secondDisc).core (secondPoint s)
  signed : ∀ s, manifoldTransverseSign4D P.orient (discCoreMap4D (F firstDisc))
    (discCoreMap4D (F secondDisc)) (firstPoint s).1 (secondPoint s).1 = signToInt s

/-- Clean framed disc and dual families, framed Whitney discs with outer collars, and
the moving patches on the disc thickenings. Each controlled carrier has scale `δ_3`. -/
structure Stage3CleanDualOutput
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (δ_3 : ControlRadius) where
  F' : ∀ i, CInfFramedDisc (P.boundary i)
  G' : ι → CInfFramedSphere M K
  F'_bij : ∀ i (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((F' i).extMap (handleToEuc4 p)) ∘ (F' i).extMap) (handleToEuc4 p))
  F'_dp_open : ∀ i (x y : ClosedD2), x ≠ y → (F' i).core x = (F' i).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  F'_small : ∀ i, HasControlDiameter r δ_3 (Set.range (F' i).framing)
  G'_small : ∀ i, HasControlDiameter r δ_3 (Set.range (G' i).framing)
  FG'_lf : LocallyFinite (fun i => Set.range (F' i).framing ∪ Set.range (G' i).framing)
  F'_int_disj_bdy : ∀ i, Disjoint ((F' i).framing '' handleInterior)
    (Set.range (P.boundary i).map)
  F'_disj_bdy_ne : ∀ i j, i ≠ j →
    Disjoint (Set.range (F' i).framing) (Set.range (P.boundary j).map)
  G'_bij : ∀ i (x : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((G' i).framing (x, v)) ∘ sphereLocalFramedMap4D (G' i) x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  G'_disj_bdy : ∀ i j, Disjoint (Set.range (G' i).framing) (Set.range (P.boundary j).map)
  geom_dual_diag : ∀ i, ∃ (x : ClosedD2) (u : SphereS2), (F' i).core x = (G' i).core u
  geom_dual_diag_unique : ∀ i x₁ x₂ u₁ u₂,
    (F' i).core x₁ = (G' i).core u₁ → (F' i).core x₂ = (G' i).core u₂ → x₁ = x₂ ∧ u₁ = u₂
  geom_dual_off_diag : ∀ i j, i ≠ j → Disjoint (Set.range (F' i).core) (Set.range (G' j).core)
  geom_dual_transverse : ∀ (i : ι) (x : ClosedD2) (u : SphereS2),
    (F' i).core x = (G' i).core u →
    IsManifoldTransverseAt 4 (discCoreMap4D (F' i))
      (fun v : Euc 2 => (G' i).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)) x.1 0
  FF_ne_balanced : ∀ i j : ι, i ≠ j →
    IsAlgebraicallyBalanced {p : ClosedD2 × ClosedD2 | (F' i).core p.1 = (F' j).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (F' i)) (discCoreMap4D (F' j)) p.1.1 p.2.1)
  FF_self_balanced : ∀ i : ι,
    IsAlgebraicallyBalanced
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F' i).core p.1 = (F' i).core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (discCoreMap4D (F' i)) (discCoreMap4D (F' i)) p.1.1 p.2.1)
  no_triple : ∀ a b c : SheetDom ι, a ≠ b → a ≠ c → b ≠ c →
    sheetCore F' G' a = sheetCore F' G' b → sheetCore F' G' a ≠ sheetCore F' G' c
  κ : Type
  whitneyPair : κ → Stage3WhitneyDoublePointPair P F'
  whitneyPair_covers : ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
    (F' i).core x = (F' j).core y →
    ∃ k s, (F' i).core x = (F' (whitneyPair k).firstDisc).core ((whitneyPair k).firstPoint s)
  b_W : κ → FramedDiskBoundary M (stage3WhitneyObstacle P F')
  b_W_pw : Pairwise (fun k l => Disjoint (Set.range (b_W k).map) (Set.range (b_W l).map))
  whitney : ∀ k, CInfFramedDisc (b_W k)
  whitney_small : ∀ k, HasControlDiameter r δ_3 (Set.range (whitney k).framing)
  whitney_lf : LocallyFinite (fun k => Set.range (whitney k).framing)
  whitney_bij_fderiv : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((whitney k).extMap (handleToEuc4 p)) ∘ (whitney k).extMap)
      (handleToEuc4 p))
  whitney_dp_open : ∀ k (x y : ClosedD2), x ≠ y → (whitney k).core x = (whitney k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  whitney_finite_dp : ∀ k,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (whitney k).core p.1 = (whitney k).core p.2}.Finite
  b_W_K : κ → FramedDiskBoundary M K
  outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k)
  whitneyPair_in_collar : ∀ k s,
    (F' (whitneyPair k).firstDisc).core ((whitneyPair k).firstPoint s) ∈
      (outerCollar k).collarMap '' outerCollarClosedHalf
  outerCollar_small : ∀ k, HasControlDiameter r δ_3 (Set.range (outerCollar k).collarMap)
  outerCollar_lf : LocallyFinite (fun k => Set.range (outerCollar k).collarMap)
  outerCollar_pw : Pairwise (fun k l =>
    Disjoint (Set.range (outerCollar k).collarMap) (Set.range (outerCollar l).collarMap))
  outerCollar_avoid_bdy : ∀ k i,
    Disjoint (Set.range (outerCollar k).collarMap) (Set.range (P.boundary i).map)
  movingDisc : κ → ι
  movingPatch : κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  moving_inj : ∀ k, Set.InjOn (F' (movingDisc k)).framing (movingPatch k)

namespace Stage3CleanDualOutput

variable (S : Stage3CleanDualOutput P δ_3)

/-- Framing openness on the interior follows from the chart differential. -/
theorem framing_open_on_interior (i : ι) (U : Set StandardHandle)
    (hU_sub : U ⊆ handleInterior) (hU_open : IsOpen U) :
    IsOpen ((S.F' i).framing '' U) :=
  (S.F' i).framing_open_on_interior_of_bijective_fderiv (fun p _ => S.F'_bij i p)
    U hU_sub hU_open

/-- The closed obstacle obtained by adding the outer halves to the Whitney obstacle. -/
abbrev obstacleWExt : Set M :=
  stage3WhitneyObstacle P S.F' ∪ ⋃ k, (S.outerCollar k).collarMap '' outerCollarClosedHalf

/-- Exact moving and stationary sheet conditions in a family of Whitney charts. -/
structure MatchesWhitneyCharts (φ : S.κ → Euc4 → M) : Prop where
  moving_sheet : ∀ k, (S.F' (S.movingDisc k)).framing '' S.movingPatch k ⊆
    φ k '' (Metric.ball (0 : Euc4) 4 ∩ thickModelSheetA')
  moving_frontier : ∀ k (p : StandardHandle), p ∈ closure (S.movingPatch k) \ S.movingPatch k →
    (S.F' (S.movingDisc k)).framing p ∉ φ k '' Metric.ball (0 : Euc4) 4
  collisions_covered : ∀ i j (p q : StandardHandle), (i, p) ≠ (j, q) →
    (S.F' i).framing p = (S.F' j).framing q →
    (S.F' i).framing p ∈ ⋃ k, φ k '' Metric.ball (0 : Euc4) 4
  stationary_sheet : ∀ k i (p : StandardHandle),
    (S.F' i).framing p ∈ φ k '' Metric.ball (0 : Euc4) 4 →
    ¬ (S.movingDisc k = i ∧ p ∈ S.movingPatch k) →
    (S.F' i).framing p ∈ φ k '' thickModelSheetB
  stationary_injective : ∀ k i j (p q : StandardHandle),
    (S.F' i).framing p ∈ φ k '' Metric.ball (0 : Euc4) 4 →
    ¬ (S.movingDisc k = i ∧ p ∈ S.movingPatch k) →
    ¬ (S.movingDisc k = j ∧ q ∈ S.movingPatch k) →
    (S.F' i).framing p = (S.F' j).framing q → i = j ∧ p = q

/-- The fixed sheet data match the glued charts for every disjoint, locally finite, small
family of flat interiors satisfying the overlap conditions. -/
def GluedChartsMatch (δ_out : ControlRadius) : Prop :=
  ∀ (ε : ControlRadius),
    let ε_int := chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega)
    (∀ t : HalfLine, δ_out t ≤ ε_int t) →
    ∀ (W_int : ∀ k : S.κ, FlatFramedDiskEmbedding (S.b_W k))
      (hOuter : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf)
        (Set.range (W_int k).map))
      (hInner : ∀ k, (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (W_int k).map '' handleInterior),
      Pairwise (fun k l => Disjoint (Set.range (W_int k).map) (Set.range (W_int l).map)) →
      LocallyFinite (fun k => Set.range (W_int k).map) →
      (∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map)) →
      S.MatchesWhitneyCharts
        (fun k => Outer.flatChartOfEmbedding ((W_int k).glueOuterCollar
          (S.outerCollar k) (hOuter k k) (hInner k)))

/-- Glue an admissible family of flat interiors and transfer the sheet data to the
resulting flat Whitney charts. -/
theorem collar_extension_of_flat_interior
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t) (hcharts : S.GluedChartsMatch δ_out)
    (ε : ControlRadius)
    (hle : ∀ t : HalfLine, δ_out t ≤
      chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega) t)
    (W_int : ∀ k : S.κ, FlatFramedDiskEmbedding (S.b_W k))
    (hOuter : ∀ k l, Disjoint ((S.outerCollar l).collarMap '' outerCollarOuterHalf)
      (Set.range (W_int k).map))
    (hInner : ∀ k, (S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (W_int k).map '' handleInterior)
    (hW_pw : Pairwise (fun k l => Disjoint (Set.range (W_int k).map) (Set.range (W_int l).map)))
    (hW_lf : LocallyFinite (fun k => Set.range (W_int k).map))
    (hW_small : ∀ k, HasControlDiameter r
      (chainControlRadius (chainControlRadius ε 3 (by omega)) 3 (by omega))
      (Set.range (W_int k).map)) :
    Nonempty (TwoScaleWhitneyCollarExtension r K P.boundary S.F' S.b_W W_int ε) := by
  obtain ⟨W, hW_eq, hWfull_pw, hWfull_lf, hWfull_small, hWfull_avoid⟩ :=
    exists_glued_twoScale_whitney_collars P.boundary
      (Set.subset_union_right.trans Set.subset_union_left)
      S.outerCollar W_int (chainControlRadius ε 3 (by omega))
      (fun k => hasControlDiameter_mono_radius (fun t => (hscale t).trans (hle t))
        (S.outerCollar_small k))
      hW_small S.outerCollar_lf hW_lf S.outerCollar_pw hW_pw S.outerCollar_avoid_bdy hOuter hInner
  have hmatch : S.MatchesWhitneyCharts (fun k => Outer.flatChartOfEmbedding (W k)) := by
    rw [funext hW_eq]
    exact hcharts ε hle W_int hOuter hInner hW_pw hW_lf hW_small
  refine ⟨{
    b_W_K := S.b_W_K
    W_full := W
    W_full_pw := hWfull_pw
    W_full_lf := hWfull_lf
    W_full_small := hWfull_small
    W_full_avoid_bdy := hWfull_avoid
    movingDisc := S.movingDisc
    movingPatch := S.movingPatch
    movingPatch_open := S.movingPatch_open
    movingPatch_maps := fun k => (hmatch.moving_sheet k).trans (image_mono inter_subset_left)
    movingPatch_fr := hmatch.moving_frontier
    outside_emb := ?_
    moving_inj := S.moving_inj
    moving_A' := fun k => (hmatch.moving_sheet k).trans (image_mono inter_subset_right)
    stationary_B := hmatch.stationary_sheet
    stationary_inj := hmatch.stationary_injective }⟩
  intro i j p q hout heq
  have hpq : (i, p) = (j, q) :=
    Classical.byContradiction fun hne => hout (hmatch.collisions_covered i j p q hne heq)
  exact Prod.mk.inj hpq

/-- The Whitney obstacle is closed by local finiteness of the disc family. -/
theorem isClosed_obstacleW : IsClosed (stage3WhitneyObstacle P S.F') := by
  have hlf : LocallyFinite (fun i => Set.range (S.F' i).core) :=
    S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left
  exact P.isClosed_K_union_bdy.union
    (hlf.isClosed_iUnion fun i => (isCompact_range (S.F' i).core.continuous).isClosed)

/-- The extended Whitney obstacle is closed by local finiteness of the collars. -/
theorem isClosed_obstacleWExt : IsClosed S.obstacleWExt :=
  S.isClosed_obstacleW.union
    ((S.outerCollar_lf.subset fun _ => Set.image_subset_range _ _).isClosed_iUnion
      fun k => (isCompact_outerCollarClosedHalf.image (S.outerCollar k).isEmbedding.continuous).isClosed)

private theorem finite_double_preimages (i : ι) :
    {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
      (S.F' i).core x = (S.F' j).core y}.Finite := by
  let C := Set.range (S.F' i).core
  let A (j : ι) := Set.range (S.F' j).core
  have hC : IsCompact C := isCompact_range (S.F' i).core.continuous
  have hA : LocallyFinite A := S.FG'_lf.subset fun j =>
    (S.F' j).range_core_subset.trans Set.subset_union_left
  choose V hV hVfin using hA
  obtain ⟨s, _, hcover⟩ := hC.elim_nhds_subcover V fun x _ => hV x
  let J := {j : ι | (A j ∩ C).Nonempty}
  have hJ : J.Finite := by
    refine (s.finite_toSet.biUnion fun x _ => hVfin x).subset ?_
    rintro j ⟨z, hzA, hzC⟩
    obtain ⟨x, hxs, hzV⟩ := Set.mem_iUnion₂.mp (hcover hzC)
    exact Set.mem_iUnion₂.mpr ⟨x, hxs, z, hzA, hzV⟩
  let D (j : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | (j ≠ i ∨ p.1 ≠ p.2) ∧ (S.F' i).core p.1 = (S.F' j).core p.2}
  have hD (j : ι) : (D j).Finite := by
    by_cases h : j = i
    · subst j
      simpa [D] using (S.FF_self_balanced i).1
    · exact (S.FF_ne_balanced i j (Ne.symm h)).1.subset fun _ hp => hp.2
  refine (hJ.biUnion fun j _ => (hD j).image Prod.fst).subset ?_
  rintro x ⟨j, y, hne, heq⟩
  exact Set.mem_iUnion₂.mpr ⟨j, ⟨(S.F' i).core x, ⟨y, heq.symm⟩, ⟨x, rfl⟩⟩,
    (x, y), ⟨hne, heq⟩, rfl⟩

/-- Apply controlled meridional piping to the clean Stage 3 discs in `M \ K`.
Here the base filling theorem is taken on the complement of the obstacle that
indexes the framed boundaries and the duals. -/
theorem one_connected_compl_cores
    (hK : IsClosed K)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ chainControlRadius η_fill 5 (by omega) t)
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ K} => r x.1)
      δ_out (chainControlRadius η_fill 5 (by omega))) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ K ∪ ⋃ i, Set.range (S.F' i).core} => r x.1)
      δ_out η_fill := by
  classical
  choose x u hhit using S.geom_dual_diag
  have hx (i : ι) : (x i : Euc 2) ∈ OpenD2 := by
    by_contra h
    have hnorm : ‖(x i : Euc 2)‖ = 1 :=
      le_antisymm (norm_le_one_of_closedD2 (x i)) (not_lt.mp (mt mem_ball_zero_iff.mpr h))
    let z : BoundaryS1 := ⟨(x i).1, mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hz : boundaryS1ToD2 z = x i := Subtype.ext rfl
    have hb : (S.F' i).core (x i) ∈ Set.range (P.boundary i).map := by
      rw [← hz, (S.F' i).core_agrees_boundary z]
      exact ⟨_, rfl⟩
    exact Set.disjoint_left.mp (S.G'_disj_bdy i i)
      ((S.G' i).range_core_subset ⟨u i, rfl⟩) (hhit i ▸ hb)
  have h_unique (i : ι) (v : SphereS2) :
      (S.G' i).core v ∈ (⋃ j, Set.range (S.F' j).core) → v = u i := by
    rintro h
    obtain ⟨j, y, hy⟩ := Set.mem_iUnion.mp h
    by_cases hji : j = i
    · subst j
      exact (S.geom_dual_diag_unique i y (x i) v (u i) hy (hhit i)).2
    · exact (Set.disjoint_left.mp (S.geom_dual_off_diag j i hji)
        ⟨y, hy⟩ ⟨v, rfl⟩).elim
  have h_clean (i j : ι) (y : ClosedD2) :
      j ≠ i ∨ x i ≠ y → (S.F' i).core (x i) ≠ (S.F' j).core y := by
    intro hne heq
    have htag : (Sum.inl (i, x i) : SheetDom ι) ≠ Sum.inl (j, y) := by
      intro h
      obtain ⟨hij, hxy⟩ := Prod.mk.inj (Sum.inl.inj h)
      exact hne.elim (fun hj => hj hij.symm) (fun hy => hy hxy)
    exact S.no_triple (Sum.inl (i, x i)) (Sum.inl (j, y)) (Sum.inr (i, u i))
      htag (by simp) (by simp) heq (hhit i)
  have hlf : LocallyFinite (fun i => Set.range (S.F' i).framing) :=
    S.FG'_lf.subset fun _ => Set.subset_union_left
  obtain ⟨GD, _, _, _⟩ := exists_geometricDualSystem_of_transverse_duals P.continuous_r
    (chainControlRadius η_fill 5 (by omega)) hK S.F' hlf S.G'
    (fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)) x hx u hhit h_unique h_clean
    (fun i => S.geom_dual_transverse i (x i) (u i) (hhit i))
  refine isDeltaEtaOneConnected_compl_of_geometricDualSystem_twoScale P.continuous_r
    δ_out η_fill hK S.F' (fun i => hasControlDiameter_mono_radius hscale (S.F'_small i))
    hlf (fun i y _ => ?_) S.finite_double_preimages GD hfill
  let p : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have heq : (S.F' i).extMap (handleToEuc4 p) = (S.F' i).core y := (S.F' i).extMap_eq p
  simpa only [heq] using S.F'_bij i p

end Stage3CleanDualOutput

private abbrev OuterTubeDomain := BoundaryS1 × Outer.Q3Open (1 + 1 / 64)

private def outerTubeCore : Set OuterTubeDomain := {p | Outer.q3Gauge p.2.1 ≤ 1}

private def outerTubeNormal (y : Euc 3) : Euc 2 := WithLp.toLp 2 ![y 1, y 2]

private def outerTubeRadius (y : Euc 3) : ℝ := 3 / 4 + y 0 / 4

private lemma outerTubeGauge_eq (y : Euc 3) :
    Outer.q3Gauge y = max |y 0| ‖outerTubeNormal y‖ := by
  rw [Outer.q3Gauge, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [outerTubeNormal, Real.norm_eq_abs]

private def outerHalfPoint (p : OuterTubeDomain) (hp : p ∈ outerTubeCore) : outerCollarAnnulus := by
  have hg : max |p.2.1 0| ‖outerTubeNormal p.2.1‖ ≤ 1 := by
    simpa only [outerTubeCore, Set.mem_ofPred_eq, outerTubeGauge_eq] using hp
  have hrlo : (1 / 2 : ℝ) ≤ outerTubeRadius p.2.1 := by
    unfold outerTubeRadius
    linarith [(abs_le.mp ((le_max_left _ _).trans hg)).1]
  have hrhi : outerTubeRadius p.2.1 ≤ 1 := by
    unfold outerTubeRadius
    linarith [(abs_le.mp ((le_max_left _ _).trans hg)).2]
  have hr : ‖outerTubeRadius p.2.1 • p.1.1‖ = outerTubeRadius p.2.1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  refine ⟨(⟨_, mem_closedBall_zero_iff.mpr (hr.trans_le hrhi)⟩,
      ⟨outerTubeNormal p.2.1, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hg)⟩), ?_⟩
  change (1 / 4 : ℝ) ≤ ‖outerTubeRadius p.2.1 • p.1.1‖
  rw [hr]
  exact (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hrlo

private lemma outerHalfPoint_mem (p : OuterTubeDomain) (hp : p ∈ outerTubeCore) :
    outerHalfPoint p hp ∈ outerCollarClosedHalf := by
  have hg : max |p.2.1 0| ‖outerTubeNormal p.2.1‖ ≤ 1 := by
    rw [← outerTubeGauge_eq]
    exact hp
  have h := (abs_le.mp ((le_max_left _ _).trans hg)).1
  have hr : (1 / 2 : ℝ) ≤ outerTubeRadius p.2.1 := by unfold outerTubeRadius; linarith
  change (1 / 2 : ℝ) ≤ ‖outerTubeRadius p.2.1 • p.1.1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  exact hr

private lemma outerHalfPoint_surj (q : outerCollarAnnulus) (hq : q ∈ outerCollarClosedHalf) :
    ∃ (p : OuterTubeDomain) (hp : p ∈ outerTubeCore), outerHalfPoint p hp = q := by
  let u : Euc 2 := q.1.1.1
  let v : Euc 2 := q.1.2.1
  have hlo : (1 / 2 : ℝ) ≤ ‖u‖ := hq
  have hhi : ‖u‖ ≤ 1 := norm_le_one_of_closedD2 q.1.1
  have hu : 0 < ‖u‖ := by linarith
  let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu), inv_mul_cancel₀ hu.ne'])⟩
  let y : Euc 3 := WithLp.toLp 2 ![4 * (‖u‖ - 3 / 4), v 0, v 1]
  have hyv : outerTubeNormal y = v := by ext i; fin_cases i <;> rfl
  have hy : Outer.q3Gauge y ≤ 1 := by
    rw [outerTubeGauge_eq, hyv]
    refine max_le ?_ (norm_le_one_of_closedD2 q.1.2)
    change |4 * (‖u‖ - 3 / 4)| ≤ 1
    rw [abs_le]
    constructor <;> linarith
  let p : OuterTubeDomain := (θ, ⟨y, lt_of_le_of_lt hy (by norm_num)⟩)
  refine ⟨p, hy, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext hyv))⟩
  change outerTubeRadius y • (‖u‖⁻¹ • u) = u
  have hyr : outerTubeRadius y = ‖u‖ := by
    change 3 / 4 + 4 * (‖u‖ - 3 / 4) / 4 = ‖u‖
    ring
  rw [hyr, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]

/-- A product neighborhood extending the closed outer half of a Whitney collar.
The normal coordinates are the centered radial coordinate scaled by four and the
two coordinates in the framing disc. -/
structure OuterWhitneyCollar4D.ClosedHalfTube {K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b b_full) where
  map : OuterTubeDomain → M
  isOpenEmbedding : Topology.IsOpenEmbedding map
  agrees : ∀ (p : OuterTubeDomain) (hp : Outer.q3Gauge p.2.1 ≤ 1),
    map p = C.collarMap (outerHalfPoint p hp)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private theorem OuterWhitneyCollar4D.ClosedHalfTube.image_core {K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    {C : OuterWhitneyCollar4D b b_full} (T : C.ClosedHalfTube) :
    T.map '' outerTubeCore = C.collarMap '' outerCollarClosedHalf := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨outerHalfPoint p hp, outerHalfPoint_mem p hp, (T.agrees p hp).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, heq⟩ := outerHalfPoint_surj q hq
    exact ⟨p, hp, (T.agrees p hp).trans (congrArg C.collarMap heq)⟩

private def outerTubeProductHomeo : Euc 3 ≃ₜ ℝ × Euc 2 where
  toFun y := (outerTubeRadius y, outerTubeNormal y)
  invFun z := WithLp.toLp 2 ![4 * (z.1 - 3 / 4), z.2 0, z.2 1]
  left_inv y := by
    ext i
    fin_cases i
    · change 4 * (3 / 4 + y 0 / 4 - 3 / 4) = y 0
      ring
    · rfl
    · rfl
  right_inv z := by
    apply Prod.ext
    · change 3 / 4 + 4 * (z.1 - 3 / 4) / 4 = z.1
      ring
    · ext i
      fin_cases i <;> rfl
  continuous_toFun := by
    have hy (i : Fin 3) : Continuous (fun y : Euc 3 => y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    refine Continuous.prodMk (continuous_const.add ((hy 0).div_const 4)) ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact hy 1
    · exact hy 2
  continuous_invFun := by
    have hz (i : Fin 2) : Continuous (fun z : ℝ × Euc 2 => z.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (continuous_fst.sub continuous_const)
    · exact hz 0
    · exact hz 1

/-- Centered radial coordinates for the enlarged closed-outer-half model in `Euc4`. -/
def outerWhitneyCollarTubeModel (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) : Euc4 :=
  Outer.euc4HomeoEuc2ProdEuc2.symm (outerTubeRadius p.2.1 • p.1.1, outerTubeNormal p.2.1)

private lemma outerTubeRadius_pos (y : Outer.Q3Open (1 + 1 / 64)) :
    0 < outerTubeRadius y.1 := by
  have hy : |y.1 0| < 1 + 1 / 64 := (le_max_left _ _).trans_lt y.2
  unfold outerTubeRadius
  linarith [(abs_lt.mp hy).1]

/-- The enlarged radial model is an open embedding in Euclidean four-space. -/
theorem isOpenEmbedding_outerWhitneyCollarTubeModel :
    Topology.IsOpenEmbedding outerWhitneyCollarTubeModel := by
  let g : Outer.Q3Open (1 + 1 / 64) → Set.Ioi (0 : ℝ) × Euc 2 :=
    fun y => (⟨outerTubeRadius y.1, outerTubeRadius_pos y⟩, outerTubeNormal y.1)
  have hg : Topology.IsOpenEmbedding g :=
    Topology.IsOpenEmbedding.of_comp g
      ((isOpen_Ioi.isOpenEmbedding_subtypeVal).prodMap Topology.IsOpenEmbedding.id)
      (outerTubeProductHomeo.isOpenEmbedding.comp
        (Outer.isOpen_Q3Open _).isOpenEmbedding_subtypeVal)
  have hpunctured : IsOpen ({(0 : Euc 2)}ᶜ : Set (Euc 2)) := isClosed_singleton.isOpen_compl
  exact Outer.euc4HomeoEuc2ProdEuc2.symm.isOpenEmbedding.comp
    ((hpunctured.isOpenEmbedding_subtypeVal.prodMap Topology.IsOpenEmbedding.id).comp
      (((homeomorphUnitSphereProd (Euc 2)).symm.isOpenEmbedding.prodMap
        Topology.IsOpenEmbedding.id).comp
        ((Homeomorph.prodAssoc BoundaryS1 (Set.Ioi (0 : ℝ)) (Euc 2)).symm.isOpenEmbedding.comp
          (Topology.IsOpenEmbedding.id.prodMap hg))))

/-- Extend a collar to a product tube using an open chart containing the enlarged radial model. -/
def OuterWhitneyCollar4D.ClosedHalfTube.ofEuclideanChart {K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b b_full)
    (e : OpenPartialHomeomorph Euc4 M)
    (he : Set.range outerWhitneyCollarTubeModel ⊆ e.source)
    (hmatch : ∀ q ∈ outerCollarClosedHalf, e (handleToEuc4 q.1) = C.collarMap q) :
    C.ClosedHalfTube where
  map := e ∘ outerWhitneyCollarTubeModel
  isOpenEmbedding := by
    let g : OuterTubeDomain → e.source :=
      fun p => ⟨outerWhitneyCollarTubeModel p, he (Set.mem_range_self p)⟩
    have hg : Topology.IsOpenEmbedding g :=
      Topology.IsOpenEmbedding.of_comp g e.open_source.isOpenEmbedding_subtypeVal
        isOpenEmbedding_outerWhitneyCollarTubeModel
    exact e.isOpenEmbedding_restrict.comp hg
  agrees p hp := by
    change e (handleToEuc4 (outerHalfPoint p hp).1) = _
    exact hmatch (outerHalfPoint p hp) (outerHalfPoint_mem p hp)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Push a filling disc off the closed outer halves, fixing its boundary.
Each changed point stays in the same enlarged product chart. -/
theorem exists_disc_avoid_outerWhitneyCollarClosedHalves {K_int : Set M} {κ : Type}
    {b : κ → FramedDiskBoundary M K_int} {b_full : κ → FramedDiskBoundary M K}
    (C : ∀ k, OuterWhitneyCollar4D (b k) (b_full k))
    (T : ∀ k, (C k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (D : C(ClosedD2, M))
    (hbdy : Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (⋃ k, (C k).collarMap '' outerCollarClosedHalf)) :
    ∃ E : C(ClosedD2, M),
      Disjoint (Set.range E) (⋃ k, (C k).collarMap '' outerCollarClosedHalf) ∧
      (∀ z : BoundaryS1, E (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ u : ClosedD2, E u = D u ∨
        ∃ k, D u ∈ Set.range (T k).map ∧ E u ∈ Set.range (T k).map) := by
  have hEq : (⋃ k, (T k).map '' outerTubeCore) = ⋃ k, (C k).collarMap '' outerCollarClosedHalf :=
    congrArg (fun A : κ → Set M => ⋃ k, A k) (funext fun k => (T k).image_core)
  rw [← hEq] at hbdy ⊢
  exact Outer.exists_disc_avoid_codim3_circleTubes_4d
    (fun k => (T k).map) (fun k => (T k).isOpenEmbedding) hTpw hTlf D hbdy

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private theorem isDeltaEtaOneConnected_of_disc_moves {A B : Set M} {κ : Type}
    (U : κ → Set M)
    (hsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ A} => r x.1)
      δ_out (chainControlRadius η_fill 3 (by omega)))
    (hmove : ∀ D : C(ClosedD2, M), (∀ u, D u ∉ A) →
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ B) →
      ∃ E : C(ClosedD2, M), (∀ u, E u ∉ A ∪ B) ∧
        (∀ z : BoundaryS1, E (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
        ∀ u : ClosedD2, E u = D u ∨ ∃ k, D u ∈ U k ∧ E u ∈ U k) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ A ∪ B} => r x.1) δ_out η_fill := by
  intro γ hγ
  let γA : C(BoundaryS1, {y : M // y ∉ A}) :=
    ⟨fun z => ⟨(γ z).1, fun h => (γ z).2 (Or.inl h)⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  have hγA : HasControlDiameter (fun x : {y : M // y ∉ A} => r x.1) δ_out (Set.range γA) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hγ (γ x) ⟨x, rfl⟩ (γ y) ⟨y, rfl⟩
  obtain ⟨Dsub, hDbdy, hDsmall⟩ := hfill γA hγA
  let D : C(ClosedD2, M) := ⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩
  have hDγ (z : BoundaryS1) : D (boundaryS1ToD2 z) = (γ z).1 :=
    congrArg Subtype.val (hDbdy z)
  obtain ⟨E, hEavoid, hEbdy, hEmove⟩ := hmove D (fun u => (Dsub u).2)
    fun z hz => (γ z).2 (Or.inr (hDγ z ▸ hz))
  have hstep (u : ClosedD2) :
      dist (r (E u)) (r (D u)) < chainControlRadius η_fill 3 (by omega) (r (E u)) ∧
      dist (r (D u)) (r (E u)) < chainControlRadius η_fill 3 (by omega) (r (D u)) := by
    rcases hEmove u with heq | ⟨k, hDk, hEk⟩
    · rw [heq, dist_self]
      exact ⟨(chainControlRadius η_fill 3 (by omega)).pos _, (chainControlRadius η_fill 3 (by omega)).pos _⟩
    · exact ⟨hsmall k _ hEk _ hDk, hsmall k _ hDk _ hEk⟩
  refine ⟨⟨fun u => ⟨E u, hEavoid u⟩, E.continuous.subtype_mk _⟩,
    fun z => Subtype.ext ((hEbdy z).trans (hDγ z)), ?_⟩
  have hEsmall : HasControlDiameter r η_fill (Set.range E) := by
    refine hasControlDiameter_of_chain (N := 3) (by omega) ?_
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    refine ⟨![E u, D u, D v, E v], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact (hstep u).1
    · exact hDsmall (Dsub u) ⟨u, rfl⟩ (Dsub v) ⟨v, rfl⟩
    · exact (hstep v).2
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  exact hEsmall (E u) ⟨u, rfl⟩ (E v) ⟨v, rfl⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Controlled collar excision when the part of each enlarged tube outside its
closed outer half is disjoint from the existing obstacle. -/
theorem isDeltaEtaOneConnected_compl_outerWhitneyCollarClosedHalves {K_int A : Set M} {κ : Type}
    {b : κ → FramedDiskBoundary M K_int} {b_full : κ → FramedDiskBoundary M K}
    (C : ∀ k, OuterWhitneyCollar4D (b k) (b_full k))
    (T : ∀ k, (C k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (hTshell : ∀ k, Disjoint
      (Set.range (T k).map \ ((C k).collarMap '' outerCollarClosedHalf)) A)
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (T k).map))
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ A} => r x.1)
      δ_out (chainControlRadius η_fill 3 (by omega))) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ A ∪ ⋃ k, (C k).collarMap '' outerCollarClosedHalf} => r x.1)
      δ_out η_fill := by
  refine isDeltaEtaOneConnected_of_disc_moves (fun k => Set.range (T k).map) hTsmall hfill ?_
  intro D hDA hDbdy
  have hbdy : Disjoint (Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z)))
      (⋃ k, (C k).collarMap '' outerCollarClosedHalf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    exact hDbdy z hz
  obtain ⟨E, hEout, hEbdy, hEmove⟩ := exists_disc_avoid_outerWhitneyCollarClosedHalves
    C T hTpw hTlf D hbdy
  refine ⟨E, ?_, hEbdy, hEmove⟩
  intro u
  have hout := Set.disjoint_left.mp hEout (Set.mem_range_self u)
  refine fun h => h.elim (fun hA => ?_) hout
  rcases hEmove u with heq | ⟨k, _, hEk⟩
  · exact hDA u (heq ▸ hA)
  · exact Set.disjoint_left.mp (hTshell k)
      ⟨hEk, fun h => hout (Set.mem_iUnion.mpr ⟨k, h⟩)⟩ hA

private def tubeLevel (R : ℝ) : Set OuterTubeDomain :=
  {p | Outer.q3Gauge p.2.1 ≤ R}

private lemma isCompact_tubeLevel (R : ℝ) (hR : R < 1 + 1 / 64) : IsCompact (tubeLevel R) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace (Outer.Q3Closed R) := isCompact_iff_compactSpace.mp (Outer.isCompact_Q3Closed R)
  let f : BoundaryS1 × Outer.Q3Closed R → OuterTubeDomain :=
    fun p => (p.1, ⟨p.2.1, lt_of_le_of_lt p.2.2 hR⟩)
  have hf : Continuous f :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hEq : tubeLevel R = Set.range f := by
    ext ⟨θ, y⟩
    constructor
    · intro hy
      exact ⟨(θ, ⟨y.1, hy⟩), rfl⟩
    · rintro ⟨⟨θ', y'⟩, heq⟩
      have hy : y'.1 = y.1 := congrArg (fun p : OuterTubeDomain => p.2.1) heq
      show Outer.q3Gauge y.1 ≤ R
      rw [← hy]
      exact y'.2
  rw [hEq]
  exact isCompact_range hf

private def radialFactor (R : ℝ) (y : Euc 3) : ℝ :=
  max R (Outer.q3Gauge y) / Outer.q3Gauge y

private lemma radialFactor_ge_one (R : ℝ) {y : Euc 3} (hy : y ≠ 0) :
    1 ≤ radialFactor R y :=
  (le_div_iff₀ (Outer.q3Gauge_pos_of_ne_zero hy)).mpr (by simp)

private lemma radialFactor_eq_one {R : ℝ} {y : Euc 3} (hy : y ≠ 0)
    (h : R ≤ Outer.q3Gauge y) : radialFactor R y = 1 := by
  unfold radialFactor
  rw [max_eq_right h, div_self (Outer.q3Gauge_pos_of_ne_zero hy).ne']

private lemma q3Gauge_radialFactor (R : ℝ) {y : Euc 3} (hy : y ≠ 0) :
    Outer.q3Gauge (radialFactor R y • y) = max R (Outer.q3Gauge y) := by
  rw [Outer.q3Gauge_smul (zero_le_one.trans (radialFactor_ge_one R hy))]
  exact div_mul_cancel₀ _ (Outer.q3Gauge_pos_of_ne_zero hy).ne'

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Radially push a disc already missing the central circles out of the closed
outer halves. At each angle the radial expansions preserve avoidance of `A`.
The push is supported below the chosen radii `R k`, so the boundary stays fixed. -/
theorem exists_disc_radial_push_off_outerWhitneyCollarClosedHalves
    {K_int A : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K_int}
    {b_full : κ → FramedDiskBoundary M K}
    (C : ∀ k, OuterWhitneyCollar4D (b k) (b_full k))
    (T : ∀ k, (C k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (hRay : ∀ k (p : OuterTubeDomain) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (T k).map p ∉ A → (T k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ A)
    (R : κ → ℝ) (hR : ∀ k, 1 < R k ∧ R k < 1 + 1 / 64)
    (D : C(ClosedD2, M)) (hD : ∀ u, D u ∉ A)
    (hCenter : ∀ k u (p : OuterTubeDomain), D u = (T k).map p → p.2.1 ≠ 0)
    (hbdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ ⋃ k, (T k).map '' tubeLevel (R k)) :
    ∃ E : C(ClosedD2, M),
      (∀ u, E u ∉ A ∪ ⋃ k, (C k).collarMap '' outerCollarClosedHalf) ∧
      (∀ z : BoundaryS1, E (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ u : ClosedD2, E u = D u ∨
        ∃ k, D u ∈ Set.range (T k).map ∧ E u ∈ Set.range (T k).map) := by
  classical
  let U (k : κ) := Set.range (T k).map
  let V (k : κ) := D ⁻¹' U k
  let S := ⋃ k, (T k).map '' tubeLevel (R k)
  have hS : IsClosed S :=
    (hTlf.subset fun k => Set.image_subset_range _ _).isClosed_iUnion fun k =>
      ((isCompact_tubeLevel (R k) (hR k).2).image (T k).isOpenEmbedding.continuous).isClosed
  let e (k : κ) : OuterTubeDomain ≃ₜ U k := (T k).isOpenEmbedding.toHomeomorph
  let coord (k : κ) (u : V k) : OuterTubeDomain := (e k).symm ⟨D u.1, u.2⟩
  have hcoord (k : κ) : Continuous (coord k) :=
    (e k).symm.continuous.comp ((D.continuous.comp continuous_subtype_val).subtype_mk _)
  have hback (k : κ) (u : V k) : (T k).map (coord k u) = D u.1 :=
    congrArg Subtype.val ((e k).apply_symm_apply ⟨D u.1, u.2⟩)
  have hne (k : κ) (u : V k) : (coord k u).2.1 ≠ 0 :=
    hCenter k u.1 (coord k u) (hback k u).symm
  let q (k : κ) (u : V k) : Euc 3 :=
    radialFactor (R k) (coord k u).2.1 • (coord k u).2.1
  have hq (k : κ) (u : V k) : Outer.q3Gauge (q k u) < 1 + 1 / 64 := by
    dsimp only [q]
    rw [q3Gauge_radialFactor _ (hne k u)]
    exact max_lt (hR k).2 (coord k u).2.2
  let pushed (k : κ) (u : V k) : OuterTubeDomain := ((coord k u).1, ⟨q k u, hq k u⟩)
  let g (k : κ) (u : V k) : M := (T k).map (pushed k u)
  have hg (k : κ) : Continuous (g k) := by
    have hy : Continuous (fun u : V k => (coord k u).2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp (hcoord k))
    have hd : Continuous (fun u : V k => Outer.q3Gauge (coord k u).2.1) :=
      Outer.continuous_q3Gauge.comp hy
    have hfac : Continuous (fun u : V k => radialFactor (R k) (coord k u).2.1) :=
      (continuous_const.max hd).div hd fun u => (Outer.q3Gauge_pos_of_ne_zero (hne k u)).ne'
    exact (T k).isOpenEmbedding.continuous.comp
      ((continuous_fst.comp (hcoord k)).prodMk ((hfac.smul hy).subtype_mk _))
  let F (u : ClosedD2) : M := if h : ∃ k, u ∈ V k then g h.choose ⟨u, h.choose_spec⟩ else D u
  have hFchart (k : κ) (u : V k) : F u.1 = g k u := by
    have hex : ∃ l, u.1 ∈ V l := ⟨k, u.2⟩
    have hk : hex.choose = k := by
      by_contra h
      exact Set.disjoint_left.mp (hTpw h) hex.choose_spec u.2
    dsimp only [F]
    rw [dite_eq_left hex]
    have hVeq (x : ClosedD2) : x ∈ V hex.choose ↔ x ∈ V k := by rw [hk]
    have heq : HEq (⟨u.1, hex.choose_spec⟩ : V hex.choose) u :=
      (Subtype.heq_iff_coe_eq hVeq).mpr rfl
    have hs : (⟨hex.choose, ⟨u.1, hex.choose_spec⟩⟩ : Σ l, V l) = ⟨k, u⟩ := Sigma.ext hk heq
    exact congrArg (fun v : Σ l, V l => g v.1 v.2) hs
  have hFfix (u : ClosedD2) (hu : D u ∉ S) : F u = D u := by
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k, hk⟩ := h
      let v : V k := ⟨u, hk⟩
      have hd : R k ≤ Outer.q3Gauge (coord k v).2.1 := by
        by_contra hn
        exact hu (Set.mem_iUnion.mpr ⟨k, coord k v, (lt_of_not_ge hn).le, hback k v⟩)
      have hqv : q k v = (coord k v).2.1 := by
        dsimp only [q]
        rw [radialFactor_eq_one (hne k v) hd, one_smul]
      have heq : pushed k v = coord k v := Prod.ext rfl (Subtype.ext hqv)
      calc
        F u = g k v := hFchart k v
        _ = D u := by
          dsimp only [g]
          rw [heq, hback]
    · exact dite_eq_right h
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k, hk⟩ := h
      have hV : IsOpen (V k) := (T k).isOpenEmbedding.isOpen_range.preimage D.continuous
      have hcont : Continuous ((V k).domRestrict F) := (hg k).congr fun v => (hFchart k v).symm
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont).continuousAt (hV.mem_nhds hk)
    · have hu : D u ∉ S := by
        intro hz
        obtain ⟨k, p, _, hp⟩ := Set.mem_iUnion.mp hz
        exact h ⟨k, p, hp⟩
      apply D.continuous.continuousAt.congr
      exact Filter.mem_of_superset ((hS.isOpen_compl.preimage D.continuous).mem_nhds hu)
        fun v hv => (hFfix v hv).symm
  refine ⟨⟨F, hF⟩, ?_, fun z => hFfix _ (hbdy z), ?_⟩
  · intro u
    have hcore (k : κ) : (T k).map '' outerTubeCore = (C k).collarMap '' outerCollarClosedHalf :=
      (T k).image_core
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k, hk⟩ := h
      let v : V k := ⟨u, hk⟩
      change F u ∉ A ∪ _
      rw [hFchart k v]
      rintro (ha | hc)
      · exact hRay k (coord k v) _ (radialFactor_ge_one _ (hne k v)) (hq k v)
          (by rw [hback]; exact hD u) ha
      · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hc
        rw [← hcore l] at hl
        have hkl : k = l := Classical.byContradiction fun hn =>
          Set.disjoint_left.mp (hTpw hn) ⟨pushed k v, rfl⟩ (Set.image_subset_range _ _ hl)
        subst l
        obtain ⟨p, hp, heq⟩ := hl
        have he : p = pushed k v := (T k).isOpenEmbedding.injective heq
        rw [he] at hp
        have hout : R k ≤ Outer.q3Gauge (q k v) := by
          dsimp only [q]
          rw [q3Gauge_radialFactor _ (hne k v)]
          exact le_max_left _ _
        exact ((hR k).1.trans_le hout).not_ge hp
    · change F u ∉ A ∪ _
      rw [show F u = D u from dite_eq_right h]
      rintro (ha | hc)
      · exact hD u ha
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hc
        rw [← hcore k] at hk
        exact h ⟨k, Set.image_subset_range _ _ hk⟩
  · intro u
    by_cases h : ∃ k, u ∈ V k
    · obtain ⟨k, hk⟩ := h
      right
      refine ⟨k, hk, ?_⟩
      change F u ∈ U k
      rw [hFchart k (⟨u, hk⟩ : V k)]
      exact ⟨pushed k ⟨u, hk⟩, rfl⟩
    · exact Or.inl (dite_eq_right h)

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private theorem choose_tube_radius {K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    {C : OuterWhitneyCollar4D b b_full} (T : C.ClosedHalfTube)
    {B : Set M} (hB : IsClosed B) (havoid : Disjoint B (C.collarMap '' outerCollarClosedHalf)) :
    ∃ R : ℝ, (1 < R ∧ R < 1 + 1 / 64) ∧ Disjoint B (T.map '' tubeLevel R) := by
  let R₀ : ℝ := 1 + 1 / 128
  have hR₀ : 1 < R₀ ∧ R₀ < 1 + 1 / 64 := by norm_num [R₀]
  let X := tubeLevel R₀ ∩ T.map ⁻¹' B
  have hX : IsCompact X :=
    (isCompact_tubeLevel R₀ hR₀.2).inter_right (hB.preimage T.isOpenEmbedding.continuous)
  by_cases hne : X.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hX.exists_isMinOn hne
      (Outer.continuous_q3Gauge.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
    have hgt : 1 < Outer.q3Gauge p.2.1 := by
      by_contra h
      apply Set.disjoint_left.mp havoid hp.2
      rw [← T.image_core]
      exact ⟨p, not_lt.mp h, rfl⟩
    let R := (1 + Outer.q3Gauge p.2.1) / 2
    have hRlt : R < Outer.q3Gauge p.2.1 := by dsimp [R]; linarith
    have hRR : R ≤ R₀ := hRlt.le.trans hp.1
    refine ⟨R, ⟨by dsimp [R]; linarith, hRR.trans_lt hR₀.2⟩, Set.disjoint_left.mpr ?_⟩
    rintro _ hmem ⟨q, hq, rfl⟩
    exact hRlt.not_ge ((hmin (show q ∈ X from ⟨hq.trans hRR, hmem⟩)).trans hq)
  · refine ⟨R₀, hR₀, Set.disjoint_left.mpr ?_⟩
    rintro _ hmem ⟨q, hq, rfl⟩
    exact hne ⟨q, hq, hmem⟩

/-- Two-scale filling in the extended Whitney complement from fillings before collar
excision and product tubes that preserve that complement under radial expansion.
The tube centers lie in the existing obstacle, so the starting fillings miss them. -/
theorem Stage3CleanDualOutput.one_connected_compl_eta
    (S : Stage3CleanDualOutput P δ_3)
    (T : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (T k).map))
    (hTlf : LocallyFinite (fun k => Set.range (T k).map))
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (T k).map))
    (hCenter : ∀ k (p : OuterTubeDomain), p.2.1 = 0 →
      (T k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : OuterTubeDomain) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (T k).map p ∉ stage3WhitneyObstacle P S.F' →
      (T k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ stage3WhitneyObstacle P S.F'} => r x.1)
      δ_out (chainControlRadius η_fill 3 (by omega))) :
    IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S.obstacleWExt} => r x.1) δ_out η_fill := by
  classical
  refine isDeltaEtaOneConnected_of_disc_moves (fun k => Set.range (T k).map) hTsmall hfill ?_
  intro D hD hDbdy
  let B := Set.range (fun z : BoundaryS1 => D (boundaryS1ToD2 z))
  have hB : IsClosed B :=
    (isCompact_range (D.continuous.comp continuous_boundaryS1ToD2)).isClosed
  have havoid (k : S.κ) : Disjoint B ((S.outerCollar k).collarMap '' outerCollarClosedHalf) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ hz
    exact hDbdy z (Set.mem_iUnion.mpr ⟨k, hz⟩)
  choose R hR hRbdy using fun k => choose_tube_radius (T k) hB (havoid k)
  refine exists_disc_radial_push_off_outerWhitneyCollarClosedHalves
    S.outerCollar T hTpw hTlf hRay R hR D hD ?_ ?_
  · intro k u p heq hz
    exact hD u (heq.symm ▸ hCenter k p hz)
  · intro z hz
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact Set.disjoint_left.mp (hRbdy k) (Set.mem_range_self z) hk

private def trivialCapSelfIntersection (f : C(ClosedD2, M)) (hinj : Function.Injective f)
    (A : Set M) : SignedDiscSelfIntersectionTrivial4D r η_fill A f :=
  let h := signedDiscSelfIntersectionTrivial_of_injective (r := r) (δ := η_fill) (K := A) hinj
  { points := h.points
    eq_offdiag_coincidence := h.eq_offdiag_coincidence
    finite := h.finite
    sign := h.sign
    pairInvolution := h.pairInvolution
    involutive := h.involutive
    no_fixed := h.no_fixed
    opposite_sign := h.opposite_sign
    controlled_whitney := h.controlled_whitney }

set_option maxHeartbeats 800000 in
/-- Assemble Proposition 16.1 from the clean dual and Whitney data, chart matching,
and a controlled filling theorem in the extended Whitney complement. The capped
surfaces are constructed near the chosen clean points of the Whitney discs. -/
theorem exists_twoScale_prop16_1_output
    (S : Stage3CleanDualOutput P δ_3)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t)
    (hcharts : S.GluedChartsMatch δ_out)
    (hfill : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S.obstacleWExt} => r x.1) δ_out η_fill)
    (q : S.κ → M)
    (hq : ∀ k, q k ∈ Set.range (S.whitney k).core)
    (hq_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core) :
    Nonempty (TwoScaleProp16_1Output P δ_out η_fill) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hq_avoid (k : S.κ) : q k ∉ stage3WhitneyObstacle P S.F' :=
    Set.disjoint_left.mp (S.whitney k).disjoint_K ((S.whitney k).range_core_subset (hq k))
  have hq_lf : LocallyFinite (fun k => ({q k} : Set M)) :=
    S.whitney_lf.subset fun k => Set.singleton_subset_iff.mpr ((S.whitney k).range_core_subset (hq k))
  have hq_pw : Pairwise (Disjoint on fun k => ({q k} : Set M)) := fun i j hij =>
    Set.disjoint_singleton.mpr fun eq => hq_clean i j hij (eq ▸ hq j)
  obtain ⟨N, _, hqN, _, hN_pw, hN_lf, _⟩ :=
    exists_disjoint_controlled_compact_nbhds (r := r) (ε := δ_out)
      P.continuous_r P.proper_r S.isClosed_obstacleW
      (fun _ => isCompact_singleton) (fun k => Set.disjoint_singleton_left.mpr (hq_avoid k))
      hq_pw hq_lf
      (fun k x hx y hy => by
        rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy, dist_self]
        exact (chainControlRadius δ_out 3 (by omega)).pos (r (q k)))
  have hOther_closed (k : S.κ) :
      IsClosed (⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core) :=
    ((S.whitney_lf.comp_injective Subtype.val_injective).subset
      fun l => (S.whitney l.1).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (S.whitney l.1).core.continuous).isClosed
  let U (k : S.κ) := interior (N k) \ ⋃ l : {l : S.κ // l ≠ k}, Set.range (S.whitney l.1).core
  have hqU (k : S.κ) : q k ∈ U k := by
    refine ⟨hqN k (Set.mem_singleton _), ?_⟩
    rintro h
    obtain ⟨⟨l, hl⟩, hmem⟩ := Set.mem_iUnion.mp h
    exact hq_clean k l hl.symm hmem
  have hclifford (k : S.κ) :=
    exists_shifted_genus1_clifford_cappedSurface_at_point P.continuous_r δ_out
      S.isClosed_obstacleW (isOpen_interior.sdiff (hOther_closed k)) (hqU k) (hq_avoid k)
  choose bSigma T hgenus hhit hTU hsmall hinjA hinjB hdisjAB using hclifford
  have hTN (k : S.κ) : (T k).carrier ⊆ N k :=
    (hTU k).trans (Set.sdiff_subset.trans interior_subset)
  have hbody (k : S.κ) : (T k).body.thickening ⊆ (T k).carrier :=
    Set.subset_union_left.trans Set.subset_union_left
  have hcap (k : S.κ) (j : Fin (T k).body.genus ⊕ Fin (T k).body.genus) :
      Set.range ⇑(Sum.elim (fun a => ((T k).capA a).core)
        (fun a => ((T k).capB a).core) j) ⊆ N k := by
    refine Set.Subset.trans ?_ (hTN k)
    rcases j with j | j
    · exact ((T k).capA j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capA a).framing) j).trans
          (Set.subset_union_right.trans Set.subset_union_left))
    · exact ((T k).capB j).range_core_subset.trans
        ((Set.subset_iUnion (fun a => Set.range ((T k).capB a).framing) j).trans
          Set.subset_union_right)
  refine ⟨{
    disc' := S.F'
    disc'_small := fun i => hasControlDiameter_mono_radius hscale (S.F'_small i)
    disc'_lf := S.FG'_lf.subset fun _ => Set.subset_union_left
    framing_open_on_interior := S.framing_open_on_interior
    dual' := S.G'
    dual'_small := fun i => hasControlDiameter_mono_radius hscale (S.G'_small i)
    geom_dual_diag := S.geom_dual_diag
    geom_dual_diag_unique := S.geom_dual_diag_unique
    geom_dual_off_diag := S.geom_dual_off_diag
    κ := S.κ
    b_W := S.b_W
    b_W_pw := S.b_W_pw
    whitney := S.whitney
    whitney_small := fun k => hasControlDiameter_mono_radius hscale (S.whitney_small k)
    whitney_lf := S.whitney_lf
    whitney_bij_fderiv := S.whitney_bij_fderiv
    whitney_dp_open := S.whitney_dp_open
    whitney_finite_dp := S.whitney_finite_dp
    b_Sigma := bSigma
    transverseCapSurf := T
    transverse_pos_genus := fun k => (hgenus k).ge
    transverseCapSurf_small := hsmall
    transverseCapSurf_lf := hN_lf.subset hTN
    transverseBody_pw := fun i j hij => (hN_pw hij).mono
      ((hbody i).trans (hTN i)) ((hbody j).trans (hTN j))
    transverse_hit := fun k => ⟨q k, hhit k, hq k⟩
    transverse_off_diag := ?_
    caps_alg_trivial_distinct := ?_
    caps_self_trivial := ?_
    b_W_K := S.b_W_K
    outerCollar := S.outerCollar
    outerCollar_small := fun k => hasControlDiameter_mono_radius hscale (S.outerCollar_small k)
    outerCollar_lf := S.outerCollar_lf
    outerCollar_pw := S.outerCollar_pw
    outerCollar_avoid_bdy := S.outerCollar_avoid_bdy
    one_connected_compl_eta := hfill
    collar_extension_of_flat_interior := fun ε hle W _ =>
      S.collar_extension_of_flat_interior hscale hcharts ε hle W }⟩
  · intro k l hkl
    exact Set.disjoint_left.mpr fun x hx hy =>
      (hTU k (hbody k ((T k).body.coreSurface_subset hx))).2
        (Set.mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hy⟩)
  · intro k l j j' hne
    by_cases hkl : k = l
    · subst l
      have hj : j ≠ j' := fun eq => hne (congrArg (Sigma.mk k) eq)
      have hfin (a b : Fin (T k).body.genus) : a = b := by
        apply Fin.ext
        have ha := a.isLt
        have hb := b.isLt
        have hg := hgenus k
        omega
      rcases j with a | a <;> rcases j' with b | b
      · exact (hj (congrArg Sum.inl (hfin a b))).elim
      · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k a b)⟩
      · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint (hdisjAB k b a).symm⟩
      · exact (hj (congrArg Sum.inr (hfin a b))).elim
    · exact ⟨signedDeltaAlgebraicallyTrivial_of_disjoint
        ((hN_pw hkl).mono (hcap k j) (hcap l j'))⟩
  · intro k j
    rcases j with a | a
    · exact ⟨trivialCapSelfIntersection _ (hinjA k a) _⟩
    · exact ⟨trivialCapSelfIntersection _ (hinjB k a) _⟩

#print axioms Stage3CleanDualOutput.framing_open_on_interior
#print axioms Stage3CleanDualOutput.collar_extension_of_flat_interior
#print axioms Stage3CleanDualOutput.isClosed_obstacleW
#print axioms Stage3CleanDualOutput.isClosed_obstacleWExt
#print axioms Stage3CleanDualOutput.one_connected_compl_cores
#print axioms isOpenEmbedding_outerWhitneyCollarTubeModel
#print axioms OuterWhitneyCollar4D.ClosedHalfTube.ofEuclideanChart
#print axioms exists_disc_avoid_outerWhitneyCollarClosedHalves
#print axioms isDeltaEtaOneConnected_compl_outerWhitneyCollarClosedHalves
#print axioms exists_disc_radial_push_off_outerWhitneyCollarClosedHalves
#print axioms Stage3CleanDualOutput.one_connected_compl_eta
#print axioms exists_twoScale_prop16_1_output

end Poincare4DModern.Core
