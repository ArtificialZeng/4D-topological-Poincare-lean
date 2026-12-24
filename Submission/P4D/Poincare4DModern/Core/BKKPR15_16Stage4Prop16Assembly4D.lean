import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyDiscGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4–5 assembly lemmas

The local Stage 3 Whitney move has a patch-level conclusion. Its output can be
packaged independently of the global iteration that must produce the clean
disc and dual-sphere families. The collar lemma below handles the geometric
part of the flat interior extension, including the cross-index conditions.
-/

namespace Poincare4DModern.Core

open Set Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private abbrev stage3PatchCore {M : Type} (f : Euc4 → M) (p : Euc 2) : M :=
  f (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])

private abbrev stage3PatchDomain (t s : ℝ) : Set (Euc 2) :=
  {p | |p 0| ≤ t ∧ |p 1| ≤ s}

/-- Witness fields and conclusions of the local two-scale Whitney move on a framed patch.
The collar formula unfolds the rescaled radial clamp at radius `3 / 2`. -/
structure Stage3TwoScalePatchOutput
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (Φ_col f_B : Euc4 → M)
    (K_disj img_sub : Set M) (r_top0 t_00 s_00 : ℝ)
    {N_ext : ℕ} (extSurf : Fin N_ext → Euc 2 → M) (extDom : Fin N_ext → Set (Euc 2)) where
  t_0 : ℝ
  s_0 : ℝ
  η : ℝ
  U_P : Set (Euc 2)
  U_col : Set (Euc 2)
  f_moved : Euc4 → M
  t_pos : 0 < t_0
  t_le : t_0 ≤ t_00
  s_gt : 1 < s_0
  s_le : s_0 ≤ s_00
  η_pos : 0 < η
  η_le : η ≤ 1
  patch_open : IsOpen U_P
  patch_subset : stage3PatchDomain t_0 s_0 ⊆ U_P
  collar_open : IsOpen U_col
  boundary_subset :
    {p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col
  smooth :
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}
  bijective_fderiv : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)
  collar_eq : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
    f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      η • ((3 / 2 : ℝ) • smoothClamp2DUnit ((3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z).2))))
  image_subset : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ img_sub
  core_avoids : ∀ p ∈ stage3PatchDomain t_0 s_0, stage3PatchCore f_moved p ∉ K_disj
  pair_cancelled : ∃ r_F_cancel > 0, r_F_cancel ≤ r_top0 ∧
    ∀ p ∈ stage3PatchDomain t_0 s_0, ∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 →
      |q 1| ≤ r_F_cancel / 8 → stage3PatchCore f_moved p ≠ Φ_col (parabSheetF q)
  external_balanced : ∀ j : Fin N_ext,
    IsAlgebraicallyBalanced
      {py : Euc 2 × Euc 2 | py.1 ∈ stage3PatchDomain t_0 s_0 ∧ py.2 ∈ extDom j ∧
        stage3PatchCore f_moved py.1 = extSurf j py.2}
      (fun py => manifoldTransverseSign4D orient (stage3PatchCore f_moved) (extSurf j) py.1 py.2)
  self_balanced :
    IsAlgebraicallyBalanced
      {pq : Euc 2 × Euc 2 | pq.1 ∈ stage3PatchDomain t_0 s_0 ∧ pq.2 ∈ stage3PatchDomain t_0 s_0 ∧
        pq.1 ≠ pq.2 ∧ stage3PatchCore f_moved pq.1 = stage3PatchCore f_moved pq.2}
      (fun pq => manifoldTransverseSign4D orient (stage3PatchCore f_moved) (stage3PatchCore f_moved) pq.1 pq.2)
  no_self_triple :
    ∀ p₁ ∈ stage3PatchDomain t_0 s_0, ∀ p₂ ∈ stage3PatchDomain t_0 s_0, ∀ p₃ ∈ stage3PatchDomain t_0 s_0,
      p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      stage3PatchCore f_moved p₁ = stage3PatchCore f_moved p₂ →
      stage3PatchCore f_moved p₁ ≠ stage3PatchCore f_moved p₃
  no_self_external_triple :
    ∀ p₁ ∈ stage3PatchDomain t_0 s_0, ∀ p₂ ∈ stage3PatchDomain t_0 s_0,
      p₁ ≠ p₂ → stage3PatchCore f_moved p₁ = stage3PatchCore f_moved p₂ →
      ∀ j, ∀ y ∈ extDom j, stage3PatchCore f_moved p₁ ≠ extSurf j y
  no_external_triple :
    ∀ p ∈ stage3PatchDomain t_0 s_0, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂,
      (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → stage3PatchCore f_moved p = extSurf j₁ y₁ →
      stage3PatchCore f_moved p ≠ extSurf j₂ y₂

/-- The existential conclusion of the local Stage 3 move, with the clamp unfolded,
can be used directly to construct the patch record. -/
theorem Stage3TwoScalePatchOutput.nonempty_iff
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (Φ_col f_B : Euc4 → M)
    (K_disj img_sub : Set M) (r_top0 t_00 s_00 : ℝ)
    {N_ext : ℕ} (extSurf : Fin N_ext → Euc 2 → M) (extDom : Fin N_ext → Set (Euc 2)) :
    Nonempty (Stage3TwoScalePatchOutput orient Φ_col f_B K_disj img_sub r_top0 t_00 s_00 extSurf extDom) ↔
    ∃ (t_0 s_0 η : ℝ) (U_P U_col : Set (Euc 2)) (f_moved : Euc4 → M),
      0 < t_0 ∧ t_0 ≤ t_00 ∧ 1 < s_0 ∧ s_0 ≤ s_00 ∧ 0 < η ∧ η ≤ 1 ∧
      IsOpen U_P ∧ ({p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P) ∧
      IsOpen U_col ∧
      ({p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
        f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • ((3 / 2 : ℝ) • smoothClamp2DUnit ((3 / 2 : ℝ)⁻¹ • (euc4ToEuc2Prod z).2))))) ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → f_moved z ∈ img_sub) ∧
      let f_core : Euc 2 → M := fun p => f_moved (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0])
      let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
      (∀ p ∈ P_G, f_core p ∉ K_disj) ∧
      (∃ r_F_cancel > 0, r_F_cancel ≤ r_top0 ∧
        ∀ p ∈ P_G, ∀ q : Euc 2, |q 0| ≤ 1 + r_F_cancel / 8 → |q 1| ≤ r_F_cancel / 8 →
          f_core p ≠ Φ_col (parabSheetF q)) ∧
      (∀ j : Fin N_ext,
        IsAlgebraicallyBalanced {py : Euc 2 × Euc 2 | py.1 ∈ P_G ∧ py.2 ∈ extDom j ∧ f_core py.1 = extSurf j py.2}
          (fun py => manifoldTransverseSign4D orient f_core (extSurf j) py.1 py.2)) ∧
      IsAlgebraicallyBalanced {pq : Euc 2 × Euc 2 | pq.1 ∈ P_G ∧ pq.2 ∈ P_G ∧ pq.1 ≠ pq.2 ∧ f_core pq.1 = f_core pq.2}
        (fun pq => manifoldTransverseSign4D orient f_core f_core pq.1 pq.2) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, ∀ p₃ ∈ P_G, p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
        f_core p₁ = f_core p₂ → f_core p₁ ≠ f_core p₃) ∧
      (∀ p₁ ∈ P_G, ∀ p₂ ∈ P_G, p₁ ≠ p₂ → f_core p₁ = f_core p₂ →
        ∀ j, ∀ y ∈ extDom j, f_core p₁ ≠ extSurf j y) ∧
      (∀ p ∈ P_G, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂, (j₁ ≠ j₂ ∨ y₁ ≠ y₂) →
        f_core p = extSurf j₁ y₁ → f_core p ≠ extSurf j₂ y₂) := by
  constructor
  · rintro ⟨W⟩
    exact ⟨W.t_0, W.s_0, W.η, W.U_P, W.U_col, W.f_moved, W.t_pos, W.t_le, W.s_gt, W.s_le,
      W.η_pos, W.η_le, W.patch_open, W.patch_subset, W.collar_open, W.boundary_subset,
      W.smooth, W.bijective_fderiv, W.collar_eq, W.image_subset, W.core_avoids, W.pair_cancelled,
      W.external_balanced, W.self_balanced, W.no_self_triple, W.no_self_external_triple, W.no_external_triple⟩
  · rintro ⟨t, s, η, U, V, f, ht, ht', hs, hs', hη, hη', hU, hU', hV, hV', hsm, hbij,
      hcol, himg, havoids, hcancel, hext, hself, hselftriple, hmixedtriple, hexttriple⟩
    exact ⟨⟨t, s, η, U, V, f, ht, ht', hs, hs', hη, hη', hU, hU', hV, hV', hsm, hbij,
      hcol, himg, havoids, hcancel, hext, hself, hselftriple, hmixedtriple, hexttriple⟩⟩

set_option maxHeartbeats 600000 in
/-- Glue the flat interiors to the outer collars with simultaneous disjointness,
local finiteness, control, and avoidance of the original disc boundaries. -/
theorem exists_glued_twoScale_whitney_collars
    {M : Type} [MetricSpace M] {ι κ : Type} {r : M → HalfLine} {K : Set M}
    {K_int : Set M} {b_W : κ → FramedDiskBoundary M K_int}
    (boundary : ι → FramedDiskBoundary M K)
    (hboundary : (⋃ i, Set.range (boundary i).map) ⊆ K_int)
    {b_W_K : κ → FramedDiskBoundary M K}
    (C : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k))
    (W_int : ∀ k, FlatFramedDiskEmbedding (b_W k))
    (ε_W : ControlRadius)
    (hC_small : ∀ k, HasControlDiameter r (chainControlRadius ε_W 3 (by omega)) (Set.range (C k).collarMap))
    (hW_small : ∀ k, HasControlDiameter r (chainControlRadius ε_W 3 (by omega)) (Set.range (W_int k).map))
    (hC_lf : LocallyFinite (fun k => Set.range (C k).collarMap))
    (hW_lf : LocallyFinite (fun k => Set.range (W_int k).map))
    (hC_pw : Pairwise (fun k l => Disjoint (Set.range (C k).collarMap) (Set.range (C l).collarMap)))
    (hW_pw : Pairwise (fun k l => Disjoint (Set.range (W_int k).map) (Set.range (W_int l).map)))
    (hC_avoid : ∀ k i, Disjoint (Set.range (C k).collarMap) (Set.range (boundary i).map))
    (hOuter : ∀ k l, Disjoint ((C l).collarMap '' outerCollarOuterHalf) (Set.range (W_int k).map))
    (hInner : ∀ k, (C k).collarMap '' outerCollarInnerOpen ⊆ (W_int k).map '' handleInterior) :
    ∃ W_full : ∀ k, FlatFramedDiskEmbedding (b_W_K k),
      (∀ k, W_full k = (W_int k).glueOuterCollar (C k) (hOuter k k) (hInner k)) ∧
      Pairwise (fun k l => Disjoint (Set.range (W_full k).map) (Set.range (W_full l).map)) ∧
      LocallyFinite (fun k => Set.range (W_full k).map) ∧
      (∀ k, HasControlDiameter r ε_W (Set.range (W_full k).map)) ∧
      (∀ k i, Disjoint (Set.range (W_full k).map) (Set.range (boundary i).map)) := by
  classical
  let W_full (k : κ) := (W_int k).glueOuterCollar (C k) (hOuter k k) (hInner k)
  have hRangeOuter (k : κ) :
      Set.range (W_full k).map ⊆ Set.range (W_int k).map ∪ (C k).collarMap '' outerCollarOuterHalf := by
    rintro x ⟨p, rfl⟩
    dsimp only [W_full, FlatFramedDiskEmbedding.glueOuterCollar]
    by_cases hp : ‖(p.1 : Euc 2)‖ ≤ 1 / 2
    · rw [dite_eq_left hp]
      exact Or.inl ⟨_, rfl⟩
    · rw [dite_eq_right hp]
      have hlt : (1 / 2 : ℝ) < ‖(p.1 : Euc 2)‖ := lt_of_not_ge hp
      let q : outerCollarAnnulus := ⟨p, (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hlt.le⟩
      exact Or.inr ⟨q, hlt, rfl⟩
  have hRange (k : κ) :
      Set.range (W_full k).map ⊆ Set.range (W_int k).map ∪ Set.range (C k).collarMap :=
    FlatFramedDiskEmbedding.glueOuterCollar_range_subset (W_int k) (C k) (hOuter k k) (hInner k)
  refine ⟨W_full, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro k l hkl
    refine (Disjoint.union_left (Disjoint.union_right (hW_pw hkl) (hOuter k l).symm)
      (Disjoint.union_right (hOuter l k)
        ((hC_pw hkl).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)))).mono
      (hRangeOuter k) (hRangeOuter l)
  · intro x
    obtain ⟨U, hU, hUfin⟩ := hW_lf x
    obtain ⟨V, hV, hVfin⟩ := hC_lf x
    refine ⟨U ∩ V, inter_mem hU hV, (hUfin.union hVfin).subset ?_⟩
    rintro k ⟨y, hyW, hyU, hyV⟩
    rcases hRange k hyW with hyInt | hyCol
    · exact Or.inl ⟨y, hyInt, hyU⟩
    · exact Or.inr ⟨y, hyCol, hyV⟩
  · intro k
    have hSmall : HasControlDiameter r ε_W (Set.range (W_int k).map ∪ ⋃ _ : Unit, Set.range (C k).collarMap) :=
      hasControlDiameter_star_union (hW_small k) (fun _ => hC_small k)
        (fun _ => FlatFramedDiskEmbedding.glueOuterCollar_seam_nonempty (W_int k) (C k))
    have hSmall' : HasControlDiameter r ε_W (Set.range (W_int k).map ∪ Set.range (C k).collarMap) := by
      simpa only [Set.iUnion_const] using hSmall
    exact hSmall'.mono (hRange k)
  · intro k i
    exact (Disjoint.union_left
      ((W_int k).disjoint_obstacle.mono_right (Set.subset_iUnion (fun j => Set.range (boundary j).map) i |>.trans hboundary))
      (hC_avoid k i)).mono_left (hRange k)


private theorem outerCollar_seam_disjoint_outerHalf
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b b_full) :
    Disjoint (Set.range b.map) (C.collarMap '' outerCollarOuterHalf) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq, heq⟩
  have hp : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hseam_norm : ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ = 1 / 2 := by
    rw [norm_smul, hp]
    norm_num
  have hnorm := congrArg (fun a : outerCollarAnnulus => ‖(a.1.1 : Euc 2)‖)
    (C.isEmbedding.injective (heq.trans (C.seam_eq p).symm))
  change ‖(q.1.1 : Euc 2)‖ = ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ at hnorm
  change (1 / 2 : ℝ) < ‖(q.1.1 : Euc 2)‖ at hq
  rw [hnorm, hseam_norm] at hq
  exact (lt_irrefl _ hq)

set_option maxHeartbeats 600000 in
/-- Construct the controlled neighborhoods from a small grope and sphere carrier.
The grope may meet its own closed outer half along the attaching region. -/
theorem exists_twoScale_grope_neighborhoods
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
    (hSmall : ∀ k, HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      ((G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing))
    (hOwn : ∀ k, Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf))
    (hCross : ∀ k l, k ≠ l →
      Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing)
        (Set.range (OG.outerCollar l).collarMap)) :
    ∃ N₀ : OG.κ → Set M,
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  let A (k : OG.κ) := (G_W k).toEmbeddedCappedGrope4D.carrier ∪ Set.range (S_W k).framing
  let Foreign (k : OG.κ) := ⋃ l : {l : OG.κ // k ≠ l}, Set.range (OG.outerCollar l.1).collarMap
  let ClosedHalf (k : OG.κ) := (OG.outerCollar k).collarMap '' outerCollarClosedHalf
  have hSphere (k : OG.κ) : Disjoint (Set.range (S_W k).framing) OG.obstacleWExt :=
    (S_W k).disjoint_K
  have hK (k : OG.κ) : IsClosed (OG.obstacleW ∪ Foreign k) :=
    OG.isClosed_obstacleW.union
      ((OG.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        (fun l => (isCompact_range (OG.outerCollar l.1).isEmbedding.continuous).isClosed))
  have hA (k : OG.κ) : Disjoint (A k) (OG.obstacleW ∪ Foreign k) :=
    Disjoint.union_right
      (Disjoint.union_left (G_W k).toEmbeddedCappedGrope4D.disjoint_K
        ((hSphere k).mono_right Set.subset_union_left))
      (disjoint_iUnion_right.mpr fun l => hCross k l.1 l.2)
  have hExists (k : OG.κ) :
      ∃ U : Set M, A k ⊆ interior U ∧ Disjoint U (OG.obstacleW ∪ Foreign k) ∧
        HasControlDiameter r (gropeHeightRaisingRadius δ_out) U := by
    obtain ⟨U, _, hAU, hUavoid, _, _, hUsmall⟩ :=
      exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r (hK k)
        (A := fun _ : Unit => A k)
        (fun _ => (G_W k).toEmbeddedCappedGrope4D.isCompact_carrier.union
          (isCompact_range (S_W k).framing.continuous))
        (fun _ => hA k) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
        (locallyFinite_of_finite _) (fun _ => hSmall k)
    exact ⟨U (), hAU (), hUavoid (), hUsmall ()⟩
  choose U hAU hUavoid hUsmall using hExists
  let V (k : OG.κ) := interior (U k) \ ClosedHalf k
  let N₀ (k : OG.κ) := V k ∪ Set.range (OG.b_W k).map
  have hNsub (k : OG.κ) : N₀ k ⊆ U k := by
    refine union_subset (Set.sdiff_subset.trans interior_subset) ?_
    exact (G_W k).toEmbeddedCappedGrope4D.bdry_subset_carrier.trans
      (Set.subset_union_left.trans ((hAU k).trans interior_subset))
  have hVint (k : OG.κ) : V k ⊆ interior (N₀ k) :=
    interior_maximal Set.subset_union_left
      (isOpen_interior.sdiff
        (isCompact_outerCollarClosedHalf.image (OG.outerCollar k).isEmbedding.continuous).isClosed)
  have hForeign (k l : OG.κ) (hkl : k ≠ l) :
      Disjoint (N₀ k) (Set.range (OG.outerCollar l).collarMap) :=
    (hUavoid k).mono (hNsub k)
      ((Set.subset_iUnion (fun j : {j : OG.κ // k ≠ j} => Set.range (OG.outerCollar j.1).collarMap)
        ⟨l, hkl⟩).trans Set.subset_union_right)
  refine ⟨N₀, fun k => (hUavoid k).mono (hNsub k) Set.subset_union_left,
    fun k => (hUsmall k).mono (hNsub k), ?_, ?_, ?_, ?_, hForeign⟩
  · intro k x hx
    by_cases hb : x ∈ Set.range (OG.b_W k).map
    · exact Or.inr hb
    · exact Or.inl ⟨hAU k (Or.inl hx), fun hh => Set.disjoint_left.mp (hOwn k) ⟨hx, hb⟩ hh⟩
  · intro k x hx
    exact hVint k ⟨hAU k (Or.inl hx.1), fun hh => Set.disjoint_left.mp (hOwn k) hx hh⟩
  · intro k x hx
    refine hVint k ⟨hAU k (Or.inr hx), fun hh => Set.disjoint_left.mp (hSphere k) hx ?_⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, hh⟩)
  · intro k l
    by_cases hkl : k = l
    · subst l
      refine Disjoint.union_left ?_ (outerCollar_seam_disjoint_outerHalf (OG.outerCollar k))
      rw [Set.disjoint_left]
      rintro x hx ⟨p, hp, rfl⟩
      change (1 / 2 : ℝ) < ‖(p.1.1 : Euc 2)‖ at hp
      have hp' : p ∈ outerCollarClosedHalf := hp.le
      exact hx.2 ⟨p, hp', rfl⟩
    · exact (hForeign k l hkl).mono_right (Set.image_subset_range _ _)

#print axioms Stage3TwoScalePatchOutput.nonempty_iff
#print axioms exists_glued_twoScale_whitney_collars
#print axioms exists_twoScale_grope_neighborhoods

end Poincare4DModern.Core
