import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_02A1_AmbientDiffeo4D

/-!
# Swarm V5 Seal (Part 2A2) — Pre-Perturbed `W_GG` Family Avoiding All `G–G` Double Points

Constructs `SwarmV5WGGData B` (`swarmV5_exists_WGG`) by applying locally finite disjoint ambient
point-slide diffeomorphisms around the discrete set `swarmV5GGDoublePoints A` of all `G–G` double
points (including self-intersections of every `A.G i`) and thinning the interior normal fiber:
- `Set.range (W_GG l).framing ⊆ Set.range (B.S3.S.whitney l).framing` (ZERO diameter loss!),
- verbatim agreement on `{7/16 ≤ ‖p.1‖}` and every `B.slipChart m.imgBall`,
- preserves full `CrossGeneric_v4` (`bij`, `dp_open`, `finite_dp`, `transverse`, `no_triple`),
- globally avoids ALL `G–G` double points (`disj_GG`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section WGGConstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Set of all `G–G` double points (distinct `i ≠ j` AND self-intersections `i = j, u₁ ≠ u₂`). -/
def swarmV5GGDoublePoints
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) : Set M :=
  {p : M | ∃ (i j : ι) (u₁ u₂ : SphereS2), (i, u₁) ≠ (j, u₂) ∧
    (A.G i).core u₁ = p ∧ (A.G j).core u₂ = p}

/-- Packaged pre-perturbed Whitney disc family `W_GG` avoiding all `G–G` double points with ZERO
control-diameter loss and verbatim agreement on `{7/16 ≤ ‖p.1‖}` and every `B.slipChart m.imgBall`. -/
structure SwarmV5WGGData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) where
  W : ∀ l : B.S3.S.κ, CInfFramedDisc (B.S3.S.b_W l)
  framing_sub : ∀ l, Set.range (W l).framing ⊆ Set.range (B.S3.S.whitney l).framing
  fine_small : ∀ l, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
    (Set.range (W l).framing)
  lf : LocallyFinite (fun l => Set.range (W l).framing)
  bij : ∀ l, SwarmW04EDiscBij (W l)
  band_eq : ∀ l (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (W l).framing p = (B.S3.S.whitney l).framing p
  slip_core_eq : ∀ l m (x : ClosedD2),
    ((W l).core x ∈ (B.slipChart m).chart.imgBall ∨ (B.S3.S.whitney l).core x ∈ (B.slipChart m).chart.imgBall) →
    (W l).core x = (B.S3.S.whitney l).core x
  slip_ev_eq : ∀ l m (x : ClosedD2), x.1 ∈ OpenD2 → (W l).core x ∈ (B.slipChart m).chart.imgBall →
    discCoreMap4D (W l) =ᶠ[𝓝 x.1] discCoreMap4D (B.S3.S.whitney l)
  dp_open : ∀ l (x y : ClosedD2), x ≠ y → (W l).core x = (W l).core y →
    x.1 ∈ OpenD2 ∧ y.1 ∈ OpenD2
  finite_dp : ∀ l, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (W l).core p.1 = (W l).core p.2}.Finite
  transverse : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W k)) (discCoreMap4D (W l)) x.1 y.1
  no_triple : ∀ k l m (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W k).core x = (W l).core y → (W k).core x ≠ (W m).core z
  disj_GG : ∀ l (x : ClosedD2), (W l).core x ∉ swarmV5GGDoublePoints A

omit [SecondCountableTopology M] in
private lemma swarmV5_disc_core_mem_interior_framing
    {Obs : Set M} {b : FramedDiskBoundary M Obs}
    (D : CInfFramedDisc b) (hbij : SwarmW04EDiscBij D)
    {x : ClosedD2} (hx : ‖(x : Euc 2)‖ < 1) :
    D.core x ∈ interior (Set.range D.framing) := by
  let p₀ : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := handleToEuc4 p₀
  let e := chartAt Euc4 (D.extMap z₀)
  have hcd : ContDiffAt ℝ ∞ (e ∘ D.extMap) z₀ :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)).comp z₀ D.contMDiff_extMap.contMDiffAt)
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap (hbij p₀)).toContinuousLinearEquiv
  have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ D.extMap) z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hfd : HasFDerivAt (e ∘ D.extMap) (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hLeq]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd.toOpenPartialHomeomorph (e ∘ D.extMap) hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let W_dom : Set Euc4 :=
    ph.source ∩ {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1} ∩ D.extMap ⁻¹' e.source
  have hW_open : IsOpen W_dom :=
    (ph.open_source.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))).inter
      (e.open_source.preimage D.contMDiff_extMap.continuous)
  have hz₀_W : z₀ ∈ W_dom := ⟨⟨hz₀_src,
    by simpa [z₀, p₀, handleToEuc4, euc4FstCLM] using hx,
    by simp [z₀, p₀, handleToEuc4, euc4SndCLM]⟩, mem_chart_source Euc4 _⟩
  have hImg_open : IsOpen (ph '' W_dom) :=
    ph.isOpen_image_iff_of_subset_source (fun _ h => h.1.1) |>.mpr hW_open
  have hImg_tgt : ph '' W_dom ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hcd.toOpenPartialHomeomorph_coe hfd (by simp)]; exact e.map_source hz.2
  have hU_open : IsOpen (e.symm '' (ph '' W_dom)) :=
    (e.symm.isOpen_image_iff_of_subset_source (by simpa using hImg_tgt)).mpr hImg_open
  refine mem_interior.mpr ⟨e.symm '' (ph '' W_dom), ?_, hU_open, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hcd.toOpenPartialHomeomorph_coe hfd (by simp)]
    simp only [Function.comp_apply, e.left_inv hz.2]
    let p : StandardHandle :=
      (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.2.1.le⟩,
       ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.1.2.2.le⟩)
    refine ⟨p, ?_⟩
    rw [← D.extMap_eq p]
    congr 1; ext i; fin_cases i <;> rfl
  · refine ⟨ph z₀, ⟨z₀, hz₀_W, rfl⟩, ?_⟩
    rw [hcd.toOpenPartialHomeomorph_coe hfd (by simp)]
    simp only [Function.comp_apply, e.left_inv (mem_chart_source Euc4 _)]
    exact D.extMap_eq p₀

set_option maxHeartbeats 1200000 in
/-- **Unconditional Existence of `W_GG`** via locally finite disjoint ambient point-slide diffeomorphisms. -/
theorem swarmV5_exists_WGG
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) :
    Nonempty (SwarmV5WGGData B) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hκ_cnt : Countable B.S3.S.κ :=
    swarmW09B_countable_of_locallyFinite_nonempty B.S3.S.whitney_lf fun l =>
      ⟨(B.S3.S.whitney l).core ⟨0, mem_closedBall_self zero_le_one⟩,
        (B.S3.S.whitney l).range_core_subset ⟨_, rfl⟩⟩
  have hSne_fin : ∀ (i j : ι), i ≠ j →
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite := fun i j hij =>
    (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j)
      (fun y₁ y₂ hEq => by rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h])
      zero_lt_one).1
  have hSself_fin : ∀ i : ι,
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite := fun i =>
    (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i)
      (fun y₁ y₂ hne hEq => by rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h])
      zero_lt_one).1
  have hZGG_fin_inter : ∀ m₀ : M, ∃ V ∈ 𝓝 m₀, (swarmV5GGDoublePoints A ∩ V).Finite := by
    intro m₀
    obtain ⟨V, hV, hfin⟩ := (A.FG_lf.subset fun i => (A.G i).range_core_subset.trans Set.subset_union_right) m₀
    refine ⟨V, hV, ?_⟩
    let F : Set ι := {i | (Set.range (A.G i).core ∩ V).Nonempty}
    have hsub : swarmV5GGDoublePoints A ∩ V ⊆
        ⋃ i ∈ F, ⋃ j ∈ F,
          if hij : i = j then
            (fun pq : SphereS2 × SphereS2 => (A.G i).core pq.1) ''
              {pq : SphereS2 × SphereS2 | pq.1 ≠ pq.2 ∧ (A.G i).core pq.1 = (A.G i).core pq.2}
          else
            (fun pq : SphereS2 × SphereS2 => (A.G i).core pq.1) ''
              {pq : SphereS2 × SphereS2 | (A.G i).core pq.1 = (A.G j).core pq.2} := by
      rintro p ⟨⟨i, j, u₁, u₂, hne, h1, h2⟩, hpV⟩
      have hiF : i ∈ F := ⟨p, ⟨u₁, h1⟩, hpV⟩
      have hjF : j ∈ F := ⟨p, ⟨u₂, h2⟩, hpV⟩
      refine Set.mem_iUnion₂.mpr ⟨i, hiF, Set.mem_iUnion₂.mpr ⟨j, hjF, ?_⟩⟩
      by_cases hij : i = j
      · subst hij; simp only [↓reduceDIte]
        exact ⟨(u₁, u₂), ⟨fun h => hne (Prod.ext rfl h), h1.trans h2.symm⟩, h1⟩
      · simp only [hij, ↓reduceDIte]; exact ⟨(u₁, u₂), h1.trans h2.symm, h1⟩
    refine ((hfin.biUnion fun i _ => hfin.biUnion fun j _ => ?_).subset hsub)
    by_cases hij : i = j
    · simp only [hij, ↓reduceDIte]; exact (hSself_fin j).image _
    · simp only [hij, ↓reduceDIte]; exact (hSne_fin i j hij).image _
  have hObs_cl : IsClosed (stage3WhitneyObstacle P B.S3.S.F') := by
    rw [B.hObs_eq]
    exact P.isClosed_K_union_bdy.union
      ((A.FG_lf.subset fun i => (A.F i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (A.F i).core.continuous).isClosed)
  have hCol_cl : IsClosed (⋃ m : B.S3.S.κ, Set.range (B.S3.S.outerCollar m).collarMap) :=
    B.S3.S.outerCollar_lf.isClosed_iUnion fun m => (isCompact_range (B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hSlip_cl : IsClosed (⋃ m : B.S3.S.κ, (B.slipChart m).chart.imgBall) :=
    B.hslip_lf.isClosed_iUnion fun m => (B.slipChart m).chart.isCompact_imgBall.isClosed
  have hBand_cl : IsClosed (⋃ l : B.S3.S.κ, (B.S3.S.whitney l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) :=
    (B.S3.S.whitney_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (B.S3.S.whitney l).framing.continuous).isClosed
  let Obs_G : Set M :=
    stage3WhitneyObstacle P B.S3.S.F' ∪
    (⋃ m : B.S3.S.κ, Set.range (B.S3.S.outerCollar m).collarMap) ∪
    (⋃ m : B.S3.S.κ, (B.slipChart m).chart.imgBall) ∪
    (⋃ l : B.S3.S.κ, (B.S3.S.whitney l).framing '' {q : StandardHandle | (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖})
  have hObsG_cl : IsClosed Obs_G := ((hObs_cl.union hCol_cl).union hSlip_cl).union hBand_cl
  have hG_av_band : ∀ (i : ι) (u : SphereS2) (l : B.S3.S.κ) (q : StandardHandle),
      (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → (A.G i).core u ≠ (B.S3.S.whitney l).framing q := fun i u l q hq hEq => by
    rw [B.hW_band_eq l q hq, B.B0.D₀_band_eq_collarExt _ q hq] at hEq
    have hmemN : (A.G i).core u ∈ B.B0.col.N (B.B0.hcol_D ▸ swarmV5ToF B l) := by
      rw [hEq]; exact interior_subset (B.B0.col.collarExt_sub_N _
        ⟨_, by
          refine ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith,
                  by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num)]
                     linarith [norm_le_one_of_closedD2 q.1],
                  by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [norm_le_one_of_closedD2 q.2]⟩, rfl⟩)
    exact Set.disjoint_left.mp (B.B0.col.N_avoid _) hmemN (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hZGG_disj_ObsG : ∀ p ∈ swarmV5GGDoublePoints A, p ∉ Obs_G := by
    rintro p ⟨i, j, u₁, u₂, hne, rfl, h2⟩ (((hobs | hcol) | hslip) | hband)
    · rw [B.hObs_eq] at hobs
      rcases hobs with (hK | hbdy) | hF
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨u₁, rfl⟩) hK
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i l) ((A.G i).range_core_subset ⟨u₁, rfl⟩) hl
      · obtain ⟨l, x, hx⟩ := mem_iUnion.mp hF
        exact A.no_triple (Sum.inr (i, u₁)) (Sum.inr (j, u₂)) (Sum.inl (l, x))
          (fun h => hne (Sum.inr_injective h)) (by intro h; cases h) (by intro h; cases h) h2.symm hx.symm
    · obtain ⟨m, q, hq⟩ := mem_iUnion.mp hcol
      rw [B.hcol_eq m] at hq
      have hmemN : (A.G i).core u₁ ∈ B.B0.col.N (B.hκ_eq ▸ m) := by
        rw [← hq, ← B.B0.col.collarExt_eq (B.hκ_eq ▸ m) q]
        exact interior_subset (B.B0.col.collarExt_sub_N _ ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact Set.disjoint_left.mp (B.B0.col.N_avoid _) hmemN (Or.inr (mem_iUnion.mpr ⟨i, u₁, rfl⟩))
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hslip
      exact Set.disjoint_left.mp (B.hslip_avoids_G m i) hm (by rw [B.hG'_eq i]; exact ⟨u₁, rfl⟩)
    · obtain ⟨l, q, hq, hEq⟩ := mem_iUnion.mp hband
      exact hG_av_band i u₁ l q hq hEq.symm
  let L_of : M → Set B.S3.S.κ := fun p => {l | p ∈ Set.range (B.S3.S.whitney l).core}
  have hL_fin : ∀ p, (L_of p).Finite := fun p => by
    obtain ⟨V, hV, hfin⟩ := B.S3.S.whitney_lf p
    exact hfin.subset fun l hl => ⟨p, (B.S3.S.whitney l).range_core_subset hl, mem_of_mem_nhds hV⟩
  have hBall_ex : ∀ p : swarmV5GGDoublePoints A, ∃ r_p : ℝ, 0 < r_p ∧
      (∀ q : swarmV5GGDoublePoints A, q ≠ p → dist q.1 p.1 ≥ 5 * r_p) ∧
      Disjoint (Metric.ball p.1 r_p) Obs_G ∧
      (∀ l ∈ L_of p.1, Metric.ball p.1 r_p ⊆ interior (Set.range (B.S3.S.whitney l).framing)) ∧
      Disjoint (Metric.ball p.1 r_p) (⋃ l : {l : B.S3.S.κ // l ∉ L_of p.1}, Set.range (B.S3.S.whitney l.1).core) := by
    intro p
    obtain ⟨V, hV_nhds, hV_fin⟩ := hZGG_fin_inter p.1
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let others : Set M := (swarmV5GGDoublePoints A ∩ V) \ {p.1}
    have hoth_cl : IsClosed others := hV_fin.sdiff.isClosed
    have hp_not_oth : p.1 ∉ others := fun h => h.2 rfl
    have hW_out_cl : IsClosed (⋃ l : {l : B.S3.S.κ // l ∉ L_of p.1}, Set.range (B.S3.S.whitney l.1).core) :=
      ((B.S3.S.whitney_lf.subset fun l => (B.S3.S.whitney l).range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (B.S3.S.whitney l.1).core.continuous).isClosed
    have hp_not_Wout : p.1 ∉ ⋃ l : {l : B.S3.S.κ // l ∉ L_of p.1}, Set.range (B.S3.S.whitney l.1).core := by
      intro h; obtain ⟨⟨l, hl⟩, hx⟩ := mem_iUnion.mp h; exact hl hx
    let W_in : Set M := ⋂ l ∈ L_of p.1, interior (Set.range (B.S3.S.whitney l).framing)
    have hWin_open : IsOpen W_in := (hL_fin p.1).isOpen_biInter fun _ _ => isOpen_interior
    have hp_Win : p.1 ∈ W_in := Set.mem_iInter₂.mpr fun l ⟨x, hx⟩ => by
      have hx_lt : ‖(x : Euc 2)‖ < 1 := by
        by_contra hge; push Not at hge
        exact hZGG_disj_ObsG p.1 p.2 (Or.inr (mem_iUnion.mpr ⟨l, (x, ⟨0, mem_closedBall_self zero_le_one⟩),
          by change (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖; linarith, hx⟩))
      exact hx ▸ swarmV5_disc_core_mem_interior_framing (B.S3.S.whitney l) (B.S3.S.whitney_bij_fderiv l) hx_lt
    let Ω : Set M := Metric.ball p.1 r₁ ∩ othersᶜ ∩ Obs_Gᶜ ∩ W_in ∩
      (⋃ l : {l : B.S3.S.κ // l ∉ L_of p.1}, Set.range (B.S3.S.whitney l.1).core)ᶜ
    have hΩ_open : IsOpen Ω :=
      (((Metric.isOpen_ball.inter hoth_cl.isOpen_compl).inter hObsG_cl.isOpen_compl).inter hWin_open).inter
        hW_out_cl.isOpen_compl
    have hp_Ω : p.1 ∈ Ω := ⟨⟨⟨⟨Metric.mem_ball_self hr₁_pos, hp_not_oth⟩, hZGG_disj_ObsG p.1 p.2⟩, hp_Win⟩, hp_not_Wout⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hΩ_open p.1 hp_Ω
    refine ⟨r₀ / 5, by positivity, fun q hqp => ?_, ?_, ?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hqΩ : q.1 ∈ Ω := hr₀_sub (Metric.mem_ball.mpr (by linarith))
      exact hqΩ.1.1.1.2 ⟨⟨q.2, hr₁_sub hqΩ.1.1.1.1⟩, fun h => hqp (Subtype.ext h)⟩
    · rw [Set.disjoint_left]; intro m hm hobs
      exact (hr₀_sub (Metric.ball_subset_ball (by linarith) hm)).1.1.2 hobs
    · intro l hl m hm
      exact Set.mem_iInter₂.mp (hr₀_sub (Metric.ball_subset_ball (by linarith) hm)).1.2 l hl
    · rw [Set.disjoint_left]; intro m hm hwo
      exact (hr₀_sub (Metric.ball_subset_ball (by linarith) hm)).2 hwo
  choose r_p hrp_pos hrp_sep hrp_obs hrp_Win hrp_Wout using hBall_ex
  have hBall_pw : Pairwise (Disjoint on fun p : swarmV5GGDoublePoints A => Metric.ball p.1 (r_p p)) := by
    intro p₁ p₂ hne
    change Disjoint (Metric.ball p₁.1 (r_p p₁)) (Metric.ball p₂.1 (r_p p₂))
    rw [Set.disjoint_left]; intro m hm1 hm2
    have hd1 : dist m p₁.1 < r_p p₁ := Metric.mem_ball.mp hm1
    have hd2 : dist m p₂.1 < r_p p₂ := Metric.mem_ball.mp hm2
    have htri : dist p₁.1 p₂.1 ≤ dist p₁.1 m + dist m p₂.1 := dist_triangle _ _ _
    rw [dist_comm p₁.1 m] at htri
    have hsep1 : 5 * r_p p₁ ≤ dist p₂.1 p₁.1 := hrp_sep p₁ p₂ (Ne.symm hne)
    have hsep2 : 5 * r_p p₂ ≤ dist p₁.1 p₂.1 := hrp_sep p₂ p₁ hne
    rw [dist_comm p₂.1 p₁.1] at hsep1
    linarith [hrp_pos p₁, hrp_pos p₂]
  have hSlide_ex : ∀ p : swarmV5GGDoublePoints A, ∃ (K_p : Set M) (φ : M ≃ₜ M),
      IsCompact K_p ∧ K_p ⊆ Metric.ball p.1 (r_p p) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ.symm ∧
      (∀ m, m ∉ K_p → φ m = m ∧ φ.symm m = m) ∧
      (∀ (l : B.S3.S.κ) (x : ClosedD2), φ ((B.S3.S.whitney l).core x) ≠ p.1) := fun p =>
    swarmV5_exists_point_slide_diffeo B.S3.S.whitney Metric.isOpen_ball (Metric.mem_ball_self (hrp_pos p))
  choose K_p φ_p hKp_cpt hKp_sub hφp_sm hφps_sm hφp_out hφp_av using hSlide_ex
  have hKp_lf : LocallyFinite K_p := by
    intro m₀
    obtain ⟨V, hV_nhds, hV_fin⟩ := hZGG_fin_inter m₀
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let Big : Set (swarmV5GGDoublePoints A) := {p | (K_p p ∩ Metric.ball m₀ (δ / 2)).Nonempty ∧ δ / 2 ≤ r_p p}
    have hBig_sub : Big.Subsingleton := by
      rintro p₁ ⟨⟨m₁, hm1K, hm1B⟩, hr1⟩ p₂ ⟨⟨m₂, hm2K, hm2B⟩, hr2⟩
      by_contra hne
      have hd1 : dist m₁ p₁.1 < r_p p₁ := Metric.mem_ball.mp (hKp_sub p₁ hm1K)
      have hd2 : dist m₂ p₂.1 < r_p p₂ := Metric.mem_ball.mp (hKp_sub p₂ hm2K)
      have hm10 : dist m₁ m₀ < δ / 2 := Metric.mem_ball.mp hm1B
      have hm20 : dist m₂ m₀ < δ / 2 := Metric.mem_ball.mp hm2B
      have htri : dist p₁.1 p₂.1 ≤ dist p₁.1 m₁ + dist m₁ m₀ + dist m₀ m₂ + dist m₂ p₂.1 := by
        linarith [dist_triangle p₁.1 m₁ p₂.1, dist_triangle m₁ m₀ p₂.1, dist_triangle m₀ m₂ p₂.1]
      rw [dist_comm p₁.1 m₁, dist_comm m₀ m₂] at htri
      have hsep1 : 5 * r_p p₁ ≤ dist p₁.1 p₂.1 := by rw [dist_comm]; exact hrp_sep p₁ p₂ (Ne.symm hne)
      have hsep2 : 5 * r_p p₂ ≤ dist p₁.1 p₂.1 := hrp_sep p₂ p₁ hne
      linarith [hr1, hr2, hd1, hd2, hm10, hm20, htri, hsep1, hsep2, hrp_pos p₁, hrp_pos p₂]
    let Small : Set (swarmV5GGDoublePoints A) := {p | (K_p p ∩ Metric.ball m₀ (δ / 2)).Nonempty ∧ r_p p < δ / 2}
    have hSmall_fin : Small.Finite := by
      have hinj : Set.InjOn Subtype.val Small := fun _ _ _ _ h => Subtype.ext h
      refine Set.Finite.of_finite_image (hV_fin.subset ?_) hinj
      rintro _ ⟨p, ⟨⟨m, hmK, hmB⟩, hrlt⟩, rfl⟩
      refine ⟨p.2, hδ_sub (Metric.mem_ball.mpr ?_)⟩
      have hd1 : dist p.1 m < r_p p := by rw [dist_comm]; exact Metric.mem_ball.mp (hKp_sub p hmK)
      have hd2 : dist m m₀ < δ / 2 := Metric.mem_ball.mp hmB
      linarith [dist_triangle p.1 m m₀]
    refine ⟨Metric.ball m₀ (δ / 2), Metric.ball_mem_nhds m₀ (half_pos hδ_pos), (hBig_sub.finite.union hSmall_fin).subset ?_⟩
    intro p hp
    by_cases hr : δ / 2 ≤ r_p p
    · exact Or.inl ⟨hp, hr⟩
    · exact Or.inr ⟨hp, not_le.mp hr⟩
  obtain ⟨Φ, hΦ_sm, hΦs_sm, hΦ_in, hΦ_out⟩ := swarmV5_glue_disjoint_diffeos K_p
    (fun p => (hKp_cpt p).isClosed)
    (hBall_pw.mono fun _ _ h => h.mono (hKp_sub _) (hKp_sub _))
    hKp_lf φ_p hφp_sm hφps_sm hφp_out
  have hΦ_fix_ObsG : ∀ m ∈ Obs_G, Φ m = m ∧ Φ.symm m = m := fun m hm =>
    hΦ_out m fun p hp => Set.disjoint_left.mp (hrp_obs p) (hKp_sub p hp) hm
  let W_raw : ∀ l : B.S3.S.κ, CInfFramedDisc (B.S3.S.b_W l) := fun l =>
    swarmV5PushDiscDiffeo (B.S3.S.whitney l) Φ hΦ_sm
      (fun q => (hΦ_fix_ObsG _ (Or.inr (mem_iUnion.mpr ⟨l, q.1,
        ⟨by
          have h1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          change (7 / 16 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖; rw [h1]; norm_num,
          (B.S3.S.whitney l).agrees_boundary q⟩⟩))).1)
      (fun m hm => (hΦ_fix_ObsG m (Or.inl (Or.inl (Or.inl hm)))).1)
  have hWraw_bij : ∀ l, SwarmW04EDiscBij (W_raw l) := fun l =>
    swarmV5PushDiscDiffeo_bij (B.S3.S.whitney l) (B.S3.S.whitney_bij_fderiv l) Φ hΦ_sm hΦs_sm _ _
  have hThin_ex : ∀ l : B.S3.S.κ, ∃ W_l : CInfFramedDisc (B.S3.S.b_W l),
      W_l.core = (W_raw l).core ∧
      (∀ q : StandardHandle, (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → W_l.framing q = (B.S3.S.whitney l).framing q) ∧
      Set.range W_l.framing ⊆ Set.range (B.S3.S.whitney l).framing ∧
      SwarmW04EDiscBij W_l := by
    intro l
    let Z_l : Set M := ⋃ p : {p : swarmV5GGDoublePoints A // l ∉ L_of p.1}, K_p p.1
    have hZl_cl : IsClosed Z_l :=
      (hKp_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p => (hKp_cpt p.1).isClosed
    have hcore_av : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 7 / 16 → (W_raw l).core x ∉ Z_l := fun x _ hz => by
      obtain ⟨⟨p, hlp⟩, hpK⟩ := mem_iUnion.mp hz
      have hback : (B.S3.S.whitney l).core x ∈ K_p p := by
        have h1 := (hΦ_in p ((W_raw l).core x) hpK).2
        change Φ.symm (Φ ((B.S3.S.whitney l).core x)) = (φ_p p).symm ((W_raw l).core x) at h1
        rw [Φ.symm_apply_apply] at h1
        by_contra hnot
        have h2 := (hφp_out p ((B.S3.S.whitney l).core x) hnot).1
        have h3 : φ_p p ((B.S3.S.whitney l).core x) = (W_raw l).core x := by rw [h1, (φ_p p).apply_symm_apply]
        exact hnot (h2 ▸ h3.symm ▸ hpK)
      exact Set.disjoint_left.mp (hrp_Wout p) (hKp_sub p hback) (mem_iUnion.mpr ⟨⟨l, hlp⟩, x, rfl⟩)
    have hband_av : ∀ q : StandardHandle, (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ → (W_raw l).framing q ∉ Z_l := fun q hq hz => by
      have hfix : (W_raw l).framing q = (B.S3.S.whitney l).framing q :=
        (hΦ_fix_ObsG _ (Or.inr (mem_iUnion.mpr ⟨l, q, hq, rfl⟩))).1
      obtain ⟨⟨p, _⟩, hpK⟩ := mem_iUnion.mp hz
      exact Set.disjoint_left.mp (hrp_obs p) (hKp_sub p hpK) (Or.inr (mem_iUnion.mpr ⟨l, q, hq, hfix.symm⟩))
    obtain ⟨W_l, hcore, hband, hrng, hbij, hdisj⟩ :=
      swarmW04H2_thin_disc_interior (W_raw l) (hWraw_bij l) (R := 7 / 16) (by norm_num) (by norm_num)
        hZl_cl hcore_av hband_av
    refine ⟨W_l, hcore, fun q hq => (hband q hq).trans (hΦ_fix_ObsG _ (Or.inr (mem_iUnion.mpr ⟨l, q, hq, rfl⟩))).1, ?_, hbij⟩
    rintro m ⟨q, rfl⟩
    by_cases hex : ∃ p : swarmV5GGDoublePoints A, W_l.framing q ∈ K_p p
    · obtain ⟨p, hpK⟩ := hex
      have hl_in : l ∈ L_of p.1 := by
        by_contra hnot
        exact Set.disjoint_left.mp hdisj ⟨q, rfl⟩ (mem_iUnion.mpr ⟨⟨p, hnot⟩, hpK⟩)
      exact interior_subset (hrp_Win p l hl_in (hKp_sub p hpK))
    · push Not at hex
      obtain ⟨q', hq'⟩ := hrng ⟨q, rfl⟩
      have hEq : W_l.framing q = (B.S3.S.whitney l).framing q' := by
        have hback : Φ.symm (W_l.framing q) = W_l.framing q := (hΦ_out _ hex).2
        rw [← hq'] at hback; change Φ.symm (Φ ((B.S3.S.whitney l).framing q')) = _ at hback
        rw [Φ.symm_apply_apply] at hback; exact hq'.symm.trans hback.symm
      exact ⟨q', hEq.symm⟩
  choose W_l hW_core hW_band hW_sub hW_bij using hThin_ex
  have hW_core_eq : ∀ l x, (W_l l).core x = Φ ((B.S3.S.whitney l).core x) := fun l x => by
    rw [hW_core l]; rfl
  have hW_ev_open : ∀ l (x : ClosedD2), x.1 ∈ OpenD2 →
      discCoreMap4D (W_l l) =ᶠ[𝓝 x.1] Φ ∘ discCoreMap4D (B.S3.S.whitney l) := fun l x hx => by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with u hu
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu
    rw [discCoreMap4D_eq_core (W_l l) ⟨u, hu_cl⟩, hW_core_eq l ⟨u, hu_cl⟩, Function.comp_apply,
      discCoreMap4D_eq_core (B.S3.S.whitney l) ⟨u, hu_cl⟩]
  have hW_slip_core : ∀ l m (x : ClosedD2),
      ((W_l l).core x ∈ (B.slipChart m).chart.imgBall ∨ (B.S3.S.whitney l).core x ∈ (B.slipChart m).chart.imgBall) →
      (W_l l).core x = (B.S3.S.whitney l).core x := fun l m x h => by
    rw [hW_core_eq l x]
    rcases h with h1 | h2
    · have hfix := (hΦ_fix_ObsG _ (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h1⟩)))).2
      rw [hW_core_eq l x, Φ.symm_apply_apply] at hfix; exact hfix.symm
    · exact (hΦ_fix_ObsG _ (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h2⟩)))).1
  have hW_slip_ev : ∀ l m (x : ClosedD2), x.1 ∈ OpenD2 → (W_l l).core x ∈ (B.slipChart m).chart.imgBall →
      discCoreMap4D (W_l l) =ᶠ[𝓝 x.1] discCoreMap4D (B.S3.S.whitney l) := fun l m x hx_open hx => by
    have hK_cl : IsClosed (⋃ p : swarmV5GGDoublePoints A, K_p p) :=
      hKp_lf.isClosed_iUnion fun p => (hKp_cpt p).isClosed
    have hx_notK : (B.S3.S.whitney l).core x ∉ ⋃ p : swarmV5GGDoublePoints A, K_p p := by
      intro hmem; obtain ⟨p, hp⟩ := mem_iUnion.mp hmem
      have hx' : (B.S3.S.whitney l).core x ∈ (B.slipChart m).chart.imgBall := by
        rwa [← hW_slip_core l m x (Or.inl hx)]
      exact Set.disjoint_left.mp (hrp_obs p) (hKp_sub p hp) (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hx'⟩)))
    have hcontW : Continuous (discCoreMap4D (B.S3.S.whitney l)) :=
      ((B.S3.S.whitney l).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    filter_upwards [hW_ev_open l x hx_open,
      hcontW.continuousAt.preimage_mem_nhds (hK_cl.isOpen_compl.mem_nhds
        (by rw [discCoreMap4D_eq_core]; exact hx_notK))] with u hu_ev hu_nK
    rw [hu_ev, Function.comp_apply]
    exact (hΦ_out _ fun p hp => hu_nK (mem_iUnion.mpr ⟨p, hp⟩)).1
  have hhit_open : ∀ k l (x y : ClosedD2), (k, x) ≠ (l, y) →
      (B.S3.S.whitney k).core x = (B.S3.S.whitney l).core y → x.1 ∈ OpenD2 ∧ y.1 ∈ OpenD2 := by
    intro k l x y hne hEq
    by_cases hkl : k = l
    · subst hkl; exact B.S3.S.whitney_dp_open k x y (fun h => hne (Prod.ext rfl h)) hEq
    · have hmem_col : ∀ (a : B.S3.S.κ) (z : ClosedD2), z.1 ∉ OpenD2 →
          (B.S3.S.whitney a).core z ∈ Set.range (B.S3.S.outerCollar a).collarMap := fun a z hz => by
        have h1 : ‖z.1‖ = 1 := le_antisymm (norm_le_one_of_closedD2 z) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hz))
        refine ⟨⟨(⟨(1 / 2 : ℝ) • z.1, mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • z.1‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩, ?_⟩
        rw [B.S3.inner_match a _ (by change ‖(1 / 2 : ℝ) • z.1‖ ≤ 1 / 2; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)]
        change (B.S3.S.whitney a).framing _ = (B.S3.S.whitney a).framing (z, ⟨0, mem_closedBall_self zero_le_one⟩)
        congr 1; apply Prod.ext
        · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • z.1) = z.1; rw [smul_smul]; norm_num
        · rfl
      constructor
      · by_contra hnot
        exact Set.disjoint_left.mp (B.S3.foreign_core_clear l k (Ne.symm hkl)) ⟨y, rfl⟩ (hEq ▸ hmem_col k x hnot)
      · by_contra hnot
        exact Set.disjoint_left.mp (B.S3.foreign_core_clear k l hkl) ⟨x, rfl⟩ (hEq.symm ▸ hmem_col l y hnot)
  refine ⟨⟨W_l, hW_sub, fun l => (B.hW_fine_small l).mono (hW_sub l),
    B.S3.S.whitney_lf.subset hW_sub, hW_bij, hW_band, hW_slip_core, hW_slip_ev,
    fun l x y hne hEq => B.S3.S.whitney_dp_open l x y hne (Φ.injective (by simpa [hW_core_eq] using hEq)),
    fun l => (B.S3.S.whitney_finite_dp l).subset (fun ⟨x, y⟩ ⟨hne, hEq⟩ => ⟨hne, Φ.injective (by simpa [hW_core_eq] using hEq)⟩),
    fun k l x y hne hEq => ?_,
    fun k l m x y z h1 h2 h3 hEq hEq2 =>
      B.S3.whitney_no_triple k l m x y z h1 h2 h3
        (Φ.injective (by simpa [hW_core_eq] using hEq))
        (Φ.injective (by simpa [hW_core_eq] using hEq2)),
    fun l x hp => ?_⟩⟩
  · have hEq0 : (B.S3.S.whitney k).core x = (B.S3.S.whitney l).core y := by
      apply Φ.injective; rw [← hW_core_eq k x, ← hW_core_eq l y]
      simpa only [discCoreMap4D_eq_core] using hEq
    obtain ⟨hxO, hyO⟩ := hhit_open k l x y hne hEq0
    have htr0 := B.S3.whitney_transverse k l x y hne
    have hmd : ∀ a : B.S3.S.κ, ∀ u : Euc 2, ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (B.S3.S.whitney a)) u :=
      fun a u => ((B.S3.S.whitney a).contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
    have htrΦ := Poincare4DModern.Outer.isManifoldTransverseAt_comp_diffeo hΦ_sm hΦs_sm (hmd k x.1) (hmd l y.1) htr0
    have hEqΦ : (Φ ∘ discCoreMap4D (B.S3.S.whitney k)) x.1 = (Φ ∘ discCoreMap4D (B.S3.S.whitney l)) y.1 := by
      simp only [Function.comp_apply, discCoreMap4D_eq_core, hEq0]
    have hspan := htrΦ hEqΦ
    have hev1 : (chartAt (Euc 4) (discCoreMap4D (W_l k) x.1) ∘ discCoreMap4D (W_l k)) =ᶠ[𝓝 x.1]
        (chartAt (Euc 4) ((Φ ∘ discCoreMap4D (B.S3.S.whitney k)) x.1) ∘ (Φ ∘ discCoreMap4D (B.S3.S.whitney k))) := by
      have hpt : discCoreMap4D (W_l k) x.1 = (Φ ∘ discCoreMap4D (B.S3.S.whitney k)) x.1 := by
        simp [discCoreMap4D_eq_core, hW_core_eq]
      rw [hpt]; exact (hW_ev_open k x hxO).mono fun u hu => congrArg _ hu
    have hev2 : (chartAt (Euc 4) (discCoreMap4D (W_l k) x.1) ∘ discCoreMap4D (W_l l)) =ᶠ[𝓝 y.1]
        (chartAt (Euc 4) ((Φ ∘ discCoreMap4D (B.S3.S.whitney k)) x.1) ∘ (Φ ∘ discCoreMap4D (B.S3.S.whitney l))) := by
      have hpt : discCoreMap4D (W_l k) x.1 = (Φ ∘ discCoreMap4D (B.S3.S.whitney k)) x.1 := by
        simp [discCoreMap4D_eq_core, hW_core_eq]
      rw [hpt]; exact (hW_ev_open l y hyO).mono fun u hu => congrArg _ hu
    dsimp only at hspan ⊢
    rw [hev1.fderiv_eq, hev2.fderiv_eq]; exact hspan
  · let p : swarmV5GGDoublePoints A := ⟨(W_l l).core x, hp⟩
    by_cases hpK : p.1 ∈ K_p p
    · have hback : (B.S3.S.whitney l).core x ∈ K_p p := by
        have h1 := (hΦ_in p p.1 hpK).2
        have h2 : Φ.symm p.1 = (B.S3.S.whitney l).core x := by
          change Φ.symm ((W_l l).core x) = _; rw [hW_core_eq l x, Φ.symm_apply_apply]
        rw [h2] at h1
        by_contra hnot
        have h3 := (hφp_out p ((B.S3.S.whitney l).core x) hnot).1
        have h4 : φ_p p ((B.S3.S.whitney l).core x) = p.1 := by rw [h1, (φ_p p).apply_symm_apply]
        exact hnot (h3 ▸ h4.symm ▸ hpK)
      have hEq : φ_p p ((B.S3.S.whitney l).core x) = p.1 := by
        rw [← (hΦ_in p ((B.S3.S.whitney l).core x) hback).1, ← hW_core_eq l x]
      exact hφp_av p l x hEq
    · have hEq : φ_p p ((B.S3.S.whitney l).core x) = p.1 := by
        have hnot_any : ∀ q : swarmV5GGDoublePoints A, p.1 ∉ K_p q := fun q hq => by
          by_cases hqp : q = p; · exact hpK (hqp ▸ hq)
          · exact Set.disjoint_left.mp (hBall_pw hqp) (hKp_sub q hq) (Metric.mem_ball_self (hrp_pos p))
        have hW_eq_p : (B.S3.S.whitney l).core x = p.1 := by
          have h1 := (hΦ_out p.1 hnot_any).2
          change Φ.symm ((W_l l).core x) = p.1 at h1
          rwa [hW_core_eq l x, Φ.symm_apply_apply] at h1
        rw [hW_eq_p, (hφp_out p p.1 hpK).1]
      exact hφp_av p l x hEq

end WGGConstruction

end Poincare4DModern.Core
