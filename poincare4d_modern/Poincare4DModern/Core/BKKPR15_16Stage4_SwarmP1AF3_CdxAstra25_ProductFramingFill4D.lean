import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D

/-! Extending a chosen continuous disk over a fixed product attaching region. -/

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology

private abbrev diskZero : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩

private def fillScale (p : StandardHandle) : ℝ :=
  max ‖(p.1 : Euc2)‖ (1 - ‖(p.2 : Euc2)‖ / 2)

private lemma fillScale_pos (p : StandardHandle) : 0 < fillScale p :=
  lt_of_lt_of_le (by linarith [norm_le_one_of_closedD2 p.2]) (le_max_right _ _)

private def fillBase (p : StandardHandle) : ClosedD2 :=
  ⟨(fillScale p)⁻¹ • (p.1 : Euc2), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (fillScale_pos p)),
      inv_mul_eq_div]
    exact (div_le_one (fillScale_pos p)).mpr (le_max_left _ _))⟩

private def clipCoord (s x : ℝ) : ℝ := max (x - s) 0 + min (x + s) 0

private lemma clip_sq_le (s x : ℝ) (hs : 0 ≤ s) : (clipCoord s x)^2 ≤ x^2 := by
  unfold clipCoord
  rcases le_total x (-s) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), zero_add]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs (show 2*x+s ≤ 0 by linarith)]
  · rw [min_eq_right (by linarith), add_zero]
    rcases le_total x s with hxs | hxs
    · rw [max_eq_right (by linarith)]
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg x
    · rw [max_eq_left (by linarith)]
      nlinarith [mul_nonneg hs (show 0 ≤ 2*x-s by linarith)]

private def fillFiber (p : StandardHandle) : ClosedD2 := by
  let v : Euc2 := WithLp.toLp 2 (fun i => clipCoord (2*(1-‖(p.1 : Euc2)‖)) (p.2.1 i))
  refine ⟨v, mem_closedBall_zero_iff.mpr ?_⟩
  have hs : 0 ≤ 2*(1-‖(p.1 : Euc2)‖) := by linarith [norm_le_one_of_closedD2 p.1]
  have hv : ‖v‖^2 ≤ ‖(p.2 : Euc2)‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    exact add_le_add (clip_sq_le _ _ hs) (clip_sq_le _ _ hs)
  nlinarith [norm_nonneg v, norm_nonneg (p.2 : Euc2), norm_le_one_of_closedD2 p.2,
    sq_nonneg (1 - ‖(p.2 : Euc2)‖)]

private def productRetract (p : StandardHandle) : StandardHandle := (fillBase p, fillFiber p)

private lemma continuous_productRetract : Continuous productRetract := by
  have hu : Continuous (fun p : StandardHandle => (p.1 : Euc2)) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous (fun p : StandardHandle => (p.2 : Euc2)) :=
    continuous_subtype_val.comp continuous_snd
  have hscale : Continuous fillScale := hu.norm.max (continuous_const.sub (hw.norm.div_const 2))
  refine Continuous.prodMk ((hscale.inv₀ (fun p => (fillScale_pos p).ne')).smul hu |>.subtype_mk _)
    (Continuous.subtype_mk ?_ _)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp hw
  have hs := (continuous_const (y := (2:ℝ))).mul ((continuous_const (y := (1:ℝ))).sub hu.norm)
  exact ((hcoord.sub hs).max continuous_const).add ((hcoord.add hs).min continuous_const)

private lemma productRetract_side (p : attachingRegion) : productRetract p.1 = p.1 := by
  have hu : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hs : fillScale p.1 = 1 := by
    unfold fillScale
    rw [hu, max_eq_left (by linarith [norm_nonneg (p.1.2 : Euc2)])]
  apply Prod.ext
  · apply Subtype.ext
    change (fillScale p.1)⁻¹ • (p.1.1 : Euc2) = _
    simp [hs]
  · apply Subtype.ext
    ext i
    change clipCoord (2*(1-‖(p.1.1 : Euc2)‖)) (p.1.2.1 i) = _
    simp only [hu, sub_self, mul_zero, clipCoord, sub_zero, add_zero]
    simpa only [add_zero] using (max_add_min (p.1.2.1 i) (0:ℝ))

private lemma productRetract_core (u : ClosedD2) : productRetract (u,diskZero) = (u,diskZero) := by
  have hs : fillScale (u,diskZero) = 1 := by
    change max ‖(u : Euc2)‖ (1 - ‖(0:Euc2)‖ / 2) = 1
    simp [max_eq_right (norm_le_one_of_closedD2 u)]
  apply Prod.ext
  · apply Subtype.ext
    change (fillScale (u,diskZero))⁻¹ • (u : Euc2) = _
    simp [hs]
  · apply Subtype.ext
    ext i
    change clipCoord (2*(1 - ‖(u : Euc2)‖)) 0 = 0
    have h : 0 ≤ 2*(1-‖(u:Euc2)‖) := by linarith [norm_le_one_of_closedD2 u]
    simp [clipCoord, min_eq_right h, max_eq_right (neg_nonpos.mpr h)]

private lemma productRetract_image (p : StandardHandle) :
    productRetract p ∈ attachingRegion ∨ (productRetract p).2 = diskZero := by
  by_cases h : 1 - ‖(p.2:Euc2)‖/2 ≤ ‖(p.1:Euc2)‖
  · left
    have hs : fillScale p = ‖(p.1:Euc2)‖ := max_eq_left h
    have hp : 0 < ‖(p.1:Euc2)‖ := hs ▸ fillScale_pos p
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(fillScale p)⁻¹ • (p.1 : Euc2)‖ = 1
    rw [norm_smul, hs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  · right
    apply Subtype.ext
    ext i
    change clipCoord (2*(1 - ‖(p.1 : Euc2)‖)) (p.2.1 i) = 0
    have hcoord := abs_le.mp (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 i)
    push Not at h
    rw [clipCoord, min_eq_right (by linarith [hcoord.1]),
      max_eq_right (by linarith [hcoord.2]), add_zero]

/-- A fixed continuous disk and the entire prescribed attaching region extend simultaneously.
The resulting handle map has exactly the union of their two images. -/
theorem cdxAstra25_continuous_product_framing_fill
    {M : Type*} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (f : C(ClosedD2,M))
    (hf : ∀ z : BoundaryS1, f (boundaryS1ToD2 z) =
      b.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩) :
    ∃ F : C(StandardHandle,M),
      (∀ u : ClosedD2, F (u,⟨0, mem_closedBall_self zero_le_one⟩) = f u) ∧
      (∀ q : attachingRegion, F q.1 = b.map q) ∧
      range F = range f ∪ range b.map := by
  classical
  let g : StandardHandle → M := fun p =>
    if h : p ∈ attachingRegion then b.map ⟨p,h⟩ else f p.1
  have gside (p : attachingRegion) : g p.1 = b.map p := dite_eq_left p.2
  have gcore (u : ClosedD2) : g (u,diskZero) = f u := by
    by_cases h : (u,diskZero) ∈ attachingRegion
    · exact (dite_eq_left h).trans (hf ⟨u.1,h⟩).symm
    · exact dite_eq_right h
  let A := {p : StandardHandle | p.2 = diskZero}
  have ha : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hb : IsClosed attachingRegion :=
    isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  have hga : ContinuousOn g A := by
    apply (f.continuous.comp continuous_fst).continuousOn.congr
    rintro ⟨u,w⟩ (h : w = diskZero)
    subst w
    exact gcore u
  have hgb : ContinuousOn g attachingRegion := continuousOn_iff_continuous_domRestrict.mpr
    (b.isEmbedding.continuous.congr fun q => (gside q).symm)
  have hc := (hga.union_of_isClosed hgb ha hb).comp_continuous continuous_productRetract
    (fun p => (productRetract_image p).symm)
  let F : C(StandardHandle,M) := ⟨g ∘ productRetract, hc⟩
  have hFcore (u : ClosedD2) : F (u,diskZero) = f u := by
    change g (productRetract (u,diskZero)) = _
    rw [productRetract_core, gcore]
  have hFside (q : attachingRegion) : F q.1 = b.map q := by
    change g (productRetract q.1) = _
    rw [productRetract_side, gside]
  refine ⟨F, hFcore, hFside, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨p,rfl⟩
    rcases productRetract_image p with hp | hp
    · exact Or.inr ⟨⟨_,hp⟩, (gside ⟨_,hp⟩).symm⟩
    · left
      refine ⟨(productRetract p).1, ?_⟩
      change _ = g (productRetract p)
      rw [← gcore, ← hp]
  · rintro _ (⟨u,rfl⟩ | ⟨q,rfl⟩)
    · exact ⟨(u,diskZero), hFcore u⟩
    · exact ⟨q.1, hFside q⟩

open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Both full product boundaries on one punctured handle have simultaneous
continuous fillings. Their joint image avoids the Stage-3 Whitney obstacle
and fits inside the Round-1 cap diameter budget. On the B zero section a
strict interior point leaves the regular torus chart. -/
theorem cdxAstra25_positive_pair_product_fill
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let chart := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ A D : C(StandardHandle,M),
      (∀ q : attachingRegion, A q.1 = ((B.branch x).bA j).map q) ∧
      (∀ q : attachingRegion, D q.1 = ((B.branch x).bB j).map q) ∧
      Disjoint (range A ∪ range D) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) (range A) ∧
      HasControlDiameter r (cdx25B_directMerRadius η_fill) (range D) ∧
      HasControlDiameter r (extra05_r1CapRadius η_fill) (range A ∪ range D) ∧
      ∃ u : ClosedD2, ‖u.1‖ < 1 ∧
        D (u,⟨0,mem_closedBall_self zero_le_one⟩) ∉ chart '' swarmParTorusOpenDom := by
  intro p chart
  let w := ContinuousMap.const BoundaryS1 diskZero
  obtain ⟨fA,fB,heA,heB,hZA,hZB,hfA,hfB,u,hu,hout⟩ :=
    cdxAstra25_positive_pair_fill B x j w w
  obtain ⟨A,_,hA,hrA⟩ := cdxAstra25_continuous_product_framing_fill _ fA heA
  obtain ⟨D,hDcore,hD,hrD⟩ := cdxAstra25_continuous_product_framing_fill _ fB heB
  let T := range ((B.branch x).bA j).map ∪ range ((B.branch x).bB j).map
  have hT := cdxAstra25_wide_child_boundary_control B x j
  let z : BoundaryS1 := ⟨torusBaseE0,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hAt : (range fA ∩ T).Nonempty :=
    ⟨_,⟨boundaryS1ToD2 z,rfl⟩,Or.inl ⟨_,(heA z).symm⟩⟩
  have hDt : (range fB ∩ T).Nonempty :=
    ⟨_,⟨boundaryS1ToD2 z,rfl⟩,Or.inr ⟨_,(heB z).symm⟩⟩
  have h₁ := cdx25B_incoming_and_exit_small η_fill hfA hT hAt
  have h₂ := cdx25B_incoming_and_exit_small η_fill hfB hT hDt
  have hAs : range A ⊆ range fA ∪ T := hrA ▸ union_subset_union_right _ subset_union_left
  have hDs : range D ⊆ range fB ∪ T := hrD ▸ union_subset_union_right _ subset_union_right
  have hcommon : ((range fA ∪ T) ∩ (range fB ∪ T)).Nonempty :=
    ⟨_,Or.inr hAt.choose_spec.2,Or.inr hAt.choose_spec.2⟩
  have hboth := extra05E_hasControlDiameter_union_weighted
    (extra05E_r1CapRadius_one_lipschitz η_fill) (c₁ := 1/8) (c₂ := 1/8)
    (by norm_num) (by norm_num) (fun t => (cdx25B_directMerRadius_eq η_fill t).le)
    (fun t => (cdx25B_directMerRadius_eq η_fill t).le) (by norm_num) h₁ h₂ hcommon
  refine ⟨A,D,hA,hD,?_,h₁.mono hAs,h₂.mono hDs,hboth.mono (union_subset_union hAs hDs),
    u,hu,?_⟩
  · rw [hrA,hrD]
    exact (hZA.union_left ((B.branch x).bA j).disjoint_obstacle).union_left
      (hZB.union_left ((B.branch x).bB j).disjoint_obstacle)
  · rwa [hDcore]

#print axioms cdxAstra25_continuous_product_framing_fill
#print axioms cdxAstra25_positive_pair_product_fill

end Poincare4DModern.Core
