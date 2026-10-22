import BlockAtlas

/-!
# CL-ACTUAL-OUTSIDE-SEAM-ATLAS: a half-space atlas from charts with LOCALLY smooth transitions

`SmoothFamily` (CP3) asks every transition formula to be smooth on all of `Ambient`. The actual seam inverses
are smooth only on their images: the parent inverse comes from the inverse function theorem, and the child
inverse uses the slit-plane argument. `LocalFamily` asks only for smoothness on the genuine overlap domain

```
overlapDom map i j = {p | ∃ hp : p ∈ src i, map i ⟨p, hp⟩ ∈ range (map j)}
```

with `map i p = map j q → q = τ p`. The constructions of CP3 (`ambChart`, the model conversion `expMap`/`logMap`,
the transition formula) are repeated for this structure. The overlap membership is carried through the
log/exp conversion into the chain rule (`lTransition_eq`, `lBackward_eq`). No global extension of a transition
is used or claimed. `SmoothFamily.toLocal` shows the CP3 families are special cases.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

section localFamily

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- The genuine overlap of chart `i` with chart `j`, in the source coordinates of chart `i`. -/
def overlapDom {src : ι → Set Ambient} (map : ∀ i, src i → M) (i j : ι) : Set Ambient :=
  {p | ∃ hp : p ∈ src i, map i ⟨p, hp⟩ ∈ range (map j)}

/-- A covering family of genuine open charts whose transitions are smooth on the actual overlaps. -/
structure LocalFamily (src : ι → Set Ambient) (map : ∀ i, src i → M) : Prop where
  isOpen_src : ∀ i, IsOpen (src i)
  nonempty : ∀ i, Nonempty (src i)
  emb : ∀ i, IsOpenEmbedding (map i)
  cover : ∀ x : M, ∃ i, x ∈ range (map i)
  trans : ∀ i j, ∃ τ : Ambient → Ambient, ContDiffOn ℝ ∞ τ (overlapDom map i j) ∧
    ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p

variable {src : ι → Set Ambient} {map : ∀ i, src i → M}

/-- A CP3 family with global transitions is in particular a local one. -/
theorem SmoothFamily.toLocal (h : SmoothFamily src map) : LocalFamily src map where
  isOpen_src := h.isOpen_src
  nonempty := h.nonempty
  emb := h.emb
  cover := h.cover
  trans i j := by
    obtain ⟨τ, hτ, he⟩ := h.trans i j
    exact ⟨τ, hτ.contDiffOn, he⟩

/-- The `Ambient`-valued chart inverting `map i`. -/
def lAmbChart (h : LocalFamily src map) (i : ι) : OpenPartialHomeomorph M Ambient :=
  haveI := h.nonempty i
  ((h.emb i).toOpenPartialHomeomorph (map i)).symm.trans
    ((h.isOpen_src i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem lAmbChart_source (h : LocalFamily src map) (i : ι) : (lAmbChart h i).source = range (map i) := by
  have := h.nonempty i
  simp [lAmbChart, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem lAmbChart_target (h : LocalFamily src map) (i : ι) : (lAmbChart h i).target = src i := by
  have := h.nonempty i
  simp [lAmbChart, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem lAmbChart_apply (h : LocalFamily src map) (i : ι) (p : src i) : lAmbChart h i (map i p) = p := by
  have := h.nonempty i
  have hl := ((h.emb i).toOpenPartialHomeomorph (map i)).left_inv (x := p) (by simp)
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hl
  simp only [lAmbChart, OpenPartialHomeomorph.trans_apply, hl, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

theorem lAmbChart_symm_apply (h : LocalFamily src map) (i : ι) (p : src i) :
    (lAmbChart h i).symm p = map i p := by
  have hs : map i p ∈ (lAmbChart h i).source := by rw [lAmbChart_source]; exact mem_range_self p
  rw [← (lAmbChart h i).left_inv hs, lAmbChart_apply]

/-- The half-space chart. -/
def lHalfChart (h : LocalFamily src map) (i : ι) : OpenPartialHomeomorph M (EuclideanHalfSpace 4) :=
  InteriorHalfSpace.convertChart ((lAmbChart h i).trans ambientEquiv.toHomeomorph.toOpenPartialHomeomorph)

theorem lHalfChart_source (h : LocalFamily src map) (i : ι) : (lHalfChart h i).source = range (map i) := by
  simp [lHalfChart, lAmbChart_source]

theorem lHalfChart_apply (h : LocalFamily src map) (i : ι) (p : src i) :
    lHalfChart h i (map i p) = modelChart (ambientEquiv (p : Ambient)) := by
  simp only [lHalfChart, InteriorHalfSpace.convertChart_apply, OpenPartialHomeomorph.trans_apply, lAmbChart_apply]
  rfl

theorem lHalfChart_symm_apply (h : LocalFamily src map) (i : ι) (p : src i) :
    (lHalfChart h i).symm (modelChart (ambientEquiv (p : Ambient))) = map i p := by
  have hs : map i p ∈ (lHalfChart h i).source := by rw [lHalfChart_source]; exact mem_range_self p
  rw [← lHalfChart_apply h i p, (lHalfChart h i).left_inv hs]

theorem lHalfChart_target_mem (h : LocalFamily src map) (i : ι) {q : EuclideanHalfSpace 4}
    (hq : q ∈ (lHalfChart h i).target) : ∃ p : src i, q = modelChart (ambientEquiv (p : Ambient)) := by
  have hs := (lHalfChart h i).map_target hq
  rw [lHalfChart_source] at hs
  obtain ⟨p, hp⟩ := hs
  refine ⟨p, ?_⟩
  rw [← lHalfChart_apply h i p, hp, (lHalfChart h i).right_inv hq]

theorem lHalfChart_target_pos (h : LocalFamily src map) (i : ι) {q : EuclideanHalfSpace 4}
    (hq : q ∈ (lHalfChart h i).target) : 0 < q.val 0 := by
  obtain ⟨p, rfl⟩ := lHalfChart_target_mem h i hq
  exact InteriorHalfSpace.modelEmbedding_normal_pos _

/-- The charted space of a local family. -/
@[instance_reducible] def lChartedSpace (h : LocalFamily src map) : ChartedSpace (EuclideanHalfSpace 4) M where
  atlas := range (lHalfChart h)
  chartAt x := lHalfChart h (h.cover x).choose
  mem_chart_source x := by rw [lHalfChart_source]; exact (h.cover x).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The transition of two half-space charts through the explicit model chart. The point
`ambientEquiv.symm (logMap y)` lies in the actual overlap domain. -/
theorem lTransition_eq (h : LocalFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p)
    {y : E4} (hy : (𝓡∂ 4).symm y ∈ ((lHalfChart h i).symm ≫ₕ lHalfChart h j).source)
    (hyr : y ∈ range (𝓡∂ 4)) :
    ((𝓡∂ 4) ∘ ((lHalfChart h i).symm ≫ₕ lHalfChart h j) ∘ (𝓡∂ 4).symm) y =
      expMap (ambientEquiv (τ (ambientEquiv.symm (logMap y)))) ∧ 0 < y 0 ∧
      ambientEquiv.symm (logMap y) ∈ overlapDom map i j := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨h1, h2⟩ := hy
  rw [OpenPartialHomeomorph.symm_source] at h1
  obtain ⟨p, hp⟩ := lHalfChart_target_mem h i h1
  have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyr
  have hpos : 0 < y 0 := by rw [← hyv]; exact lHalfChart_target_pos h i h1
  rw [mem_preimage, hp, lHalfChart_symm_apply, lHalfChart_source] at h2
  obtain ⟨q, hq⟩ := h2
  have hq' := hτ p q hq.symm
  have hpy : (p : Ambient) = ambientEquiv.symm (logMap y) := by
    have := congrArg (fun z => modelChart.symm z) hp
    rw [modelChart.left_inv (by simp), modelChart_symm_eq _ (by rw [hyv]; exact hpos), hyv] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_, hpos, ?_⟩
  · simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
    rw [hp, lHalfChart_symm_apply, ← hq, lHalfChart_apply]
    change (modelChart (ambientEquiv (q : Ambient))).val = _
    rw [modelChart_val, hq', hpy]
  · rw [← hpy]
    exact ⟨p.2, q, hq⟩

theorem lIsManifold (h : LocalFamily src map) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ M _ (lChartedSpace h) := by
  let := lChartedSpace h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  obtain ⟨τ, hτ, hτeq⟩ := h.trans i j
  have hg : ContDiffOn ℝ ∞ (fun y : E4 => ambientEquiv.symm (logMap y)) {y : E4 | 0 < y 0} :=
    ambientEquiv.symm.contDiff.comp_contDiffOn contDiffOn_logMap
  have hτg : ContDiffOn ℝ ∞ (fun y : E4 => τ (ambientEquiv.symm (logMap y)))
      ((𝓡∂ 4).symm ⁻¹' ((lHalfChart h i).symm ≫ₕ lHalfChart h j).source ∩ range (𝓡∂ 4)) :=
    hτ.comp (hg.mono fun y hy => (lTransition_eq h i j τ hτeq hy.1 hy.2).2.1)
      (fun y hy => (lTransition_eq h i j τ hτeq hy.1 hy.2).2.2)
  have hsm := (contDiff_expMap.comp ambientEquiv.contDiff).comp_contDiffOn hτg
  refine hsm.congr ?_
  rintro y ⟨hy, hyr⟩
  exact (lTransition_eq h i j τ hτeq hy hyr).1

theorem lIsInteriorPoint (h : LocalFamily src map) (x : M) :
    @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ (lChartedSpace h) x := by
  let := lChartedSpace h
  change (extChartAt (𝓡∂ 4) x) x ∈ interior (range (𝓡∂ 4))
  have hpos : 0 < ((extChartAt (𝓡∂ 4) x) x) 0 := by
    rw [extChartAt_coe]
    exact InteriorHalfSpace.convertChart_normal_pos _ x
  have hO : IsOpen {y : E4 | 0 < y 0} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hsub : {y : E4 | 0 < y 0} ⊆ range (𝓡∂ 4) := fun y hy => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show 0 < y 0 from hy)
  exact interior_maximal hsub hO hpos

theorem lForward_eq (h : LocalFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p)
    (p : src i) (hs : map i p ∈ (lHalfChart h j).source) :
    ((lHalfChart h j) (map i p)).val = expMap (ambientEquiv (τ p)) := by
  rw [lHalfChart_source] at hs
  obtain ⟨q, hq⟩ := hs
  rw [← hq, lHalfChart_apply, modelChart_val, hτ p q hq.symm]

theorem lBackward_eq (h : LocalFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (q : src j) (p : src i), map j q = map i p → (p : Ambient) = τ q)
    {z : E4} (hzr : z ∈ range (𝓡∂ 4)) (hz : (𝓡∂ 4).symm z ∈ (lHalfChart h j).target)
    (hm : (lHalfChart h j).symm ((𝓡∂ 4).symm z) ∈ range (map i)) :
    lAmbChart h i ((lHalfChart h j).symm ((𝓡∂ 4).symm z)) = τ (ambientEquiv.symm (logMap z)) ∧ 0 < z 0 ∧
      ambientEquiv.symm (logMap z) ∈ overlapDom map j i := by
  obtain ⟨q, hq⟩ := lHalfChart_target_mem h j hz
  have hzv : ((𝓡∂ 4).symm z).val = z := (𝓡∂ 4).right_inv hzr
  have hpos : 0 < z 0 := by rw [← hzv]; exact lHalfChart_target_pos h j hz
  have hqz : (q : Ambient) = ambientEquiv.symm (logMap z) := by
    have := congrArg (fun w => modelChart.symm w) hq
    rw [modelChart.left_inv (by simp), modelChart_symm_eq _ (by rw [hzv]; exact hpos), hzv] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  rw [hq, lHalfChart_symm_apply] at hm ⊢
  obtain ⟨p, hp⟩ := hm
  refine ⟨?_, hpos, ?_⟩
  · rw [← hp, lAmbChart_apply, hτ q p hp.symm, hqz]
  · rw [← hqz]
    exact ⟨q.2, p, hp⟩

/-- **Each chart of a local family is a smooth chart.** -/
def lChartDiffeo (h : LocalFamily src map) (i : ι) :
    @PartialDiffeomorph ℝ _ Ambient _ _ E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
      Ambient _ _ M _ (lChartedSpace h) ∞ :=
  letI := lChartedSpace h
  haveI := lIsManifold h
  { toPartialEquiv := (lAmbChart h i).symm.toPartialEquiv
    open_source := (lAmbChart h i).symm.open_source
    open_target := (lAmbChart h i).symm.open_target
    contMDiffOn_toFun := by
      rw [contMDiffOn_iff]
      refine ⟨(lAmbChart h i).symm.continuousOn, fun x y => ?_⟩
      obtain ⟨τ, hτ, hτeq⟩ := h.trans i (h.cover y).choose
      have hsm : ContDiffOn ℝ ∞ (fun p => expMap (ambientEquiv (τ p))) (overlapDom map i (h.cover y).choose) :=
        (contDiff_expMap.comp ambientEquiv.contDiff).comp_contDiffOn hτ
      have key : ∀ p ∈ (extChartAt 𝓘(ℝ, Ambient) x).target ∩ (extChartAt 𝓘(ℝ, Ambient) x).symm ⁻¹'
          ((lAmbChart h i).symm.source ∩ (lAmbChart h i).symm ⁻¹' (extChartAt (𝓡∂ 4) y).source),
          ∃ hp1 : p ∈ src i, map i ⟨p, hp1⟩ ∈ (lHalfChart h (h.cover y).choose).source ∧
            (lAmbChart h i).symm p = map i ⟨p, hp1⟩ := by
        rintro p ⟨-, hp1, hp2⟩
        simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
          id] at hp1 hp2
        change p ∈ (lAmbChart h i).target at hp1
        rw [lAmbChart_target] at hp1
        have he : (lAmbChart h i).symm p = map i ⟨p, hp1⟩ := lAmbChart_symm_apply h i ⟨p, hp1⟩
        rw [extChartAt_source] at hp2
        change (lAmbChart h i).symm p ∈ (lHalfChart h (h.cover y).choose).source at hp2
        rw [he] at hp2
        exact ⟨hp1, hp2, he⟩
      refine (hsm.mono fun p hp => ?_).congr fun p hp => ?_
      · obtain ⟨hp1, hp2, -⟩ := key p hp
        rw [lHalfChart_source] at hp2
        exact ⟨hp1, hp2⟩
      · obtain ⟨hp1, hp2, he⟩ := key p hp
        simp only [extChartAt_model_space_eq_id, Function.comp_apply]
        rw [extChartAt_coe]
        change ((lHalfChart h (h.cover y).choose) ((lAmbChart h i).symm p)).val = _
        rw [he]
        exact lForward_eq h i _ τ hτeq ⟨p, hp1⟩ hp2
    contMDiffOn_invFun := by
      rw [contMDiffOn_iff]
      refine ⟨(lAmbChart h i).continuousOn, fun x y => ?_⟩
      obtain ⟨τ, hτ, hτeq⟩ := h.trans (h.cover x).choose i
      have key : ∀ z ∈ (extChartAt (𝓡∂ 4) x).target ∩ (extChartAt (𝓡∂ 4) x).symm ⁻¹'
          ((lAmbChart h i).source ∩ (lAmbChart h i) ⁻¹' (extChartAt 𝓘(ℝ, Ambient) y).source),
          lAmbChart h i ((lHalfChart h (h.cover x).choose).symm ((𝓡∂ 4).symm z)) =
            τ (ambientEquiv.symm (logMap z)) ∧ 0 < z 0 ∧
            ambientEquiv.symm (logMap z) ∈ overlapDom map (h.cover x).choose i := by
        rintro z ⟨hz1, hz2, -⟩
        rw [extChartAt_target] at hz1
        rw [extChartAt_coe_symm] at hz2
        change (lHalfChart h (h.cover x).choose).symm ((𝓡∂ 4).symm z) ∈ (lAmbChart h i).source at hz2
        rw [lAmbChart_source] at hz2
        exact lBackward_eq h i _ τ hτeq hz1.2 hz1.1 hz2
      have hg : ContDiffOn ℝ ∞ (fun z : E4 => ambientEquiv.symm (logMap z)) {z : E4 | 0 < z 0} :=
        ambientEquiv.symm.contDiff.comp_contDiffOn contDiffOn_logMap
      have hsm := hτ.comp (hg.mono fun z hz => (key z hz).2.1) (fun z hz => (key z hz).2.2)
      refine hsm.congr fun z hz => ?_
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_apply, id]
      rw [extChartAt_coe_symm]
      exact (key z hz).1 }

theorem lChartDiffeo_source (h : LocalFamily src map) (i : ι) :
    letI := lChartedSpace h
    (lChartDiffeo h i).toPartialEquiv.source = src i := by
  change (lAmbChart h i).symm.source = src i
  rw [OpenPartialHomeomorph.symm_source, lAmbChart_target]

theorem lChartDiffeo_apply (h : LocalFamily src map) (i : ι) (p : Ambient) (hp : p ∈ src i) :
    letI := lChartedSpace h
    (lChartDiffeo h i).toPartialEquiv p = map i ⟨p, hp⟩ :=
  lAmbChart_symm_apply h i ⟨p, hp⟩

end localFamily

end Poincare4D.ThreeStageSmoothAtlas
