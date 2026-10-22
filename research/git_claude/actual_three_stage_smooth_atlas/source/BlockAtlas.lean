import KinkCharts
import Poincare4D.PlumbingInteriorHalfSpace

/-!
# CL-ACTUAL-THREE-STAGE-SMOOTH-ATLAS, CP3: smooth half-space atlas on every actual block interior

`blockAtlas_holds : blockAtlasTarget`.

**Model chart.** The existing `InteriorHalfSpace.modelChart` (`x ↦ (exp x₀, x₁, x₂, x₃)`) is read explicitly.
- `modelChart_val` identifies it with `expMap`.
- `modelChart_symm_eq` identifies its inverse on the positive half-space with `logMap`.
- Both are smooth: `contDiff_expMap` and `contDiffOn_logMap`, the latter on `{y₀ > 0}`.

**Generic atlas (`SmoothFamily`).** Take a covering family of genuine open charts `map i : src i → M` from
open subsets of `Ambient`, with transition formulas `τ` that are smooth on all of `Ambient`. Each chart gives
`halfChart i = modelChart ∘ ambientEquiv ∘ (map i)⁻¹`. Then:
- `transition_eq`: every transition is `expMap ∘ ambientEquiv ∘ τ ∘ ambientEquiv⁻¹ ∘ logMap` on the
  overlap. This gives `isManifoldOf`.
- `isInteriorPointOf`: every point is interior, since the normal coordinate is positive.
- `chartDiffeo`: every `map i` is a `PartialDiffeomorph` with source `src i`. The proof goes through
  `contMDiffOn_iff` in both directions, with `forward_eq` and `backward_eq`.

**The actual block (`blockFamily`).** The charts are the original `FiniteNormalGerms.outsideChart` and the port
disk charts of CP2, as maps into the non-boundary points of the actual block.
- *Interiority* comes from the original `localInclusion_mem_iff` and `outsideInclusion_mem_iff`.
- *Coverage* runs over every adjunction representative:
  - outside points either lie in the free base or lie on a port circle;
  - a patch point has `‖r₂‖ < normalRadius`, so it lies in the left-port chart, or `‖r₁‖ < normalRadius`, so
    it lies in the right-port chart (`diskChart_diskPoint`).
- *Transitions*:
  - the identity, between charts that agree on coordinates;
  - `plumbSwap` and its inverse, between the two charts of one kink;
  - vacuous, across kinks.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open InteriorHalfSpace (E4 euclideanProduct modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

/-! ### The normal-exponential model chart, made explicit -/

/-- `x ↦ (exp x₀, x₁, x₂, x₃)`. -/
def expMap (x : E4) : E4 := euclideanProduct.symm (Real.exp (x 0), (euclideanProduct x).2)

/-- `y ↦ (log y₀, y₁, y₂, y₃)`. -/
def logMap (y : E4) : E4 := euclideanProduct.symm (Real.log (y 0), (euclideanProduct y).2)

theorem expMap_zero (x : E4) : expMap x 0 = Real.exp (x 0) := rfl

theorem contDiff_expMap : ContDiff ℝ ∞ expMap := by
  unfold expMap
  exact euclideanProduct.symm.contDiff.comp
    ((Real.contDiff_exp.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff)).prodMk
      (contDiff_snd.comp euclideanProduct.contDiff))

theorem contDiffOn_logMap : ContDiffOn ℝ ∞ logMap {y | 0 < y 0} := by
  unfold logMap
  refine euclideanProduct.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk ?_ ?_)
  · exact Real.contDiffOn_log.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn)
      (fun y hy => ne_of_gt hy)
  · exact (contDiff_snd.comp euclideanProduct.contDiff).contDiffOn

theorem modelChart_val (x : E4) : (modelChart x).val = expMap x := by
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact InteriorHalfSpace.modelEmbedding_normal x
  · exact InteriorHalfSpace.modelEmbedding_tangent x k

theorem modelChart_symm_eq (q : EuclideanHalfSpace 4) (hq : 0 < q.val 0) :
    modelChart.symm q = logMap q.val := by
  have hm : modelChart (logMap q.val) = q := by
    apply Subtype.ext
    rw [modelChart_val]
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · change Real.exp (Real.log (q.val 0)) = q.val 0
      exact Real.exp_log hq
    · rfl
  conv_lhs => rw [← hm]
  exact modelChart.left_inv (by simp)

/-! ### A smooth half-space atlas from open charts of `Ambient` -/

section generic

variable {M : Type*} [TopologicalSpace M] {ι : Type*}

/-- A covering family of genuine open charts from open subsets of `Ambient`, with globally smooth
transition formulas on the overlaps. -/
structure SmoothFamily (src : ι → Set Ambient) (map : ∀ i, src i → M) : Prop where
  isOpen_src : ∀ i, IsOpen (src i)
  nonempty : ∀ i, Nonempty (src i)
  emb : ∀ i, IsOpenEmbedding (map i)
  cover : ∀ x : M, ∃ i, x ∈ range (map i)
  trans : ∀ i j, ∃ τ : Ambient → Ambient, ContDiff ℝ ∞ τ ∧
    ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p

variable {src : ι → Set Ambient} {map : ∀ i, src i → M}

/-- The `Ambient`-valued chart inverting `map i`. -/
def ambChart (h : SmoothFamily src map) (i : ι) : OpenPartialHomeomorph M Ambient :=
  haveI := h.nonempty i
  ((h.emb i).toOpenPartialHomeomorph (map i)).symm.trans
    ((h.isOpen_src i).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem ambChart_source (h : SmoothFamily src map) (i : ι) : (ambChart h i).source = range (map i) := by
  have := h.nonempty i
  simp [ambChart, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem ambChart_target (h : SmoothFamily src map) (i : ι) : (ambChart h i).target = src i := by
  have := h.nonempty i
  simp [ambChart, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem ambChart_apply (h : SmoothFamily src map) (i : ι) (p : src i) : ambChart h i (map i p) = p := by
  have := h.nonempty i
  have hl := ((h.emb i).toOpenPartialHomeomorph (map i)).left_inv (x := p) (by simp)
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hl
  simp only [ambChart, OpenPartialHomeomorph.trans_apply, hl, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

theorem ambChart_symm_apply (h : SmoothFamily src map) (i : ι) (p : src i) :
    (ambChart h i).symm p = map i p := by
  have hs : map i p ∈ (ambChart h i).source := by rw [ambChart_source]; exact mem_range_self p
  rw [← (ambChart h i).left_inv hs, ambChart_apply]

/-- The half-space chart. -/
def halfChart (h : SmoothFamily src map) (i : ι) : OpenPartialHomeomorph M (EuclideanHalfSpace 4) :=
  InteriorHalfSpace.convertChart ((ambChart h i).trans ambientEquiv.toHomeomorph.toOpenPartialHomeomorph)

theorem halfChart_source (h : SmoothFamily src map) (i : ι) : (halfChart h i).source = range (map i) := by
  simp [halfChart, ambChart_source]

theorem halfChart_apply (h : SmoothFamily src map) (i : ι) (p : src i) :
    halfChart h i (map i p) = modelChart (ambientEquiv (p : Ambient)) := by
  simp only [halfChart, InteriorHalfSpace.convertChart_apply, OpenPartialHomeomorph.trans_apply, ambChart_apply]
  rfl

theorem halfChart_symm_apply (h : SmoothFamily src map) (i : ι) (p : src i) :
    (halfChart h i).symm (modelChart (ambientEquiv (p : Ambient))) = map i p := by
  have hs : map i p ∈ (halfChart h i).source := by rw [halfChart_source]; exact mem_range_self p
  rw [← halfChart_apply h i p, (halfChart h i).left_inv hs]

theorem halfChart_target_mem (h : SmoothFamily src map) (i : ι) {q : EuclideanHalfSpace 4}
    (hq : q ∈ (halfChart h i).target) : ∃ p : src i, q = modelChart (ambientEquiv (p : Ambient)) := by
  have hs := (halfChart h i).map_target hq
  rw [halfChart_source] at hs
  obtain ⟨p, hp⟩ := hs
  refine ⟨p, ?_⟩
  rw [← halfChart_apply h i p, hp, (halfChart h i).right_inv hq]

theorem halfChart_target_pos (h : SmoothFamily src map) (i : ι) {q : EuclideanHalfSpace 4}
    (hq : q ∈ (halfChart h i).target) : 0 < q.val 0 := by
  obtain ⟨p, rfl⟩ := halfChart_target_mem h i hq
  exact InteriorHalfSpace.modelEmbedding_normal_pos _

/-- The charted space of a smooth family. -/
@[instance_reducible] def chartedSpaceOf (h : SmoothFamily src map) : ChartedSpace (EuclideanHalfSpace 4) M where
  atlas := range (halfChart h)
  chartAt x := halfChart h (h.cover x).choose
  mem_chart_source x := by rw [halfChart_source]; exact (h.cover x).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The transition of two half-space charts, read through the explicit model chart. -/
theorem transition_eq (h : SmoothFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p)
    {y : E4} (hy : (𝓡∂ 4).symm y ∈ ((halfChart h i).symm ≫ₕ halfChart h j).source)
    (hyr : y ∈ range (𝓡∂ 4)) :
    ((𝓡∂ 4) ∘ ((halfChart h i).symm ≫ₕ halfChart h j) ∘ (𝓡∂ 4).symm) y =
      expMap (ambientEquiv (τ (ambientEquiv.symm (logMap y)))) ∧ 0 < y 0 := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨h1, h2⟩ := hy
  rw [OpenPartialHomeomorph.symm_source] at h1
  obtain ⟨p, hp⟩ := halfChart_target_mem h i h1
  have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyr
  have hpos : 0 < y 0 := by rw [← hyv]; exact halfChart_target_pos h i h1
  rw [mem_preimage, hp, halfChart_symm_apply, halfChart_source] at h2
  obtain ⟨q, hq⟩ := h2
  have hq' := hτ p q hq.symm
  have hpy : (p : Ambient) = ambientEquiv.symm (logMap y) := by
    have := congrArg (fun z => modelChart.symm z) hp
    rw [modelChart.left_inv (by simp), modelChart_symm_eq _ (by rw [hyv]; exact hpos), hyv] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_, hpos⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
  rw [hp, halfChart_symm_apply, ← hq, halfChart_apply]
  change (modelChart (ambientEquiv (q : Ambient))).val = _
  rw [modelChart_val, hq', hpy]


theorem isManifoldOf (h : SmoothFamily src map) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ M _ (chartedSpaceOf h) := by
  let := chartedSpaceOf h
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  obtain ⟨τ, hτ, hτeq⟩ := h.trans i j
  have hsm : ContDiffOn ℝ ∞ (fun y => expMap (ambientEquiv (τ (ambientEquiv.symm (logMap y)))))
      {y : E4 | 0 < y 0} :=
    (contDiff_expMap.comp (ambientEquiv.contDiff.comp (hτ.comp ambientEquiv.symm.contDiff))).comp_contDiffOn
      contDiffOn_logMap
  refine (hsm.mono ?_).congr ?_
  · rintro y ⟨hy, hyr⟩
    exact (transition_eq h i j τ hτeq hy hyr).2
  · rintro y ⟨hy, hyr⟩
    exact (transition_eq h i j τ hτeq hy hyr).1

theorem isInteriorPointOf (h : SmoothFamily src map) (x : M) :
    @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ (chartedSpaceOf h) x := by
  let := chartedSpaceOf h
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


theorem forward_eq (h : SmoothFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (p : src i) (q : src j), map i p = map j q → (q : Ambient) = τ p)
    (p : src i) (hs : map i p ∈ (halfChart h j).source) :
    ((halfChart h j) (map i p)).val = expMap (ambientEquiv (τ p)) := by
  rw [halfChart_source] at hs
  obtain ⟨q, hq⟩ := hs
  rw [← hq, halfChart_apply, modelChart_val, hτ p q hq.symm]

theorem backward_eq (h : SmoothFamily src map) (i j : ι) (τ : Ambient → Ambient)
    (hτ : ∀ (q : src j) (p : src i), map j q = map i p → (p : Ambient) = τ q)
    {z : E4} (hzr : z ∈ range (𝓡∂ 4)) (hz : (𝓡∂ 4).symm z ∈ (halfChart h j).target)
    (hm : (halfChart h j).symm ((𝓡∂ 4).symm z) ∈ range (map i)) :
    ambChart h i ((halfChart h j).symm ((𝓡∂ 4).symm z)) = τ (ambientEquiv.symm (logMap z)) ∧ 0 < z 0 := by
  obtain ⟨q, hq⟩ := halfChart_target_mem h j hz
  have hzv : ((𝓡∂ 4).symm z).val = z := (𝓡∂ 4).right_inv hzr
  have hpos : 0 < z 0 := by rw [← hzv]; exact halfChart_target_pos h j hz
  have hqz : (q : Ambient) = ambientEquiv.symm (logMap z) := by
    have := congrArg (fun w => modelChart.symm w) hq
    rw [modelChart.left_inv (by simp), modelChart_symm_eq _ (by rw [hzv]; exact hpos), hzv] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_, hpos⟩
  rw [hq, halfChart_symm_apply] at hm ⊢
  obtain ⟨p, hp⟩ := hm
  rw [← hp, ambChart_apply, hτ q p hp.symm, hqz]

/-- **Each original chart is a smooth chart.** -/
def chartDiffeo (h : SmoothFamily src map) (i : ι) :
    @PartialDiffeomorph ℝ _ Ambient _ _ E4 _ _ Ambient _ (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
      Ambient _ _ M _ (chartedSpaceOf h) ∞ :=
  letI := chartedSpaceOf h
  haveI := isManifoldOf h
  { toPartialEquiv := (ambChart h i).symm.toPartialEquiv
    open_source := (ambChart h i).symm.open_source
    open_target := (ambChart h i).symm.open_target
    contMDiffOn_toFun := by
      rw [contMDiffOn_iff]
      refine ⟨(ambChart h i).symm.continuousOn, fun x y => ?_⟩
      obtain ⟨τ, hτ, hτeq⟩ := h.trans i (h.cover y).choose
      have hsm : ContDiffOn ℝ ∞ (fun p => expMap (ambientEquiv (τ p))) univ :=
        (contDiff_expMap.comp (ambientEquiv.contDiff.comp hτ)).contDiffOn
      refine (hsm.mono (subset_univ _)).congr ?_
      rintro p ⟨-, hp1, hp2⟩
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        Function.comp_apply, id] at hp1 hp2 ⊢
      change p ∈ (ambChart h i).target at hp1
      rw [ambChart_target] at hp1
      rw [extChartAt_coe]
      have he : (ambChart h i).symm p = map i ⟨p, hp1⟩ := ambChart_symm_apply h i ⟨p, hp1⟩
      rw [extChartAt_source] at hp2
      change (ambChart h i).symm p ∈ (halfChart h (h.cover y).choose).source at hp2
      rw [he] at hp2
      change ((halfChart h (h.cover y).choose) ((ambChart h i).symm p)).val = _
      rw [he]
      exact forward_eq h i _ τ hτeq ⟨p, hp1⟩ hp2
    contMDiffOn_invFun := by
      rw [contMDiffOn_iff]
      refine ⟨(ambChart h i).continuousOn, fun x y => ?_⟩
      obtain ⟨τ, hτ, hτeq⟩ := h.trans (h.cover x).choose i
      have hsm : ContDiffOn ℝ ∞ (fun z => τ (ambientEquiv.symm (logMap z))) {z : E4 | 0 < z 0} :=
        (hτ.comp ambientEquiv.symm.contDiff).comp_contDiffOn contDiffOn_logMap
      have key : ∀ z ∈ (extChartAt (𝓡∂ 4) x).target ∩ (extChartAt (𝓡∂ 4) x).symm ⁻¹'
          ((ambChart h i).source ∩ (ambChart h i) ⁻¹' (extChartAt 𝓘(ℝ, Ambient) y).source),
          ambChart h i ((halfChart h (h.cover x).choose).symm ((𝓡∂ 4).symm z)) =
            τ (ambientEquiv.symm (logMap z)) ∧ 0 < z 0 := by
        rintro z ⟨hz1, hz2, -⟩
        rw [extChartAt_target] at hz1
        rw [extChartAt_coe_symm] at hz2
        change (halfChart h (h.cover x).choose).symm ((𝓡∂ 4).symm z) ∈ (ambChart h i).source at hz2
        rw [ambChart_source] at hz2
        exact backward_eq h i _ τ hτeq hz1.2 hz1.1 hz2
      refine (hsm.mono fun z hz => (key z hz).2).congr fun z hz => ?_
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.comp_apply, id]
      rw [extChartAt_coe_symm]
      exact (key z hz).1 }

theorem chartDiffeo_source (h : SmoothFamily src map) (i : ι) :
    letI := chartedSpaceOf h
    (chartDiffeo h i).toPartialEquiv.source = src i := by
  change (ambChart h i).symm.source = src i
  rw [OpenPartialHomeomorph.symm_source, ambChart_target]

theorem chartDiffeo_apply (h : SmoothFamily src map) (i : ι) (p : Ambient) (hp : p ∈ src i) :
    letI := chartedSpaceOf h
    (chartDiffeo h i).toPartialEquiv p = map i ⟨p, hp⟩ :=
  ambChart_symm_apply h i ⟨p, hp⟩

end generic

/-! ### The actual block interior -/

section block

variable {n : ℕ}

open FiniteKinkPorts (Label center outerRadius)

theorem isOpen_blockInterior (sign : Fin n → Bool) : IsOpen (blockInterior sign) :=
  (FiniteKinkBoundary.isClosed_boundarySet sign).isOpen_compl

theorem localInclusion_interior_iff (sign : Fin n → Bool) (k : Fin n) (q : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.localInclusion sign k q ∈ blockInterior sign ↔
      ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).1‖ < normalRadius ∨
      ‖(KinkyPlumbing.closedRealization (sign k) (by norm_num : normalRadius ≤ portRadius) q).2‖ < normalRadius := by
  change ¬ _ ↔ _
  rw [FiniteKinkBoundary.localInclusion_mem_iff]
  change ¬ ((⟨k, q⟩ : FiniteKinkPlumbing.LocalPatches sign) ∈ FiniteKinkBoundary.localBoundary sign) ↔ _
  rw [FiniteKinkBoundary.localBoundary_iff]
  constructor
  · intro h
    by_contra h'
    exact h ⟨not_lt.mp (fun h1 => h' (Or.inl h1)), not_lt.mp (fun h2 => h' (Or.inr h2))⟩
  · rintro (h | h) ⟨h1, h2⟩
    · exact absurd h1 (not_le.mpr h)
    · exact absurd h2 (not_le.mpr h)

theorem outsideInclusion_interior_iff (sign : Fin n → Bool) (o : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign o ∈ blockInterior sign ↔
      ‖(o.1 : Plane)‖ < outerRadius n ∧ ‖(o.2 : Plane)‖ < normalRadius := by
  change ¬ _ ↔ _
  rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary, mem_compl_iff, not_not]
  rfl

theorem diskSource_norm_lt {a : Label n} {p : Ambient} (hp : p ∈ diskSource a) : ‖p.1‖ < outerRadius n := by
  have hc := FiniteKinkPorts.norm_center_le a
  have ht : ‖p.1‖ ≤ ‖center a‖ + dist p.1 (center a) := by
    rw [dist_eq_norm]
    calc ‖p.1‖ = ‖center a + (p.1 - center a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖center a‖ + ‖p.1 - center a‖ := norm_add_le _ _
  have := hp.1
  unfold outerRadius
  linarith

theorem diskChart_mem (sign : Fin n → Bool) (a : Label n) (p : diskSource a) :
    diskChart sign a p ∈ blockInterior sign := by
  by_cases hd : portRadius ≤ dist (p : Ambient).1 (center a)
  · rw [diskChart_out sign a p hd, outsideInclusion_interior_iff]
    exact ⟨diskSource_norm_lt p.2, p.2.2⟩
  · rw [diskChart_in sign a p (not_le.mp hd), localInclusion_interior_iff, realization_symm]
    unfold patchCoord portMap
    split_ifs
    · left
      change ‖KinkyPlumbing.planeTwist _ (p : Ambient).2‖ < _
      rw [norm_planeTwist]; exact p.2.2
    · right
      exact p.2.2

theorem outsideChart_mem (sign : Fin n → Bool) (p : FiniteNormalGerms.outsideSource n) :
    FiniteNormalGerms.outsideChart sign p ∈ blockInterior sign :=
  (outsideInclusion_interior_iff sign _).mpr ⟨p.2.1.1, p.2.2⟩

theorem diskChart_diskPoint (sign : Fin n → Bool) (a : Label n) (q : GlobalSelfPlumbing.LocalPatch (sign a.1))
    (hs : diskPoint sign a q ∈ diskSource a) :
    diskChart sign a ⟨diskPoint sign a q, hs⟩ = FiniteKinkPlumbing.localInclusion sign a.1 q := by
  rw [diskChart_le sign a _ (diskPoint_dist sign a q)]
  congr 1
  apply (homeo sign a.1).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (patchCoord_diskPoint sign a q)

/-- Chart sources: the original outside chart and the port disk charts. -/
def blockSrc : Option (Label n) → Set Ambient
  | none => FiniteNormalGerms.outsideSource n
  | some a => diskSource a

/-- Chart maps into the actual block interior. -/
def blockMap (sign : Fin n → Bool) : ∀ i : Option (Label n), blockSrc i → blockInterior sign
  | none, p => ⟨FiniteNormalGerms.outsideChart sign p, outsideChart_mem sign p⟩
  | some a, p => ⟨diskChart sign a p, diskChart_mem sign a p⟩

theorem outsideSource_nonempty : (FiniteNormalGerms.outsideSource n).Nonempty := by
  refine ⟨(Complex.I, 0), ⟨⟨?_, fun a => ?_⟩, by norm_num [normalRadius]⟩⟩
  · rw [Complex.norm_I]
    unfold outerRadius
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · rw [dist_eq_norm]
    have h := Complex.abs_im_le_norm (Complex.I - center a)
    have him : (Complex.I - center a).im = 1 := by simp [FiniteKinkPorts.center]
    rw [him, abs_one] at h
    norm_num [portRadius]
    linarith

theorem blockFamily (sign : Fin n → Bool) : SmoothFamily blockSrc (blockMap sign) where
  isOpen_src i := by
    cases i with
    | none => exact FiniteNormalGerms.isOpen_outsideSource n
    | some a => exact isOpen_diskSource a
  nonempty i := by
    cases i with
    | none => exact outsideSource_nonempty.to_subtype
    | some a => exact ⟨⟨(center a, 0), by rw [dist_self]; norm_num, by rw [norm_zero]; norm_num [normalRadius]⟩⟩
  emb i := by
    cases i with
    | none =>
      exact IsOpenEmbedding.of_comp _ (isOpen_blockInterior sign).isOpenEmbedding_subtypeVal
        (FiniteNormalGerms.isOpenEmbedding_outsideChart sign)
    | some a =>
      exact IsOpenEmbedding.of_comp _ (isOpen_blockInterior sign).isOpenEmbedding_subtypeVal
        (isOpenEmbedding_diskChart sign a)
  cover x := by
    obtain ⟨x, hx⟩ := x
    induction x using Quot.ind with
    | mk z =>
    cases z with
    | inr o =>
      have hg := (outsideInclusion_interior_iff sign o).mp hx
      by_cases hf : ∀ a : Label n, portRadius < dist (o.1 : Plane) (center a)
      · refine ⟨none, ⟨⟨((o.1 : Plane), (o.2 : Plane)), ⟨⟨hg.1, hf⟩, hg.2⟩⟩, ?_⟩⟩
        rfl
      · obtain ⟨a, ha⟩ := not_forall.mp hf
        have ha := not_lt.mp ha
        have hd : portRadius ≤ dist (o.1 : Plane) (center a) := by
          have := o.1.2.2
          rw [mem_iUnion, not_exists] at this
          exact not_lt.mp (this a)
        have hs : ((o.1 : Plane), (o.2 : Plane)) ∈ diskSource a :=
          ⟨by norm_num [portRadius] at ha ⊢; linarith, hg.2⟩
        refine ⟨some a, ⟨⟨_, hs⟩, ?_⟩⟩
        apply Subtype.ext
        change diskChart sign a ⟨_, hs⟩ = FiniteKinkPlumbing.outsideInclusion sign o
        rw [diskChart_out sign a _ hd]
    | inl c =>
      obtain ⟨k, q⟩ := c
      have hg := (localInclusion_interior_iff sign k q).mp hx
      have hb := cross_bound (homeo sign k q).2
      rcases hg with h1 | h2
      · have hs : diskPoint sign (k, true) q ∈ diskSource (k, true) := by
          refine ⟨(diskPoint_dist sign (k, true) q).trans_lt (by norm_num [portRadius]), ?_⟩
          change ‖(portMap sign (k, true) (homeo sign k q : Ambient) + (center (k, true), 0)).2‖ < normalRadius
          simp only [portMap, ite_true, Prod.snd_add, add_zero]
          change ‖KinkyPlumbing.planeTwist (sign k) (homeo sign k q : Ambient).1‖ < normalRadius
          rw [norm_planeTwist]
          exact h1
        exact ⟨some (k, true), ⟨⟨_, hs⟩, Subtype.ext (diskChart_diskPoint sign (k, true) q hs)⟩⟩
      · have hs : diskPoint sign (k, false) q ∈ diskSource (k, false) := by
          refine ⟨(diskPoint_dist sign (k, false) q).trans_lt (by norm_num [portRadius]), ?_⟩
          change ‖(portMap sign (k, false) (homeo sign k q : Ambient) + (center (k, false), 0)).2‖ < normalRadius
          simp only [portMap, Bool.false_eq_true, ite_false, Prod.snd_add, add_zero]
          exact h2
        exact ⟨some (k, false), ⟨⟨_, hs⟩, Subtype.ext (diskChart_diskPoint sign (k, false) q hs)⟩⟩
  trans i j := by
    cases i with
    | none =>
      cases j with
      | none =>
        refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
        exact congrArg Subtype.val ((FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective
          (congrArg Subtype.val hpq)).symm
      | some b =>
        refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
        exact diskChart_eq_outsideChart sign b q p (congrArg Subtype.val hpq).symm
    | some a =>
      cases j with
      | none =>
        refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
        exact (diskChart_eq_outsideChart sign a p q (congrArg Subtype.val hpq)).symm
      | some b =>
        obtain ⟨k, s⟩ := a
        obtain ⟨k', s'⟩ := b
        by_cases hk : k = k'
        · subst hk
          cases s <;> cases s'
          · refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
            exact congrArg Subtype.val ((diskChart_injective sign _) (congrArg Subtype.val hpq)).symm
          · refine ⟨plumbSwap sign k, contDiff_plumbSwap sign k, fun p q hpq => ?_⟩
            exact ((plumbing_overlap sign k p q).mp (congrArg Subtype.val hpq)).2
          · refine ⟨plumbSwapInv sign k, contDiff_plumbSwapInv sign k, fun p q hpq => ?_⟩
            have h := ((plumbing_overlap sign k q p).mp (congrArg Subtype.val hpq).symm).2
            rw [h, plumbSwap_leftInverse]
          · refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
            exact congrArg Subtype.val ((diskChart_injective sign _) (congrArg Subtype.val hpq)).symm
        · refine ⟨id, contDiff_id, fun p q hpq => ?_⟩
          exact (disjoint_left.mp (diskChart_disjoint sign (k, s) (k', s') hk) (mem_range_self p)
            ⟨q, (congrArg Subtype.val hpq).symm⟩).elim

end block

/-- **CP3, proved at its exact frozen type.** -/
theorem blockAtlas_holds : blockAtlasTarget := by
  intro n sign
  let h := blockFamily sign
  refine ⟨chartedSpaceOf h, isManifoldOf h, isInteriorPointOf h, fun a => ⟨chartDiffeo h (some a),
    chartDiffeo_source h (some a), fun p hp => ?_⟩, ⟨chartDiffeo h none, chartDiffeo_source h none,
      fun p hp => ?_⟩⟩
  · exact congrArg Subtype.val (chartDiffeo_apply h (some a) p hp)
  · exact congrArg Subtype.val (chartDiffeo_apply h none p hp)

end Poincare4D.ThreeStageSmoothAtlas

