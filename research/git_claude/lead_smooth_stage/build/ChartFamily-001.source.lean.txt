import StageInterior

/-!
# LEAD-CL-SMOOTH-STAGE, supplier: half-space chart families (generic)

* `Compat e e'`: the transition of two half-space charts lies in `contDiffGroupoid ∞ (𝓡∂ 4)`.
* `compat_of_local`: compatibility is local and passes through a third chart.
* `chartedOf`, `isManifoldOf`, `boundaryOf`: a covering, pairwise compatible family is a `C^∞` manifold with
  boundary, and its model boundary is any set that every chart reads as height `0`.
* `halfOf`: the half-space chart inverting an open embedding `g : src → X` of an open subset of `Ambient`
  (the same normal-exponential conversion as `ThreeStageSmoothAtlas.halfChart`), `halfOf_compat`, and
  `diffeoOf`: if `halfOf g` belongs to the family then `g` is a `PartialDiffeomorph` with source `src`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val modelChart_symm_eq)

abbrev H4 := EuclideanHalfSpace 4

section generic
variable {X : Type*} [TopologicalSpace X]

/-- Smooth compatibility of two half-space charts. -/
def Compat (e e' : OpenPartialHomeomorph X H4) : Prop :=
  e.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡∂ 4)

theorem Compat.symm {e e' : OpenPartialHomeomorph X H4} (h : Compat e e') : Compat e' e := by
  have h1 := (contDiffGroupoid ∞ (𝓡∂ 4)).symm h
  rwa [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] at h1

/-- Compatibility is local: it may be checked through a third chart near every point of the overlap. -/
theorem compat_of_local {e e' : OpenPartialHomeomorph X H4}
    (h : ∀ x ∈ (e.symm ≫ₕ e').source, ∃ f : OpenPartialHomeomorph X H4,
      e.symm x ∈ f.source ∧ Compat e f ∧ Compat f e') : Compat e e' := by
  refine (contDiffGroupoid ∞ (𝓡∂ 4)).locality fun x hx => ?_
  obtain ⟨f, hf, A, B⟩ := h x hx
  let s := e.target ∩ e.symm ⁻¹' f.source
  have hs : IsOpen s := by
    apply e.symm.continuousOn_toFun.isOpen_inter_preimage <;> apply OpenPartialHomeomorph.open_source
  have xs : x ∈ s := ⟨((mem_inter_iff _ _ _).1 hx).1, hf⟩
  refine ⟨s, hs, xs, ?_⟩
  have C : (e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e' ∈ contDiffGroupoid ∞ (𝓡∂ 4) :=
    (contDiffGroupoid ∞ (𝓡∂ 4)).trans A B
  have D : (e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e' ≈ (e.symm ≫ₕ e').restr s :=
    calc
      (e.symm ≫ₕ f) ≫ₕ f.symm ≫ₕ e' = e.symm ≫ₕ (f ≫ₕ f.symm) ≫ₕ e' := by
        simp only [OpenPartialHomeomorph.trans_assoc]
      _ ≈ e.symm ≫ₕ OpenPartialHomeomorph.ofSet f.source f.open_source ≫ₕ e' :=
        OpenPartialHomeomorph.EqOnSource.trans' (refl _)
          (OpenPartialHomeomorph.EqOnSource.trans' (OpenPartialHomeomorph.self_trans_symm _) (refl _))
      _ ≈ (e.symm ≫ₕ OpenPartialHomeomorph.ofSet f.source f.open_source) ≫ₕ e' := by
        rw [OpenPartialHomeomorph.trans_assoc]
      _ ≈ e.symm.restr s ≫ₕ e' := by rw [OpenPartialHomeomorph.trans_of_set']; apply refl
      _ ≈ (e.symm ≫ₕ e').restr s := by rw [OpenPartialHomeomorph.restr_trans]
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource C (Setoid.symm D)

theorem compat_of_disjoint {e e' : OpenPartialHomeomorph X H4} (h : Disjoint e.source e'.source) :
    Compat e e' :=
  compat_of_local fun x hx => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact absurd hx.2 (disjoint_left.mp h (e.map_target hx.1))

variable {ι : Type*}

/-- The charted space of a covering family. -/
@[instance_reducible] def chartedOf (c : ι → OpenPartialHomeomorph X H4) (hc : ∀ x, ∃ i, x ∈ (c i).source) :
    ChartedSpace H4 X where
  atlas := range c
  chartAt x := c (hc x).choose
  mem_chart_source x := (hc x).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem isManifoldOf (c : ι → OpenPartialHomeomorph X H4) (hc : ∀ x, ∃ i, x ∈ (c i).source)
    (h : ∀ i j, Compat (c i) (c j)) :
    @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ X _ (chartedOf c hc) := by
  let := chartedOf c hc
  have : HasGroupoid X (contDiffGroupoid ∞ (𝓡∂ 4)) := ⟨by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact h i j⟩
  exact IsManifold.mk' (𝓡∂ 4) ∞ X

theorem boundaryOf (c : ι → OpenPartialHomeomorph X H4) (hc : ∀ x, ∃ i, x ∈ (c i).source) (S : Set X)
    (hb : ∀ i, ∀ x ∈ (c i).source, (x ∈ S ↔ (c i x).val 0 = 0)) :
    @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 4) X _ (chartedOf c hc) = S := by
  let := chartedOf c hc
  ext x
  change (𝓡∂ 4).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace, extChartAt_coe]
  change (0 : ℝ) = ((c (hc x).choose) x).val 0 ↔ _
  rw [hb _ x (hc x).choose_spec]
  exact eq_comm

end generic

/-! ### The half-space chart of an open embedding of an open subset of `Ambient` -/

section half
variable {X : Type*} [TopologicalSpace X]

/-- An open embedding of a nonempty open subset of `Ambient`. -/
structure AmbientPatch (X : Type*) [TopologicalSpace X] where
  src : Set Ambient
  map : src → X
  isOpen_src : IsOpen src
  nonempty : Nonempty src
  emb : IsOpenEmbedding map

namespace AmbientPatch
variable (A B : AmbientPatch X)

/-- The `Ambient`-valued chart inverting `A.map`. -/
def amb : OpenPartialHomeomorph X Ambient :=
  haveI := A.nonempty
  (A.emb.toOpenPartialHomeomorph A.map).symm.trans
    (A.isOpen_src.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem amb_source : A.amb.source = range A.map := by
  have := A.nonempty
  simp [amb, IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem amb_target : A.amb.target = A.src := by
  have := A.nonempty
  simp [amb, IsOpenEmbedding.toOpenPartialHomeomorph_target, IsOpenEmbedding.toOpenPartialHomeomorph_source]

theorem amb_apply (p : A.src) : A.amb (A.map p) = p := by
  have := A.nonempty
  have hl := (A.emb.toOpenPartialHomeomorph A.map).left_inv (x := p) (by simp)
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hl
  simp only [amb, OpenPartialHomeomorph.trans_apply, hl, IsOpenEmbedding.toOpenPartialHomeomorph_apply]

theorem amb_symm_apply (p : A.src) : A.amb.symm p = A.map p := by
  have hs : A.map p ∈ A.amb.source := by rw [amb_source]; exact mem_range_self p
  rw [← A.amb.left_inv hs, amb_apply]

/-- The half-space chart. -/
def half : OpenPartialHomeomorph X H4 :=
  InteriorHalfSpace.convertChart (A.amb.trans ambientEquiv.toHomeomorph.toOpenPartialHomeomorph)

theorem half_source : A.half.source = range A.map := by
  simp [half, amb_source]

theorem half_apply (p : A.src) : A.half (A.map p) = modelChart (ambientEquiv (p : Ambient)) := by
  simp only [half, InteriorHalfSpace.convertChart_apply, OpenPartialHomeomorph.trans_apply, amb_apply]
  rfl

theorem half_symm_apply (p : A.src) : A.half.symm (modelChart (ambientEquiv (p : Ambient))) = A.map p := by
  have hs : A.map p ∈ A.half.source := by rw [half_source]; exact mem_range_self p
  rw [← half_apply A p, A.half.left_inv hs]

theorem half_target_mem {q : H4} (hq : q ∈ A.half.target) :
    ∃ p : A.src, q = modelChart (ambientEquiv (p : Ambient)) := by
  have hs := A.half.map_target hq
  rw [half_source] at hs
  obtain ⟨p, hp⟩ := hs
  refine ⟨p, ?_⟩
  rw [← half_apply A p, hp, A.half.right_inv hq]

theorem half_pos (x : X) : 0 < (A.half x).val 0 :=
  InteriorHalfSpace.convertChart_normal_pos _ x

theorem half_target_pos {q : H4} (hq : q ∈ A.half.target) : 0 < q.val 0 := by
  obtain ⟨p, rfl⟩ := half_target_mem A hq
  exact InteriorHalfSpace.modelEmbedding_normal_pos _

theorem logMap_expMap (u : E4) : logMap (expMap u) = u := by
  have h := modelChart_symm_eq (modelChart u) (InteriorHalfSpace.modelEmbedding_normal_pos _)
  rw [modelChart.left_inv (by simp), modelChart_val] at h
  exact h.symm

/-- One direction of the transition, read through the explicit model chart. -/
theorem transition_eq (τ : Ambient → Ambient)
    (hτ : ∀ (p : A.src) (q : B.src), A.map p = B.map q → (q : Ambient) = τ p)
    {y : E4} (hy : (𝓡∂ 4).symm y ∈ (A.half.symm ≫ₕ B.half).source) (hyr : y ∈ range (𝓡∂ 4)) :
    ((𝓡∂ 4) ∘ (A.half.symm ≫ₕ B.half) ∘ (𝓡∂ 4).symm) y =
      expMap (ambientEquiv (τ (ambientEquiv.symm (logMap y)))) ∧ 0 < y 0 := by
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨h1, h2⟩ := hy
  rw [OpenPartialHomeomorph.symm_source] at h1
  obtain ⟨p, hp⟩ := half_target_mem A h1
  have hyv : ((𝓡∂ 4).symm y).val = y := (𝓡∂ 4).right_inv hyr
  have hpos : 0 < y 0 := by rw [← hyv]; exact half_target_pos A h1
  rw [mem_preimage, hp, half_symm_apply, half_source] at h2
  obtain ⟨q, hq⟩ := h2
  have hq' := hτ p q hq.symm
  have hpy : (p : Ambient) = ambientEquiv.symm (logMap y) := by
    have := congrArg (fun z => modelChart.symm z) hp
    rw [modelChart.left_inv (by simp), modelChart_symm_eq _ (by rw [hyv]; exact hpos), hyv] at this
    rw [this, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_, hpos⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply]
  rw [hp, half_symm_apply, ← hq, half_apply]
  change (modelChart (ambientEquiv (q : Ambient))).val = _
  rw [modelChart_val, hq', hpy]

theorem transition_contDiffOn (τ : Ambient → Ambient) (hs : ContDiff ℝ ∞ τ)
    (hτ : ∀ (p : A.src) (q : B.src), A.map p = B.map q → (q : Ambient) = τ p) :
    ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (A.half.symm ≫ₕ B.half) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' (A.half.symm ≫ₕ B.half).source ∩ range (𝓡∂ 4)) := by
  have hsm : ContDiffOn ℝ ∞ (fun y => expMap (ambientEquiv (τ (ambientEquiv.symm (logMap y)))))
      {y : E4 | 0 < y 0} :=
    (contDiff_expMap.comp (ambientEquiv.contDiff.comp (hs.comp ambientEquiv.symm.contDiff))).comp_contDiffOn
      contDiffOn_logMap
  refine (hsm.mono ?_).congr ?_
  · rintro y ⟨hy, hyr⟩
    exact (transition_eq A B τ hτ hy hyr).2
  · rintro y ⟨hy, hyr⟩
    exact (transition_eq A B τ hτ hy hyr).1

/-- Two patches with smooth transition formulas in both directions are compatible. -/
theorem half_compat (τ τ' : Ambient → Ambient) (hs : ContDiff ℝ ∞ τ) (hs' : ContDiff ℝ ∞ τ')
    (hτ : ∀ (p : A.src) (q : B.src), A.map p = B.map q → (q : Ambient) = τ p)
    (hτ' : ∀ (q : B.src) (p : A.src), B.map q = A.map p → (p : Ambient) = τ' q) :
    Compat A.half B.half := by
  refine mem_groupoid_of_pregroupoid.mpr ⟨transition_contDiffOn A B τ hs hτ, ?_⟩
  have h := transition_contDiffOn B A τ' hs' hτ'
  have he : (A.half.symm ≫ₕ B.half).symm = B.half.symm ≫ₕ A.half := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  rw [← OpenPartialHomeomorph.symm_source, he]
  exact h

end AmbientPatch
end half

end Poincare4D.SmoothStageLead
