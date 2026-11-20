import I5XHalfSpaceExtension
import DifferentialGeometry.Topology.Manifold.ClosedBall
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.LocallyFlat.Smooth
import DifferentialGeometry.Topology.Manifold.ImmersionDifferential
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
The relative ambient extension of a smooth closed cell, adapted from
`DifferentialGeometry.Topology.Handle.Extension`,
`DifferentialGeometry.Topology.Embedding.Extension` and
`DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed`.
-/

noncomputable section
set_option autoImplicit false

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

private theorem exists_contDiff_extension_of_local
    {M : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ∞} {f : M → V} {g : M → F} {K : Set M}
    (hK : IsClosed (f '' K))
    (hloc : ∀ x ∈ K, ∃ U ∈ 𝓝 (f x), ∃ G : V → F, ContDiffOn ℝ n G U ∧
      ∀ y ∈ K, f y ∈ U → G (f y) = g y) :
    ∃ G : V → F, ContDiff ℝ n G ∧ EqOn (G ∘ f) g K := by
  let C : V → Set F := fun z => {v | ∀ x ∈ K, f x = z → v = g x}
  have hC (z : V) : Convex ℝ (C z) := by
    rw [convex_iff_add_mem]
    intro a ha b hb s t _ _ hsum x hx hfx
    rw [ha x hx hfx, hb x hx hfx, ← add_smul, hsum, one_smul]
  have hlocal (z : V) : ∃ U ∈ 𝓝 z, ∃ G : V → F,
      ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, F) n G U ∧ ∀ y ∈ U, G y ∈ C y := by
    by_cases hz : z ∈ f '' K
    · obtain ⟨x, hx, rfl⟩ := hz
      obtain ⟨U, hU, G, hG, hGf⟩ := hloc x hx
      refine ⟨U, hU, G, hG.contMDiffOn, ?_⟩
      intro y hy x' hx' hxy
      subst y
      exact hGf x' hx' hy
    · refine ⟨(f '' K)ᶜ, hK.isOpen_compl.mem_nhds hz, 0, contMDiffOn_const, ?_⟩
      intro y hy x hx hxy
      exact False.elim (hy ⟨x, hx, hxy⟩)
  obtain ⟨G, hG⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, V)) (n := n) hC hlocal
  exact ⟨G, G.contMDiff.contDiff, fun x hx => hG (f x) x hx rfl⟩

private theorem exists_contDiffOn_local_extension_of_model_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {V C : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → V} {g : M → F} {x : M}
    (h : IsImmersionAtOfComplement C I 𝓘(ℝ, V) ∞ f x)
    (hf : IsInducing f) (hg : ContMDiff I 𝓘(ℝ, F) ∞ g)
    (hext : ∀ {W : Set E} {φ : E → F} {z : E}, IsOpen W →
      ContDiffOn ℝ ∞ φ (W ∩ range I) → z ∈ W →
        ∃ G : E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝[range I] z] φ) :
    ∃ U : Set V, IsOpen U ∧ f x ∈ U ∧ ∃ G : V → F,
      ContDiffOn ℝ ∞ G U ∧ ∀ y, f y ∈ U → G (f y) = g y := by
  let A : Set E := I.symm ⁻¹' h.domChart.target
  have hA : IsOpen A := h.domChart.open_target.preimage I.continuous_symm
  have hxA : (h.domChart.extend I) x ∈ A := by
    change I.symm (I (h.domChart x)) ∈ h.domChart.target
    rw [I.left_inv]
    exact h.domChart.map_source h.mem_domChart_source
  have hread : ContDiffOn ℝ ∞ (g ∘ (h.domChart.extend I).symm) (A ∩ range I) := by
    change ContDiffOn ℝ ∞ (g ∘ (h.domChart.extend I).symm)
      ((I.symm ⁻¹' h.domChart.target) ∩ range I)
    rw [← I.image_eq]
    exact (hg.comp_contMDiffOn
      (contMDiffOn_extend_symm h.domChart_mem_maximalAtlas)).contDiffOn
  obtain ⟨G₀, hG₀, hG₀eq⟩ :=
    hext hA hread hxA
  let Ψ : V → E × C :=
    h.equiv.symm ∘ h.codChart.extend 𝓘(ℝ, V)
  have hΨ : ContDiffOn ℝ ∞ Ψ h.codChart.source :=
    h.contMDiffOn_equiv_symm_extend_codChart.contDiffOn
  have hkey (y : M) (hy : y ∈ h.domChart.source) :
      Ψ (f y) = ((h.domChart.extend I) y, 0) := by
    exact h.equiv_symm_extend_codChart_apply hy
  let G : V → F := fun z => G₀ (Ψ z).1
  have hG : ContDiffOn ℝ ∞ G h.codChart.source := hG₀.comp_contDiffOn hΨ.fst
  have ht : Tendsto (h.domChart.extend I) (𝓝 x)
      (𝓝[range I] (h.domChart.extend I) x) :=
    le_of_eq (h.domChart.map_extend_nhds h.mem_domChart_source)
  have heq : ∀ᶠ y in 𝓝 x, G (f y) = g y := by
    filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source,
      hG₀eq.comp_tendsto ht] with y hy hyeq
    change G₀ (Ψ (f y)).1 = g y
    rw [hkey y hy]
    change G₀ ((h.domChart.extend I) y) =
      g ((h.domChart.extend I).symm ((h.domChart.extend I) y)) at hyeq
    rwa [(h.domChart.extend I).left_inv (by rwa [h.domChart.extend_source])] at hyeq
  obtain ⟨W, hW, hWA⟩ := hf.isOpen_iff.1 (isOpen_interior (s := {y | G (f y) = g y}))
  have hxW : f x ∈ W := by
    change x ∈ f ⁻¹' W
    rw [hWA]
    exact mem_interior_iff_mem_nhds.mpr heq
  refine ⟨h.codChart.source ∩ W, h.codChart.open_source.inter hW,
    ⟨h.mem_codChart_source, hxW⟩, G, hG.mono inter_subset_left, ?_⟩
  intro y hy
  have hyA : y ∈ interior {z | G (f z) = g z} := by
    rw [← hWA]
    exact hy.2
  exact (interior_subset (s := {z | G (f z) = g z})) hyA

theorem exists_contDiff_closedCell_extension (m : ℕ)
    {u : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))}
    (hu : Manifold.IsImmersion (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ u) :
    ∃ F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      ContDiff ℝ ∞ F ∧
      (∀ x : ClosedCell (m + 1), F x.val = u x) ∧
      ∀ x : ClosedCell (m + 1), Function.Bijective (fderiv ℝ F x.val) := by
  let i : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := Subtype.val
  have hi : IsSmoothEmbedding (𝓡∂ (m + 1)) (𝓡 (m + 1)) ∞ i :=
    DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_closedCell_inclusion m
  have hK : IsClosed (i '' (univ : Set (ClosedCell (m + 1)))) := by
    have heq : i '' (univ : Set (ClosedCell (m + 1))) = {x | ‖x‖ ≤ 1} := by
      ext x
      exact ⟨fun ⟨y, _, h⟩ => h ▸ y.property, fun hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩⟩
    rw [heq]
    exact isClosed_le continuous_norm continuous_const
  obtain ⟨F, hF, hFu⟩ := exists_contDiff_extension_of_local (n := (⊤ : ℕ∞)) hK (by
    intro x _
    obtain ⟨U,hU,hxU,G,hG,hGu⟩ := exists_contDiffOn_local_extension_of_model_extension
      (hi.isImmersion.isImmersionOfComplement_complement x) hi.isEmbedding.isInducing hu.contMDiff
      (fun hW hφ hz => exists_contDiff_extension_halfspace_local hW hφ hz)
    exact ⟨U,hU.mem_nhds hxU,G,hG,fun y _ hy => hGu y hy⟩)
  have hcomp : F ∘ (Subtype.val : ClosedCell (m + 1) →
      EuclideanSpace ℝ (Fin (m + 1))) = u := by
    funext x
    exact hFu (Set.mem_univ x)
  refine ⟨F, hF, fun x => congrFun hcomp x, ?_⟩
  intro x
  let : FiniteDimensional ℝ (TangentSpace (𝓡∂ (m + 1)) x) := by
    change FiniteDimensional ℝ (EuclideanSpace ℝ (Fin (m + 1)))
    infer_instance
  have hi := DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
    (𝓡∂ (m + 1)) (𝓡 (m + 1)) u x (hu.isImmersionAt x)
  rw [← hcomp, mfderiv_comp x
    (hF.contMDiff.mdifferentiable (by simp) x.val)
    ((closedCellInclusion_contMDiff m).mdifferentiable (by simp) x),
    mfderiv_eq_fderiv] at hi
  have hs : Function.Surjective ((fderiv ℝ F x.val).comp
      (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
        (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x)) :=
    LinearMap.surjective_of_injective
      (f := ((fderiv ℝ F x.val).comp
        (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
          (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x)).toLinearMap) hi
  change Function.Surjective (fun v : TangentSpace (𝓡∂ (m + 1)) x =>
    fderiv ℝ F x.val (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
      (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x v)) at hs
  have hFsurj : Function.Surjective (fderiv ℝ F x.val) :=
    Function.Surjective.of_comp (f := fderiv ℝ F x.val)
      (g := mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1))
        (Subtype.val : ClosedCell (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) x) hs
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ F x.val).toLinearMap)).mpr hFsurj, hFsurj⟩

end Poincare4D.H1.Handle.I5X
