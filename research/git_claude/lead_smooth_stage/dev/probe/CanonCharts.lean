import ChartFamily

/-!
# LEAD-CL-SMOOTH-STAGE, supplier: canonical block charts of the Stage

* `AmbientPatch.diffeoOf`: in the manifold of a pairwise compatible covering family that contains `A.half`,
  the open embedding `A.map` is a `PartialDiffeomorph` with source exactly `A.src`.
* `canonChart T m d hd v i`: the half-space chart of `Stage T m` inverting the literal block chart map
  `p ↦ blockIn T m d hd v (blockMap (T.sign d v) i p)`; its source is the image of `blockSrc i`.
* `canon_compat`: any two canonical charts are smoothly compatible (the original transitions inside one
  block, disjoint sources for distinct blocks).
* `canon_reads`: no point of a canonical chart is a physical-boundary point, and its height is positive.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4 modelChart)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)
open PlacementContractR3 (Stage blockIn physicalBoundary)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap modelChart_val modelChart_symm_eq
  blockSrc blockMap blockFamily)

section generic
variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- **The open embedding of a patch is a partial diffeomorphism** of every manifold whose atlas contains
its half-space chart. -/
def AmbientPatch.diffeoOf (A : AmbientPatch X) (c : ι → OpenPartialHomeomorph X H4)
    (hc : ∀ x, ∃ i, x ∈ (c i).source) (h : ∀ i j, Compat (c i) (c j)) (i₀ : ι) (hi : c i₀ = A.half) :
    @PartialDiffeomorph ℝ _ Ambient _ _ E4 _ _ Ambient _ H4 _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
      Ambient _ _ X _ (chartedOf c hc) ∞ :=
  letI := chartedOf c hc
  haveI := isManifoldOf c hc h
  have hmem : A.half ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨i₀, hi⟩
  have hrefl : OpenPartialHomeomorph.refl Ambient ∈ IsManifold.maximalAtlas 𝓘(ℝ, Ambient) ∞ Ambient := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Ambient)) (n := ∞) (0 : Ambient)
    rwa [chartAt_self_eq] at this
  { toPartialEquiv := A.amb.symm.toPartialEquiv
    open_source := A.amb.symm.open_source
    open_target := A.amb.symm.open_target
    contMDiffOn_toFun := by
      have hmaps : MapsTo A.amb.symm A.amb.symm.source A.half.source := by
        intro p hp
        rw [AmbientPatch.half_source, ← AmbientPatch.amb_source]
        exact A.amb.symm.map_source hp
      refine (contMDiffOn_iff_of_mem_maximalAtlas' hrefl hmem (fun _ _ => mem_univ _) hmaps).mpr ?_
      have hsm : ContDiffOn ℝ ∞ (fun p : Ambient => expMap (ambientEquiv p)) univ :=
        (contDiff_expMap.comp ambientEquiv.contDiff).contDiffOn
      refine (hsm.mono (subset_univ _)).congr ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [OpenPartialHomeomorph.symm_source, AmbientPatch.amb_target] at hp
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
        OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, id]
      rw [A.amb_symm_apply ⟨p, hp⟩, A.half_apply ⟨p, hp⟩]
      exact modelChart_val _
    contMDiffOn_invFun := by
      have hsub : A.amb.symm.target ⊆ A.half.source := by
        rw [OpenPartialHomeomorph.symm_target, AmbientPatch.half_source, AmbientPatch.amb_source]
      refine (contMDiffOn_iff_of_mem_maximalAtlas' hmem hrefl hsub (fun _ _ => mem_univ _)).mpr ?_
      have hsm : ContDiffOn ℝ ∞ (fun z : E4 => ambientEquiv.symm (logMap z)) {z : E4 | 0 < z 0} :=
        ambientEquiv.symm.contDiff.comp_contDiffOn contDiffOn_logMap
      have key : ∀ z ∈ A.half.extend (𝓡∂ 4) '' A.amb.symm.target, 0 < z 0 ∧
          ((OpenPartialHomeomorph.refl Ambient).extend 𝓘(ℝ, Ambient) ∘ A.amb ∘ (A.half.extend (𝓡∂ 4)).symm) z =
            ambientEquiv.symm (logMap z) := by
        rintro _ ⟨x, hx, rfl⟩
        rw [OpenPartialHomeomorph.symm_target, AmbientPatch.amb_source] at hx
        obtain ⟨p, rfl⟩ := hx
        have hsrc : A.map p ∈ A.half.source := by rw [AmbientPatch.half_source]; exact mem_range_self p
        refine ⟨A.half_pos _, ?_⟩
        simp only [Function.comp_apply]
        rw [OpenPartialHomeomorph.extend_left_inv _ hsrc, A.amb_apply]
        simp only [OpenPartialHomeomorph.extend_coe, Function.comp_apply, OpenPartialHomeomorph.refl_apply,
          modelWithCornersSelf_coe, id]
        rw [A.half_apply p]
        change (p : Ambient) = ambientEquiv.symm (logMap (modelChart (ambientEquiv (p : Ambient))).val)
        rw [modelChart_val, AmbientPatch.logMap_expMap, ContinuousLinearEquiv.symm_apply_apply]
      exact (hsm.mono fun z hz => (key z hz).1).congr fun z hz => (key z hz).2 }

theorem AmbientPatch.diffeoOf_source (A : AmbientPatch X) (c : ι → OpenPartialHomeomorph X H4)
    (hc : ∀ x, ∃ i, x ∈ (c i).source) (h : ∀ i j, Compat (c i) (c j)) (i₀ : ι) (hi : c i₀ = A.half) :
    letI := chartedOf c hc
    (A.diffeoOf c hc h i₀ hi).toPartialEquiv.source = A.src := by
  change A.amb.symm.source = A.src
  rw [OpenPartialHomeomorph.symm_source, AmbientPatch.amb_target]

theorem AmbientPatch.diffeoOf_apply (A : AmbientPatch X) (c : ι → OpenPartialHomeomorph X H4)
    (hc : ∀ x, ∃ i, x ∈ (c i).source) (h : ∀ i j, Compat (c i) (c j)) (i₀ : ι) (hi : c i₀ = A.half)
    (p : Ambient) (hp : p ∈ A.src) :
    letI := chartedOf c hc
    (A.diffeoOf c hc h i₀ hi).toPartialEquiv p = A.map ⟨p, hp⟩ :=
  A.amb_symm_apply ⟨p, hp⟩

end generic

variable (T : LevelTree) (m : ℕ)

/-- The canonical block chart map as an `AmbientPatch` of the Stage. -/
def canonPatch (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    AmbientPatch (Stage T m) where
  src := blockSrc i
  map := stageBlockMap T m d hd v i
  isOpen_src := (blockFamily (T.sign d v)).isOpen_src i
  nonempty := (blockFamily (T.sign d v)).nonempty i
  emb := isOpenEmbedding_stageBlockMap T m d hd v i

/-- **The canonical half-space chart of the Stage on a block chart.** -/
def canonChart (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    OpenPartialHomeomorph (Stage T m) H4 :=
  (canonPatch T m d hd v i).half

theorem canonChart_source (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    (canonChart T m d hd v i).source = range (stageBlockMap T m d hd v i) :=
  (canonPatch T m d hd v i).half_source

theorem canonChart_apply (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (p : blockSrc i) :
    canonChart T m d hd v i (stageBlockMap T m d hd v i p) = modelChart (ambientEquiv (p : Ambient)) :=
  (canonPatch T m d hd v i).half_apply p

theorem canonChart_source_subset (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    (canonChart T m d hd v i).source ⊆ interiorImage T m d hd v := by
  rw [canonChart_source]
  rintro _ ⟨p, rfl⟩
  exact stageBlockMap_mem T m d hd v i p

/-- Every block-interior point lies in a canonical chart. -/
theorem exists_canonChart {x : Stage T m} (hx : x ∈ interiorRegion T m) :
    ∃ (d : ℕ) (hd : d ≤ m) (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
      x ∈ (canonChart T m d hd v i).source := by
  obtain ⟨d, hx⟩ := mem_iUnion.mp hx
  obtain ⟨v, p, hp, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨i, q, hq⟩ := (blockFamily (T.sign d.val v)).cover ⟨p, hp⟩
  refine ⟨d.val, by omega, v, i, ?_⟩
  rw [canonChart_source]
  refine ⟨q, ?_⟩
  change blockIn T m d.val _ v (blockMap (T.sign d.val v) i q).val = _
  rw [hq]

theorem canon_compat_same (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i j : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    Compat (canonChart T m d hd v i) (canonChart T m d hd v j) := by
  obtain ⟨τ, hτ, hτeq⟩ := (blockFamily (T.sign d v)).trans i j
  obtain ⟨τ', hτ', hτeq'⟩ := (blockFamily (T.sign d v)).trans j i
  refine AmbientPatch.half_compat (canonPatch T m d hd v i) (canonPatch T m d hd v j) τ τ' hτ hτ' ?_ ?_
  · intro p q hpq
    exact hτeq p q (Subtype.ext (blockIn_injective T m d hd v hpq))
  · intro q p hqp
    exact hτeq' q p (Subtype.ext (blockIn_injective T m d hd v hqp))

/-- **Any two canonical charts of the Stage are smoothly compatible.** -/
theorem canon_compat (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (d' : ℕ) (hd' : d' ≤ m) (v' : Vertex T d')
    (i' : Option (FiniteKinkPorts.Label (T.kinkCount d' v'))) :
    Compat (canonChart T m d hd v i) (canonChart T m d' hd' v' i') := by
  by_cases h : (⟨d, v⟩ : Index T) = ⟨d', v'⟩
  · cases h
    exact canon_compat_same T m d hd v i i'
  · exact compat_of_disjoint ((disjoint_interiorImage T m hd hd' v v' h).mono
      (canonChart_source_subset T m d hd v i) (canonChart_source_subset T m d' hd' v' i'))

/-- A canonical chart reads the physical boundary correctly: it contains no boundary point and its height is
positive. -/
theorem canon_reads (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) (x : Stage T m)
    (hx : x ∈ (canonChart T m d hd v i).source) :
    (x ∈ physicalBoundary T m ↔ ((canonChart T m d hd v i) x).val 0 = 0) := by
  constructor
  · intro hb
    exact absurd hb (interiorImage_not_physicalBoundary T m d hd v (canonChart_source_subset T m d hd v i hx))
  · intro h0
    exact absurd h0 (ne_of_gt ((canonPatch T m d hd v i).half_pos x))

end Poincare4D.SmoothStageLead
