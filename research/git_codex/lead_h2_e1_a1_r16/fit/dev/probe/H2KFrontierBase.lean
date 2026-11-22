import H2KSqueezeInterior
import H2KSlabSeeds

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem frontier_rawShell_covered (O : AnchoredOutput seed) (i : ℕ) (j k : CutRole)
    {S : Set (W U)} (hS : S ⊆ whole O i) (hK : IsCompact S)
    (hread : S = tail (canonicalWindows O) (cutIndex O i j) \
        interior (tail (canonicalWindows O) (cutIndex O i k))) (s : Bool) :
    frontier (smoothImage O i hS) ⊆
      (rawCut O i j ∪ rawCut O i k) ∪
        (capAt O i s (smoothImage O i hS) ∪ capAt O i (!s) (smoothImage O i hS)) := by
  intro x hx
  have hcl : x ∈ smoothImage O i hS := (smoothImage_compact O i hK hS).isClosed.frontier_subset hx
  have hb := squeezeScale_pos O i
  have hb' := squeezeScale_le O i
  obtain ⟨p,rfl⟩ := hcl
  let f := smoothTrack O i (1,⟨p.val,hS p.property⟩)
  have hf : f ∈ smoothImage O i hS := ⟨p,rfl⟩
  by_cases hj : p.val ∈ originalCut O i j
  · exact Or.inl (Or.inl ⟨⟨p.val,hj⟩,rfl⟩)
  by_cases hk : p.val ∈ originalCut O i k
  · exact Or.inl (Or.inr ⟨⟨p.val,hk⟩,rfl⟩)
  by_cases hz : level U p.val = 0
  · have hh : f ∈ capAt O i false (smoothImage O i hS) := by
      refine ⟨hf,?_⟩
      change level U f-squeezeScale O i/2 = 0
      dsimp [f]
      rw [smoothTrack_finish_level,hz,(smoothSqueeze_endpoints hb hb').1,sub_self]
    exact Or.inr (match s with | false => Or.inl hh | true => Or.inr hh)
  by_cases ho : level U p.val = 1
  · have hh : f ∈ capAt O i true (smoothImage O i hS) := by
      refine ⟨hf,?_⟩
      change 1-squeezeScale O i/2-level U f = 0
      dsimp [f]
      rw [smoothTrack_finish_level,ho,(smoothSqueeze_endpoints hb hb').2,sub_self]
    exact Or.inr (match s with | false => Or.inr hh | true => Or.inl hh)
  have hr : level U p.val ∈ Icc (0:ℝ) 1 := p.val.val.2.property
  have hpc : p.val ∈ tail (canonicalWindows O) (cutIndex O i j) ∧
      p.val ∉ interior (tail (canonicalWindows O) (cutIndex O i k)) := hread ▸ p.property
  have hi : p.val ∈ interior (tail (canonicalWindows O) (cutIndex O i j)) := by
    by_contra hi
    exact hj ⟨subset_closure hpc.1,hi⟩
  have hn : p.val ∉ tail (canonicalWindows O) (cutIndex O i k) := by
    intro h
    exact hk ⟨subset_closure h,hpc.2⟩
  have hI : p.val ∈ interior S := by
    have hyp : interior (tail (canonicalWindows O) (cutIndex O i j)) \ tail (canonicalWindows O) (cutIndex O i k) ⊆ S := by
      rw [hread]
      exact fun _ h => ⟨interior_subset h.1,fun hx => h.2 (interior_subset hx)⟩
    exact (interior_maximal hyp (isOpen_interior.sdiff (O.ends.raw.closed _))) ⟨hi,hn⟩
  have hpI := smoothTrack_interior O i hS hI ⟨lt_of_le_of_ne hr.1 (Ne.symm hz),lt_of_le_of_ne hr.2 ho⟩
  exact False.elim (hx.2 hpI)

theorem frontier_slab_marked (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole) :
    frontier (slabTriad O i j).carrier ⊆ (slabTriad O i j).boundary := by
  intro x hx
  obtain ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩ := (slabTriad O i j).compact.isClosed.frontier_subset hx
  rw [(slabTriad O i j).boundary_eq]
  by_cases h₀ : a = collarZero
  · exact Or.inl (Or.inl ⟨(p,a),⟨hp,h₀⟩,rfl⟩)
  by_cases h₁ : a = shortDepth O i
  · exact Or.inr ⟨(p,a),⟨hp,h₁⟩,rfl⟩
  by_cases hpi : p ∈ interior (baseFor O i j)
  · exfalso
    apply hx.2
    let S := interior (baseFor O i j) ×ˢ Ioo collarZero (shortDepth O i)
    have ho : IsOpen ((boundaryCollar U).map '' S) :=
      collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo) (fun z hz => by
        have h : (z.2:ℝ) < (shortDepth O i:ℝ) := hz.2.2
        change (z.2:ℝ) < 2*squeezeScale O i at h
        linarith [squeezeScale_le O i])
    refine (interior_maximal (s := _) (t := _) ?_ ho) ?_
    · exact image_mono (fun _ h => ⟨interior_subset h.1,Ioo_subset_Icc_self h.2⟩)
    · exact ⟨(p,a),⟨hpi,lt_of_le_of_ne ha.1 (Ne.symm h₀),lt_of_le_of_ne ha.2 h₁⟩,rfl⟩
  · exact Or.inl (Or.inr ⟨(p,a),⟨⟨subset_closure hp,hpi⟩,ha⟩,rfl⟩)

end Poincare4D.H2K
