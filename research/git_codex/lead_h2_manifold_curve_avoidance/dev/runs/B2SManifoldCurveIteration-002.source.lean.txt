import B2SManifoldCurveTile

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- Clear a finite compact-tile cover. Every step retains the whole track in V,
keeps every tile in its assigned chart, and preserves avoidance on the union of
the protected compact set and all previously cleared tiles. -/
theorem exists_manifold_curve_clear_finite_tiles
    {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
    (D : DiskInput L) (f : ℂ → L) (hf : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ f)
    (S P U : Set ℂ) (hS : IsCompact S) (hP : IsCompact P) (hU : IsOpen U)
    (hTrack : MapsTo f S D.V) (hProtected : MapsTo f P (D.V \ D.A))
    (ι : Type) [Fintype ι] (K : ι → Set ℂ)
    (e : ι → PartialDiffeomorph 𝓘(ℝ,E4) 𝓘(ℝ,E4) L E4 ∞)
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U) (hKS : ∀ i, K i ⊆ S)
    (hChart : ∀ i, MapsTo f (K i) (e i).source)
    (hCover : S ⊆ P ∪ ⋃ i, K i) :
    ∃ (g : ℂ → L) (C : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧ IsCompact C ∧ C ⊆ U ∧
      (∀ z ∉ C, g =ᶠ[𝓝 z] f) ∧ MapsTo g S (D.V \ D.A) := by
  classical
  let cleared (s : Finset ι) : Set ℂ := P ∪ ⋃ i ∈ s, K i
  have hc (s : Finset ι) : IsCompact (cleared s) :=
    hP.union (s.isCompact_biUnion (fun i _ => hK i))
  have iterate (s : Finset ι) :
      ∃ (g : ℂ → L) (C : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
        IsCompact C ∧ C ⊆ U ∧ (∀ z ∉ C, g =ᶠ[𝓝 z] f) ∧
        MapsTo g S D.V ∧ MapsTo g (cleared s) (D.V \ D.A) ∧
        ∀ i, MapsTo g (K i) (e i).source := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨f,∅,hf,isCompact_empty,empty_subset _,fun _ _ => EventuallyEq.rfl,hTrack,
        by simpa [cleared] using hProtected,hChart⟩
    | @insert i s _ ih =>
      obtain ⟨g,C,hg,hC,hCU,hFixed,hgTrack,hGood,hgChart⟩ := ih
      let B : Option (Option ι) → Set ℂ
        | none => S
        | some none => cleared s
        | some (some j) => K j
      let O : Option (Option ι) → Set L
        | none => D.V
        | some none => D.V \ D.A
        | some (some j) => (e j).source
      have hB : ∀ j, IsCompact (B j) := by
        rintro (_ | (_ | j))
        · exact hS
        · exact hc s
        · exact hK j
      have hO : ∀ j, IsOpen (O j) := by
        rintro (_ | (_ | j))
        · exact D.open_V
        · exact D.open_V.sdiff D.closed
        · exact (e j).open_source
      have hBO : ∀ j, MapsTo g (B j) (O j) := by
        rintro (_ | (_ | j))
        · exact hgTrack
        · exact hGood
        · exact hgChart j
      obtain ⟨β,χ,_,hβ,_,_,_,hχCompact,hχSupport,_,_,_,hGerm,hNew,hKeep⟩ :=
        exists_manifold_curve_clear_tile D g hg (e i) (K i) U (hK i) hU (hKU i)
          (hgChart i) (fun _ hz => hgTrack (hKS i hz))
          (Option (Option ι)) B O hB hO hBO (ε := 1) zero_lt_one
      have hRetain : MapsTo β (cleared s) (D.V \ D.A) := hKeep (some none)
      have hGood' : MapsTo β (cleared (insert i s)) (D.V \ D.A) := by
        intro z hz
        rcases hz with hp | ht
        · exact hRetain (Or.inl hp)
        · obtain ⟨j,hj,hKz⟩ := mem_iUnion₂.mp ht
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hNew hKz
          · exact hRetain (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hKz⟩))
      refine ⟨β,C ∪ tsupport χ,hβ,hC.union hχCompact,
        union_subset hCU (hχSupport.trans inter_subset_left),?_,hKeep none,hGood',
        fun j => hKeep (some (some j))⟩
      intro z hz
      exact (hGerm z (fun hn => hz (Or.inr hn))).trans (hFixed z (fun hn => hz (Or.inl hn)))
  obtain ⟨g,C,hg,hC,hCU,hFixed,_,hGood,_⟩ := iterate Finset.univ
  refine ⟨g,C,hg,hC,hCU,hFixed,?_⟩
  intro z hz
  rcases hCover hz with hp | ht
  · exact hGood (Or.inl hp)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    exact hGood (Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hi⟩))

end Poincare4D.B2S
