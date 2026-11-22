import H1I2Nov18DisjointCuts

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The outstanding geometric assertion supplies smooth disjoint arcs for a
finite family of already-cut requests. The two original feet need only remain
joined to the new strict-interior feet in the old tail within B on that side. -/
def DisjointSmoothSideReplacement (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (j : ℕ) (s : Fin j → Side) (A : Fin j → ArcRequest X),
      (∀ i, (A i).placement = .half (s i) ∧ range (A i).path ⊆ B) →
      ∃ f : Fin j → ℝ → W U,
        (∀ i, ContMDiff 𝓘(ℝ) nativeModel ∞ (f i) ∧
          (∀ t ∈ Icc (0:ℝ) 1, f i t ∈ B ∩ sideSet U (s i)) ∧
          InjOn (f i) (Icc (0:ℝ) 1) ∧
          N.c < N.ρ (f i 0) ∧ N.c < N.ρ (f i 1) ∧
          JoinedIn (X ∩ (B ∩ sideSet U (s i))) (A i).source (f i 0) ∧
          JoinedIn (X ∩ (B ∩ sideSet U (s i))) (A i).target (f i 1)) ∧
        Pairwise (fun i k => Disjoint (f i '' Icc (0:ℝ) 1) (f k '' Icc (0:ℝ) 1))

/-- All finite cutting and relative transversality have been supplied. The
only assumption here is the stated smooth embedding of the cut connections. -/
theorem disjointPaths_of_disjointSmoothSideReplacement
    (hH : DisjointSmoothSideReplacement U) : DisjointPaths U := by
  classical
  intro X N B hB ι hι s p q γ hx hγ
  obtain ⟨j,A,owner,hA,_,hjoin⟩ := finite_side_path_cuts N hB s p q γ hx hγ
  have hAB (i : Fin j) : (A i).placement = .half (s (owner i)) ∧ range (A i).path ⊆ B :=
    ⟨(hA i).1,fun _ hw => by
      obtain ⟨t,rfl⟩ := (hA i).2 hw
      exact (hγ (owner i) t).1⟩
  obtain ⟨f,hf,hdf⟩ := hH X N B hB j (s ∘ owner) A hAB
  let K : Fin j → Set (W U) := fun i => f i '' Icc (0:ℝ) 1
  have hK : ∀ i, IsCompact (K i) := fun i => isCompact_Icc.image (hf i).1.continuous
  have hKB : ∀ i, K i ⊆ B := by
    rintro i w ⟨t,ht,rfl⟩
    exact ((hf i).2.1 t ht).1
  obtain ⟨O,hO,hKO,hOB,hdO⟩ := disjoint_compact_open_supports K hK hdf B hB hKB
  have htr (i : Fin j) := transverse_side_curve N (hO i) (s (owner i)) (f i)
    (hf i).1 (fun t ht => ⟨hKO i ⟨t,ht,rfl⟩,((hf i).2.1 t ht).2⟩)
    (hf i).2.2.1 (hf i).2.2.2.1 (hf i).2.2.2.2.1
  choose g hg hOg hgi hreg hp0 hp1 using htr
  have hgX (i : Fin j) : g i 0 ∈ X ∧ g i 1 ∈ X :=
    ⟨(hp0 i).target_mem.1,(hp1 i).target_mem.1⟩
  have hBg (i : Fin j) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      g i t ∈ B ∩ sideSet U (s (owner i)) :=
    ⟨hOB i (hOg i t ht).1,(hOg i t ht).2⟩
  have hdg : Pairwise (fun i k => Disjoint (g i '' Icc (0:ℝ) 1) (g k '' Icc (0:ℝ) 1)) := by
    intro i k hik
    apply (hdO hik).mono
    · rintro _ ⟨t,ht,rfl⟩; exact (hOg i t ht).1
    · rintro _ ⟨t,ht,rfl⟩; exact (hOg k t ht).1
  obtain ⟨k,Q,hdQ,hQB,hlinks⟩ := disjoint_cuts_of_transverse_curves N hB (s ∘ owner)
    g (fun i => (hg i).continuous) hgX hBg hgi hdg hreg
  let D : Side → Set (W U) := fun z => networkGraph X Q ∩ sideSet U z
  have old (z : Side) : X ∩ (B ∩ sideSet U z) ⊆ D z :=
    fun _ hw => ⟨Or.inl hw.1,hw.2.2⟩
  refine ⟨k,Q,hdQ,hQB,hjoin D old ?_⟩
  intro i
  have hm : X ∩ (O i ∩ sideSet U (s (owner i))) ⊆ D (s (owner i)) :=
    fun _ hw => ⟨Or.inl hw.1,hw.2.2⟩
  have hs := ((hf i).2.2.2.2.2.1.mono (old _)).trans ((hp0 i).mono hm)
  have ht := ((hf i).2.2.2.2.2.2.mono (old _)).trans ((hp1 i).mono hm)
  exact hs.trans ((hlinks i).trans ht.symm)
end Poincare4D.H1.Handle.H1I2
