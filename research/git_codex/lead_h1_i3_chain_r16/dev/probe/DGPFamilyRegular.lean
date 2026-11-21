import DGPRegularizeDisk

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private abbrev D := closedBall (0 : ℂ) 1

/-- Regularize one embedded disk at a time with all the other disks fixed. -/
theorem regularize_embedded_complex_family {X : Set (W U)} (N : NeatFrontier U X)
    {k : ℕ} (f : Fin k → ℂ → W U)
    (hf : ∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (f i) D)
    (hInj : ∀ i, InjOn (f i) D)
    (hRank : ∀ i, ∀ z ∈ D, Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (f i) D z))
    (hSep : Pairwise (fun i j => Disjoint (f i '' D) (f j '' D)))
    (V : Fin k → Set (W U)) (hV : ∀ i, IsOpen (V i)) (hI : ∀ i, V i ⊆ interiorStratum U)
    (hMap : ∀ i, MapsTo (f i) (ball 0 1) (V i))
    (r R : Fin k → ℝ) (hrR : ∀ i, r i < R i) (hR : ∀ i, R i < 1)
    (hShell : ∀ i, ∀ z ∈ D, r i ≤ ‖z‖ → N.ρ (f i z) = N.c →
      fderivWithin ℝ (N.ρ ∘ f i) D z ≠ 0) :
    ∃ g : Fin k → ℂ → W U,
      (∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (g i) D) ∧
      (∀ i, InjOn (g i) D) ∧
      (∀ i, ∀ z ∈ D, Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (g i) D z)) ∧
      (∀ i, LevelRegularOnDisk N (g i)) ∧
      (∀ i, Nonempty (DiskMotion (univ ×ˢ V i) (ball 0 (R i))ᶜ (f i) (g i))) ∧
      Pairwise (fun i j => Disjoint (g i '' D) (g j '' D)) := by
  classical
  have hStep (n : ℕ) (hn : n ≤ k) : ∃ g : Fin k → ℂ → W U,
      (∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (g i) D) ∧
      (∀ i, InjOn (g i) D) ∧
      (∀ i, ∀ z ∈ D, Injective (mfderivWithin 𝓘(ℝ,ℂ) nativeModel (g i) D z)) ∧
      (∀ i, i.val < n → LevelRegularOnDisk N (g i)) ∧
      (∀ i, n ≤ i.val → g i = f i) ∧
      (∀ i, Nonempty (DiskMotion (univ ×ˢ V i) (ball 0 (R i))ᶜ (f i) (g i))) ∧
      Pairwise (fun i j => Disjoint (g i '' D) (g j '' D)) := by
    induction n with
    | zero =>
      exact ⟨f,hf,hInj,hRank,fun i h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl,
        fun i => ⟨DiskMotion.refl (hf i).continuousOn (fun z hz => ⟨mem_univ _,hMap i hz⟩)⟩,hSep⟩
    | succ n ih =>
      obtain ⟨b,hb,hBi,hBr,hBreg,hBf,hBm,hBs⟩ := ih (Nat.le_of_succ_le hn)
      let a : Fin k := ⟨n,by omega⟩
      have hA : b a = f a := hBf a le_rfl
      let e := (Fintype.equivFin {i : Fin k // i ≠ a}).symm
      obtain ⟨j,hj,hji,hjr,hjreg,⟨J⟩,hjs⟩ := regularize_embedded_complex_disk N (f a)
        (hf a) (hInj a) (hRank a) (hV a) (hI a) (hMap a) (hrR a) (hR a) (hShell a)
        (fun u => b (e u).val) (fun u => (hb (e u).val).continuousOn)
        (fun u => hA ▸ hBs ((e u).property.symm))
      have hs (i : Fin k) (hi : i ≠ a) : Disjoint (j '' D) (b i '' D) := by
        have h := hjs (e.symm ⟨i,hi⟩)
        simpa only [Equiv.apply_symm_apply] using h
      let g := Function.update b a j
      have he : g a = j := Function.update_self a j b
      have hne (i : Fin k) (hi : i ≠ a) : g i = b i := Function.update_of_ne hi _ _
      refine ⟨g,?_,?_,?_,?_,?_,?_,?_⟩
      · intro i; by_cases h : i = a
        · subst i; rw [he]; exact hj
        · rw [hne i h]; exact hb i
      · intro i; by_cases h : i = a
        · subst i; rw [he]; exact hji
        · rw [hne i h]; exact hBi i
      · intro i; by_cases h : i = a
        · subst i; rw [he]; exact hjr
        · rw [hne i h]; exact hBr i
      · intro i hi; by_cases h : i = a
        · subst i; rw [he]; exact hjreg
        · rw [hne i h]; apply hBreg i
          have hv : i.val ≠ n := fun hn => h (Fin.ext hn)
          omega
      · intro i hi
        have h : i ≠ a := fun h => by subst i; exact Nat.not_succ_le_self _ hi
        rw [hne i h]; exact hBf i (Nat.le_of_succ_le hi)
      · intro i; by_cases h : i = a
        · subst i; rw [he]; exact ⟨J⟩
        · rw [hne i h]; exact hBm i
      · intro i l hil
        by_cases hi : i = a
        · subst i; rw [he,hne l hil.symm]; exact hs l hil.symm
        · by_cases hl : l = a
          · subst l; rw [he,hne i hi]; exact (hs i hi).symm
          · rw [hne i hi,hne l hl]; exact hBs hil
  obtain ⟨g,hg,hgi,hgr,hgreg,_,hgm,hgs⟩ := hStep k le_rfl
  exact ⟨g,hg,hgi,hgr,fun i => hgreg i i.isLt,hgm,hgs⟩

end Poincare4D.H1.Handle.DGP
