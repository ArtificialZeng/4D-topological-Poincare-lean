import H1I2Nov18Batch

noncomputable section
open Set Function Topology Filter Metric TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Finite choice with fresh values in possibly overlapping infinite sets. -/
theorem injective_choice_of_infinite {ι Z : Type} [Finite ι] [Nonempty Z]
    (S : ι → Set Z) (hS : ∀ i, (S i).Infinite) :
    ∃ f : ι → Z, Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  letI := Fintype.ofFinite ι
  have aux (T : Finset ι) : ∃ f : ι → Z, InjOn f (↑T : Set ι) ∧ ∀ i ∈ T, f i ∈ S i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice ‹Nonempty Z›,by simp,by simp⟩
    | @insert a T ha ih =>
      obtain ⟨f,hf,hmem⟩ := ih
      obtain ⟨y,hy,hfresh⟩ := (hS a).exists_notMem_finset (T.image f)
      let g := Function.update f a y
      have hga : g a = y := by simp [g]
      have hgt (i : ι) (hi : i ∈ T) : g i = f i := by
        have hn : i ≠ a := fun e => ha (e ▸ hi)
        exact Function.update_of_ne hn _ _
      refine ⟨g,?_,?_⟩
      · intro i hi k hk hik
        have hi' : i ∈ insert a T := hi
        have hk' : k ∈ insert a T := hk
        rcases Finset.mem_insert.mp hi' with rfl | hiT
        · rcases Finset.mem_insert.mp hk' with rfl | hkT
          · rfl
          · rw [hga,hgt k hkT] at hik
            exact False.elim (hfresh (Finset.mem_image.mpr ⟨k,hkT,hik.symm⟩))
        · rcases Finset.mem_insert.mp hk' with rfl | hkT
          · rw [hgt i hiT,hga] at hik
            exact False.elim (hfresh (Finset.mem_image.mpr ⟨i,hiT,hik⟩))
          · exact hf hiT hkT ((hgt i hiT).symm.trans (hik.trans (hgt k hkT)))
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | ht
        · rw [hga]; exact hy
        · rw [hgt _ ht]; exact hmem _ ht
  obtain ⟨f,hf,hm⟩ := aux Finset.univ
  exact ⟨f,fun _ _ he => hf (Finset.mem_univ _) (Finset.mem_univ _) he,
    fun i => hm i (Finset.mem_univ _)⟩

/-- Positive collar times supply infinitely many distinct strict-side feet
connected to the old foot inside X, B and the selected physical side. -/
theorem infinite_strict_side_feet {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) {w : W U} (hw : w ∈ frontier X) (hwB : w ∈ B)
    (hwS : w ∈ sideSet U s) :
    {z | N.c < N.ρ z ∧ JoinedIn (X ∩ (B ∩ sideSet U s)) w z}.Infinite := by
  have hlevel : N.ρ w = N.c := by simpa only [neat_frontier_eq N,mem_ofPred_eq] using hw
  obtain ⟨O,_,hwO,ε,hε,⟨C⟩⟩ := hcCompactLevelCollarsTarget_holds X N {w}
    isCompact_singleton (singleton_subset_iff.mpr hlevel)
  have hO : w ∈ O := hwO (mem_singleton w)
  let f : ℝ → W U := fun t => C.fflow (w,t)
  have hf : ContinuousOn f (Ioo (-ε) ε) :=
    C.fflow_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hO,ht⟩)
  have hzero : f 0 = w := C.fflow_zero w hO
  have hf0 : ContinuousAt f 0 := hf.continuousAt
    (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε,hε⟩)
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.mp
    (hf0.preimage_mem_nhds (hB.mem_nhds (hzero.symm ▸ hwB)))
  let r := min ε δ
  have hr : 0 < r := lt_min hε hδ
  have hεr : r ≤ ε := min_le_left _ _
  have hδr : r ≤ δ := min_le_right _ _
  have htime {t : ℝ} (ht0 : 0 ≤ t) (ht : t < r) : t ∈ Ioo (-ε) ε :=
    ⟨(neg_lt_zero.mpr hε).trans_le ht0,ht.trans_le hεr⟩
  have hrho {t : ℝ} (ht0 : 0 ≤ t) (ht : t < r) : N.ρ (f t) = N.c + t := by
    exact (C.fflow_level w hO t (htime ht0 ht)).trans (congrArg (· + t) hlevel)
  have hmem {t : ℝ} (ht0 : 0 ≤ t) (ht : t < r) : f t ∈ X ∩ (B ∩ sideSet U s) := by
    refine ⟨(Set.ext_iff.mp N.eq _).mpr (by change N.c ≤ N.ρ (f t); rw [hrho ht0 ht]; linarith),?_,
      (C.fflow_strata w hO t (htime ht0 ht) s).mpr hwS⟩
    apply hδB
    simpa [mem_ball,Real.dist_eq,abs_of_nonneg ht0] using ht.trans_le hδr
  apply Set.Infinite.mono _ ((Set.Ioo_infinite hr).image (f := f) ?_)
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨by rw [hrho ht.1.le ht.2]; linarith [ht.1],?_⟩
    have hg : ContinuousOn (fun u : ℝ => f (t*u)) unitInterval :=
      hf.comp (continuous_const.mul continuous_id).continuousOn (fun u hu =>
        htime (mul_nonneg ht.1.le hu.1)
          ((mul_le_of_le_one_right ht.1.le hu.2).trans_lt ht.2))
    apply JoinedIn.ofLine hg
    · simpa using hzero
    · simp
    · rintro _ ⟨u,hu,rfl⟩
      exact hmem (mul_nonneg ht.1.le hu.1)
        ((mul_le_of_le_one_right ht.1.le hu.2).trans_lt ht.2)
  · intro a ha b hb he
    have he' := congrArg N.ρ he
    rw [hrho ha.1.le ha.2,hrho hb.1.le hb.2] at he'
    linarith

end Poincare4D.H1.Handle.H1I2
