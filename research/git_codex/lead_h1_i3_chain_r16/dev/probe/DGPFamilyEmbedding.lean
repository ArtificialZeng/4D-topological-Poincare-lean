import DGPAtlasEmbedding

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

abbrev disk := closedBall (0 : ℂ) 1

private theorem pairNe_swap {k : ℕ} {i j : Fin k} {x y : ℂ}
    (h : (i,x) ≠ (j,y)) : (j,y) ≠ (i,x) := fun he => h he.symm

/-- Finish a finite family of smooth collared reads by processing one disk at
a time. Every separated pair stays separated throughout the endpoint
induction, and every collision involving a processed patch is excluded. -/
theorem embed_smooth_complex_disk_family {k : ℕ}
    (f : Fin k → ℂ → W U) (hf : ∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (f i) disk)
    (K O : Fin k → Set ℂ) (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, K i ⊆ O i) (hDisk : ∀ i, O i ⊆ ball 0 1)
    (V : Fin k → Set (W U)) (hV : ∀ i, IsOpen (V i)) (hInterior : ∀ i, V i ⊆ interiorStratum U)
    (hVf : ∀ i, MapsTo (f i) (ball 0 1) (V i))
    (hRank : ∀ i, ∀ x ∈ disk, x ∉ K i → DiskRank (f i) x)
    (hDisj : ∀ i j, ∀ x ∈ disk, ∀ y ∈ disk, (i,x) ≠ (j,y) →
      x ∉ K i → y ∉ K j → f i x ≠ f j y) :
    ∃ g : Fin k → ℂ → W U,
      (∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (g i) disk) ∧
      (∀ i, Nonempty (DiskMotion (univ ×ˢ V i) (O i)ᶜ (f i) (g i))) ∧
      (∀ i, ∀ x ∈ disk, DiskRank (g i) x) ∧
      (∀ i, InjOn (g i) disk) ∧
      Pairwise (fun i j => Disjoint (g i '' disk) (g j '' disk)) := by
  classical
  let done (n : ℕ) (i : Fin k) (x : ℂ) := i.val < n ∧ x ∈ K i
  have hLoop (n : ℕ) : n ≤ k → ∃ g : Fin k → ℂ → W U,
      (∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (g i) disk) ∧
      (∀ i, Nonempty (DiskMotion (univ ×ˢ V i) (O i)ᶜ (f i) (g i))) ∧
      (∀ i x, x ∈ disk → DiskRank (f i) x ∨ done n i x → DiskRank (g i) x) ∧
      ∀ i j, ∀ x ∈ disk, ∀ y ∈ disk, (i,x) ≠ (j,y) →
        f i x ≠ f j y ∨ done n i x ∨ done n j y → g i x ≠ g j y := by
    induction n with
    | zero =>
      intro _
      have hz (j : Fin k) (x : ℂ) : ¬ done 0 j x := fun h => (Nat.not_lt_zero _ h.1)
      refine ⟨f,hf,fun i => ⟨DiskMotion.refl (hf i).continuousOn
        (fun z hz => ⟨mem_univ _,hVf i hz⟩)⟩,?_,?_⟩
      · exact fun i x _ h => h.resolve_right (hz i x)
      · exact fun i j x _ y _ _ h => h.resolve_right (fun hh => hh.elim (hz i x) (hz j y))
    | succ n ih =>
      intro hn
      obtain ⟨g,hg,hMotion,hRg,hSg⟩ := ih (Nat.le_of_succ_le hn)
      let a : Fin k := ⟨n,by omega⟩
      obtain ⟨H⟩ := hMotion a
      have hGa (z : ℂ) (hz : z ∈ ball 0 1) : (z,g a z) ∈ (univ : Set ℂ) ×ˢ V a := by
        have he := H.finish ⟨z,ball_subset_closedBall hz⟩
        have h := H.graph 1 ⟨z,ball_subset_closedBall hz⟩ hz
        change (z,H.move (1,⟨z,ball_subset_closedBall hz⟩)) ∈ _ at h
        rwa [he] at h
      obtain ⟨j,hj,⟨J⟩,hRj,hSj,hCj⟩ :=
        embed_compact_region_by_finite_charts (g a) (hg a) (hK a) (hO a) (hKO a) (hDisk a)
          (fun z hz => hInterior a (hGa z (hDisk a hz)).2)
          (univ ×ˢ V a) (isOpen_univ.prod (hV a)) hGa g hg
      let g' := Function.update g a j
      have hA : g' a = j := Function.update_self a j g
      have hN (b : Fin k) (hb : b ≠ a) : g' b = g b := Function.update_of_ne hb _ _
      have hNew (b : Fin k) (x : ℂ) :
          done (n+1) b x → (b = a ∧ x ∈ K a) ∨ done n b x := by
        intro hd
        by_cases he : b = a
        · subst b; exact Or.inl ⟨rfl,hd.2⟩
        · refine Or.inr ⟨?_,hd.2⟩
          have hh : b.val ≠ n := fun h => he (Fin.ext h)
          have := hd.1
          omega
      refine ⟨g',?_,?_,?_,?_⟩
      · intro b
        by_cases he : b = a
        · subst b; rw [hA]; exact hj
        · rw [hN b he]; exact hg b
      · intro b
        by_cases he : b = a
        · subst b
          rw [hA]
          exact ⟨H.trans J (hf a).continuousOn (hg a).continuousOn hj.continuousOn⟩
        · rw [hN b he]; exact hMotion b
      · intro b x hx h
        by_cases he : b = a
        · subst b
          rw [hA]
          apply hRj x hx
          rcases h with hh | hh
          · exact Or.inr (hRg a x hx (Or.inl hh))
          · rcases hNew a x hh with hh | hh
            · exact Or.inl hh.2
            · exact Or.inr (hRg a x hx (Or.inr hh))
        · rw [hN b he]
          apply hRg b x hx
          rcases h with hh | hh
          · exact Or.inl hh
          · exact Or.inr ((hNew b x hh).resolve_left fun hh => he hh.1)
      · intro i b x hx y hy hxy hit
        have hOldOr (u v : Fin k) (z w : ℂ) (hz : z ∈ disk) (hw : w ∈ disk)
            (hne : (u,z) ≠ (v,w))
            (h : f u z ≠ f v w ∨ done (n+1) u z ∨ done (n+1) v w) :
            g u z ≠ g v w ∨ (u = a ∧ z ∈ K a) ∨ (v = a ∧ w ∈ K a) := by
          rcases h with h | h | h
          · exact Or.inl (hSg u v z hz w hw hne (Or.inl h))
          · rcases hNew u z h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inl (hSg u v z hz w hw hne (Or.inr (Or.inl h)))
          · rcases hNew v w h with h | h
            · exact Or.inr (Or.inr h)
            · exact Or.inl (hSg u v z hz w hw hne (Or.inr (Or.inr h)))
        have hGood := hOldOr i b x y hx hy hxy hit
        by_cases hi : i = a
        · subst i
          rw [hA]
          by_cases hb : b = a
          · subst b
            rw [hA]
            exact hSj x hx y hy (fun h => hxy (Prod.ext rfl h))
              (hGood.imp id (fun h => h.imp And.right And.right))
          · rw [hN b hb]
            apply hCj b x hx y hy
            rcases hGood with h | h | h
            · exact Or.inl h
            · exact Or.inr h.2
            · exact (hb h.1).elim
        · rw [hN i hi]
          by_cases hb : b = a
          · subst b
            rw [hA]
            apply Ne.symm
            apply hCj i y hy x hx
            rcases hGood with h | h | h
            · exact Or.inl h.symm
            · exact (hi h.1).elim
            · exact Or.inr h.2
          · rw [hN b hb]
            exact hGood.resolve_right (fun h => h.elim (fun he => hi he.1) (fun he => hb he.1))
  obtain ⟨g,hg,hH,hR,hS⟩ := hLoop k le_rfl
  have hTotal (i j : Fin k) (x : ℂ) (hx : x ∈ disk) (y : ℂ) (hy : y ∈ disk)
      (hne : (i,x) ≠ (j,y)) : g i x ≠ g j y := by
    apply hS i j x hx y hy hne
    by_cases ha : x ∈ K i
    · exact Or.inr (Or.inl ⟨i.isLt,ha⟩)
    · by_cases hb : y ∈ K j
      · exact Or.inr (Or.inr ⟨j.isLt,hb⟩)
      · exact Or.inl (hDisj i j x hx y hy hne ha hb)
  refine ⟨g,hg,hH,?_,?_,?_⟩
  · intro i x hx
    apply hR i x hx
    by_cases h : x ∈ K i
    · exact Or.inr ⟨i.isLt,h⟩
    · exact Or.inl (hRank i x hx h)
  · intro i x hx y hy he
    by_contra hne
    exact hTotal i i x hx y hy (fun h => hne (congrArg Prod.snd h)) he
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hTotal i j x hx y hy (fun h => hij (congrArg Prod.fst h)) he.symm

end Poincare4D.H1.Handle.DGP
