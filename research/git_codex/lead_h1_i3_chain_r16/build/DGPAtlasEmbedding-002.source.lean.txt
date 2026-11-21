import DGPNativeAvoidance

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

/-- A finite chart induction secures the whole controlled compact region
of one disk. It avoids every collision involving that region against the
same disk and a finite collection of fixed smooth disks. -/
theorem embed_compact_region_by_finite_charts
    (f : ℂ → W U) (hf : ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ f (closedBall 0 1))
    {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hDisk : O ⊆ ball 0 1)
    (hNative : MapsTo f O (interiorStratum U))
    (Q : Set (ℂ × W U)) (hQ : IsOpen Q) (hQf : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q)
    {m : ℕ} (other : Fin m → ℂ → W U)
    (hOther : ∀ i, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ (other i) (closedBall 0 1)) :
    ∃ g : ℂ → W U, ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧
      Nonempty (DiskMotion Q Oᶜ f g) ∧
      (∀ x ∈ closedBall 0 1, x ∈ K ∨ DiskRank f x → DiskRank g x) ∧
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, x ≠ y →
        f x ≠ f y ∨ x ∈ K ∨ y ∈ K → g x ≠ g y) ∧
      ∀ i, ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, f x ≠ other i y ∨ x ∈ K → g x ≠ other i y := by
  obtain ⟨n,a,r,d,hr,hsub,hCover⟩ := finite_controlled_chart_balls hK hO hKO f
    (hf.continuousOn.mono (hDisk.trans ball_subset_closedBall)) hNative
  let T (i : Fin n) := ((closedBall (a i) (r i))ᶜ ×ˢ (univ : Set (W U))) ∪
    ((univ : Set ℂ) ×ˢ (d i).source)
  let Q' := Q ∩ ⋂ i, T i
  have hQ' : IsOpen Q' := hQ.inter (isOpen_iInter_of_finite fun i =>
    (isClosed_closedBall.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod (d i).open_source))
  have hQ'f (z : ℂ) (hz : z ∈ ball 0 1) : (z,f z) ∈ Q' := by
    refine ⟨hQf z hz,mem_iInter.mpr (fun i => ?_)⟩
    by_cases h : z ∈ closedBall (a i) (r i)
    · exact Or.inr ⟨mem_univ _,(hsub i h).2⟩
    · exact Or.inl ⟨h,mem_univ _⟩
  have hSub (j : Fin n) : ball (a j) (r j) ⊆ O :=
    ball_subset_closedBall.trans (fun _ hz => (hsub j hz).1)
  let covered (k : ℕ) (x : ℂ) := ∃ i : Fin n, i.val < k ∧ x ∈ closedBall (a i) (r i/2)
  have hStep (k : ℕ) : k ≤ n → ∃ g : ℂ → W U,
      ContMDiffOn 𝓘(ℝ,ℂ) nativeModel ∞ g (closedBall 0 1) ∧ Nonempty (DiskMotion Q' Oᶜ f g) ∧
      (∀ x ∈ closedBall 0 1, covered k x ∨ DiskRank f x → DiskRank g x) ∧
      (∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, x ≠ y →
        f x ≠ f y ∨ covered k x ∨ covered k y → g x ≠ g y) ∧
      ∀ i, ∀ x ∈ closedBall 0 1, ∀ y ∈ closedBall 0 1, f x ≠ other i y ∨ covered k x → g x ≠ other i y := by
    induction k with
    | zero =>
      intro _
      have hz (x : ℂ) : ¬ covered 0 x := fun ⟨i,hi,_⟩ => (Nat.not_lt_zero _ hi).elim
      refine ⟨f,hf,⟨DiskMotion.refl hf.continuousOn hQ'f⟩,?_,?_,?_⟩
      · exact fun x _ h => h.resolve_left (hz x)
      · exact fun x _ y _ _ h => h.resolve_right (fun e => e.elim (hz x) (hz y))
      · exact fun _ x _ _ _ h => h.resolve_right (hz x)
    | succ k ih =>
      intro hk
      obtain ⟨g,hg,⟨H⟩,hRank,hSelf,hCross⟩ := ih (Nat.le_of_succ_le hk)
      let i : Fin n := ⟨k,by omega⟩
      let L := closedBall (a i) (r i/2)
      have hCovered (x : ℂ) (hx : covered (k+1) x) : x ∈ L ∨ covered k x := by
        obtain ⟨j,hj,hxj⟩ := hx
        by_cases he : j = i
        · subst j
          exact Or.inl hxj
        · apply Or.inr
          refine ⟨j,?_,hxj⟩
          have hne : j.val ≠ k := fun h => he (Fin.ext h)
          omega
      have hQ'g (z : ℂ) (hz : z ∈ ball 0 1) : (z,g z) ∈ Q' := by
        have he := H.finish ⟨z,ball_subset_closedBall hz⟩
        have h := H.graph 1 ⟨z,ball_subset_closedBall hz⟩ hz
        change (z,H.move (1,⟨z,ball_subset_closedBall hz⟩)) ∈ Q' at h
        rwa [he] at h
      have hChart : MapsTo g (ball (a i) (r i)) (d i).source := by
        intro z hz
        have h := mem_iInter.mp (hQ'g z (hDisk (hSub i hz))).2 i
        rcases h with ha | hb
        · exact (ha.1 (ball_subset_closedBall hz)).elim
        · exact hb.2
      obtain ⟨g',hg',⟨F⟩,hNextR,hNextS,hNextC⟩ :=
        embed_patch_without_new_collisions (d i) g hg (isCompact_closedBall _ _) isOpen_ball
          (closedBall_subset_ball (half_lt_self (hr i))) ((hSub i).trans hDisk) hChart Q' hQ' hQ'g other hOther
      let G : DiskMotion Q' Oᶜ g g' :=
        ⟨F.move,F.start,F.finish,fun t z hz => F.fixed t z (fun h => hz (hSub i h)),F.graph⟩
      refine ⟨g',hg',⟨H.trans G hf.continuousOn hg.continuousOn hg'.continuousOn⟩,?_,?_,?_⟩
      · intro x hx hh
        apply hNextR x hx
        rcases hh with ha | hb
        · rcases hCovered x ha with hL | hp
          · exact Or.inl hL
          · exact Or.inr (hRank x hx (Or.inl hp))
        · exact Or.inr (hRank x hx (Or.inr hb))
      · intro x hx y hy hxy hh
        apply hNextS x hx y hy hxy
        rcases hh with ha | hb | hc
        · exact Or.inl (hSelf x hx y hy hxy (Or.inl ha))
        · rcases hCovered x hb with hL | hp
          · exact Or.inr (Or.inl hL)
          · exact Or.inl (hSelf x hx y hy hxy (Or.inr (Or.inl hp)))
        · rcases hCovered y hc with hL | hp
          · exact Or.inr (Or.inr hL)
          · exact Or.inl (hSelf x hx y hy hxy (Or.inr (Or.inr hp)))
      · intro j x hx y hy hh
        apply hNextC j x hx y hy
        rcases hh with ha | hb
        · exact Or.inl (hCross j x hx y hy (Or.inl ha))
        · rcases hCovered x hb with hL | hp
          · exact Or.inr hL
          · exact Or.inl (hCross j x hx y hy (Or.inr hp))
  obtain ⟨g,hg,⟨H⟩,hR,hS,hC⟩ := hStep n le_rfl
  have hc (x : ℂ) (hx : x ∈ K) : covered n x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
    exact ⟨i,i.isLt,ball_subset_closedBall hi⟩
  refine ⟨g,hg,⟨⟨H.move,H.start,H.finish,H.fixed,fun t z hz => (H.graph t z hz).1⟩⟩,?_,?_,?_⟩
  · exact fun x hx => fun h => hR x hx (h.imp (hc x) id)
  · exact fun x hx y hy hxy h => hS x hx y hy hxy (h.imp id (fun h => h.imp (hc x) (hc y)))
  · exact fun i x hx y hy h => hC i x hx y hy (h.imp id (hc x))

end Poincare4D.H1.Handle.DGP
