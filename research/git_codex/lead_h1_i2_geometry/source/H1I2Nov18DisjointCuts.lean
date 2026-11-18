import H1I2Nov18GapDisjoint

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

/-- Finite cuts of already disjoint embedded transverse curves are disjoint
as closed images, including at their frontier endpoints. -/
theorem disjoint_cuts_of_transverse_curves {X B : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B) {ι : Type} [Finite ι]
    (s : ι → Side) (f : ι → ℝ → W U) (hf : ∀ i, Continuous (f i))
    (hfx : ∀ i, f i 0 ∈ X ∧ f i 1 ∈ X)
    (hBf : ∀ i t, t ∈ Icc (0:ℝ) 1 → f i t ∈ B ∩ sideSet U (s i))
    (hInj : ∀ i, InjOn (f i) (Icc (0:ℝ) 1))
    (hdisj : Pairwise (fun i k => Disjoint (f i '' Icc (0:ℝ) 1) (f k '' Icc (0:ℝ) 1)))
    (hreg : ∀ i t, t ∈ Icc (0:ℝ) 1 → N.ρ (f i t) = N.c → deriv (N.ρ ∘ f i) t ≠ 0) :
    ∃ (j : ℕ) (A : Fin j → ArcRequest X),
      Pairwise (fun a b => Disjoint (range (A a).path) (range (A b).path)) ∧
      (∀ i, range (A i).path ⊆ B) ∧
      ∀ i, JoinedIn (networkGraph X A ∩ sideSet U (s i)) (f i 0) (f i 1) := by
  classical
  letI := Fintype.ofFinite ι
  let γ : ∀ i, Path (f i 0) (f i 1) := fun i =>
    Path.ofLine (hf i).continuousOn rfl rfl
  have hγ (i : ι) (t : unitInterval) : γ i t ∈ B ∩ sideSet U (s i) := hBf i t.val t.property
  have ext_eq (i : ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (γ i).extend t = f i t :=
    (γ i).extend_apply ht
  have hCuts := fun i => finite_path_frontier_gaps N hB (s i) (γ i) (hfx i).1 (hfx i).2 (hγ i)
  choose S hS hlink using hCuts
  let J := Σ i : ι, ↥(S i)
  let E := Fintype.equivFin J
  let R : J → ArcRequest X := fun a =>
    gapArcRequest hB (s a.1) (γ a.1) (hγ a.1)
      (hS a.1 a.2.val a.2.property).1 (hS a.1 a.2.val a.2.property).2
  let A : Fin (Fintype.card J) → ArcRequest X := fun i => R (E.symm i)
  have hinterval (a : J) : Icc a.2.val.1.val a.2.val.2.val ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc a.2.val.1.property.1.1 a.2.val.2.property.1.2
  have himage (a : J) : range (R a).path ⊆ f a.1 '' Icc a.2.val.1.val a.2.val.2.val := by
    rintro _ ⟨t,rfl⟩
    let l := a.2.val.1.val
    let r := a.2.val.2.val
    have hr : l < r := (hS a.1 a.2.val a.2.property).1.1
    have hmem : l + (r-l)*t.val ∈ Icc l r := by
      have h0 := mul_nonneg (sub_nonneg.mpr hr.le) t.property.1
      have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hr.le) t.property.2
      exact ⟨by linarith,by linarith⟩
    change (γ a.1).extend (l + (r-l)*t.val) ∈ _
    rw [ext_eq _ (hinterval a hmem)]
    exact ⟨_,hmem,rfl⟩
  have hsame (i : ι) (a b : ↥(S i)) (hne : a ≠ b) :
      Disjoint (range (R ⟨i,a⟩).path) (range (R ⟨i,b⟩).path) := by
    have ha := (hS i a.val a.property).1
    have hb := (hS i b.val b.property).1
    have hheight (x : FrontierHit X (γ i)) : N.c ≤ N.ρ (f i x.val) := by
      rw [← ext_eq i x.property.1]
      exact (Set.ext_iff.mp N.eq _).mp x.property.2
    have hfoot (u v : FrontierHit X (γ i)) (hg : FrontierGap (FrontierHit X (γ i)) u v) :
        N.ρ (f i v.val) = N.c := by
      rw [← ext_eq i v.property.1]
      have hh := (gap_endpoint_frontier hg).2
      rwa [neat_frontier_eq N] at hh
    have hout (u v : FrontierHit X (γ i)) (hg : FrontierGap (FrontierHit X (γ i)) u v)
        (t : ℝ) (ht : t ∈ Ioo u.val v.val) : N.ρ (f i t) < N.c := by
      have htI : t ∈ Icc (0:ℝ) 1 := ⟨u.property.1.1.trans ht.1.le,ht.2.le.trans v.property.1.2⟩
      rw [← ext_eq i htI]
      exact lt_of_not_ge (fun hh => gap_outside hg ht ((Set.ext_iff.mp N.eq _).mpr hh))
    have hd := disjoint_closed_frontier_gaps (N.ρ ∘ f i) N.c a.val.1 a.val.2 b.val.1 b.val.2
      ha hb (fun he => hne (Subtype.ext he)) hheight
      (hfoot _ _ ha) (hfoot _ _ hb) (hout _ _ ha) (hout _ _ hb)
      (fun x => hreg i x.val x.property.1)
    apply Set.disjoint_left.mpr
    intro w hwa hwb
    obtain ⟨u,hu,huW⟩ := himage ⟨i,a⟩ hwa
    obtain ⟨v,hv,hvW⟩ := himage ⟨i,b⟩ hwb
    have he := hInj i (hinterval ⟨i,a⟩ hu) (hinterval ⟨i,b⟩ hv) (huW.trans hvW.symm)
    exact Set.disjoint_left.mp hd hu (he.symm ▸ hv)
  have hkeep (i : Fin (Fintype.card J)) : range (A i).path ⊆ B := (A i).in_support
  refine ⟨_,A,?_,hkeep,?_⟩
  · intro i k hik
    let a := E.symm i
    let b := E.symm k
    have hab : a ≠ b := fun he => hik (E.symm.injective he)
    change Disjoint (range (R a).path) (range (R b).path)
    obtain ⟨u,a⟩ := a
    obtain ⟨v,b⟩ := b
    by_cases huv : u = v
    · subst v
      exact hsame u a b (fun he => hab (he ▸ rfl))
    · exact (hdisj huv).mono ((himage _).trans (image_mono (hinterval _)))
        ((himage _).trans (image_mono (hinterval _)))
  · intro i
    refine hlink i (networkGraph X A ∩ sideSet U (s i))
      (fun _ hw => ⟨Or.inl hw.1,hw.2.2⟩) ?_
    intro z hz
    let a : J := ⟨i,⟨z,hz⟩⟩
    let k := E a
    have hk : A k = R a := congrArg R (E.symm_apply_apply a)
    have hp : JoinedIn (networkGraph X A ∩ sideSet U (s i)) (A k).source (A k).target := by
      refine ⟨(A k).path,fun t => ⟨Or.inr (mem_iUnion.mpr ⟨k,t,rfl⟩),?_⟩⟩
      have hs : range (A k).path ⊆ sideSet U (s i) := by
        rw [hk]
        exact (R a).in_stratum
      exact hs ⟨t,rfl⟩
    rw [hk] at hp
    exact hp
end Poincare4D.H1.Handle.H1I2
