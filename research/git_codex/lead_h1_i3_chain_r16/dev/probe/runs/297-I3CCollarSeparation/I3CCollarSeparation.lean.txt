import I3CAnchoredFamily

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem separated_thin_shells_of_disjoint_circles {M : Type} [TopologicalSpace M] [T2Space M]
    {f g : Disk 2 → M} (hf : ContinuousOn f (closedBall 0 1))
    (hg : ContinuousOn g (closedBall 0 1))
    (hDisj : Disjoint (f '' sphere 0 1) (g '' sphere 0 1)) :
    ∃ r < 1, ∀ v ≥ r, Disjoint (f '' DGP.shell (Disk 2) v) (g '' DGP.shell (Disk 2) v) := by
  let D := DGP.DiskDomain (Disk 2)
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let H : Set (D × D) := {p | f p.1.val = g p.2.val}
  have hf' := continuousOn_iff_continuous_domRestrict.mp hf
  have hg' := continuousOn_iff_continuous_domRestrict.mp hg
  have hH : IsCompact H := (isClosed_eq (hf'.comp continuous_fst) (hg'.comp continuous_snd)).isCompact
  let a (p : D × D) := min ‖p.1.val‖ ‖p.2.val‖
  have ha : Continuous a := ((continuous_subtype_val.comp continuous_fst).norm).min
    ((continuous_subtype_val.comp continuous_snd).norm)
  by_cases h : H.Nonempty
  · obtain ⟨p,hp,hMax⟩ := hH.exists_isMaxOn h ha.continuousOn
    have hp₁ := mem_closedBall_zero_iff.mp p.1.property
    have hp₂ := mem_closedBall_zero_iff.mp p.2.property
    have hlt : a p < 1 := by
      by_contra! hn
      have h₁ : ‖p.1.val‖ = 1 := le_antisymm hp₁ ((le_min_iff.mp hn).1)
      have h₂ : ‖p.2.val‖ = 1 := le_antisymm hp₂ ((le_min_iff.mp hn).2)
      exact (Set.disjoint_left.mp hDisj (mem_image_of_mem f (mem_sphere_zero_iff_norm.mpr h₁)))
        ⟨p.2.val,mem_sphere_zero_iff_norm.mpr h₂,(show f p.1.val = g p.2.val from hp).symm⟩
    let r := (a p + 1)/2
    have hr : a p < r := by dsimp [r]; linarith
    refine ⟨r,by dsimp [r]; linarith,?_⟩
    intro v hv
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    let q : D × D := (⟨z,hz.1⟩,⟨w,hw.1⟩)
    have hq : q ∈ H := he.symm
    have haQ : v ≤ a q := le_min hz.2 hw.2
    exact (not_le_of_gt hr) (hv.trans (haQ.trans (hMax hq)))
  · refine ⟨0,zero_lt_one,?_⟩
    intro v _
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact h ⟨(⟨z,hz.1⟩,⟨w,hw.1⟩),he.symm⟩

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {γ δ : Path p q} {Δ : γ.Homotopy δ}

private def ActualAdmittedCollar.thinnerFill {C : I3A.CollaredDisk R m b X N s γ δ Δ}
    (D : ActualAdmittedCollar C) {v : ℝ} (h : D.radius ≤ v) (hv : v < 1) :
    ActualAdmittedCollar C where
  upper := D.upper
  upper_regular := D.upper_regular
  upper_fixed := D.upper_fixed
  annulus := D.annulus
  admitted := D.admitted
  radius := v
  wider_than_annulus := D.wider_than_annulus.trans_le h
  below_one := hv
  fill := D.fill
  in_band := D.in_band
  in_interior := D.in_interior
  exact_fill := fun z hz => D.exact_fill z (h.trans hz)

def AnchoredCollarBatch.disjointBoundaries {A : Presentation X}
    (F : AnchoredCollarBatch R m b N A) : Prop :=
  Pairwise (fun i j => Disjoint ((F.admitted i).diskTwo.seed '' sphere 0 1)
    ((F.admitted j).diskTwo.seed '' sphere 0 1))

def DisjointAnchoredBoundariesLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A → ∃ F : AnchoredCollarBatch R m b N A, F.disjointBoundaries

theorem anchored_shells_disjoint_of_boundary_disjoint {A : Presentation X}
    (F : AnchoredCollarBatch R m b N A) (hB : F.disjointBoundaries) :
    ∃ G : AnchoredCollarBatch R m b N A, G.disjointShells := by
  classical
  have he (i j : Fin A.count) : ∃ r < 1, ∀ v ≥ r, i ≠ j →
      Disjoint ((F.admitted i).diskTwo.seed '' DGP.shell (Disk 2) v)
        ((F.admitted j).diskTwo.seed '' DGP.shell (Disk 2) v) := by
    by_cases h : i = j
    · exact ⟨0,zero_lt_one,fun _ _ hn => (hn h).elim⟩
    · obtain ⟨r,hr,hSep⟩ := separated_thin_shells_of_disjoint_circles
        (F.admitted i).diskTwo.continuous (F.admitted j).diskTwo.continuous (hB h)
      exact ⟨r,hr,fun v hv _ => hSep v hv⟩
  choose r hr hSep using he
  let u (i : Fin A.count ⊕ (Fin A.count × Fin A.count)) : ℝ :=
    i.elim (fun j => (F.admitted j).radius) (fun p => r p.1 p.2)
  have hu (i : Fin A.count ⊕ (Fin A.count × Fin A.count)) : u i < 1 := by
    cases i with
    | inl j => exact (F.admitted j).below_one
    | inr p => exact hr p.1 p.2
  have hU : ∀ᶠ v : ℝ in 𝓝[<] 1, ∀ j, u j ≤ v := by
    apply Filter.eventually_all.mpr
    intro j
    have hj : ∀ᶠ v : ℝ in 𝓝[<] 1, u j < v := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hu j))
    exact hj.mono fun _ h => le_of_lt h
  have hw : ∀ᶠ v : ℝ in 𝓝[<] 1, v < 1 := self_mem_nhdsWithin
  obtain ⟨v,hv,hUv⟩ := (hw.and hU).exists
  let G : AnchoredCollarBatch R m b N A :=
    ⟨F.δ,F.Δ,F.raw,fun i => (F.admitted i).thinnerFill (hUv (.inl i)) hv⟩
  refine ⟨G,?_⟩
  intro i j hij
  change Disjoint ((F.admitted i).diskTwo.seed '' DGP.shell (Disk 2) v)
    ((F.admitted j).diskTwo.seed '' DGP.shell (Disk 2) v)
  exact hSep i j v (hUv (.inr (i,j))) hij

theorem disjoint_anchored_collars_of_disjoint_boundaries
    (h : DisjointAnchoredBoundariesLeaf R) : DisjointAnchoredCollarsLeaf R := by
  intro m b X N A hD
  obtain ⟨F,hF⟩ := h m b X N A hD
  exact anchored_shells_disjoint_of_boundary_disjoint F hF

end Poincare4D.H1.Handle.I3C
