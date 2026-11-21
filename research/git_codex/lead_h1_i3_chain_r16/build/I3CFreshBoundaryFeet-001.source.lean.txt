import I3CBoundaryImages
import H1I3StrictLowerPaths

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Collar I3Middle I3StrictLower I3SmoothMiddle I3UpperSide
open I3AttachingCircle I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- The finite-family preparation, applied before the embedding and annulus
steps, preserves distinct feet for actual admitted disks on one physical side. -/
theorem finite_admitted_collars_with_distinct_side_feet
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) (s : Side) {ι : Type} [Finite ι]
    (p q : ι → W U) (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i))
    (hγ : ∀ i t, γ i t ∈ X ∩ H1.band R m b)
    (hδ : ∀ i t, δ i t ∈ sideSet U s ∩ H1.band R m b)
    (hΔ : ∀ i z, Δ i z ∈ H1.band R m b) :
    ∃ (C : ∀ i, I3A.CollaredDisk R m b X N s (γ i) (δ i) (Δ i)),
      Nonempty (∀ i, ActualAdmittedCollar (C i)) ∧
      Injective (fun a : ι × Bool => if a.2 then (C a.1).q' else (C a.1).p') := by
  obtain ⟨F,lower,ηL,hηL,hStrict,hInt,hSide,_,_⟩ :=
    finite_strict_separated_lower_paths R m b N s p q γ δ Δ hγ hδ hΔ
  have hRaw (i : ι) :
      ∃ C : I3A.CollaredDisk R m b X N s (γ i) (δ i) (Δ i),
        C.p' = F.foot (i,false) ∧ C.q' = F.foot (i,true) := by
    have hpq : F.foot (i,false) ≠ F.foot (i,true) :=
      fun h => Bool.false_ne_true (congrArg Prod.snd (F.inj h))
    obtain ⟨T⟩ := prepare_original_tip_pair R m b N s hpq (lower i)
      (((F.left i).trans (δ i)).trans (F.right i)) (hStrict i) (hInt i) (hSide i)
    obtain ⟨D,⟨E⟩⟩ := T.original_full_lower_embedding
    obtain ⟨K,_,_,_⟩ := original_full_upper_side_embedding T E
    obtain ⟨S⟩ := I3A.markedStripGermLeaf_holds T E K
    obtain ⟨M,_,_⟩ := S.original_annulus_exact
    have hL (t : unitInterval) : F.left i t ∈ X ∩ sideSet U s ∩ H1.band R m b :=
      ⟨⟨(F.left_mem i t).1,(F.left_mem i t).2.2⟩,(F.left_mem i t).2.1⟩
    have hR (t : unitInterval) : F.right i t ∈ X ∩ sideSet U s ∩ H1.band R m b :=
      ⟨⟨(F.right_mem i t).1,(F.right_mem i t).2.2⟩,(F.right_mem i t).2.1⟩
    obtain ⟨v,hv,hv₁,G,hBand,hShell,hEmb,hLower,hUpper⟩ :=
      M.fill_original_marked_disk (Δ i) (F.left i) (F.right i) (ηL i) T E K (hηL i) hL hR (hΔ i)
    exact ⟨⟨F.foot (i,false),F.foot (i,true),F.left i,F.right i,hL,hR,
      lower i,ηL i,hηL i,T,D,E,K,M,v,hv,hv₁,G,hBand,hShell,hEmb,hLower,hUpper⟩,rfl,rfl⟩
  choose C hP hQ using hRaw
  have hFeet : (fun a : ι × Bool => if a.2 then (C a.1).q' else (C a.1).p') = F.foot := by
    funext a
    rcases a with ⟨i,t⟩
    cases t
    · simpa only [Bool.false_eq_true, if_false] using hP i
    · simpa only [if_true] using hQ i
  exact ⟨C,⟨fun i => (actual_admitted_collared_disk (C i) (hΔ i)).some⟩,hFeet.symm ▸ F.inj⟩

end Poincare4D.H1.Handle.I3C
