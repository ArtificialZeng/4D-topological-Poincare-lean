import H1I3NativeMiddle

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3Middle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
open I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The two literal class compositions for the same old lower and band
homotopies. Only the lower composition is required to stay in old X. -/
theorem middle_class_compositions
    {X B : Set (W U)} {p q p' q' : W U} {γ δ : Path p q} (Δ : γ.Homotopy δ)
    (left : Path p' p) (right : Path q q') {L L' : Path p' q'}
    (η : ((left.trans γ).trans right).Homotopy L) (H : L.Homotopy L')
    (hη : ∀ z, η z ∈ X ∩ B) (hH : ∀ z, H z ∈ X ∩ B)
    (hleft : ∀ t, left t ∈ B) (hright : ∀ t, right t ∈ B)
    (hΔ : ∀ z, Δ z ∈ B) :
    (∀ z, (η.trans H) z ∈ X ∩ B) ∧
    (∀ z, ((η.trans H).symm.trans (I3Collar.whiskerHomotopy left right Δ)) z ∈ B) := by
  have hold : ∀ z, (η.trans H) z ∈ X ∩ B := I3Collar.trans_mem _ _ hη hH
  refine ⟨hold,?_⟩
  intro z
  apply I3Collar.trans_mem _ _ ?_ ?_ z
  · intro w
    exact (hold _).2
  · intro w
    apply I3Collar.hcomp_mem
    · intro z'
      exact I3Collar.hcomp_mem _ _ (fun v => hleft v.2) hΔ z'
    · intro z'
      exact hright z'.2

/-- The accepted separated family, with controlled replacements of the
middle of each actual lower path and preservation of both literal classes. -/
theorem finite_strict_lower_middle_replacement
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    (s : Side) {ι : Type} [Finite ι] (p q : ι → W U)
    (γ δ : ∀ i, Path (p i) (q i)) (Δ : ∀ i, (γ i).Homotopy (δ i))
    (hγ : ∀ i t, γ i t ∈ X ∩ H1.band R m b)
    (hδ : ∀ i t, δ i t ∈ sideSet U s ∩ H1.band R m b)
    (hΔ : ∀ i z, Δ i z ∈ H1.band R m b) :
    ∃ F : TaggedStrictFeet (B := H1.band R m b) N s p q,
      ∃ lower : ∀ i, Path (F.foot (i,false)) (F.foot (i,true)),
      ∃ ηL : ∀ i, (((F.left i).trans (γ i)).trans (F.right i)).Homotopy (lower i),
      (∀ i z, ηL i z ∈ X ∩ H1.band R m b) ∧
      (∀ i t, lower i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ i t, t ≠ 0 → t ≠ 1 → lower i t ∈ interiorStratum U) ∧
      (∀ i t, (((F.left i).trans (δ i)).trans (F.right i)) t ∈
        sideSet U s ∩ H1.band R m b) ∧
      (∀ i, range (lower i) ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
        {F.foot (i,false),F.foot (i,true)}) ∧
      (∀ i z, ((ηL i).symm.trans (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z
        ∈ H1.band R m b) ∧
      (∀ i (a d : I), 0 < a → a < d → d < 1 →
        ∃ D : MiddleWindows (lower i).toContinuousMap (strictMiddleRegion R m b N) (Icc a d),
          IsOpen D.neighborhood ∧ (lower i).toContinuousMap ∈ D.neighborhood ∧
          ∀ L' : Path (F.foot (i,false)) (F.foot (i,true)),
            L'.toContinuousMap ∈ D.neighborhood → EqOn L' (lower i) (Icc a d)ᶜ →
            ∃ H : (lower i).Homotopy L',
              (∀ u t, t ∉ Ioo a d → H (u,t) = lower i t) ∧
              (∀ z, H z ∈ X ∩ H1.band R m b) ∧
              (∀ z, H z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
              (∀ u t, t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U) ∧
              (range L' ∩ range (((F.left i).trans (δ i)).trans (F.right i)) =
                {F.foot (i,false),F.foot (i,true)}) ∧
              (∀ z, ((ηL i).trans H) z ∈ X ∩ H1.band R m b) ∧
              (∀ z, (((ηL i).trans H).symm.trans
                (I3Collar.whiskerHomotopy (F.left i) (F.right i) (Δ i))) z ∈ H1.band R m b)) := by
  obtain ⟨F,lower,ηL,hηL,hstrict,hint,hu,hsep,hband⟩ :=
    finite_strict_separated_lower_paths R m b N s p q γ δ Δ hγ hδ hΔ
  refine ⟨F,lower,ηL,hηL,hstrict,hint,hu,hsep,hband,?_⟩
  intro i a d ha had hd
  obtain ⟨D⟩ := native_middle_windows R m b N (lower i) ha hd (hstrict i) (hint i)
  refine ⟨D,D.neighborhood_open isCompact_Icc,D.original_mem,?_⟩
  intro L' hclose heq
  obtain ⟨H,hfix,hOld,hStrict,hInterior⟩ :=
    controlled_middle_track R m b N (lower i) L' ha had hd (hstrict i) (hint i) D hclose heq
  have hI' (t : I) (h0 : t ≠ 0) (h1 : t ≠ 1) : L' t ∈ interiorStratum U := by
    have e : H (1,t) = L' t := H.apply_one t
    exact e ▸ hInterior 1 t h0 h1
  have hsep' := separated_path_ranges s L' (((F.left i).trans (δ i)).trans (F.right i))
    hI' (fun t => (hu i t).1)
  obtain ⟨hOldComp,hBandComp⟩ := middle_class_compositions (Δ i) (F.left i) (F.right i)
    (ηL i) H (hηL i) hOld (fun t => (F.left_mem i t).2.1)
    (fun t => (F.right_mem i t).2.1) (hΔ i)
  exact ⟨H,hfix,hOld,hStrict,hInterior,hsep',hOldComp,hBandComp⟩

end Poincare4D.H1.Handle.I3Middle
