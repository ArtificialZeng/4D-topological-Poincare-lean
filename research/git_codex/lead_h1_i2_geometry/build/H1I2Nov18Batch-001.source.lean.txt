import H1I2Nov18Cut
import H1I2R3Routing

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

/-- Simultaneous finite cuts. Every request is a literal subpath of its
designated original path. For each original path the retained links suffice,
even if the exterior pieces are subsequently replaced. -/
theorem finite_side_path_cuts {X B : Set (W U)} (N : NeatFrontier U X) (hB : IsOpen B)
    {ι : Type} [Finite ι] (s : ι → Side) (p q : ι → W U) (γ : ∀ i, Path (p i) (q i))
    (hx : ∀ i, p i ∈ X ∧ q i ∈ X) (hγ : ∀ i t, γ i t ∈ B ∩ sideSet U (s i)) :
    ∃ (j : ℕ) (A : Fin j → ArcRequest X) (owner : Fin j → ι),
      (∀ k, (A k).placement = .half (s (owner k)) ∧
        range (A k).path ⊆ range (γ (owner k))) ∧
      (∀ i, JoinedIn (networkGraph X A ∩ (B ∩ sideSet U (s i))) (p i) (q i)) ∧
      ∀ (D : Side → Set (W U)), (∀ side, X ∩ (B ∩ sideSet U side) ⊆ D side) →
        (∀ k, JoinedIn (D (s (owner k))) (A k).source (A k).target) →
        ∀ i, JoinedIn (D (s i)) (p i) (q i) := by
  classical
  letI := Fintype.ofFinite ι
  have cut := fun i => finite_path_frontier_cut N hB (s i) (γ i) (hx i).1 (hx i).2 (hγ i)
  choose j A hA hpath hlink using cut
  let K := Σ i : ι, Fin (j i)
  let e := Fintype.equivFin K
  let R : Fin (Fintype.card K) → ArcRequest X := fun k => A (e.symm k).1 (e.symm k).2
  let owner : Fin (Fintype.card K) → ι := fun k => (e.symm k).1
  refine ⟨_,R,owner,fun k => hA (e.symm k).1 (e.symm k).2,?_,?_⟩
  · intro i
    apply (hpath i).mono
    rintro w ⟨hw,hside⟩
    refine ⟨?_,hside⟩
    rcases hw with hw | hw
    · exact Or.inl hw
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hw
      apply Or.inr
      apply mem_iUnion.mpr
      refine ⟨e (⟨i,k⟩ : K),?_⟩
      have he : e.symm (e (⟨i,k⟩ : K)) = (⟨i,k⟩ : K) := e.symm_apply_apply _
      have heq : R (e (⟨i,k⟩ : K)) = A i k :=
        congrArg (fun z : K => A z.1 z.2) he
      exact heq.symm ▸ hk
  · intro D hD hpairs i
    apply hlink i (D (s i)) (hD (s i))
    intro k
    have he : e.symm (e (⟨i,k⟩ : K)) = (⟨i,k⟩ : K) := e.symm_apply_apply _
    have heq : R (e (⟨i,k⟩ : K)) = A i k :=
      congrArg (fun z : K => A z.1 z.2) he
    have ho : owner (e (⟨i,k⟩ : K)) = i := congrArg (fun z : K => z.1) he
    have hh := hpairs (e (⟨i,k⟩ : K))
    rwa [ho,heq] at hh

/-- The remaining separation problem starts with already cut exterior
requests. Each request must be replaced in the same half stratum and open
support, with its feet joined to the old feet in the old side of the tail. -/
def ExteriorRequestSeparation (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (B : Set (W U)), IsOpen B →
    ∀ (j : ℕ) (s : Fin j → Side) (A : Fin j → ArcRequest X),
      (∀ i, (A i).placement = .half (s i) ∧ range (A i).path ⊆ B) →
      ∃ A' : Fin j → ArcRequest X,
        Pairwise (fun i k => Disjoint (range (A' i).path) (range (A' k).path)) ∧
        ∀ i, (A' i).placement = .half (s i) ∧ range (A' i).path ⊆ B ∧
          JoinedIn (X ∩ (B ∩ sideSet U (s i))) (A i).source (A' i).source ∧
          JoinedIn (X ∩ (B ∩ sideSet U (s i))) (A i).target (A' i).target

/-- Only relative separation of already cut exterior requests is used here. -/
theorem disjointPaths_of_exteriorRequestSeparation
    (hsep : ExteriorRequestSeparation U) : DisjointPaths U := by
  intro X N B hB ι hι s p q γ hx hγ
  obtain ⟨j,A,owner,hA,_,hjoin⟩ := finite_side_path_cuts N hB s p q γ hx hγ
  have hAB (i : Fin j) : (A i).placement = .half (s (owner i)) ∧ range (A i).path ⊆ B :=
    ⟨(hA i).1,fun _ hw => by
      obtain ⟨t,rfl⟩ := (hA i).2 hw
      exact (hγ (owner i) t).1⟩
  obtain ⟨A',hdisj,hrepl⟩ := hsep X N B hB j (s ∘ owner) A hAB
  let D : Side → Set (W U) := fun side => networkGraph X A' ∩ sideSet U side
  have hD (side : Side) : X ∩ (B ∩ sideSet U side) ⊆ D side :=
    fun _ hw => ⟨Or.inl hw.1,hw.2.2⟩
  refine ⟨j,A',hdisj,fun i => (hrepl i).2.1,hjoin D hD ?_⟩
  intro i
  obtain ⟨hp',_,hsource,htarget⟩ := hrepl i
  have hside : range (A' i).path ⊆ sideSet U (s (owner i)) := by
    have hh := (A' i).in_stratum
    rw [hp'] at hh
    exact hh
  have hlink : JoinedIn (D (s (owner i))) (A' i).source (A' i).target := by
    refine ⟨(A' i).path,fun t => ⟨Or.inr (mem_iUnion.mpr ⟨i,t,rfl⟩),hside ⟨t,rfl⟩⟩⟩
  exact (hsource.mono (hD _)).trans (hlink.trans (htarget.mono (hD _)).symm)

end Poincare4D.H1.Handle.H1I2
