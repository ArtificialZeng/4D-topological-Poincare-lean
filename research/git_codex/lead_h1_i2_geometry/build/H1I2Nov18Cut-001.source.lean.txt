import H1I2Nov18Select
import H1I2Nov18Local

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

/-- The selected gaps suffice even if a later construction replaces their
images. Only their endpoint connections are needed. -/
theorem finite_path_frontier_gaps {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) {p q : W U} (γ : Path p q)
    (hp : p ∈ X) (hq : q ∈ X) (hγ : ∀ t, γ t ∈ B ∩ sideSet U s) :
    ∃ S : Finset (FrontierHit X γ × FrontierHit X γ),
      (∀ ab ∈ S, FrontierGap (FrontierHit X γ) ab.1 ab.2 ∧
        γ.extend ab.1.val ≠ γ.extend ab.2.val) ∧
      ∀ D : Set (W U), X ∩ (B ∩ sideSet U s) ⊆ D →
        (∀ ab ∈ S, JoinedIn D (γ.extend ab.1.val) (γ.extend ab.2.val)) →
        JoinedIn D p q := by
  classical
  let K := FrontierHit X γ
  have hK : IsCompact K := frontierHit_compact (neat_isClosed N) γ
  let C := X ∩ (B ∩ sideSet U s)
  have hval (a : K) : γ.extend a.val ∈ C := by
    refine ⟨a.property.2,?_⟩
    rw [γ.extend_apply a.property.1]
    exact hγ ⟨a.val,a.property.1⟩
  let r : K → K → Prop := fun a b => JoinedIn C (γ.extend a.val) (γ.extend b.val)
  have hr : Equivalence r :=
    ⟨fun a => JoinedIn.refl (hval a),fun h => h.symm,fun h h' => h.trans h'⟩
  have hro : ∀ a, IsOpen {b | r a b} := hit_joined_classes_open N hB s γ hγ
  obtain ⟨T,hT,hrep⟩ := finite_gap_selection hK r hr hro
  let S := T.filter (fun ab => γ.extend ab.1.val ≠ γ.extend ab.2.val)
  refine ⟨S,?_,?_⟩
  · intro ab hab
    obtain ⟨ha,hne⟩ := Finset.mem_filter.mp hab
    exact ⟨hT ab ha,hne⟩
  intro D hCD hD
  let rel : K → K → Prop := fun a b => JoinedIn D (γ.extend a.val) (γ.extend b.val)
  have hre : Equivalence rel :=
    ⟨fun a => JoinedIn.refl (hCD (hval a)),fun h => h.symm,fun h h' => h.trans h'⟩
  have hrle : ∀ a b, r a b → rel a b := fun _ _ h => h.mono hCD
  have hrelO := open_coarser_classes hre hrle hro hr.refl
  have hgap (a b : K) (hab : FrontierGap K a b) : rel a b := by
    obtain ⟨ab,habT,ha,hb⟩ := hrep a b hab
    have hj : rel ab.1 ab.2 := by
      by_cases he : γ.extend ab.1.val = γ.extend ab.2.val
      · change JoinedIn D (γ.extend ab.1.val) (γ.extend ab.2.val)
        rw [← he]
        exact JoinedIn.refl (hCD (hval ab.1))
      · exact hD ab (Finset.mem_filter.mpr ⟨habT,he⟩)
    exact hre.trans (hrle _ _ ha) (hre.trans hj (hre.symm (hrle _ _ hb)))
  let zero : K := ⟨0, by exact ⟨⟨le_rfl,zero_le_one⟩,by simpa using hp⟩⟩
  let one : K := ⟨1, by exact ⟨⟨zero_le_one,le_rfl⟩,by simpa using hq⟩⟩
  have hj := gap_classes_join hK zero one (fun t => t.property.1.1)
    (fun t => t.property.1.2) rel hre hrelO hgap
  change JoinedIn D (γ.extend 0) (γ.extend 1) at hj
  rwa [γ.extend_zero,γ.extend_one] at hj

/-- A finite family of literal exterior subpaths of the given side path suffices
to preserve its endpoint connection. No finiteness of crossings is assumed. -/
theorem finite_path_frontier_cut {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (s : Side) {p q : W U} (γ : Path p q)
    (hp : p ∈ X) (hq : q ∈ X) (hγ : ∀ t, γ t ∈ B ∩ sideSet U s) :
    ∃ (j : ℕ) (A : Fin j → ArcRequest X),
      (∀ i, (A i).placement = .half s ∧ range (A i).path ⊆ range γ) ∧
      JoinedIn (networkGraph X A ∩ (B ∩ sideSet U s)) p q ∧
      ∀ D : Set (W U), X ∩ (B ∩ sideSet U s) ⊆ D →
        (∀ i, JoinedIn D (A i).source (A i).target) → JoinedIn D p q := by
  classical
  obtain ⟨S,hS,hlink⟩ := finite_path_frontier_gaps N hB s γ hp hq hγ
  let e := Fintype.equivFin (↥S)
  let A : Fin (Fintype.card (↥S)) → ArcRequest X := fun i =>
    let ab := e.symm i
    gapArcRequest hB s γ hγ (hS ab.val ab.property).1 (hS ab.val ab.property).2
  have huniv (D : Set (W U)) (hDC : X ∩ (B ∩ sideSet U s) ⊆ D)
      (hpieces : ∀ i, JoinedIn D (A i).source (A i).target) : JoinedIn D p q := by
    apply hlink D hDC
    intro ab hab
    let i := e (⟨ab,hab⟩ : ↥S)
    have he : e.symm i = (⟨ab,hab⟩ : ↥S) := e.symm_apply_apply _
    simpa only [A,he,gapArcRequest] using hpieces i
  refine ⟨_,A,fun i => ⟨rfl,affineSubpath_range _ _ _⟩,?_,huniv⟩
  refine huniv (networkGraph X A ∩ (B ∩ sideSet U s)) ?_ ?_
  · intro w hw
    exact ⟨Or.inl hw.1,hw.2⟩
  · intro i
    refine ⟨(A i).path,?_⟩
    intro t
    refine ⟨Or.inr (mem_iUnion.mpr ⟨i,t,rfl⟩),?_⟩
    obtain ⟨v,hv⟩ := affineSubpath_range γ (e.symm i).val.1.val (e.symm i).val.2.val
      (show (A i).path t ∈ range (A i).path from ⟨t,rfl⟩)
    exact hv ▸ hγ v

end Poincare4D.H1.Handle.H1I2
