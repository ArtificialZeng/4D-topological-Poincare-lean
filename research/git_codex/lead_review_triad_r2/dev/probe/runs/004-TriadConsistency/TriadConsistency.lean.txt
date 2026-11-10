import TriadPresentation
set_option autoImplicit false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.CompactTriadInterface
open Poincare4D.OriginalCountableMorseDecomposition DifferentialGeometry.Topology
namespace IndependentTriadReview
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {Z : CompactTriad U} {D : RelativeFiltration Z}

def unitDisk (k : ℕ) [NeZero k] : Disk k :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    change ‖EuclideanSpace.single (0 : Fin k) (1 : ℝ) - 0‖ ≤ 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
theorem unitDisk_norm (k : ℕ) [NeZero k] : ‖(unitDisk k).val‖ = 1 := by
  simp [unitDisk, EuclideanSpace.single, PiLp.norm_single]

-- All points of the old middle have function at most the strict interior cut.
theorem upper_not_old (F : RelativeModification R Z D) (x : Z.carrier)
    (hu : x ∈ Z.upper) (ho : x ∈ Old D.threeLayer) : False := by
  have hle : F.function x ≤ F.cuts 1 := by rw [F.middle_sublevel] at ho; exact ho
  have he := F.upper x hu
  have hlt := F.cut_order.2.2
  linarith

-- A genuine corner of EVERY final 3-handle is both old and final upper.
theorem no_three_handle (F : RelativeModification R Z D) (j : Fin D.three) : False := by
  let q : Handle 3 := (unitDisk 3, unitDisk 2)
  have hf : q ∈ Foot 3 := by exact unitDisk_norm 3
  have hg : q ∈ FreeFace 3 := by exact unitDisk_norm 2
  have hu : D.threeLayer.cells (j,q) ∈ Z.upper := by
    rw [D.threeLayer.upper_eq]
    exact Or.inr ⟨(j,q), hg, rfl⟩
  have ho : D.threeLayer.cells (j,q) ∈ Old D.threeLayer := by
    refine ⟨(D.threeLayer.attach (j,⟨q,hf⟩)).val, ?_⟩
    exact (D.threeLayer.seam (j,⟨q,hf⟩)).symm
  exact upper_not_old F _ hu ho

theorem no_handles_no_upper (F : RelativeModification R Z D) (h : D.three = 0)
    (x : Z.carrier) (hu : x ∈ Z.upper) : False := by
  rw [D.threeLayer.upper_eq] at hu
  rcases hu with ⟨a, _, rfl⟩ | ⟨q, _, _⟩
  · exact upper_not_old F _ (by rw [D.threeLayer.upper_eq]; exact Or.inl ⟨a, by assumption, rfl⟩) ⟨a,rfl⟩
  · have := q.1.isLt
    omega

theorem modification_upper_empty (F : RelativeModification R Z D) : Z.upper = ∅ := by
  have h : D.three = 0 := by
    by_contra hn
    exact no_three_handle F ⟨0, Nat.pos_of_ne_zero hn⟩
  ext x
  constructor
  · intro hx; exact (no_handles_no_upper F h x hx).elim
  · intro hx; exact hx.elim

-- Both requested honest test cases are impossible, not merely unconstructed.
example (F : RelativeModification R Z D) (h : D.two = 1 ∧ D.three = 1) : False :=
  no_three_handle F ⟨0, by omega⟩
example (F : RelativeModification R Z D) (h : D.two = 0 ∧ D.three = 0)
    (hu : Z.upper.Nonempty) : False := by
  obtain ⟨x,hx⟩ := hu
  exact no_handles_no_upper F h.2 x hx
#print axioms modification_upper_empty
end IndependentTriadReview
