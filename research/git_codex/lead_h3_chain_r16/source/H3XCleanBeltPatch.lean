import H3XAugmentedSlide
import H3XBandTopology

/-! Finite augmented hits leave an actual open region of each belt available
for a cut disk. The connecting clean chart is a separate geometric choice. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H3X

open OriginalCountableMorseDecomposition Section10Skeleton H2R5 H2R5PortBridge H3

private theorem sphere2_infinite : Infinite Sphere2 := by
  letI : PathConnectedSpace Sphere2 :=
    isPathConnected_iff_pathConnectedSpace.mp (unitSphere_pathConnected (n := 3) (by decide))
  obtain ⟨x,hx⟩ := (unitSphere_pathConnected (n := 3) (by decide)).nonempty
  have hn : -x ∈ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  letI : Nontrivial Sphere2 := ⟨⟨⟨x,hx⟩,⟨-x,hn⟩, fun he => by
    have ex := congrArg (fun x : Sphere2 => x.val) he
    have e₀ : x = 0 := by
      ext j
      have h := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y j) ex
      change x j = -x j at h
      change x j = 0
      linarith
    simp [e₀] at hx⟩⟩
  exact PreconnectedSpace.infinite

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {T : RawMiddle B.core} {i : ℕ} {M : DMatrix (B := B) i}
  {S : PassPresentation (B := B) i M} {a : H3aCertificateR3 T}

def beltForbidden (k : DIndex (B := B) i) : Set Sphere2 :=
  ⋃ α : AIndex T i, range (fun p : ActualBeltHit (T := T) S k α => p.d)

theorem belt_has_open_region_off_A (H : OrientedBeltHits a S) (k : DIndex (B := B) i) :
    ∃ V : Set Sphere2, IsOpen V ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ α (y : (T.Xsystem i).domain α), S.beltInM2 k x ≠ ascending T i α y := by
  letI := (T.Xsystem i).finiteA
  let bad := beltForbidden (S := S) (T := T) k
  have hf : bad.Finite := by
    apply finite_iUnion
    intro α
    letI := H.finite k α
    exact finite_range _
  letI : Infinite Sphere2 := sphere2_infinite
  obtain ⟨x,hx⟩ := hf.exists_notMem
  refine ⟨badᶜ, hf.isClosed.isOpen_compl, ⟨x,hx⟩, ?_⟩
  intro y hy α z he
  exact hy (mem_iUnion.mpr ⟨α, ⟨⟨y,z,he⟩, rfl⟩⟩)

#print axioms belt_has_open_region_off_A
end Poincare4D.H3X
