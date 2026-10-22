import TripleMasterBall
import TripleMasterAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTripleMasterBall
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
open FiniteNativePatchFamily ActualFiniteTripleExclusion ActualLocalTripleExclusion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem exists_triple_master_ball {n : ℕ}
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z)) (ht : NativeSelfTransverse d S)
    (center : Fin n → Triple) (D : ∀ i,TripleCoverData d U (center i)) :
    let e := packetCharts D
    let ρ := packetBumps D
    let B := packetBuffers D
    ∃ η : ℝ, 0<η ∧ ∃ ε : ℝ, 0<ε ∧
      (∀ k : Fin (n*2+1), ContMDiffOn (JointModel (n*2)) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (ball 0 η ×ˢ univ)) ∧
      ∀ v : Parameters (n*2), ‖v‖<η →
        (∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z)) ∧
        (∀ z∈S, JFour.IsInteriorPoint (masterFamily e ρ d v z)) ∧
        NativeSelfTransverse (masterFamily e ρ d v) S ∧
        (∀ x∈S, ∀ y∈S, dist x y<ε → masterFamily e ρ d v x=masterFamily e ρ d v y → x=y) ∧
        ∀ k : Fin (n*2+1), ∀ j, MapsTo (prefixFamily e ρ d k.val v) (B j) (e j).source := by
  have hρ (j : Fin (n*2)) : ContDiff ℝ ∞ (packetBumps D j) := by
    unfold packetBumps
    split_ifs
    · exact (D (packetIndex j)).smooth_left
    · exact (D (packetIndex j)).smooth_right
  have hB (j : Fin (n*2)) : IsCompact (packetBuffers D j) := (D (packetIndex j)).compact_source
  have hsupp (j : Fin (n*2)) : tsupport (packetBumps D j)⊆packetBuffers D j := by
    unfold packetBumps packetBuffers
    split_ifs
    · exact (D (packetIndex j)).support_left_buffer
    · exact (D (packetIndex j)).support_right_buffer
  have hb (j : Fin (n*2)) (z : ℂ) : packetBumps D j z∈Icc (0:ℝ) 1 := by
    unfold packetBumps
    split_ifs
    · exact ((D (packetIndex j)).bounds z).1
    · exact ((D (packetIndex j)).bounds z).2
  have hbound (j : Fin (n*2)) (z : ℂ) : ‖packetBumps D j z‖≤1 := by
    rw [Real.norm_of_nonneg (hb j z).1]
    exact (hb j z).2
  exact tripleMasterBallTarget_holds X (n*2) d hd (packetCharts D) (packetBumps D)
    hρ (packetBuffers D) hB hsupp hbound (fun j => (D (packetIndex j)).source_safe)
    S hS himm hint ht
end Poincare4D.ActualTripleMasterBall
#print axioms Poincare4D.ActualTripleMasterBall.exists_triple_master_ball
