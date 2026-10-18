import UpperArcCoordinates

/-! The two genuine compact zero sections meet at exactly the paired
corners. These literal sets determine where full band-germ equality is
needed by the gluing theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyBoundaryRealization
open Set Filter Metric Topology Function CleanArcRealization
open scoped ContDiff Manifold

def movingZero : Set FourSpace := boundaryAxis '' Icc (-1 : ℝ) 1
def stationaryZero : Set FourSpace := (fun t : ℝ => (UpperArc.circle t,(0 : Plane))) '' Icc (-1 : ℝ) 1

theorem isCompact_movingZero : IsCompact movingZero :=
  isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)

theorem isCompact_stationaryZero : IsCompact stationaryZero :=
  isCompact_Icc.image (UpperArc.contDiff_circle.continuous.prodMk continuous_const)

theorem movingZero_inter_stationaryZero :
    movingZero∩stationaryZero={boundaryAxis (-1),boundaryAxis 1} := by
  ext p
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,⟨u,hu,he⟩⟩
    have hbase : UpperArc.circle u=(t : Plane) := congrArg Prod.fst he
    have ht2 : t^2=1 := by
      have hh := congrArg Complex.normSq hbase
      simpa only [UpperArc.circle_normSq,Complex.normSq_ofReal,pow_two] using hh.symm
    have hprod : (t-1)*(t+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h|h
    · have ht1 : t=1 := by linarith
      simp [ht1]
    · have htm : t=-1 := by linarith
      simp [htm]
  · rintro (rfl|rfl)
    · exact ⟨⟨-1,by norm_num,rfl⟩,⟨-1,by norm_num,by simp [boundaryAxis]⟩⟩
    · exact ⟨⟨1,by norm_num,rfl⟩,⟨1,by norm_num,by simp [boundaryAxis]⟩⟩

theorem band_germs_from_corners {Fm Fs : FourSpace → FourSpace}
    (hm : Fm=ᶠ[𝓝 (boundaryAxis (-1))] Fs)
    (hp : Fm=ᶠ[𝓝 (boundaryAxis 1)] Fs) :
    ∀ p∈movingZero∩stationaryZero,Fm=ᶠ[𝓝 p] Fs := by
  intro p hp'
  rw [movingZero_inter_stationaryZero] at hp'
  rcases hp' with rfl|rfl
  · exact hm
  · exact hp

end Poincare4D.WhitneyBoundaryRealization
