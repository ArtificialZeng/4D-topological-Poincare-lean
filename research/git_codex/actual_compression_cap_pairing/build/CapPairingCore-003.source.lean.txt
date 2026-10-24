import CapPairingRaw

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionCapPairing
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

@[simp] theorem reflect_height (p : CellBoundary 3) :
    CompressionSphere.sh (capReflect p) = -CompressionSphere.sh p := by
  simp [capReflect, CompressionSphere.sh]

@[simp] theorem reflect_capCoord (p : CellBoundary 3) :
    CompressionSphere.capCoord (capReflect p) = CompressionSphere.capCoord p := by
  simp [CompressionSphere.capCoord, CompressionSphere.sxy,
    CompressionSphere.sx, CompressionSphere.sy, capReflect]

theorem reflect_involutive : Function.Involutive capReflect := by
  intro p
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [capReflect]

theorem continuous_reflect : Continuous capReflect := by
  apply Continuous.subtype_mk
  change Continuous (fun p : CellBoundary 3 => !₂[p.val 0, p.val 1, -p.val 2])
  fun_prop

theorem reflect_lower_iff (ε : ℝ) (p : CellBoundary 3) :
    p∈lowerCore ε ↔ capReflect p∈upperCore ε := by
  simp only [lowerCore, upperCore, mem_ofPred_eq, reflect_height, reflect_capCoord]
  constructor <;> rintro ⟨h,hr⟩ <;> exact ⟨by linarith,hr⟩

theorem reflect_mem_union {ε : ℝ} {p : CellBoundary 3}
    (hp : p∈lowerCore ε ∪ upperCore ε) : capReflect p∈lowerCore ε ∪ upperCore ε := by
  rcases hp with hp | hp
  · exact Or.inr ((reflect_lower_iff ε p).mp hp)
  · exact Or.inl ((reflect_lower_iff ε (capReflect p)).mpr (by
      rw [reflect_involutive p]; exact hp))

theorem reflect_ne_of_mem {ε : ℝ} {p : CellBoundary 3}
    (hp : p∈lowerCore ε ∪ upperCore ε) : capReflect p≠p := by
  intro he
  have hz := congrArg CompressionSphere.sh he
  rw [reflect_height] at hz
  rcases hp with hp | hp
  · have h := hp.1; linarith
  · have h := hp.1; linarith

def lowerPole : CellBoundary 3 := ⟨!₂[0,0,-1], by
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  norm_num⟩

theorem cores_nonempty {ε : ℝ} (hε : ε≤2) :
    (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty := by
  have hp : lowerPole∈lowerCore ε := by
    constructor
    · norm_num [lowerPole,CompressionSphere.sh]
    · change ‖(2 / Real.sqrt 3 : ℝ) • (0 : ℂ)‖ ≤ 1-ε/2
      rw [smul_zero,norm_zero]
      linarith
  exact ⟨⟨lowerPole,hp⟩,⟨capReflect lowerPole,(reflect_lower_iff ε lowerPole).mp hp⟩⟩

/-- The SAME source reflection pairs the complete deep cap cores, including
their closed boundary. This is geometric pairing, not an orientation convention. -/
theorem actualCapPairingTarget_holds : actualCapPairingTarget := by
  refine ⟨continuous_reflect,reflect_involutive,?_⟩
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hd,hrank,hcol,ha,hab,hbh,
    _hθ,_hell,_hpos,_hlow,_hhigh,_hclock,_hleft,_hright,_houter,_hinner,_hm,
    hs,hsi,hlo,hup,_hmid⟩ := actualRoundedCompressionSphereTarget_holds T hT v j β δ hδ hδπ
  have hε2 : ε≤2 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hfixed : ∀ p, p∈lowerCore ε ∪ upperCore ε →
      roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
        d (CompressionSphere.capCoord p) := by
    intro p hp
    have hn : ‖CompressionSphere.capCoord p‖≤1-ε/2 := hp.elim And.right And.right
    have hfar : ε/2≤|‖CompressionSphere.capCoord p‖-1| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    rcases hp with hp | hp
    · rw [hlo p (by have hh := hp.1; linarith)]
      exact jointCap_fixed (ieMarkedChart T v hT j) hε β d hcol hfar
    · rw [hup p (by have hh := hp.1; linarith)]
      exact jointCap_fixed (ieMarkedChart T v hT j) hε β d hcol hfar
  obtain ⟨hlne,hune⟩ := cores_nonempty hε2
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hd,hrank,hcol,ha,hab,hbh,hs,hsi,
    hlne,hune,reflect_lower_iff ε,?_⟩
  intro p hp
  exact ⟨reflect_ne_of_mem hp,reflect_capCoord p,hfixed p hp,by
    simpa only [reflect_capCoord] using hfixed (capReflect p) (reflect_mem_union hp)⟩

theorem exact_consumer : actualCapPairingTarget := exactRaw actualCapPairingTarget_holds

end Poincare4D.ActualCompressionCapPairing
