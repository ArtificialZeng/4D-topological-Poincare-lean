import I3CNativeChartDisk
import I3CAdmitted
import H1I3NativeMiddle

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open DifferentialGeometry.Topology.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem actual_interiorDisk_chart_point {O X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : InteriorDiskRequest O X N mode) {z : Disk 2}
    (hz : z ∈ closedBall (0 : Disk 2) 1) :
    ∃ d : PartialDiffeomorph nativeModel 𝓘(ℝ,Euclidean4 × Disk 1) (W U)
        (Euclidean4 × Disk 1) ∞, Q.seed z ∈ d.source := by
  have h := Q.stratum hz
  rw [I3Middle.physical_interior_native] at h
  obtain ⟨d,hd,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates h
  exact ⟨d,hd⟩

private theorem reparametrized_rank {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) {f : B → W U} {z : A}
    (hf : MDifferentiableAt 𝓘(ℝ,B) nativeModel f (e z))
    (hr : Injective (mfderiv 𝓘(ℝ,B) nativeModel f (e z))) :
    Injective (mfderiv 𝓘(ℝ,A) nativeModel (f ∘ e) z) := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : HasFDerivAt (e : A → B) L z := L.hasFDerivAt
  have he : MDifferentiableAt 𝓘(ℝ,A) 𝓘(ℝ,B) (e : A → B) z :=
    hL.differentiableAt.mdifferentiableAt
  have h := mfderiv_comp z hf he
  have hF : @Eq (A →L[ℝ] B) (mfderiv 𝓘(ℝ,A) 𝓘(ℝ,B) (e : A → B) z) L :=
    (mfderiv_eq_fderiv (f := (e : A → B)) (x := z)).trans hL.fderiv
  rw [h,hF]
  exact hr.comp e.injective

/-- The exact admitted-site conclusion for an original request whose closed
seed disk fits in one native interior chart. The collar is kept as a map on
the whole outer region of the original `Disk 2` source. -/
theorem admitted_interiorSite_of_native_chart {O X : Set (W U)} {N : NeatFrontier U X}
    {mode : Mode} (Q : InteriorDiskRequest O X N mode)
    (d : PartialDiffeomorph nativeModel 𝓘(ℝ,Euclidean4 × Disk 1) (W U)
      (Euclidean4 × Disk 1) ∞)
    (hChart : MapsTo Q.seed (closedBall 0 1) d.source) :
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∃ r', Q.r < r' ∧ r' < 1 ∧
        ∀ x : Disk 2, r' < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x := by
  let j : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let e : (Euclidean4 × Disk 1) ≃L[ℝ] FiveSpace :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  let f : ℂ → W U := Q.seed ∘ j
  have hj : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,Disk 2) ∞ (j : ℂ → Disk 2) :=
    j.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
  have hChart' : MapsTo f (closedBall 0 1) d.source := by
    intro z hz
    apply hChart
    rw [mem_closedBall_zero_iff,j.norm_map]
    exact mem_closedBall_zero_iff.mp hz
  let B := O ∩ interiorStratum U ∩ coreSide X mode
  have hB : IsOpen B := by
    have hi : IsOpen (interiorStratum U) := by
      rw [I3Middle.physical_interior_native]
      exact nativeModel.isOpen_interior (n := ∞) (by simp)
    have hS : IsOpen (coreSide X mode) := by
      cases mode
      · exact (neat_isClosed N).isOpen_compl
      · exact isOpen_interior
    exact (Q.support.inter hi).inter hS
  have hSafe : MapsTo f (ball 0 1) B := by
    intro z hz
    have h₁ : j z ∈ ball (0 : Disk 2) 1 := by
      rw [mem_ball_zero_iff,j.norm_map]
      exact mem_ball_zero_iff.mp hz
    have h₂ := ball_subset_closedBall h₁
    exact ⟨⟨Q.band h₂,Q.stratum h₂⟩,Q.side h₁⟩
  have hjOuter : MapsTo j {z : ℂ | Q.r < ‖z‖} {z : Disk 2 | Q.r < ‖z‖} := by
    intro z hz
    change Q.r < ‖j z‖
    rw [j.norm_map]
    exact hz
  have hjClosed : MapsTo j (closedBall (0 : ℂ) 1) (closedBall (0 : Disk 2) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff,j.norm_map]
    exact mem_closedBall_zero_iff.mp hz
  have hSmooth := Q.collar_smooth.comp hj.contMDiffOn hjOuter
  have hInj : InjOn f (closedBall 0 1 ∩ {z : ℂ | Q.r < ‖z‖}) := by
    intro z hz w hw he
    exact j.injective (Q.collar_inj ⟨hjClosed hz.1,hjOuter hz.2⟩ ⟨hjClosed hw.1,hjOuter hw.2⟩ he)
  have hRank (z : ℂ) (hz : z ∈ closedBall 0 1 ∩ {z : ℂ | Q.r < ‖z‖}) :
      Injective (mfderiv 𝓘(ℝ,ℂ) nativeModel f z) := by
    have hJ := hjOuter hz.2
    have ho : IsOpen {x : Disk 2 | Q.r < ‖x‖} := isOpen_lt continuous_const continuous_norm
    exact reparametrized_rank j
      ((Q.collar_smooth (j z) hJ).contMDiffAt (ho.mem_nhds hJ) |>.mdifferentiableAt (by simp))
      (Q.collar_rank (j z) ⟨hjClosed hz.1,hJ⟩)
  obtain ⟨r',g,hr',hr₁,hg,hi,hD,hMap,hEq⟩ :=
    relative_disk_of_partialDiffeomorph d e f (Q.continuous.comp j.continuous)
      hB hSafe hChart' Q.r_nonneg Q.r_lt_one hSmooth hInj hRank
  let g' : Disk 2 → W U := g ∘ j.symm
  have hJ' : ContMDiff 𝓘(ℝ,Disk 2) 𝓘(ℝ,ℂ) ∞ (j.symm : Disk 2 → ℂ) :=
    j.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff
  have hgi := hg.comp hJ'
  have hBall {x : Disk 2} (hx : x ∈ closedBall 0 1) : j.symm x ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff,j.symm.norm_map]
    exact mem_closedBall_zero_iff.mp hx
  have hInject : InjOn g' (closedBall 0 1) := by
    intro x hx y hy he
    exact j.symm.injective (hi (hBall hx) (hBall hy) he)
  have hDerivative (x : Disk 2) (hx : x ∈ closedBall 0 1) :
      Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel g' x) :=
    reparametrized_rank j.symm (hg.mdifferentiableAt (by simp)) (hD _ (hBall hx))
  have hImage : MapsTo g' (closedBall 0 r') B := by
    intro x hx
    apply hMap
    rw [mem_ball_zero_iff,j.symm.norm_map]
    exact (mem_closedBall_zero_iff.mp hx).trans_lt hr₁
  have hShell (x : Disk 2) (hx : r' < ‖x‖) : g' x = Q.seed x := by
    have hx' : j.symm x ∈ {z : ℂ | r' < ‖z‖} := by
      change r' < ‖j.symm x‖
      rwa [j.symm.norm_map]
    have H := hEq hx'
    simpa [g',f] using H
  let Q' : InteriorDiskRequest O X N mode := { Q with
    r := r'
    r_nonneg := Q.r_nonneg.trans hr'.le
    r_lt_one := hr₁
    collar_smooth := Q.collar_smooth.mono (fun _ hz => hr'.trans hz)
    collar_inj := Q.collar_inj.mono (show closedBall (0 : Disk 2) 1 ∩ {x | r' < ‖x‖} ⊆
      closedBall 0 1 ∩ {x | Q.r < ‖x‖} from fun _ hz => ⟨hz.1,hr'.trans hz.2⟩)
    collar_rank := fun x hx => Q.collar_rank x ⟨hx.1,hr'.trans hx.2⟩ }
  obtain ⟨S,hk,hp,hO,hExact⟩ :=
    interiorSite_of_disk_data Q' g' hgi hInject hDerivative hImage hShell
  exact ⟨S,hk,hp,hO,r',hr',hr₁,hExact⟩

end Poincare4D.H1.Handle.I3C
