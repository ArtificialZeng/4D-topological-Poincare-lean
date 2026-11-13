import HTP2CenterHalfTransfer
import HTP2EndTop
import HTP2CenterSubtype
import HTP2RadialHalf
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The centre chart for either half placement, with a product inverse through the end. -/
theorem htp2_center_half {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (s : Side) (hp : S.placement = .half s)
    (G : Set (W U)) (hG : IsOpen G) (hSG : S.disk ⊆ G) : Nonempty (HACenterChart S G) := by
  have h0 : (0 : Disk S.k) ∈ coreDom S.placement S.k := by rw [htp2_coreDom S]; simp
  have hs (x : Disk S.k) (hx : x ∈ closedBall 0 1) : S.core x ∈ sideSet U s := by
    have h := S.in_stratum
    rw [hp] at h
    exact h ⟨x,hx,rfl⟩
  let c : Disk S.k → P := haPi U ∘ S.core
  have hc : ContMDiff 𝓘(ℝ,Disk S.k) 𝓘(ℝ,Euclidean4) ∞ c := haPi_smooth.comp S.smooth
  have hi := htp_projected_core_immersion S 0 h0 s (hs 0 (by simp))
  obtain ⟨d,hd0,_hdint,_hd,_hdi⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates
    (BoundarylessManifold.isInteriorPoint (I:=𝓘(ℝ,Euclidean4)) (x:=c 0))
  have hdim : Module.finrank ℝ (Disk S.k) + Module.finrank ℝ (Disk (4-S.k)) = Module.finrank ℝ Euclidean4 := by
    have hk := S.le_two
    simp [Disk,Euclidean4]
    omega
  cases s with
  | bottom =>
    obtain ⟨C⟩ := htp2_normal_coordinates (Z:=Disk (4-S.k)) c hc hi d hd0 hdim univ isOpen_univ (mem_univ _)
    apply htp2_center_half_transfer S .bottom hp htp2_bottom_product c univ C _ G hG hSG
    intro x hx
    change haIb U (c x,0) = S.core x
    rw [haIb_zero]
    obtain ⟨p,hpx⟩ := hs x hx
    change bottom (U : Set P) (haPi U (S.core x)) = S.core x
    rw [← hpx]
    rfl
  | top =>
    obtain ⟨u0,hu0⟩ := hs 0 (by simp)
    have hc0 : c 0 ∈ U := by
      change haPi U (S.core 0) ∈ U
      rw [← hu0]
      exact u0.property
    obtain ⟨C⟩ := htp2_normal_coordinates (Z:=Disk (4-S.k)) c hc hi d hd0 hdim (U : Set P) U.isOpen hc0
    let e := openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨u0⟩
    let cU := e.symm ∘ c
    let CU := htp2_coordinates_subtype u0 c C
    apply htp2_center_half_transfer S .top hp (htp2_top_product u0) cU univ CU _ G hG hSG
    intro x hx
    change haIt U (e.symm (c x),0) = S.core x
    rw [haIt_zero]
    obtain ⟨u,hux⟩ := hs x hx
    have hcu : e.symm (c x) = u := by
      change e.symm (haPi U (S.core x)) = u
      rw [← hux]
      apply e.left_inv
      rw [openSubtypePartialDiffeomorph_source]
      exact mem_univ _
    rw [hcu]
    exact hux
end Poincare4D.H1.Handle
