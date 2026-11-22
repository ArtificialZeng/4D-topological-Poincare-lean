import I3CInteriorCutContract
import I3CCutRadial
import DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies
import DifferentialGeometry.Topology.PlanarJordan.RegularCurve
import DGPChartSmoothing
import DGPNativeStability
import DGPInterior

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry DifferentialGeometry.Topology NativeComparisonTransport PlanarJordan
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

private theorem cut_source_compress {R : ℝ} (hR : 1 < R) :
    ∃ a : Disk 2 → Disk 2, ContDiff ℝ ∞ a ∧ MapsTo a univ (ball 0 R) ∧
      ∀ z ∈ cutDisk, a =ᶠ[𝓝 z] id := by
  have hSubset : cutDisk ⊆ ball 0 R := closedBall_subset_ball hR
  obtain ⟨S,hS,hKS,hSR,hSc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_closedBall (0 : Disk 2) 1) isOpen_ball hSubset
  obtain ⟨T,hT,hST,hTR,hTc⟩ := exists_open_between_and_isCompact_closure hSc isOpen_ball hSR
  obtain ⟨χ,hχ,hχI,hSupp,hOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff hT isClosed_closure hST (n := (⊤ : ℕ∞))
  let a (z : Disk 2) := χ z • z
  refine ⟨a,hχ.smul contDiff_id,?_,?_⟩
  · intro z _
    by_cases hz : z ∈ support χ
    · have hzT : z ∈ T := hSupp ▸ hz
      have hzn := mem_ball_zero_iff.mp (hTR (subset_closure hzT))
      have hχz := hχI (mem_range_self z)
      apply mem_ball_zero_iff.mpr
      change ‖χ z • z‖ < R
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hχz.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hχz.2).trans_lt hzn
    · change χ z • z ∈ ball 0 R
      rw [notMem_support.mp hz,zero_smul]
      exact mem_ball_self (zero_lt_one.trans hR)
  · intro z hz
    filter_upwards [hS.mem_nhds (hKS hz)] with w hw
    change χ w • w = w
    rw [(hOne w).mp (subset_closure hw),one_smul]

private theorem diffeomorph_disk_rank (e : Disk 2 ≃ₘ[ℝ] Disk 2) (z : Disk 2) :
    Injective (mfderiv 𝓘(ℝ,Disk 2) 𝓘(ℝ,Disk 2) e z) := by
  have h := mfderiv_comp z (e.symm.contMDiff.mdifferentiableAt (by simp) (x := e z))
    (e.contMDiff.mdifferentiableAt (by simp) (x := z))
  have he : (e.symm : Disk 2 → Disk 2) ∘ (e : Disk 2 → Disk 2) = id :=
    funext e.symm_apply_apply
  rw [he,mfderiv_id] at h
  intro x y hxy
  have hx := DFunLike.congr_fun h x
  have hy := DFunLike.congr_fun h y
  exact hx.trans ((congrArg (mfderiv 𝓘(ℝ,Disk 2) 𝓘(ℝ,Disk 2) e.symm (e z)) hxy).trans hy.symm)

/-- Produce the literal I3 interior request from the bounded cut of a regular
embedded disk. Its seed on the unit disk is the original read with the
Schoenflies reparametrization. -/
theorem smooth_interior_request_of_actual_circle_cut {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)}
    (G : DGP.RelativeDiskResult Q) (hB : IsOpen B) (hV : V ⊆ interiorStratum U)
    (C : InteriorCutCircle N G.read) :
    ∃ (mode : Mode) (Q' : InteriorDiskRequest B X N mode),
      Q'.seed '' cutDisk = G.read '' C.closedCut ∧
      Q'.seed '' cutCircle = G.read '' {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c} ∧
      ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ Q'.seed ∧ InjOn Q'.seed cutDisk ∧
      (∀ z ∈ cutDisk, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel Q'.seed z)) := by
  let g := N.ρ ∘ G.read
  let U₀ := {z | z ∈ C.window ∧ g z = N.c}
  have hf : ContMDiffOn 𝓘(ℝ,Disk 2) nativeModel ∞ G.read cutBall :=
    G.smooth.mono ball_subset_closedBall
  have hDiff : ContDiffOn ℝ ∞ g cutBall := contMDiffOn_iff_contDiffOn.mp (N.smooth.comp_contMDiffOn hf)
  have hW (z : Disk 2) (hz : z ∈ cutBall) : cutDisk ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hReg (z : Disk 2) (hz : z ∈ cutBall) (h : g z = N.c) : fderiv ℝ g z ≠ 0 := by
    have h' := G.regular z (ball_subset_closedBall hz) h
    rwa [fderivWithin_of_mem_nhds (hW z hz)] at h'
  have hRank (z : Disk 2) (hz : z ∈ cutBall) :
      Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel G.read z) := by
    have h' := G.rank z (ball_subset_closedBall hz)
    rwa [mfderivWithin_of_mem_nhds (hW z hz)] at h'
  obtain ⟨γ,hγ,hRange⟩ := exists_circle_embedding_of_isCompact_isConnected_regular_level
    (E := Disk 2) (f := g) (U := C.window) (a := N.c) (by simp [Disk]) C.open_window (hDiff.mono C.window_in_disk) C.compact_level C.connected_level
    (fun z hz h => hReg z (C.window_in_disk hz) h)
  obtain ⟨e,heCircle,heBall,heDisk⟩ := smooth_schoenflies hγ
  have heC : e '' cutCircle = U₀ := heCircle.trans hRange
  have heD : e '' cutDisk = C.closedCut := by
    rw [hRange] at heDisk
    exact heDisk
  have heB : e '' cutBall = Schoenflies.inside U₀ := by rwa [hRange] at heBall
  have hE : MapsTo e cutDisk cutBall := by
    intro z hz
    apply C.inside_in_disk
    change e z ∈ C.closedCut
    rw [← heD]
    exact mem_image_of_mem _ hz
  let W : Set (Disk 2) := (e : Disk 2 → Disk 2) ⁻¹' cutBall
  have hOW : IsOpen W := (isOpen_ball : IsOpen cutBall).preimage e.continuous
  have hSubW : cutDisk ⊆ W := hE
  obtain ⟨δ,hδ,hThick⟩ := IsCompact.exists_thickening_subset_open
    (isCompact_closedBall (0 : Disk 2) (1 : ℝ)) hOW hSubW
  have hBallThick : Metric.thickening δ cutDisk = ball (0 : Disk 2) (1 + δ) := by
    change Metric.thickening δ (closedBall (0 : Disk 2) (1 : ℝ)) = _
    rw [thickening_closedBall hδ zero_le_one (0 : Disk 2)]
    simp only [add_comm]
  have hR : 1 < 1+δ := lt_add_of_pos_right 1 hδ
  have hEB : MapsTo e (ball 0 (1+δ)) cutBall := by
    intro z hz
    exact hThick (hBallThick.symm ▸ hz)
  obtain ⟨a,ha,haB,haExact⟩ := cut_source_compress hR
  let f := G.read ∘ (e : Disk 2 → Disk 2) ∘ a
  have hf' : ContMDiff 𝓘(ℝ,Disk 2) nativeModel ∞ f :=
    contMDiffOn_univ.mp (hf.comp (e.contMDiff.comp ha.contMDiff).contMDiffOn (hEB.comp haB))
  have hExact (z : Disk 2) (hz : z ∈ cutDisk) : f =ᶠ[𝓝 z] G.read ∘ e :=
    (haExact z hz).mono (fun _ h => congrArg (G.read ∘ e) h)
  have hEq : EqOn f (G.read ∘ e) cutDisk := fun z hz => (hExact z hz).eq_of_nhds
  have hRank' (z : Disk 2) (hz : z ∈ cutDisk) :
      Injective (mfderiv 𝓘(ℝ,Disk 2) nativeModel f z) := by
    rw [DGP.model_mfderiv_eq_of_eventuallyEq (hExact z hz),
      mfderiv_comp z (((hf _ (hE hz)).contMDiffAt (isOpen_ball.mem_nhds (hE hz))).mdifferentiableAt (by simp))
        (e.contMDiff.mdifferentiableAt (by simp))]
    exact (hRank _ (hE hz)).comp (diffeomorph_disk_rank e z)
  have hI : InjOn f cutDisk := by
    intro x hx y hy he
    rw [hEq hx,hEq hy] at he
    exact e.injective (G.injOn (ball_subset_closedBall (hE hx)) (ball_subset_closedBall (hE hy)) he)
  have hF (z : Disk 2) (hz : z ∈ cutCircle) : N.ρ (f z) = N.c := by
    rw [hEq (sphere_subset_closedBall hz)]
    exact (show e z ∈ U₀ from heC ▸ mem_image_of_mem _ hz).2
  have hLevel (z : Disk 2) (hz : z ∈ cutCircle) : fderiv ℝ (N.ρ ∘ f) z ≠ 0 := by
    have hzD : z ∈ cutDisk := sphere_subset_closedBall hz
    have hn : fderiv ℝ g (e z) ≠ 0 := hReg _ (hE hzD)
      ((show e z ∈ U₀ from heC ▸ mem_image_of_mem _ hz).2)
    have ha : (N.ρ ∘ f) =ᶠ[𝓝 z] g ∘ e := (hExact z hzD).mono (fun _ h => congrArg N.ρ h)
    rw [ha.fderiv_eq (𝕜 := ℝ), fderiv_comp z
      (((hDiff _ (hE hzD)).contDiffAt (isOpen_ball.mem_nhds (hE hzD))).differentiableAt (by simp))
      (e.contMDiff.contDiff.differentiable (by simp) z)]
    have hsurj : Surjective (fderiv ℝ e z) := by
      apply LinearMap.surjective_of_injective
      have h := diffeomorph_disk_rank e z
      rw [mfderiv_eq_fderiv] at h
      exact h
    intro hZero
    apply hn
    ext w
    obtain ⟨t,rfl⟩ := hsurj w
    exact DFunLike.congr_fun hZero t
  have hInside (z : Disk 2) (hz : z ∈ cutBall) : N.ρ (f z) ≠ N.c := by
    rw [hEq (ball_subset_closedBall hz)]
    exact C.inside_clear _ (heB ▸ mem_image_of_mem _ hz)
  let g' := N.ρ ∘ f
  have hgs : ContDiff ℝ ∞ g' := contMDiff_iff_contDiff.mp (N.smooth.comp hf')
  have hSign : (∀ z ∈ cutBall, N.ρ (f z) < N.c) ∨
      (∀ z ∈ cutBall, N.c < N.ρ (f z)) :=
    (convex_ball (0 : Disk 2) 1).isPreconnected.subset_or_subset
      (isOpen_lt hgs.continuous continuous_const) (isOpen_lt continuous_const hgs.continuous)
      (disjoint_left.mpr (fun z hi hj => lt_asymm (show g' z < N.c from hi) (show N.c < g' z from hj)))
      (fun z hz => (lt_or_gt_of_ne (hInside z hz)).elim Or.inl Or.inr)
  have hQ (mode : Mode) (hSide : MapsTo f cutBall (coreSide X mode))
      (hTrans : ∀ z ∈ cutCircle, Transverse mode (N.ρ ∘ f) z) :
      ∃ (Q' : InteriorDiskRequest B X N mode),
        Q'.seed '' cutDisk = G.read '' C.closedCut ∧ Q'.seed '' cutCircle = G.read '' U₀ ∧
        ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ Q'.seed ∧ InjOn Q'.seed cutDisk ∧
        (∀ z ∈ cutDisk, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel Q'.seed z)) := by
    let Q' : InteriorDiskRequest B X N mode :=
      ⟨f,hf'.continuous,0,le_rfl,zero_lt_one,hB,
        fun z hz => hEq hz ▸ G.band (ball_subset_closedBall (hE hz)),
        fun z hz => hEq hz ▸ hV (G.moving (hE hz)),
        fun z hz => (neat_frontier_eq N).symm ▸ hF z hz,hSide,hf'.contMDiffOn,
        hI.mono inter_subset_left,fun z hz => hRank' z hz.1,hTrans⟩
    refine ⟨Q',?_,?_,hf',hI,hRank'⟩
    · change f '' cutDisk = _
      rw [hEq.image_eq,image_comp,heD]
    · change f '' cutCircle = _
      rw [(hEq.mono sphere_subset_closedBall).image_eq,image_comp,heC]
  rcases hSign with hNeg | hPos
  · have hSide : MapsTo f cutBall (coreSide X .attach) := by
      intro z hz
      change f z ∉ X
      rw [N.eq]
      exact not_le_of_gt (hNeg z hz)
    obtain ⟨Q',hD,hC,hData⟩ := hQ .attach hSide (fun z hz =>
      disk_cut_radial_positive hgs.contDiffAt hF hz (hLevel z hz) hNeg)
    exact ⟨.attach,Q',hD,hC,hData⟩
  · have hSide : MapsTo f cutBall (coreSide X .subtract) := by
      intro z hz
      change f z ∈ interior X
      rw [neat_interior_eq N]
      exact hPos z hz
    obtain ⟨Q',hD,hC,hData⟩ := hQ .subtract hSide (fun z hz =>
      disk_cut_radial_negative hgs.contDiffAt hF hz (hLevel z hz) hPos)
    exact ⟨.subtract,Q',hD,hC,hData⟩

theorem interior_request_of_actual_circle_cut {X : Set (W U)} {N : NeatFrontier U X}
    {B V : Set (W U)} {Q : DGP.AdmittedDisk N B V (Disk 2)}
    (G : DGP.RelativeDiskResult Q) (hB : IsOpen B) (hV : V ⊆ interiorStratum U)
    (C : InteriorCutCircle N G.read) :
    ∃ (mode : Mode) (Q' : InteriorDiskRequest B X N mode),
      Q'.seed '' cutDisk = G.read '' C.closedCut ∧
      Q'.seed '' cutCircle = G.read '' {z | z ∈ C.window ∧ N.ρ (G.read z) = N.c} := by
  obtain ⟨mode,Q',hDisk,hCircle,_⟩ := smooth_interior_request_of_actual_circle_cut G hB hV C
  exact ⟨mode,Q',hDisk,hCircle⟩

end Poincare4D.H1.Handle.I3C
