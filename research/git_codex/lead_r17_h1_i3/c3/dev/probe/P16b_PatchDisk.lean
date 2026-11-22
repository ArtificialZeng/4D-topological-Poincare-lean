import I3WPatchCont

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Smoothing, embedding, and contour erasure for the post-Move-2 disk replacement -/

theorem post_move2_patched_disk {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (hB : IsOpen B) (C : BoundaryCutR2 S.geometry)
    (M : HalfExchange B N) (W_car : Set (Disk 2))
    (hFlat : M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d)
    (hLower : Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window))
    (hRest : Disjoint ((S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
      (closure M.window))
    (hOpp : ∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (S.geometry.disk C.i).read z ∈ oppSide X M.mode)
    (hFar : Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ W_car)) (closure M.window))
    (r : M.Result) (F : Disk 2 ≃ₜ Disk 2) {c : Disk 2} {R : ℝ} (hRpos : 0 < R)
    (hDSubBall : F '' closedBall c R ⊆ cutBall)
    (hSphereVopp : (S.geometry.disk C.i).read '' (F '' sphere c R) ⊆ oppSide r.tail M.mode)
    (hSurvFr : (S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R) ∩ frontier r.tail =
      (S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
    (M' : InteriorExchange B r.neat) (hm' : M'.mode = M.mode)
    (hSelf' : Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R)) (closure M'.window))
    (r' : M'.Result)
    {p₁ : W U} (H_p : C(unitInterval × CollarSphere, W U))
    (hHp0 : ∀ q, H_p (0, q) = (S.geometry.disk C.i).read (F (c + R • q.val)))
    (hHp1 : ∀ q, H_p (1, q) = p₁)
    (hHpMem : ∀ p, (if M.mode = .attach then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B) :
    ∃ (V_new : Set (W U)) (Q_new : DGP.AdmittedDisk r'.neat B V_new (Disk 2))
      (G_new : DGP.RelativeDiskResult Q_new),
      Nonempty (ExchangeBoundaryMark r'.neat (S.geometry.presentation.mark C.i).side G_new.read) ∧
      IsOpen V_new ∧ V_new ⊆ B ∩ interiorStratum U ∧
      EqOn G_new.read (S.geometry.disk C.i).read cutCircle ∧
      (∀ j, j ≠ C.i → Disjoint (G_new.read '' cutDisk) ((S.geometry.disk j).read '' cutDisk)) ∧
      diskFrontierPreimage r'.neat G_new.read =
        diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved := by
  classical
  let f := (S.geometry.disk C.i).read
  let V_side : Set (W U) := oppSide r'.tail M.mode ∩ (B ∩ interiorStratum U)
  have hVsideOpen : IsOpen V_side := (isOpen_oppSide r'.neat M.mode).inter (hB.inter DGP.interior_open)
  obtain ⟨h_cont, hhCont, hhEqDiff, hhInVside⟩ :=
    post_move2_continuous_patch S hB C M r F hRpos hDSubBall hSphereVopp M' hm' r' H_p hHp0 hHp1 hHpMem
  let D_p : Set (Disk 2) := F '' closedBall c R
  let U_p : Set (Disk 2) := F '' ball c R
  have hDpComp : IsCompact D_p := (isCompact_closedBall c R).image F.continuous
  have hPreVOpen : IsOpen (cutBall ∩ {z | h_cont z ∈ V_side}) :=
    (hhCont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hVsideOpen
  have hDpSub : D_p ⊆ cutBall ∩ {z | h_cont z ∈ V_side} := fun z hz => ⟨hDSubBall hz, hhInVside hz⟩
  obtain ⟨O_1, hO1, hDpO1, hClO1Sub, hClO1Comp⟩ := exists_open_between_and_isCompact_closure hDpComp hPreVOpen hDpSub
  obtain ⟨O_2, hO2, hClO1O2, hClO2Sub, hClO2Comp⟩ := exists_open_between_and_isCompact_closure hClO1Comp hPreVOpen hClO1Sub
  obtain ⟨O_3, hO3, hClO2O3, hClO3Sub, hClO3Comp⟩ := exists_open_between_and_isCompact_closure hClO2Comp hPreVOpen hClO2Sub
  obtain ⟨O_4, hO4, hClO3O4, hClO4Sub, _⟩ := exists_open_between_and_isCompact_closure hClO3Comp hPreVOpen hClO3Sub
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  have hPreComp {K : Set (Disk 2)} (hK : IsCompact K) : IsCompact (e ⁻¹' K) := by
    have hEq : e ⁻¹' K = e.symm '' K := by
      ext w; exact ⟨fun h => ⟨e w, h, e.symm_apply_apply w⟩, fun ⟨z, hz, he⟩ => by
        rw [← he]; change e (e.symm z) ∈ K; rw [e.apply_symm_apply]; exact hz⟩
    rw [hEq]; exact hK.image e.symm.continuous
  let K₁ := e ⁻¹' closure O_1; let O₂C := e ⁻¹' O_2; let K₂ := e ⁻¹' closure O_2
  let O₃C := e ⁻¹' O_3; let K₃ := e ⁻¹' closure O_3; let O₄C := e ⁻¹' O_4
  let V_all : Set (W U) := S.geometry.V C.i ∪ V_side
  have hVallOpen : IsOpen V_all := (S.geometry.openV C.i).union hVsideOpen
  have hVallSub : V_all ⊆ B ∩ interiorStratum U := union_subset (S.geometry.inV C.i) inter_subset_right
  let Q_gr : Set (ℂ × W U) := ((univ : Set ℂ) ×ˢ V_all) ∩ ((O₄C ×ˢ V_side) ∪ (K₃ᶜ ×ˢ univ))
  have hQgrOpen : IsOpen Q_gr :=
    (isOpen_univ.prod hVallOpen).inter (((hO4.preimage e.continuous).prod hVsideOpen).union
      ((hPreComp hClO3Comp).isClosed.isOpen_compl.prod isOpen_univ))
  let hC : ℂ → W U := h_cont ∘ e
  have hMemD {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : e z ∈ cutDisk := by
    rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff]
  have hMemDS {z : Disk 2} (hz : z ∈ cutDisk) : e.symm z ∈ closedBall (0 : ℂ) 1 := by
    rwa [mem_closedBall_zero_iff, e.symm.norm_map, ← mem_closedBall_zero_iff]
  have hQgrInit (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, hC z) ∈ Q_gr := by
    have hzB : e z ∈ cutBall := by rwa [mem_ball_zero_iff, e.norm_map, ← mem_ball_zero_iff]
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · by_cases hzD : e z ∈ U_p
      · exact Or.inr (hhInVside (image_mono ball_subset_closedBall hzD))
      · exact Or.inl (by change h_cont (e z) ∈ _; rw [hhEqDiff ⟨ball_subset_closedBall hzB, hzD⟩]; exact (S.geometry.disk C.i).moving hzB)
    · by_cases hzO4 : z ∈ O₄C
      · exact Or.inl ⟨hzO4, (hClO4Sub (subset_closure hzO4)).2⟩
      · exact Or.inr ⟨fun hK3 => hzO4 (hClO3O4 hK3), mem_univ _⟩
  have hhCInit (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzNotK1 : z ∉ K₁) : DGP.SmoothAtDisk hC z := by
    have hzNotDp : e z ∉ D_p := fun h => hzNotK1 (subset_closure (hDpO1 h))
    have hEv : hC =ᶠ[𝓝[closedBall (0 : ℂ) 1] z] (f ∘ e) := by
      filter_upwards [nhdsWithin_le_nhds ((hDpComp.isClosed.isOpen_compl.preimage e.continuous).mem_nhds hzNotDp),
        self_mem_nhdsWithin] with w hw hwD
      exact hhEqDiff ⟨hMemD hwD, fun hU => hw (image_mono ball_subset_closedBall hU)⟩
    exact (((S.geometry.disk C.i).smooth.comp (DGP.iso_smooth e).contMDiffOn (fun _ => hMemD)) z hz).congr_of_eventuallyEq_of_mem hEv hz
  have hhCCont : ContinuousOn hC (closedBall (0 : ℂ) 1) := hhCont.comp e.continuous.continuousOn (fun _ => hMemD)
  have hO2CBall : O₂C ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, ← e.norm_map]; exact mem_ball_zero_iff.mp (hClO2Sub (subset_closure hz)).1
  have hO3CBall : O₃C ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, ← e.norm_map]; exact mem_ball_zero_iff.mp (hClO3Sub (subset_closure hz)).1
  obtain ⟨g₁, hg₁Smooth, ⟨M₁⟩⟩ := DGP.smooth_disk_by_finite_charts hC hhCCont
    (hPreComp hClO1Comp) (hO2.preimage e.continuous) (fun _ h => hClO1O2 h) hO2CBall
    (fun z hz => (hClO2Sub (subset_closure hz)).2.2.2) hhCInit Q_gr hQgrOpen hQgrInit
  have hg₁Graph (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₁ z) ∈ Q_gr := by
    have h1 := M₁.graph 1 ⟨z, ball_subset_closedBall hz⟩ hz; rwa [M₁.finish] at h1
  let J_oth := {j : Fin S.geometry.presentation.count // j ≠ C.i}
  let _ : Fintype J_oth := inferInstance
  let eJ : Fin (Fintype.card J_oth) ≃ J_oth := (Fintype.equivFin J_oth).symm
  let other : Fin (Fintype.card J_oth) → ℂ → W U := fun k => (S.geometry.disk (eJ k).val).read ∘ e
  have hOtherSm (k : Fin (Fintype.card J_oth)) : ContMDiffOn 𝓘(ℝ, ℂ) nativeModel ∞ (other k) (closedBall (0 : ℂ) 1) :=
    (S.geometry.disk (eJ k).val).smooth.comp (DGP.iso_smooth e).contMDiffOn (fun _ => hMemD)
  obtain ⟨g₂, hg₂Smooth, ⟨M₂⟩, hg₂Rank, hg₂Inj, hg₂Other⟩ :=
    DGP.embed_compact_region_by_finite_charts g₁ hg₁Smooth
      (hPreComp hClO2Comp) (hO3.preimage e.continuous) (fun _ h => hClO2O3 h) hO3CBall
      (fun z hz => (hVallSub (hg₁Graph z (hO3CBall hz)).1.2).2) Q_gr hQgrOpen hg₁Graph other hOtherSm
  have hg₂Graph (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₂ z) ∈ Q_gr := by
    have h1 := M₂.graph 1 ⟨z, ball_subset_closedBall hz⟩ hz; rwa [M₂.finish] at h1
  have hg₂Fix (z : ℂ) (hzD : z ∈ closedBall (0 : ℂ) 1) (hzNot3 : z ∉ O₃C) : g₂ z = f (e z) := by
    have hzNot2 : z ∉ O₂C := fun h => hzNot3 (hClO2O3 (subset_closure h))
    have hzNotU : e z ∉ U_p := fun h => hzNot2 (hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall h))))
    exact (M₂.fixed_end ⟨hzD, hzNot3⟩).trans ((M₁.fixed_end ⟨hzD, hzNot2⟩).trans (hhEqDiff ⟨hMemD hzD, hzNotU⟩))
  let g : Disk 2 → W U := g₂ ∘ e.symm
  have hgFixOut (z : Disk 2) (hzD : z ∈ cutDisk) (hzNot3 : z ∉ O_3) : g z = f z := by
    simpa [g] using hg₂Fix (e.symm z) (hMemDS hzD) (fun h => hzNot3 (by simpa [O₃C] using h))
  have hgInO3 (z : Disk 2) (hz3 : z ∈ O_3) : g z ∈ V_side := by
    rcases (hg₂Graph (e.symm z) (hO3CBall (by simpa [O₃C] using hz3))).2 with hV | hNotK3
    · exact hV.2
    · exact (hNotK3.1 (by simpa [K₃] using subset_closure hz3)).elim
  have hgSmooth : ContMDiffOn 𝓘(ℝ, Disk 2) nativeModel ∞ g cutDisk :=
    hg₂Smooth.comp (DGP.iso_smooth e.symm).contMDiffOn (fun _ => hMemDS)
  have hgInj : InjOn g cutDisk := fun x hx y hy hxy => by
    by_contra hne
    apply hg₂Inj (e.symm x) (hMemDS hx) (e.symm y) (hMemDS hy) (fun h => hne (e.symm.injective h)) _ hxy
    by_cases hx2 : e.symm x ∈ K₂
    · exact Or.inr (Or.inl hx2)
    · by_cases hy2 : e.symm y ∈ K₂
      · exact Or.inr (Or.inr hy2)
      · left
        have hxNotO2 : e.symm x ∉ O₂C := fun h => hx2 (by change e (e.symm x) ∈ closure O_2; rw [e.apply_symm_apply]; exact subset_closure (by simpa [O₂C] using h))
        have hyNotO2 : e.symm y ∉ O₂C := fun h => hy2 (by change e (e.symm y) ∈ closure O_2; rw [e.apply_symm_apply]; exact subset_closure (by simpa [O₂C] using h))
        have hxU : x ∉ U_p := fun h => hxNotO2 (by simpa [O₂C] using hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall h))))
        have hyU : y ∉ U_p := fun h => hyNotO2 (by simpa [O₂C] using hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall h))))
        rw [M₁.fixed_end ⟨hMemDS hx, hxNotO2⟩, M₁.fixed_end ⟨hMemDS hy, hyNotO2⟩]
        change h_cont (e (e.symm x)) ≠ h_cont (e (e.symm y))
        rw [e.apply_symm_apply, e.apply_symm_apply, hhEqDiff ⟨hx, hxU⟩, hhEqDiff ⟨hy, hyU⟩]
        exact fun h => hne ((S.geometry.disk C.i).injOn hx hy h)
  have hgRank (z : Disk 2) (hz : z ∈ cutDisk) : Injective (mfderivWithin 𝓘(ℝ, Disk 2) nativeModel g cutDisk z) := by
    have hR2 : DGP.DiskRank g₂ (e.symm z) := by
      apply hg₂Rank (e.symm z) (hMemDS hz)
      by_cases hz2 : e.symm z ∈ K₂
      · exact Or.inl hz2
      · right
        have hEv : g₁ =ᶠ[𝓝[closedBall (0 : ℂ) 1] e.symm z] (f ∘ e) := by
          filter_upwards [nhdsWithin_le_nhds ((hPreComp hClO2Comp).isClosed.isOpen_compl.mem_nhds hz2),
            self_mem_nhdsWithin] with w hw hwD
          have hwNotO2 : w ∉ O₂C := fun h => hw (by change e w ∈ closure O_2; exact subset_closure h)
          have hwU : e w ∉ U_p := fun h => hwNotO2 (by simpa [O₂C] using hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall h))))
          exact (M₁.fixed_end ⟨hwD, hwNotO2⟩).trans (hhEqDiff ⟨hMemD hwD, hwU⟩)
        have hEqD : mfderivWithin 𝓘(ℝ, ℂ) nativeModel g₁ (closedBall (0 : ℂ) 1) (e.symm z) =
            mfderivWithin 𝓘(ℝ, ℂ) nativeModel (f ∘ e) (closedBall (0 : ℂ) 1) (e.symm z) :=
          hEv.mfderivWithin_eq (hEv.self_of_nhdsWithin (hMemDS hz))
        unfold DGP.DiskRank; rw [hEqD]
        exact DGP.iso_rank_comp e (hMemDS hz) (DGP.disk_uniqueMDiff _ (hMemDS hz)) (fun _ => hMemD)
          (by rw [e.apply_symm_apply]; exact ((S.geometry.disk C.i).smooth z hz).mdifferentiableWithinAt (by simp))
          (by rw [e.apply_symm_apply]; exact (S.geometry.disk C.i).rank z hz)
    exact DGP.iso_rank_comp e.symm hz (DGP.disk_uniqueMDiff _ hz) (fun _ => hMemDS)
      ((hg₂Smooth _ (hMemDS hz)).mdifferentiableWithinAt (by simp)) hR2
  have hgEqCirc : EqOn g f cutCircle := fun z hzS => hgFixOut z (sphere_subset_closedBall hzS) fun hz3 =>
    (mem_ball_zero_iff.mp (hClO3Sub (subset_closure hz3)).1).ne (mem_sphere_zero_iff_norm.mp hzS)
  have hgDisjOther (j : Fin S.geometry.presentation.count) (hj : j ≠ C.i) :
      Disjoint (g '' cutDisk) ((S.geometry.disk j).read '' cutDisk) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    let k := eJ.symm ⟨j, hj⟩
    have hOthEq : other k (e.symm y) = (S.geometry.disk j).read y := by
      dsimp [other, k]; rw [eJ.apply_symm_apply, e.apply_symm_apply]
    apply hg₂Other k (e.symm x) (hMemDS hx) (e.symm y) (hMemDS hy) _ (hEq.symm.trans hOthEq.symm)
    by_cases hx2 : e.symm x ∈ K₂
    · exact Or.inr hx2
    · left
      have hxNotO2 : e.symm x ∉ O₂C := fun h => hx2 (by change e (e.symm x) ∈ closure O_2; rw [e.apply_symm_apply]; exact subset_closure (by simpa [O₂C] using h))
      have hxU : x ∉ U_p := fun h => hxNotO2 (by simpa [O₂C] using hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall h))))
      rw [M₁.fixed_end ⟨hMemDS hx, hxNotO2⟩, hOthEq]
      change h_cont (e (e.symm x)) ≠ (S.geometry.disk j).read y
      rw [e.apply_symm_apply, hhEqDiff ⟨hx, hxU⟩]
      exact fun h => disjoint_left.mp (S.geometry.disjoint hj.symm) ⟨x, hx, rfl⟩ ⟨y, hy, h.symm⟩
  -- Surviving frontier preimage and regularity of `g`!
  have hSurv (z : Disk 2) (hz : z ∈ diskFrontierPreimage N f \ range C.curved) :
      f z ∈ f '' (cutDisk \ U_p) ∩ frontier r.tail :=
    hSurvFr.symm ▸ (⟨z, hz, rfl⟩ : f z ∈ f '' (diskFrontierPreimage N f \ range C.curved))
  have hgPreEq : diskFrontierPreimage r'.neat g = diskFrontierPreimage N f \ range C.curved := by
    ext z; rw [diskFrontierPreimage_eq (N := r'.neat)]
    constructor
    · rintro ⟨hzD, hFr'⟩
      have hzNot3 : z ∉ O_3 := fun hz3 =>
        disjoint_left.mp (oppSide_disjoint_frontier r'.neat M.mode) (hgInO3 z hz3).1 hFr'
      have hzNotU : z ∉ U_p := fun hzU => hzNot3 (hClO2O3 (subset_closure (hClO1O2 (subset_closure (hDpO1 (image_mono ball_subset_closedBall hzU))))))
      change g z ∈ frontier r'.tail at hFr'
      rw [hgFixOut z hzD hzNot3] at hFr'
      have hzNotM' : f z ∉ closure M'.window := fun hw => disjoint_left.mp hSelf' ⟨z, ⟨hzD, hzNotU⟩, rfl⟩ hw
      have hFrR : f z ∈ frontier r.tail := (frontier_eq_off_exchange_closure r'.outside _ hzNotM').mpr hFr'
      have hIn : f z ∈ f '' (diskFrontierPreimage N f \ range C.curved) := hSurvFr ▸ ⟨⟨z, ⟨hzD, hzNotU⟩, rfl⟩, hFrR⟩
      obtain ⟨w, hw, hEq⟩ := hIn
      exact ((S.geometry.disk C.i).injOn hw.1.1 hzD hEq) ▸ hw
    · rintro ⟨hzL, hzNotCu⟩
      have hS := hSurv z ⟨hzL, hzNotCu⟩
      have hzNot3 : z ∉ O_3 := fun hz3 => by
        have h2 : f z ∈ V_side := by
          have hzNotU : z ∉ U_p := by obtain ⟨w, hw, hEq⟩ := hS.1; exact ((S.geometry.disk C.i).injOn hw.1 hzL.1 hEq) ▸ hw.2
          change (S.geometry.disk C.i).read z ∈ V_side
          rw [← hhEqDiff ⟨hzL.1, hzNotU⟩]; exact (hClO3Sub (subset_closure hz3)).2
        have hNoM' : f z ∉ closure M'.window := fun hw => disjoint_left.mp hSelf' hS.1 hw
        exact disjoint_left.mp (oppSide_disjoint_frontier r'.neat M.mode) h2.1
          ((frontier_eq_off_exchange_closure r'.outside _ hNoM').mp hS.2)
      have hNoM' : f z ∉ closure M'.window := fun hw => disjoint_left.mp hSelf' hS.1 hw
      refine ⟨hzL.1, ?_⟩
      change g z ∈ frontier r'.tail
      rw [hgFixOut z hzL.1 hzNot3]
      exact (frontier_eq_off_exchange_closure r'.outside _ hNoM').mp hS.2
  have hgReg : DiskRegularAt r'.neat g := fun z hzD hl => by
    have hzL : z ∈ diskFrontierPreimage N f \ range C.curved := hgPreEq ▸ ⟨hzD, hl⟩
    have hS := hSurv z hzL
    have hzNotCl3 : z ∉ closure O_3 := fun hz3 => by
      have hzNotU : z ∉ U_p := by obtain ⟨w, hw, hEq⟩ := hS.1; exact ((S.geometry.disk C.i).injOn hw.1 hzD hEq) ▸ hw.2
      have h2 : f z ∈ V_side := by
        change (S.geometry.disk C.i).read z ∈ V_side; rw [← hhEqDiff ⟨hzD, hzNotU⟩]; exact (hClO3Sub hz3).2
      have hNoM' : f z ∉ closure M'.window := fun hw => disjoint_left.mp hSelf' hS.1 hw
      exact disjoint_left.mp (oppSide_disjoint_frontier r'.neat M.mode) h2.1
        ((frontier_eq_off_exchange_closure r'.outside _ hNoM').mp hS.2)
    have hEv : r'.neat.ρ ∘ g =ᶠ[𝓝[cutDisk] z] r'.neat.ρ ∘ f := by
      filter_upwards [nhdsWithin_le_nhds (isClosed_closure.isOpen_compl.mem_nhds hzNotCl3), self_mem_nhdsWithin] with w hw hwD
      change r'.neat.ρ (g w) = r'.neat.ρ (f w); rw [hgFixOut w hwD fun h => hw (subset_closure h)]
    have hFderivEq : fderivWithin ℝ (r'.neat.ρ ∘ g) cutDisk z = fderivWithin ℝ (r'.neat.ρ ∘ f) cutDisk z :=
      hEv.fderivWithin_eq (by change r'.neat.ρ (g z) = r'.neat.ρ (f z); rw [hgFixOut z hzD fun h => hzNotCl3 (subset_closure h)])
    rw [hFderivEq]
    have hNoM : f z ∉ closure M.window := fun hw => disjoint_left.mp hRest ⟨z, hzL, rfl⟩ hw
    have hNoM' : f z ∉ closure M'.window := fun hw => disjoint_left.mp hSelf' hS.1 hw
    have hFrX : f z ∈ frontier X := by rw [neat_frontier_eq N]; exact hzL.1.2
    have hRegR : fderivWithin ℝ (r.neat.ρ ∘ f) cutDisk z ≠ 0 :=
      scalar_regularity_within_off_exchange r.outside (((S.geometry.disk C.i).smooth z hzD).mdifferentiableWithinAt (by simp))
        (DGP.disk_uniqueMDiff z hzD) hFrX hNoM ((S.geometry.disk C.i).regular z hzD hzL.1.2)
    exact scalar_regularity_within_off_exchange r'.outside (((S.geometry.disk C.i).smooth z hzD).mdifferentiableWithinAt (by simp))
      (DGP.disk_uniqueMDiff z hzD) hS.2 hNoM' hRegR
  -- Build `Q_new`, `G_new`, and `ExchangeBoundaryMark`!
  have hgBand : MapsTo g cutDisk B := fun z hzD => by
    by_cases hz3 : z ∈ O_3
    · exact (hgInO3 z hz3).2.1
    · rw [hgFixOut z hzD hz3]; exact (S.geometry.disk C.i).band hzD
  have hgMov : MapsTo g cutBall V_all := fun z hzB =>
    (hg₂Graph (e.symm z) (by rwa [mem_ball_zero_iff, e.symm.norm_map, ← mem_ball_zero_iff])).1.2
  let Q_new : DGP.AdmittedDisk r'.neat B V_all (Disk 2) :=
    { seed := g, continuous := hgSmooth.continuousOn, band := hgBand, moving := hgMov,
      r := 1 / 4, r_pos := by norm_num, r_lt_one := by norm_num,
      collar_smooth := hgSmooth.mono inter_subset_left, collar_inj := hgInj.mono inter_subset_left,
      collar_rank := fun z hz => by
        rw [((hgSmooth z hz.1).mdifferentiableWithinAt (by simp)).mfderivWithin_mono
          ((DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz).uniqueMDiffWithinAt) inter_subset_left]
        exact hgRank z hz.1,
      collar_regular := fun z hz hl => by
        have hδ := ((r'.neat.smooth.comp_contMDiffOn hgSmooth).contDiffOn.differentiableOn (by simp)) z hz.1
        rw [(hδ.hasFDerivWithinAt.mono fun _ h => h.1).fderivWithin (DGP.shell_uniqueDiffOn (by norm_num) (by norm_num) z hz)]
        exact hgReg z hz.1 hl }
  let G_new : DGP.RelativeDiskResult Q_new :=
    { read := g, smooth := hgSmooth, injOn := hgInj, rank := hgRank, regular := hgReg,
      radius := 1 / 2, thin := by norm_num, radius_lt_one := by norm_num, exact_shell := fun _ _ => rfl,
      phase := ⟨fun p => g p.2.val, (continuousOn_iff_continuous_domRestrict.mp hgSmooth.continuousOn).comp continuous_snd⟩,
      phase_zero := fun _ => rfl, phase_one := fun _ => rfl, phase_rel := fun _ _ _ => rfl,
      phase_band := fun p => hgBand p.2.property, phase_moving := fun _ p hp => hgMov hp }
  have hCircDisj' : Disjoint (f '' cutCircle) (closure M'.window) := hSelf'.mono_left (by
    rintro _ ⟨z, hzS, rfl⟩
    exact ⟨z, ⟨sphere_subset_closedBall hzS, fun hzU =>
      (mem_ball_zero_iff.mp (hDSubBall (image_mono ball_subset_closedBall hzU))).ne (mem_sphere_zero_iff_norm.mp hzS)⟩, rfl⟩)
  let hBdry2 : ExchangeBoundaryMark r'.neat (S.geometry.presentation.mark C.i).side f :=
    boundary_mark_off_exchange r'.outside (half_result_boundary_mark C M W_car hFlat hLower hOpp hFar r) hCircDisj'
  let hBdryG : ExchangeBoundaryMark r'.neat (S.geometry.presentation.mark C.i).side g :=
    { hBdry2 with
      lower_strict := fun t => by
        rw [hgEqCirc (by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact I3Collar.lower_diskRadius t)]
        exact hBdry2.lower_strict t
      upper_exact := fun t => by
        rw [hgEqCirc (by rw [mem_sphere_zero_iff_norm, e.norm_map]; exact I3Collar.upper_diskRadius t)]
        exact hBdry2.upper_exact t }
  exact ⟨V_all, Q_new, G_new, ⟨hBdryG⟩, hVallOpen, hVallSub, hgEqCirc, hgDisjOther, hgPreEq⟩

end Poincare4D.H1.Handle.I3W
