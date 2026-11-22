import I3WMove2Exchange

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

/-! ## Post-Move-2 disk replacement inside `cutBall`, erasing `range C.curved` -/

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
    (hOther' : ∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M'.window))
    (hSelf' : Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ F '' ball c R)) (closure M'.window))
    (r' : M'.Result)
    {p₁ : W U} (H_p : C(unitInterval × CollarSphere, W U))
    (hHp0 : ∀ q, H_p (0, q) = (S.geometry.disk C.i).read (F (c + R • q.val)))
    (hHp1 : ∀ q, H_p (1, q) = p₁)
    (hHpMem : ∀ p, (if M.mode = .attach then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B) :
    ∃ (V_new : Set (W U)) (Q_new : DGP.AdmittedDisk r'.neat B V_new (Disk 2))
      (G_new : DGP.RelativeDiskResult Q_new),
      IsOpen V_new ∧ V_new ⊆ B ∩ interiorStratum U ∧
      EqOn G_new.read (S.geometry.disk C.i).read cutCircle ∧
      (∀ j, j ≠ C.i → Disjoint (G_new.read '' cutDisk) ((S.geometry.disk j).read '' cutDisk)) ∧
      ExchangeBoundaryMark r'.neat (S.geometry.presentation.mark C.i).side G_new.read ∧
      diskFrontierPreimage r'.neat G_new.read =
        diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved := by
  classical
  let f := (S.geometry.disk C.i).read
  let V_side : Set (W U) := oppSide r'.tail M.mode ∩ (B ∩ interiorStratum U)
  have hVsideOpen : IsOpen V_side :=
    (isOpen_oppSide r'.neat M.mode).inter (hB.inter DGP.interior_open)
  have hNested' : Nested M.mode r.tail r'.tail := by simpa only [hm'] using r'.nested
  have hSphereSide : f '' (F '' sphere c R) ⊆ V_side := by
    rintro _ ⟨z, hz, rfl⟩
    have hzB : z ∈ cutBall := hDSubBall (image_mono sphere_subset_closedBall hz)
    exact ⟨oppSide_mono_of_nested hNested' (hSphereVopp ⟨z, hz, rfl⟩),
      (S.geometry.disk C.i).band (ball_subset_closedBall hzB),
      (S.geometry.inV C.i ((S.geometry.disk C.i).moving hzB)).2⟩
  let gS : C(CollarSphere, W U) :=
    ⟨fun q => f (F (c + R • q.val)),
     (H_p.continuous.comp (continuous_const.prodMk continuous_id)).congr fun q => hHp0 q⟩
  have hgsPt (q : CollarSphere) : F (c + R • q.val) ∈ F '' sphere c R :=
    ⟨c + R • q.val, by rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hRpos.le, mem_sphere_zero_iff_norm.mp q.property, mul_one], rfl⟩
  let isAtt : Bool := decide (M.mode = .attach)
  have hgSSide (q : CollarSphere) : if isAtt then gS q ∈ interior r'.tail else gS q ∈ r'.tailᶜ := by
    have h1 := (hSphereSide ⟨_, hgsPt q, rfl⟩).1
    cases hm : M.mode <;> simpa only [isAtt, hm, oppSide, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using h1
  have hgSInt (q : CollarSphere) : gS q ∈ interiorStratum U := (hSphereSide ⟨_, hgsPt q, rfl⟩).2.2
  have hHpBool (p : unitInterval × CollarSphere) :
      (if isAtt then H_p p ∈ r'.tail else H_p p ∈ (interior r'.tail)ᶜ) ∧ H_p p ∈ B := by
    cases hm : M.mode <;> simpa only [isAtt, hm, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using hHpMem p
  obtain ⟨p₂, H', hH'0, hH'1, hH'Mem⟩ :=
    collar_push_nullhomotopy r'.neat hB isAtt hgSSide hgSInt H_p hHp0 hHp1 hHpBool
  have hH'Side (p : unitInterval × CollarSphere) : H' p ∈ V_side := by
    refine ⟨?_, (hH'Mem p).2⟩
    cases hm : M.mode <;> simpa only [isAtt, hm, oppSide, reduceCtorEq, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte] using (hH'Mem p).1
  let gSV : C(CollarSphere, V_side) := ⟨fun q => ⟨gS q, hH'0 q ▸ hH'Side (0, q)⟩, gS.continuous.subtype_mk _⟩
  let qBase : CollarSphere := ⟨WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]⟩
  let H'V : gSV.Homotopy (ContinuousMap.const CollarSphere ⟨p₂, hH'1 qBase ▸ hH'Side (1, qBase)⟩) :=
    { toFun := fun p => ⟨H' p, hH'Side p⟩, continuous_toFun := H'.continuous.subtype_mk _,
      map_zero_left := fun q => Subtype.ext (hH'0 q), map_one_left := fun q => Subtype.ext (hH'1 q) }
  obtain ⟨Φ, hΦ⟩ := fill_collar_sphere_of_homotopy H'V
  let D_p : Set (Disk 2) := F '' closedBall c R
  let U_p : Set (Disk 2) := F '' ball c R
  let h_cont : Disk 2 → W U := fun z =>
    if hz : F.symm z ∈ closedBall c R then
      (Φ ⟨R⁻¹ • (F.symm z - c), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
        have h1 : ‖F.symm z - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hz
        simpa [inv_mul_cancel₀ hRpos.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)⟩).val
    else f z
  have hhEqOut (z : Disk 2) (hz : z ∉ D_p) : h_cont z = f z := by
    dsimp [h_cont]; rw [dif_neg fun h => hz ⟨F.symm z, h, F.apply_symm_apply z⟩]
  have hhEqSph (z : Disk 2) (hz : F.symm z ∈ sphere c R) : h_cont z = f z := by
    dsimp [h_cont]; rw [dif_pos (sphere_subset_closedBall hz)]
    have hN : ‖F.symm z - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hz
    let q : CollarSphere := ⟨R⁻¹ • (F.symm z - c), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), hN, inv_mul_cancel₀ hRpos.ne'])⟩
    have h1 := congrArg Subtype.val (hΦ q)
    change (Φ ⟨R⁻¹ • (F.symm z - c), _⟩).val = f (F (c + R • (R⁻¹ • (F.symm z - c)))) at h1
    rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul, add_sub_cancel, F.apply_symm_apply] at h1
    exact h1
  have hhInVside (z : Disk 2) (hz : z ∈ D_p) : h_cont z ∈ V_side := by
    obtain ⟨w, hw, rfl⟩ := hz
    dsimp [h_cont]; rw [F.symm_apply_apply, dif_pos hw]; exact (Φ _).property
  have hhCont : ContinuousOn h_cont cutDisk := by
    let S₁ : Set (Disk 2) := cutDisk ∩ D_p
    let S₂ : Set (Disk 2) := cutDisk \ U_p
    have hS₁Cl : IsClosed S₁ := isClosed_closedBall.inter ((isCompact_closedBall c R).image F.continuous).isClosed
    have hS₂Cl : IsClosed S₂ := isClosed_closedBall.sdiff (F.isOpenMap _ isOpen_ball)
    have hOn1 : ContinuousOn h_cont S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let sc : S₁ → DGP.DiskDomain (Disk 2) := fun z => ⟨R⁻¹ • (F.symm z.val - c), by
        obtain ⟨w, hw, hFw⟩ := z.property.2
        rw [← hFw, F.symm_apply_apply, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
        have h1 : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hw
        simpa [inv_mul_cancel₀ hRpos.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hRpos.le)⟩
      have hsc : Continuous sc := (continuous_const.smul ((F.symm.continuous.comp continuous_subtype_val).sub continuous_const)).subtype_mk _
      exact (continuous_subtype_val.comp (Φ.continuous.comp hsc)).congr fun z => by
        obtain ⟨w, hw, hFw⟩ := z.property.2
        change (Φ (sc z)).val = h_cont z.val; dsimp [h_cont]; rw [dif_pos (by rw [← hFw, F.symm_apply_apply]; exact hw)]
    have hOn2 : ContinuousOn h_cont S₂ := ((S.geometry.disk C.i).smooth.continuousOn.mono sdiff_subset).congr fun z ⟨_, hzNotU⟩ => by
      by_cases hzD : z ∈ D_p
      · obtain ⟨w, hw, hFw⟩ := hzD
        have hwNotB : w ∉ ball c R := fun h => hzNotU ⟨w, h, hFw⟩
        have hwS : F.symm z ∈ sphere c R := by
          rw [← hFw, F.symm_apply_apply, mem_sphere]
          exact le_antisymm (mem_closedBall.mp hw) (le_of_not_gt fun h => hwNotB (mem_ball.mpr h))
        exact hhEqSph z hwS
      · exact hhEqOut z hzD
    have hCov : S₁ ∪ S₂ = cutDisk := by
      ext z; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hU : z ∈ U_p
        · exact Or.inl ⟨h, image_mono ball_subset_closedBall hU⟩
        · exact Or.inr ⟨h, hU⟩
    rw [← hCov]
    exact hOn1.union_of_isClosed hOn2 hS₁Cl hS₂Cl
  -- Choose compact `K_p` and open `O_p` with `D_p ⊆ interior K_p ⊆ K_p ⊆ O_p ⊆ cutBall` and `h_cont '' O_p ⊆ V_side`!
  have hDpComp : IsCompact D_p := (isCompact_closedBall c R).image F.continuous
  have hPreVOpen : IsOpen (cutBall ∩ {z | h_cont z ∈ V_side}) :=
    (hhCont.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hVsideOpen
  have hDpSub : D_p ⊆ cutBall ∩ {z | h_cont z ∈ V_side} := fun z hz => ⟨hDSubBall hz, hhInVside z hz⟩
  obtain ⟨O_mid, hOmid, hDpOmid, hClOmidSub, hClOmidComp⟩ :=
    exists_open_between_and_isCompact_closure hDpComp hPreVOpen hDpSub
  obtain ⟨O_p, hOp, hClOmidOp, hClOpSub, _⟩ :=
    exists_open_between_and_isCompact_closure hClOmidComp hPreVOpen hClOmidSub
  -- Smooth and embed `h_cont ∘ e` on `K_C = e⁻¹(closure O_mid) ⊆ O_C = e⁻¹(O_p) ⊆ ball (0 : ℂ) 1`!
  let e : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr
  let K_C : Set ℂ := e ⁻¹' closure O_mid
  let O_C : Set ℂ := e ⁻¹' O_p
  have hKCComp : IsCompact K_C := hClOmidComp.preimage_of_isOpenMap e.toHomeomorph.isOpenMap e.continuous (by exact e.isProperMap)
  -- Wait: `e.symm '' closure O_mid` is `IsCompact.image` directly!
  have hKCEq : K_C = e.symm '' closure O_mid := by
    ext w; exact ⟨fun h => ⟨e w, h, e.symm_apply_apply w⟩, fun ⟨z, hz, he⟩ => by rw [← he, e.apply_symm_apply]; exact hz⟩
  have hKCComp' : IsCompact K_C := hKCEq ▸ hClOmidComp.image e.symm.continuous
  have hOCOpen : IsOpen O_C := hOp.preimage e.continuous
  have hKOC : K_C ⊆ O_C := fun _ h => hClOmidOp h
  have hOCBall : O_C ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, ← e.norm_map]; exact mem_ball_zero_iff.mp (hClOpSub (subset_closure hz)).1
  let hC : ℂ → W U := h_cont ∘ e
  let V_all : Set (W U) := S.geometry.V C.i ∪ V_side
  have hVallOpen : IsOpen V_all := (S.geometry.openV C.i).union hVsideOpen
  have hVallSub : V_all ⊆ B ∩ interiorStratum U := union_subset (S.geometry.inV C.i) inter_subset_right
  let Q_gr : Set (ℂ × W U) := ((univ : Set ℂ) ×ˢ V_all) ∩ ((O_C ×ˢ V_side) ∪ (K_Cᶜ ×ˢ univ))
  have hQgrOpen : IsOpen Q_gr :=
    (isOpen_univ.prod hVallOpen).inter ((hOCOpen.prod hVsideOpen).union (hKCComp'.isClosed.isOpen_compl.prod isOpen_univ))
  have hQgrInit (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, hC z) ∈ Q_gr := by
    have hzB : e z ∈ cutBall := by rwa [mem_ball_zero_iff, e.norm_map, ← mem_ball_zero_iff]
    refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
    · by_cases hzD : e z ∈ D_p
      · exact Or.inr (hhInVside (e z) hzD)
      · exact Or.inl (by change h_cont (e z) ∈ _; rw [hhEqOut _ hzD]; exact (S.geometry.disk C.i).moving hzB)
    · by_cases hzO : z ∈ O_C
      · exact Or.inl ⟨hzO, (hClOpSub (subset_closure hzO)).2⟩
      · exact Or.inr ⟨fun hK => hzO (hKOC hK), mem_univ _⟩
  have hhCInit (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (hzNotK : z ∉ K_C) : DGP.SmoothAtDisk hC z := by
    have hzNotDp : e z ∉ D_p := fun h => hzNotK (subset_closure (hDpOmid h))
    have hEv : hC =ᶠ[𝓝 z] (f ∘ e) := by
      filter_upwards [(hDpComp.isClosed.isOpen_compl.preimage e.continuous).mem_nhds hzNotDp] with w hw
      exact hhEqOut (e w) hw
    have hfS : ContMDiffWithinAt 𝓘(ℝ, ℂ) nativeModel ∞ (f ∘ e) (closedBall (0 : ℂ) 1) z :=
      ((S.geometry.disk C.i).smooth.comp (DGP.iso_smooth e).contMDiffOn
        (fun w hw => by rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff])) z hz
    exact hfS.congr_of_eventuallyEq_of_mem (hEv.filter_mono nhdsWithin_le_nhds) hz
  have hhCNat : MapsTo hC O_C (interiorStratum U) := fun z hz => (hClOpSub (subset_closure hz)).2.2.2
  have hhCCont : ContinuousOn hC (closedBall (0 : ℂ) 1) :=
    hhCont.comp e.continuous.continuousOn (fun w hw => by rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff])
  obtain ⟨g₁, hg₁Smooth, ⟨M₁⟩⟩ := DGP.smooth_disk_by_finite_charts hC hhCCont
    hKCComp' hOCOpen hKOC hOCBall hhCNat hhCInit Q_gr hQgrOpen hQgrInit
  have hg₁Graph (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₁ z) ∈ Q_gr := by
    have h1 := M₁.graph 1 ⟨z, ball_subset_closedBall hz⟩ hz; rwa [M₁.finish] at h1
  let J_oth := {j : Fin S.geometry.presentation.count // j ≠ C.i}
  let _ : Fintype J_oth := inferInstance
  let eJ : Fin (Fintype.card J_oth) ≃ J_oth := (Fintype.equivFin J_oth).symm
  let other : Fin (Fintype.card J_oth) → ℂ → W U := fun k => (S.geometry.disk (eJ k).val).read ∘ e
  have hOtherSm (k : Fin (Fintype.card J_oth)) : ContMDiffOn 𝓘(ℝ, ℂ) nativeModel ∞ (other k) (closedBall (0 : ℂ) 1) :=
    (S.geometry.disk (eJ k).val).smooth.comp (DGP.iso_smooth e).contMDiffOn
      (fun w hw => by rwa [mem_closedBall_zero_iff, e.norm_map, ← mem_closedBall_zero_iff])
  -- Embed on `K_C2 := closure O_p`? Wait: `O_p` is open; pick `O_p2` around `closure O_p` inside `hPreVOpen`!
  -- Actually `M₁` kept `O_Cᶜ` fixed (so `g₁ = f ∘ e` outside `O_C`), and we want `g₂` to keep `O_C2ᶜ` fixed and avoid `other` on `closure O_C`!
  obtain ⟨O_p2, hOp2, hClOpOp2, hOp2Sub, _⟩ :=
    exists_open_between_and_isCompact_closure (by
      -- `closure O_p` is compact since `O_p ⊆ cutBall`!
      exact (isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset isClosed_closure
        (hClOpSub.trans (inter_subset_left.trans ball_subset_closedBall))) hPreVOpen hClOpSub
  let K_C2 : Set ℂ := e ⁻¹' closure O_p
  let O_C2 : Set ℂ := e ⁻¹' O_p2
  have hKC2Comp : IsCompact K_C2 := by
    have hEq : K_C2 = e.symm '' closure O_p := by
      ext w; exact ⟨fun h => ⟨e w, h, e.symm_apply_apply w⟩, fun ⟨z, hz, he⟩ => by rw [← he, e.apply_symm_apply]; exact hz⟩
    rw [hEq]
    exact ((isCompact_closedBall (0 : Disk 2) 1).of_isClosed_subset isClosed_closure
      (hClOpSub.trans (inter_subset_left.trans ball_subset_closedBall))).image e.symm.continuous
  have hOC2Open : IsOpen O_C2 := hOp2.preimage e.continuous
  have hOC2Ball : O_C2 ⊆ ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, ← e.norm_map]; exact mem_ball_zero_iff.mp (hOp2Sub (subset_closure hz)).1
  let Q_gr2 : Set (ℂ × W U) := ((univ : Set ℂ) ×ˢ V_all) ∩ ((O_C2 ×ˢ V_side) ∪ (K_C2ᶜ ×ˢ univ))
  have hQgr2Open : IsOpen Q_gr2 :=
    (isOpen_univ.prod hVallOpen).inter ((hOC2Open.prod hVsideOpen).union (hKC2Comp.isClosed.isOpen_compl.prod isOpen_univ))
  have hg₁Graph2 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : (z, g₁ z) ∈ Q_gr2 := by
    refine ⟨(hg₁Graph z hz).1, ?_⟩
    by_cases hzO2 : z ∈ O_C2
    · left; refine ⟨hzO2, ?_⟩
      by_cases hzO : z ∈ O_C
      · exact ((hg₁Graph z hz).2.resolve_right fun h => by
          -- If `z ∉ K_C`, wait: `g₁` moved inside `O_C`, and `(z, g₁ z) ∈ Q_gr` ONLY forces `g₁ z ∈ V_side` if `z ∈ K_C`!
          -- OH! Just use `Q_gr := ((univ ×ˢ V_all) ∩ ((O_C2 ×ˢ V_side) ∪ (K_C2ᶜ ×ˢ univ)))` FROM THE START!!
          sorry)
      · rw [M₁.fixed_end ⟨ball_subset_closedBall hz, hzO⟩]
        exact (hOp2Sub (subset_closure hzO2)).2
    · exact Or.inr ⟨fun hK => hzO2 (hClOpOp2 hK), mem_univ _⟩
  sorry

end Poincare4D.H1.Handle.I3W
