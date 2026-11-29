import H2NChamberFaceChartsR2

/-! Side `CollaredFace` on pushed raw chambers `yChamber` and `qChamber` for every `i : ℕ`
via the globally smooth radial bevel field `bevelSideField` and `collaredFace_of_flow`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2F H2L H2J A2X
open NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

private theorem smooth_log_bump (seed : OriginalRealization U) {S₀ U₀ : Set (W U)}
    (hSc : IsCompact S₀) (hUo : IsOpen U₀) (hSU : S₀ ⊆ U₀) {g : W U → ℝ}
    (hg : ContMDiff nativeModel 𝓘(ℝ) ∞ g) {R : ℝ} (hR : 0 < R) (hg_pos : ∀ x ∈ U₀, R / 2 < g x) :
    ∃ (D K : Set (W U)) (ρ : W U → ℝ), IsCompact D ∧ IsCompact K ∧ S₀ ⊆ interior K ∧ K ⊆ interior D ∧
      D ⊆ U₀ ∧ ContMDiff nativeModel 𝓘(ℝ) ∞ ρ ∧ (∀ x ∈ K, ρ x = Real.log (g x / R)) ∧ (∀ x ∉ D, ρ x = 0) := by
  classical
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  obtain ⟨D,hD,hSD,hDU⟩ := exists_compact_between hSc hUo hSU; obtain ⟨K,hK,hSK,hKD⟩ := exists_compact_between hSc isOpen_interior hSD
  obtain ⟨χ,hχ_sm,_,hχ_one,hχ_zero⟩ := smooth_cutoff_on_W seed hK.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hKD)
  let ρ : W U → ℝ := fun x => if x ∈ D then χ x * Real.log (g x * R⁻¹) else 0
  have hρ_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ := fun x => by
    by_cases hx : x ∈ D
    · have hpos : 0 < g x * R⁻¹ := mul_pos (by linarith [hg_pos x (hDU hx)]) (inv_pos.2 hR)
      have hsm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χ w * Real.log (g w * R⁻¹)) x :=
        (hχ_sm x).mul ((Real.contDiffAt_log.2 hpos.ne').contMDiffAt.comp x ((hg x).mul contMDiffAt_const))
      refine hsm.congr_of_eventuallyEq (Filter.mem_of_superset (hUo.mem_nhds (hDU hx)) fun w _ => ?_)
      show ρ w = χ w * Real.log (g w * R⁻¹)
      by_cases hw : w ∈ D
      · simp [ρ,hw]
      · simp [ρ,hw,hχ_zero w (fun hi => hw (interior_subset hi))]
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.mem_of_superset (hD.isClosed.isOpen_compl.mem_nhds hx) fun w (hw : w ∉ D) => by simp [ρ,hw])
  exact ⟨D,K,ρ,hD,hK,hSK,hKD,hDU,hρ_sm,
    fun x hx => by have hxd : x ∈ D := interior_subset (hKD hx); simp [ρ,hxd,hχ_one x hx,div_eq_mul_inv],
    fun x hx => by simp [ρ,hx]⟩

private theorem stay_clopen_left {A B : Set (W U)} (hAo : IsOpen A) (hBo : IsOpen B) (hdis : Disjoint A B)
    {γ : ℝ → W U} (hγ : Continuous γ) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b) (h0A : γ 0 ∈ A)
    (hcov : ∀ s ∈ Icc a b, γ s ∈ A ∪ B) : ∀ s ∈ Icc a b, γ s ∈ A :=
  (isPreconnected_Icc.subset_or_subset (hAo.preimage hγ) (hBo.preimage hγ)
    (disjoint_left.2 fun _ h1 h2 => disjoint_left.1 hdis h1 h2) hcov).elim id
    fun h2 => (disjoint_left.1 hdis h0A (h2 h0)).elim

private theorem eq_iff_log_div_eq_zero {a R : ℝ} (hR : 0 < R) (hge : R ≤ a) :
    a = R ↔ Real.log (a / R) = 0 := by
  have hpos : 0 < a / R := div_pos (by linarith) hR
  rw [Real.log_eq_zero]
  exact ⟨fun he => Or.inr (Or.inl (by rw [he,div_self hR.ne'])),
    fun h => h.elim (fun _ => by linarith) fun h' => h'.elim (div_eq_one_iff_eq hR.ne').1 fun _ => by linarith⟩

theorem chamber_sideCollar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU) {K_DS : Set (W U)}
    (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFS : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).side, FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).side a)
    (hS_ne : (markImage (rawMotionAt O i) S.rawMarking).side.Nonempty)
    (hcrossU : sameMark O i (S.lowerEnd,S.upperCut) = false)
    (hcrossL : ∀ _ : 0 < cutIndex O i S.lowerCut, sameMark O i (!S.lowerEnd,S.lowerCut) = false)
    (hrawU : ∀ y ∈ chosenClearance O i (S.lowerEnd,S.upperCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i S.lowerEnd y ∧ (chosenBox O i (S.lowerEnd,S.upperCut) hnU).depths.cut y ≤ 0)
    (hrawL : ∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ y ∈ chosenClearance O i (!S.lowerEnd,S.lowerCut),
      y ∈ S.carrier ↔ 0 ≤ ridgeDepth O i (!S.lowerEnd) y ∧ 0 ≤ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y) :
    letI := shellChartedSpace DS
    Nonempty (CollaredFace (markImage (rawMotionAt O i) S.rawMarking).carrier
      {x | x.val ∈ (markImage (rawMotionAt O i) S.rawMarking).side}) := by
  classical
  letI := shellChartedSpace DS
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let M := markImage (rawMotionAt O i) S.rawMarking
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side
  let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hS1_comp : IsCompact S1 := S.lowBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  have hS2_comp : IsCompact S2 := S.highBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  obtain ⟨D1,K1,ρ1,hD1,hK1,hS1_K1,hK1_D1,hD1_U1,hρ1_sm,hρ1_on,hρ1_zero⟩ := smooth_log_bump seed hS1_comp
    (isOpen_interior.inter (isOpen_Ioi.preimage hsum1_sm.continuous))
    (fun x hx => ⟨C.low_side_in_K hx,by
      change B1.radius / 2 < sum1 x
      have heq : sum1 x = B1.radius := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2; linarith [B1.radius_pos]⟩)
    hsum1_sm B1.radius_pos (fun _ h => h.2)
  have h2_ex : ∃ (D2 K2 : Set (W U)) (ρ2 : W U → ℝ), IsCompact D2 ∧ IsCompact K2 ∧
      S2 ⊆ interior K2 ∧ K2 ⊆ interior D2 ∧ D2 ⊆ interior C.K_high ∧ ContMDiff nativeModel 𝓘(ℝ) ∞ ρ2 ∧
      (∀ x ∉ D2, ρ2 x = 0) ∧ (¬ 0 < cutIndex O i S.lowerCut → K2 = ∅) ∧
      (∀ hnL : 0 < cutIndex O i S.lowerCut, ∀ x ∈ K2, ρ2 x = Real.log
        ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
          (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius)) := by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
      let sum2 : W U → ℝ := fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x
      have hsum2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum2 := (ridgeDepth_smooth O i (!S.lowerEnd)).add B2.depths.smooth
      obtain ⟨D2,K2,ρ2,hD2,hK2,hS2_K2,hK2_D2,hD2_U2,hρ2_sm,hρ2_on,hρ2_zero⟩ := smooth_log_bump seed hS2_comp
        (isOpen_interior.inter (isOpen_Ioi.preimage hsum2_sm.continuous))
        (fun x hx => ⟨(C.K_high_pos hnL).1 hx,by
          change B2.radius / 2 < sum2 x
          have heq : sum2 x = B2.radius := ((hhf x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2; linarith [B2.radius_pos]⟩)
        hsum2_sm B2.radius_pos (fun _ h => h.2)
      exact ⟨D2,K2,ρ2,hD2,hK2,hS2_K2,hK2_D2,fun _ h => (hD2_U2 h).1,hρ2_sm,hρ2_zero,fun h => (h hnL).elim,fun _ x hx => hρ2_on x hx⟩
    · exact ⟨∅,∅,fun _ => 0,isCompact_empty,isCompact_empty,by dsimp only [S2]; rw [hdec.2.2.1 hnL]; simp,
        empty_subset _,empty_subset _,contMDiff_const,fun _ _ => rfl,fun _ => rfl,fun h => (hnL h).elim⟩
  obtain ⟨D2,K2,ρ2,hD2,hK2,hS2_K2,hK2_D2,hD2_Khigh,hρ2_sm,hρ2_zero,hK2_emp,hρ2_on⟩ := h2_ex
  have hdisD : Disjoint D1 D2 := C.K_high_disjoint.mono (fun _ h => interior_subset (hD1_U1 h).1) (fun _ h => interior_subset (hD2_Khigh h))
  have hdisK_int : Disjoint (interior K1) (interior K2) :=
    hdisD.mono (interior_subset.trans (hK1_D1.trans interior_subset)) (interior_subset.trans (hK2_D2.trans interior_subset))
  let ρS : W U → ℝ := fun x => ρ1 x + ρ2 x
  have hρS_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρS := hρ1_sm.add hρ2_sm
  let W2 : NativeField U := if hnL : 0 < cutIndex O i S.lowerCut then bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) else fun _ => 0
  have hW2_sm : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,W2 x⟩ : TangentBundle nativeModel (W U))) := by
    dsimp only [W2]; split_ifs with hnL; exact bevelSideField_smooth _; exact contMDiff_zeroSection ℝ (TangentSpace nativeModel)
  let Ts (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K1 then {bevelSideField B1 x} else if x ∈ K2 then {W2 x} else if x ∈ interior D1 ∪ interior D2 then univ else {0}
  have hconvS (x : W U) : Convex ℝ (Ts x) := by dsimp only [Ts]; split_ifs <;> simp [convex_univ]
  have hlocS (x : W U) : ∃ J ∈ 𝓝 x, ∃ L : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) J ∧ ∀ y ∈ J, L y ∈ Ts y := by
    by_cases h1 : x ∈ K1
    · refine ⟨interior D1 ∩ K2ᶜ,inter_mem (isOpen_interior.mem_nhds (hK1_D1 h1))
        (hK2.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hdisD (interior_subset (hK1_D1 h1)) (interior_subset (hK2_D2 h))),
        bevelSideField B1,(bevelSideField_smooth B1).contMDiffOn,fun y hy => ?_⟩
      by_cases hy1 : y ∈ K1
      · simp [Ts,hy1]
      · have hy2 : y ∉ K2 := hy.2; simp [Ts,hy1,hy2,hy.1]
    by_cases h2 : x ∈ K2
    · refine ⟨interior D2 ∩ K1ᶜ,inter_mem (isOpen_interior.mem_nhds (hK2_D2 h2))
        (hK1.isClosed.isOpen_compl.mem_nhds fun h => disjoint_right.1 hdisD (interior_subset (hK2_D2 h2)) (interior_subset (hK1_D1 h))),
        W2,hW2_sm.contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1 := hy.2
      by_cases hy2 : y ∈ K2
      · simp [Ts,hy1,hy2]
      · simp [Ts,hy1,hy2,hy.1]
    · refine ⟨(K1 ∪ K2)ᶜ,(hK1.isClosed.union hK2.isClosed).isOpen_compl.mem_nhds (fun h => h.elim h1 h2),
        fun _ => 0,(contMDiff_zeroSection ℝ (TangentSpace nativeModel)).contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1 := fun h => hy (Or.inl h); have hy2 : y ∉ K2 := fun h => hy (Or.inr h)
      simp only [Ts,hy1,hy2,ite_false]; split_ifs <;> simp
  obtain ⟨sW,hsW⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) Ts hconvS hlocS
  let Wside : NativeField U := fun x => sW x
  have hW_supp : tsupport Wside ⊆ D1 ∪ D2 := closure_minimal (fun x hx => by
    by_contra hxd
    have h1 : x ∉ K1 := fun h => hxd (Or.inl (interior_subset (hK1_D1 h)))
    have h2 : x ∉ K2 := fun h => hxd (Or.inr (interior_subset (hK2_D2 h)))
    have h3 : x ∉ interior D1 ∪ interior D2 := fun h => hxd (h.elim (fun a => Or.inl (interior_subset a)) (fun b => Or.inr (interior_subset b)))
    have hsx := hsW x; simp only [Ts,h1,h2,h3,ite_false,mem_singleton_iff] at hsx; exact hx hsx) (hD1.isClosed.union hD2.isClosed)
  have hW_away : Disjoint (tsupport Wside) (cylinderBoundary U) := disjoint_left.2 fun x hx hb => (hW_supp hx).elim
    (fun h1 => mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry (interior_subset (hD1_U1 h1).1))) hb)
    (fun h2 => mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry (interior_subset (hD2_Khigh h2)))) hb)
  obtain ⟨Ψs⟩ := nativeFlowFamily_exists Wside sW.contMDiff ((hD1.union hD2).of_isClosed_subset isClosed_closure hW_supp) hW_away
  have hW_on1 : ∀ x ∈ K1, Wside x = bevelSideField B1 x := fun x hx => by simpa [Wside,Ts,hx] using hsW x
  have hW_on2 : ∀ x ∈ K2, Wside x = W2 x := fun x hx => by
    have hn1 : x ∉ K1 := fun h => disjoint_left.1 hdisD (interior_subset (hK1_D1 h)) (interior_subset (hK2_D2 hx))
    simpa [Wside,Ts,hn1,hx] using hsW x
  have hK1_box {y : W U} (hy : y ∈ K1) : y ∈ B1.localBox.region :=
    C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)
  have hdf1 : ∀ y ∈ K1, mvfderiv nativeModel B1.depths.cut y (Wside y) = B1.depths.cut y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box hy))).1
  have hdg1 : ∀ y ∈ K1, mvfderiv nativeModel (ridgeDepth O i j1.1) y (Wside y) = ridgeDepth O i j1.1 y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box hy))).2.1
  have hK2_box (hnL : 0 < cutIndex O i S.lowerCut) {y : W U} (hy : y ∈ K2) :
      y ∈ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region :=
    (C.K_high_pos hnL).2.1 (interior_subset (hD2_Khigh (interior_subset (hK2_D2 hy))))
  have hdf2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2,
      mvfderiv nativeModel (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y (Wside y) =
        (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y := fun y hy => by
    have hWe : W2 y = bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) y := by dsimp only [W2]; rw [dite_eq_left hnL]
    rw [hW_on2 y hy,hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL hy))).1
  have hdg2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2,
      mvfderiv nativeModel (ridgeDepth O i (!S.lowerEnd)) y (Wside y) = ridgeDepth O i (!S.lowerEnd) y := fun y hy => by
    have hWe : W2 y = bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) y := by dsimp only [W2]; rw [dite_eq_left hnL]
    rw [hW_on2 y hy,hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL hy))).2.1
  have hS_in_K : M.side ⊆ interior K1 ∪ interior K2 := by rw [hdec.2.2.2]; exact union_subset_union hS1_K1 hS2_K2
  obtain ⟨ε0,hε0,G0,hG0o,hS_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψs M.side_compact (isOpen_interior.union isOpen_interior) hS_in_K
  obtain ⟨ε1,hε1,G1,hG1o,hS_G1,_,hstay1⟩ := Ψs.uniformConfinement M.side_compact
    (hG0o.inter (isOpen_interior.union isOpen_interior)) (fun x hx => ⟨hS_G0 hx,hS_in_K hx⟩)
  let ε := min ε0 ε1; have hε : 0 < ε := lt_min hε0 hε1
  let Ucol := G0 ∩ (interior K1 ∪ interior K2) ∩ ρS ⁻¹' Iio ε
  have hUcol : IsOpen Ucol := (hG0o.inter (isOpen_interior.union isOpen_interior)).inter (isOpen_Iio.preimage hρS_sm.continuous)
  have hρS_on1 (x : W U) (hx : x ∈ K1) : ρS x = Real.log (sum1 x / B1.radius) := by
    dsimp only [ρS]; rw [hρ1_on x hx,hρ2_zero x (disjoint_left.1 hdisD (interior_subset (hK1_D1 hx))),add_zero]
  have hρS_on2 (hnL : 0 < cutIndex O i S.lowerCut) (x : W U) (hx : x ∈ K2) :
      ρS x = Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
        (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) := by
    dsimp only [ρS]; rw [hρ1_zero x (disjoint_right.1 hdisD (interior_subset (hK2_D2 hx))),hρ2_on hnL x hx,zero_add]
  have hstay_K1 (x : W U) (hxG0 : x ∈ G0) (hx1 : x ∈ interior K1) {a b : ℝ} (h0 : (0:ℝ) ∈ Icc a b)
      (hab : Icc a b ⊆ Icc (-ε0) ε0) : ∀ s ∈ Icc a b, Ψs.flow (s,x) ∈ interior K1 :=
    stay_clopen_left isOpen_interior isOpen_interior hdisK_int (nativeFlow_curve_smooth Ψs x).continuous h0 (by rwa [Ψs.zero]) fun s hs => hstay0 ⟨hab hs,hxG0⟩
  have hstay_K2 (x : W U) (hxG0 : x ∈ G0) (hx2 : x ∈ interior K2) {a b : ℝ} (h0 : (0:ℝ) ∈ Icc a b)
      (hab : Icc a b ⊆ Icc (-ε0) ε0) : ∀ s ∈ Icc a b, Ψs.flow (s,x) ∈ interior K2 :=
    stay_clopen_left isOpen_interior isOpen_interior hdisK_int.symm (nativeFlow_curve_smooth Ψs x).continuous h0 (by rwa [Ψs.zero]) fun s hs => (hstay0 ⟨hab hs,hxG0⟩).symm
  have hk2_absurd (hnl : ¬ 0 < cutIndex O i S.lowerCut) {x : W U} (hk2 : x ∈ interior K2) : False := by
    rw [hK2_emp hnl,interior_empty] at hk2; exact hk2
  refine ⟨collaredFace_of_flow DS M.side_in hS_ne DFS hρS_sm Ψs hε hUcol
    (fun x hx => ⟨⟨hS_G0 hx,hS_in_K hx⟩,by
      change ρS x < ε; rcases (hdec.2.2.2 ▸ hx : x ∈ S1 ∪ S2) with h1 | h2
      · have heq1 : sum1 x = B1.radius := ((hlow_f x (hdec.1 h1)).2.1.1 hx).2
        rw [hρS_on1 x (interior_subset (hS1_K1 h1)),heq1,div_self B1.radius_pos.ne',Real.log_one]; exact hε
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
          rw [hρS_on2 hnL x (interior_subset (hS2_K2 h2)),((hhf x (hdec.2.1 hnL h2)).2.1.1 hx).2,div_self B2.radius_pos.ne',Real.log_one]; exact hε
        · have h2' : x ∈ (rawMotionAt O i).finish '' S.highBand.mark.side := h2; rw [hdec.2.2.1 hnL] at h2'; exact h2'.elim⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith [min_le_left ε0 ε1]) (min_le_left _ _)) (inter_subset_left.trans inter_subset_left)))
    ?_ (fun x hx => hx.2.2) ?_ ?_ ?_⟩
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · rw [hρS_on1 x (interior_subset hk1)]; exact Real.log_nonneg ((one_le_div B1.radius_pos).2 ((hlow_f x (hK1_box (interior_subset hk1))).1.1 hxM).2.2)
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · rw [hρS_on2 hnL x (interior_subset hk2)]
        exact Real.log_nonneg ((one_le_div (chosenBox O i _ hnL).radius_pos).2 ((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hK2_box hnL (interior_subset hk2))).1.1 hxM).2.2)
      · exact (hk2_absurd hnL hk2).elim
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · have hbox := hK1_box (interior_subset hk1); rw [hρS_on1 x (interior_subset hk1),(hlow_f x hbox).2.1,and_iff_right hxM]
      exact eq_iff_log_div_eq_zero B1.radius_pos ((hlow_f x hbox).1.1 hxM).2.2
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL); have hbox := hK2_box hnL (interior_subset hk2)
        rw [hρS_on2 hnL x (interior_subset hk2),(hhf x hbox).2.1,and_iff_right hxM]
        exact eq_iff_log_div_eq_zero (chosenBox O i _ hnL).radius_pos ((hhf x hbox).1.1 hxM).2.2
      · exact (hk2_absurd hnL hk2).elim
  · rintro x ⟨hxM,⟨hxG0,hk1 | hk2⟩,hρlt⟩
    · change ρS x < ε at hρlt; have hbox := hK1_box (interior_subset hk1); have hcar := (hlow_f x hbox).1.1 hxM
      have hρe := hρS_on1 x (interior_subset hk1); have hge : B1.radius ≤ sum1 x := hcar.2.2
      have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B1.radius_pos).2 hge)
      have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K1 := fun s hs => interior_subset
        (hstay_K1 x hxG0 hk1 ⟨by linarith,le_rfl⟩ (fun u hu => ⟨by linarith [hu.1,min_le_left ε0 ε1],by linarith [hu.2,hε0]⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hbox_t := hK1_box (hst (-ρS x) ⟨le_rfl,by linarith⟩)
      have hexp : Real.exp (-ρS x) = B1.radius / sum1 x := by rw [hρe,Real.exp_neg,Real.exp_log (div_pos (by linarith [B1.radius_pos]) B1.radius_pos),inv_div]
      have hsum_t : ridgeDepth O i j1.1 (Ψs.flow (-ρS x,x)) - B1.depths.cut (Ψs.flow (-ρS x,x)) = B1.radius := by
        rw [hg_t,hf_t,← mul_sub,hexp]; change (B1.radius / sum1 x) * sum1 x = B1.radius; exact div_mul_cancel₀ _ (by linarith [B1.radius_pos])
      exact (hlow_f _ hbox_t).2.1.2 ⟨(hlow_f _ hbox_t).1.2 ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
        by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · change ρS x < ε at hρlt; let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL); have hbox := hK2_box hnL (interior_subset hk2)
        have hcar := (hhf x hbox).1.1 hxM; have hρe := hρS_on2 hnL x (interior_subset hk2)
        have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B2.radius_pos).2 hcar.2.2)
        have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K2 := fun s hs => interior_subset
          (hstay_K2 x hxG0 hk2 ⟨by linarith,le_rfl⟩ (fun u hu => ⟨by linarith [hu.1,min_le_left ε0 ε1],by linarith [hu.2,hε0]⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hbox_t := hK2_box hnL (hst (-ρS x) ⟨le_rfl,by linarith⟩)
        have hexp : Real.exp (-ρS x) = B2.radius / (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) := by
          rw [hρe,Real.exp_neg,Real.exp_log (div_pos (by linarith [hcar.2.2,B2.radius_pos]) B2.radius_pos),inv_div]
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (-ρS x,x)) + B2.depths.cut (Ψs.flow (-ρS x,x)) = B2.radius := by
          rw [hg_t,hf_t,← mul_add,hexp]; exact div_mul_cancel₀ _ (by linarith [hcar.2.2,B2.radius_pos])
        exact (hhf _ hbox_t).2.1.2 ⟨(hhf _ hbox_t).1.2 ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
          by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
      · exact (hk2_absurd hnL hk2).elim
  · intro a ha t ht
    have hst_G : Ψs.flow (t,a) ∈ G0 ∩ (interior K1 ∪ interior K2) :=
      hstay1 ⟨⟨by linarith [ht.1,hε1],ht.2.le.trans (min_le_right ε0 ε1)⟩,hS_G1 ha⟩
    rcases (hdec.2.2.2 ▸ ha : a ∈ S1 ∪ S2) with h1 | h2
    · have hcar := (hlow_f a (hdec.1 h1)).1.1 (M.side_in ha); have hsum_a : sum1 a = B1.radius := ((hlow_f a (hdec.1 h1)).2.1.1 ha).2
      have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K1 := fun s hs => interior_subset
        (hstay_K1 a (hS_G0 ha) (hS1_K1 h1) ⟨le_rfl,ht.1⟩ (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans (min_le_left _ _))⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hsum_t : sum1 (Ψs.flow (t,a)) = Real.exp t * B1.radius := by dsimp only [sum1]; rw [hg_t,hf_t,← mul_sub]; exact congrArg (Real.exp t * ·) hsum_a
      have hρ_t : ρS (Ψs.flow (t,a)) = t := by rw [hρS_on1 _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B1.radius_pos.ne',Real.log_exp]
      have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hlow_f _ (hK1_box (hst t ⟨ht.1,le_rfl⟩))).1.2
        ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
         by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,
         by change B1.radius ≤ sum1 _; rw [hsum_t]; exact le_mul_of_one_le_left B1.radius_pos.le (Real.one_le_exp ht.1)⟩
      exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL; have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hcar := (hhf a (hdec.2.1 hnL h2)).1.1 (M.side_in ha); have hsum_a : ridgeDepth O i (!S.lowerEnd) a + B2.depths.cut a = B2.radius := ((hhf a (hdec.2.1 hnL h2)).2.1.1 ha).2
        have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K2 := fun s hs => interior_subset
          (hstay_K2 a (hS_G0 ha) (hS2_K2 h2) ⟨le_rfl,ht.1⟩ (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans (min_le_left _ _))⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (t,a)) + B2.depths.cut (Ψs.flow (t,a)) = Real.exp t * B2.radius := by rw [hg_t,hf_t,← mul_add,hsum_a]
        have hρ_t : ρS (Ψs.flow (t,a)) = t := by rw [hρS_on2 hnL _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B2.radius_pos.ne',Real.log_exp]
        have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hhf _ (hK2_box hnL (hst t ⟨ht.1,le_rfl⟩))).1.2
          ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,
           by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,
           by rw [hsum_t]; exact le_mul_of_one_le_left B2.radius_pos.le (Real.one_le_exp ht.1)⟩
        exact ⟨⟨hcar_t,⟨hst_G.1,hst_G.2⟩,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
      · have h2' : a ∈ (rawMotionAt O i).finish '' S.highBand.mark.side := h2; rw [hdec.2.2.1 hnL] at h2'; exact h2'.elim

end Poincare4D.H2N
