import H2NChamberFaceChartsR2
import H2NFlowHelpersR2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Side `CollaredFace` on pushed raw chambers via the glued inward bevel-side
field `bevelSideField` and logarithmic depth `log(S / r)`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem log_div_zero_iff {a r : ℝ} (hr : 0 < r) (ha : r ≤ a) :
    a = r ↔ Real.log (a / r) = 0 := by
  have hpos : 0 < a / r := div_pos (by linarith) hr
  rw [Real.log_eq_zero]
  exact ⟨fun heq => Or.inr (Or.inl (by rw [heq,div_self hr.ne'])),
    fun h => h.elim (fun h0 => by linarith) (fun h1 => h1.elim (fun h2 => (div_eq_one_iff_eq hr.ne').1 h2) (fun h3 => by linarith))⟩

private theorem contMDiffAt_mul_log_div {χ g : W U → ℝ} {r : ℝ} {x : W U} (hr : 0 < r) (hgx : 0 < g x)
    (hχ : ContMDiffAt nativeModel 𝓘(ℝ) ∞ χ x) (hg : ContMDiffAt nativeModel 𝓘(ℝ) ∞ g x) :
    ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => χ w * Real.log (g w / r)) x := by
  have hm : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => g w * r⁻¹) x := hg.mul contMDiffAt_const
  have hdiv : ContMDiffAt nativeModel 𝓘(ℝ) ∞ (fun w => g w / r) x := by simpa only [div_eq_mul_inv] using hm
  exact hχ.mul ((Real.contDiffAt_log.2 (div_pos hgx hr).ne').contMDiffAt.comp x hdiv)

/-- Side face collar on any pushed raw chamber via `bevelSideField` and `log(bevelHeightSum / radius)`. -/
theorem chamber_side_collar (O : AnchoredOutput seed) (i : ℕ) (S : ChamberSpec O i)
    (hnU : 0 < cutIndex O i S.upperCut) (C : ChamberFlowData O i S hnU)
    {K_DS : Set (W U)} (DS : ∀ x : (markImage (rawMotionAt O i) S.rawMarking).carrier, ShellLocalChart K_DS x)
    (DFS : ∀ a : (markImage (rawMotionAt O i) S.rawMarking).side,
      FaceLocalChart (markImage (rawMotionAt O i) S.rawMarking).side a)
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
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) := ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let : SigmaCompactSpace (W U) := SigmaCompactSpace_iff_exists_compact_covering.mpr
    ⟨seed.original_exhaustion,seed.original_exhaustion.isCompact,seed.original_exhaustion.iUnion_eq'⟩
  let M := markImage (rawMotionAt O i) S.rawMarking
  let j1 := (S.lowerEnd,S.upperCut); let B1 := chosenBox O i j1 hnU
  let S1 := (rawMotionAt O i).finish '' S.lowBand.mark.side; let S2 := (rawMotionAt O i).finish '' S.highBand.mark.side
  have hdec := chamber_side_in_boxes O i S hnU hcrossU hcrossL
  have hlow_f := chamber_lowBand_faces O i S hnU hcrossU hrawU
  have hS1_comp : IsCompact S1 := S.lowBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  have hS2_comp : IsCompact S2 := S.highBand.mark.side_compact.image (finish_continuous (rawMotionAt O i))
  let sum1 : W U → ℝ := fun x => ridgeDepth O i j1.1 x - B1.depths.cut x
  have hsum1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ sum1 := (ridgeDepth_smooth O i j1.1).sub B1.depths.smooth
  let U1p : Set (W U) := interior C.K_low ∩ sum1 ⁻¹' Ioi (B1.radius / 2)
  have hU1p : IsOpen U1p := isOpen_interior.inter (isOpen_Ioi.preimage hsum1_sm.continuous)
  have hS1_U1p : S1 ⊆ U1p := fun x hx => ⟨C.low_side_in_K hx,by
    change B1.radius / 2 < sum1 x; have := ((hlow_f x (hdec.1 hx)).2.1.1 (hdec.2.2.2 ▸ Or.inl hx)).2; linarith [B1.radius_pos]⟩
  obtain ⟨D1,hD1,hS1_D1,hD1_U1⟩ := exists_compact_between hS1_comp hU1p hS1_U1p
  obtain ⟨K1,hK1,hS1_K1,hK1_D1⟩ := exists_compact_between hS1_comp isOpen_interior hS1_D1
  obtain ⟨χ1,hχ1_sm,_,hχ1_one,hχ1_zero⟩ := smooth_cutoff_on_W seed hK1.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hK1_D1)
  let ρ1 : W U → ℝ := fun x => if x ∈ D1 then χ1 x * Real.log (sum1 x / B1.radius) else 0
  have hρ1_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ1 := fun x => by
    by_cases hx : x ∈ D1
    · have hxU : B1.radius / 2 < sum1 x := (hD1_U1 hx).2
      refine (contMDiffAt_mul_log_div B1.radius_pos (by linarith [B1.radius_pos]) (hχ1_sm x) (hsum1_sm x)).congr_of_eventuallyEq
        (Filter.mem_of_superset (hU1p.mem_nhds (hD1_U1 hx)) fun w _ => ?_)
      show (if w ∈ D1 then χ1 w * Real.log (sum1 w / B1.radius) else 0) = χ1 w * Real.log (sum1 w / B1.radius)
      split_ifs with hw; · rfl
      · rw [hχ1_zero w (fun hi => hw (interior_subset hi)),zero_mul]
    · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD1.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by
        show (if w ∈ D1 then χ1 w * Real.log (sum1 w / B1.radius) else 0) = 0; exact ite_eq_right hw)
  let U2p : Set (W U) := if hnL : 0 < cutIndex O i S.lowerCut then
    interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) ⁻¹'
      Ioi ((chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius / 2) else ∅
  have hU2p : IsOpen U2p := by
    dsimp only [U2p]; split_ifs with hnL
    · exact isOpen_interior.inter (isOpen_Ioi.preimage ((ridgeDepth_smooth O i (!S.lowerEnd)).add (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.smooth).continuous)
    · exact isOpen_empty
  have hS2_U2p : S2 ⊆ U2p := by
    dsimp only [U2p]; split_ifs with hnL
    · intro x hx; refine ⟨(C.K_high_pos hnL).1 hx,?_⟩
      have heq := ((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hdec.2.1 hnL hx)).2.1.1 (hdec.2.2.2 ▸ Or.inr hx)).2
      change (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius / 2 < ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x
      dsimp only at heq; linarith [(chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius_pos]
    · dsimp only [S2]; rw [hdec.2.2.1 hnL]
  obtain ⟨D2,hD2,hS2_D2,hD2_U2⟩ := exists_compact_between hS2_comp hU2p hS2_U2p
  obtain ⟨K2,hK2,hS2_K2,hK2_D2⟩ := exists_compact_between hS2_comp isOpen_interior hS2_D2
  obtain ⟨χ2,hχ2_sm,_,hχ2_one,hχ2_zero⟩ := smooth_cutoff_on_W seed hK2.isClosed isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.2 hK2_D2)
  let ρ2 : W U → ℝ := if hnL : 0 < cutIndex O i S.lowerCut then
    fun x => if x ∈ D2 then χ2 x * Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
      (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) else 0 else fun _ => 0
  have hρ2_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρ2 := by
    dsimp only [ρ2]; split_ifs with hnL
    · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
      have hU2e : U2p = interior C.K_high ∩ (fun x => ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) ⁻¹' Ioi (B2.radius / 2) := dite_eq_left hnL
      intro x; by_cases hx : x ∈ D2
      · have hxU : x ∈ interior C.K_high ∩ (fun y => ridgeDepth O i (!S.lowerEnd) y + B2.depths.cut y) ⁻¹' Ioi (B2.radius / 2) := hU2e ▸ hD2_U2 hx
        have hgt : B2.radius / 2 < ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x := hxU.2
        refine (contMDiffAt_mul_log_div (g := fun w => ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w)
          B2.radius_pos (by linarith [B2.radius_pos]) (hχ2_sm x)
          ((ridgeDepth_smooth O i (!S.lowerEnd) x).add (B2.depths.smooth x))).congr_of_eventuallyEq
          (Filter.mem_of_superset (hU2p.mem_nhds (hD2_U2 hx)) fun w _ => ?_)
        show (if w ∈ D2 then χ2 w * Real.log ((ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) / B2.radius) else 0) =
          χ2 w * Real.log ((ridgeDepth O i (!S.lowerEnd) w + B2.depths.cut w) / B2.radius)
        split_ifs with hw; · rfl
        · rw [hχ2_zero w (fun hi => hw (interior_subset hi)),zero_mul]
      · exact contMDiffAt_const.congr_of_eventuallyEq (Filter.mem_of_superset (hD2.isClosed.isOpen_compl.mem_nhds hx) fun w hw => by
          show (if w ∈ D2 then _ else 0) = 0; exact ite_eq_right hw)
    · exact contMDiff_const
  have hdisD : Disjoint D1 D2 := C.K_high_disjoint.mono (fun x hx => interior_subset (hD1_U1 hx).1) fun x hx => by
    by_cases hnL : 0 < cutIndex O i S.lowerCut
    · have hU2e : U2p = _ := dite_eq_left hnL; exact interior_subset (hU2e ▸ hD2_U2 hx).1
    · have hU2e : U2p = ∅ := dite_eq_right hnL; exact (show x ∈ (∅ : Set (W U)) from hU2e ▸ hD2_U2 hx).elim
  have hdisK : Disjoint K1 K2 := hdisD.mono (hK1_D1.trans interior_subset) (hK2_D2.trans interior_subset)
  let ρS : W U → ℝ := fun x => ρ1 x + ρ2 x; have hρS_sm : ContMDiff nativeModel 𝓘(ℝ) ∞ ρS := hρ1_sm.add hρ2_sm
  let W2 : NativeField U := if hnL : 0 < cutIndex O i S.lowerCut then bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) else fun _ => 0
  have hW2_sm : ContMDiff nativeModel nativeModel.tangent ∞ (fun x => (⟨x,W2 x⟩ : TangentBundle nativeModel (W U))) := by
    dsimp only [W2]; split_ifs with hnL; exact bevelSideField_smooth _; exact contMDiff_zeroSection ℝ (TangentSpace nativeModel)
  let Ts (x : W U) : Set (TangentSpace nativeModel x) :=
    if x ∈ K1 then {bevelSideField B1 x} else if x ∈ K2 then {W2 x} else if x ∈ interior D1 ∪ interior D2 then univ else {0}
  have hconvS (x : W U) : Convex ℝ (Ts x) := by
    dsimp only [Ts]; split_ifs <;> first | exact convex_univ | exact convex_singleton _
  have hlocS (x : W U) : ∃ J ∈ 𝓝 x, ∃ L : NativeField U,
      ContMDiffOn nativeModel nativeModel.tangent ∞ (fun y => (⟨y,L y⟩ : TangentBundle nativeModel (W U))) J ∧ ∀ y ∈ J, L y ∈ Ts y := by
    by_cases h1 : x ∈ K1
    · refine ⟨interior D1 ∩ K2ᶜ,inter_mem (isOpen_interior.mem_nhds (hK1_D1 h1)) (hK2.isClosed.isOpen_compl.mem_nhds (fun h2 => disjoint_left.1 hdisK h1 h2)),
        bevelSideField B1,(bevelSideField_smooth B1).contMDiffOn,fun y hy => ?_⟩
      have hy2 : y ∉ K2 := hy.2; by_cases hy1 : y ∈ K1
      · simp only [Ts,hy1,ite_true,mem_singleton_iff]
      · simp only [Ts,hy1,hy2,ite_false,show y ∈ interior D1 ∪ interior D2 from Or.inl hy.1,ite_true,mem_univ]
    by_cases h2 : x ∈ K2
    · refine ⟨interior D2 ∩ K1ᶜ,inter_mem (isOpen_interior.mem_nhds (hK2_D2 h2)) (hK1.isClosed.isOpen_compl.mem_nhds (fun h1' => disjoint_right.1 hdisK h2 h1')),
        W2,hW2_sm.contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1 := hy.2; by_cases hy2 : y ∈ K2
      · simp only [Ts,hy1,hy2,ite_false,ite_true,mem_singleton_iff]
      · simp only [Ts,hy1,hy2,ite_false,show y ∈ interior D1 ∪ interior D2 from Or.inr hy.1,ite_true,mem_univ]
    · refine ⟨(K1 ∪ K2)ᶜ,(hK1.isClosed.union hK2.isClosed).isOpen_compl.mem_nhds (fun h => h.elim h1 h2),
        fun _ => 0,(contMDiff_zeroSection ℝ (TangentSpace nativeModel)).contMDiffOn,fun y hy => ?_⟩
      have hy1 : y ∉ K1 := fun h => hy (Or.inl h); have hy2 : y ∉ K2 := fun h => hy (Or.inr h)
      by_cases hy3 : y ∈ interior D1 ∪ interior D2 <;> simp only [Ts,hy1,hy2,hy3,ite_false,ite_true,mem_univ,mem_singleton_iff]
  obtain ⟨sW,hsW⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (I := nativeModel) (n := (⊤ : ℕ∞)) (F_fiber := ShellE) (TangentSpace nativeModel) Ts hconvS hlocS
  let Wside : NativeField U := fun x => sW x
  have hW_supp : tsupport Wside ⊆ D1 ∪ D2 := closure_minimal (fun x hx => by
    by_contra hxd
    have h1 : x ∉ K1 := fun h => hxd (Or.inl (interior_subset (hK1_D1 h)))
    have h2 : x ∉ K2 := fun h => hxd (Or.inr (interior_subset (hK2_D2 h)))
    have h3 : x ∉ interior D1 ∪ interior D2 := fun h => hxd (h.elim (fun ha => Or.inl (interior_subset ha)) (fun hb => Or.inr (interior_subset hb)))
    have h0 : Wside x ∈ Ts x := hsW x
    simp only [Ts,h1,h2,h3,ite_false,mem_singleton_iff] at h0; exact hx h0) (hD1.isClosed.union hD2.isClosed)
  have hW_comp : IsCompact (tsupport Wside) := (hD1.union hD2).of_isClosed_subset isClosed_closure hW_supp
  have hW_away : Disjoint (tsupport Wside) (cylinderBoundary U) := disjoint_left.2 fun x hx hb => by
    rcases hW_supp hx with h1 | h2
    · exact mark_free_off_physical O i (C.K_bdry_free (C.K_low_in_bdry (interior_subset (hD1_U1 h1).1))) hb
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · have hU2e : U2p = _ := dite_eq_left hnL; exact mark_free_off_physical O i (C.K_bdry_free (C.K_high_in_bdry (interior_subset (hU2e ▸ hD2_U2 h2).1))) hb
      · have hU2e : U2p = ∅ := dite_eq_right hnL; exact (show x ∈ (∅ : Set (W U)) from hU2e ▸ hD2_U2 h2).elim
  obtain ⟨Ψs⟩ := nativeFlowFamily_exists Wside sW.contMDiff hW_comp hW_away
  have hW_on1 : ∀ x ∈ K1, Wside x = bevelSideField B1 x := fun x hx => by simpa [Wside,Ts,hx] using hsW x
  have hW_on2 : ∀ x ∈ K2, Wside x = W2 x := fun x hx => by
    have hn1 : x ∉ K1 := disjoint_right.1 hdisK hx; simpa [Wside,Ts,hn1,hx] using hsW x
  have hS_in_K : M.side ⊆ interior K1 ∪ interior K2 := by rw [hdec.2.2.2]; exact union_subset_union hS1_K1 hS2_K2
  obtain ⟨ε0,hε0,G0,hG0o,hS_G0,hsm0,hstay0⟩ := nativeFlowFamily_smooth_tube Ψs M.side_compact (isOpen_interior.union isOpen_interior) hS_in_K
  obtain ⟨ε1,hε1,G1,hG1o,hS_G1,_,hstay1⟩ := Ψs.uniformConfinement M.side_compact
    (hG0o.inter (isOpen_interior.union isOpen_interior)) (fun x hx => ⟨hS_G0 hx,hS_in_K hx⟩)
  let ε := min ε0 ε1; have hε : 0 < ε := lt_min hε0 hε1; have hε_0 : ε ≤ ε0 := min_le_left _ _; have hε_1 : ε ≤ ε1 := min_le_right _ _
  let Ucol := G0 ∩ (interior K1 ∪ interior K2) ∩ ρS ⁻¹' Iio ε
  have hUcol : IsOpen Ucol := (hG0o.inter (isOpen_interior.union isOpen_interior)).inter (isOpen_Iio.preimage hρS_sm.continuous)
  have hρS_on1 (x : W U) (hx : x ∈ K1) : ρS x = Real.log (sum1 x / B1.radius) := by
    have hn2 : x ∉ D2 := disjoint_left.1 hdisD (interior_subset (hK1_D1 hx))
    have h2 : ρ2 x = 0 := by dsimp only [ρ2]; split_ifs <;> simp [hn2]
    dsimp only [ρS,ρ1]; rw [ite_eq_left (interior_subset (hK1_D1 hx)),hχ1_one x hx,one_mul,h2,add_zero]
  have hρS_on2 (hnL : 0 < cutIndex O i S.lowerCut) (x : W U) (hx : x ∈ K2) :
      ρS x = Real.log ((ridgeDepth O i (!S.lowerEnd) x + (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut x) /
        (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).radius) := by
    have hn1 : x ∉ D1 := disjoint_right.1 hdisD (interior_subset (hK2_D2 hx))
    have h1 : ρ1 x = 0 := by dsimp only [ρ1]; rw [ite_eq_right hn1]
    dsimp only [ρS,ρ2]; rw [dite_eq_left hnL,ite_eq_left (interior_subset (hK2_D2 hx)),hχ2_one x hx,one_mul,h1,zero_add]
  have hK1_box : ∀ y ∈ K1, y ∈ B1.localBox.region := fun y hy => C.K_low_in_box (interior_subset (hD1_U1 (interior_subset (hK1_D1 hy))).1)
  have hdf1 : ∀ y ∈ K1, mvfderiv nativeModel B1.depths.cut y (Wside y) = B1.depths.cut y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box y hy))).1
  have hdg1 : ∀ y ∈ K1, mvfderiv nativeModel (ridgeDepth O i j1.1) y (Wside y) = ridgeDepth O i j1.1 y := fun y hy => by
    rw [hW_on1 y hy]; exact (bevelSideField_derivs B1 true (actualRidgeBox_region_sub B1 (hK1_box y hy))).2.1
  have hK2_box (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, y ∈ (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).localBox.region := fun y hy => by
    have hU2e : U2p = _ := dite_eq_left hnL; exact (C.K_high_pos hnL).2.1 (interior_subset (hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))).1)
  have hK2_empty (hnL : ¬ 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, False := fun y hy => by
    have hU2e : U2p = ∅ := dite_eq_right hnL; exact show y ∈ (∅ : Set (W U)) from hU2e ▸ hD2_U2 (interior_subset (hK2_D2 hy))
  have hdf2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, mvfderiv nativeModel (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y (Wside y) =
      (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL).depths.cut y := fun y hy => by
    rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) y := by dsimp only [W2]; rw [dite_eq_left hnL]
    rw [hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL y hy))).1
  have hdg2 (hnL : 0 < cutIndex O i S.lowerCut) : ∀ y ∈ K2, mvfderiv nativeModel (ridgeDepth O i (!S.lowerEnd)) y (Wside y) =
      ridgeDepth O i (!S.lowerEnd) y := fun y hy => by
    rw [hW_on2 y hy]; have hWe : W2 y = bevelSideField (chosenBox O i (!S.lowerEnd,S.lowerCut) hnL) y := by dsimp only [W2]; rw [dite_eq_left hnL]
    rw [hWe]; exact (bevelSideField_derivs _ false (actualRidgeBox_region_sub _ (hK2_box hnL y hy))).2.1
  have hstay0_swap : MapsTo Ψs.flow (Icc (-ε0) ε0 ×ˢ G0) (interior K2 ∪ interior K1) := fun p hp => (hstay0 hp).symm
  refine ⟨collaredFace_of_flow DS M.side_in hS_ne DFS hρS_sm Ψs hε hUcol
    (fun x hx => ⟨⟨hS_G0 hx,hS_in_K hx⟩,by
      change ρS x < ε
      rcases (hdec.2.2.2 ▸ hx : x ∈ S1 ∪ S2) with h1 | h2
      · rw [hρS_on1 x (interior_subset (hS1_K1 h1))]; change Real.log ((ridgeDepth O i j1.1 x - B1.depths.cut x) / B1.radius) < ε
        rw [((hlow_f x (hdec.1 h1)).2.1.1 hx).2,div_self B1.radius_pos.ne',Real.log_one]; exact hε
      · by_cases hnL : 0 < cutIndex O i S.lowerCut
        · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
          rw [hρS_on2 hnL x (interior_subset (hS2_K2 h2)),((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hdec.2.1 hnL h2)).2.1.1 hx).2,div_self B2.radius_pos.ne',Real.log_one]; exact hε
        · rw [hdec.2.2.1 hnL] at h2; exact h2.elim⟩)
    (hsm0.mono (Set.prod_mono (Ioo_subset_Ioo (by linarith) hε_0) (inter_subset_left.trans inter_subset_left)))
    ?_ (fun x hx => hx.2.2) ?_ ?_ ?_⟩
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · rw [hρS_on1 x (interior_subset hk1)]
      exact Real.log_nonneg ((one_le_div B1.radius_pos).2 ((hlow_f x (hK1_box x (interior_subset hk1))).1.1 hxM).2.2)
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL
        rw [hρS_on2 hnL x (interior_subset hk2)]
        exact Real.log_nonneg ((one_le_div B2.radius_pos).2 ((chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL) x (hK2_box hnL x (interior_subset hk2))).1.1 hxM).2.2)
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · rintro x ⟨hxM,⟨_,hk1 | hk2⟩,_⟩
    · have hbox := hK1_box x (interior_subset hk1)
      rw [hρS_on1 x (interior_subset hk1),(hlow_f x hbox).2.1,and_iff_right hxM]
      exact log_div_zero_iff B1.radius_pos ((hlow_f x hbox).1.1 hxM).2.2
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL; have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hbox := hK2_box hnL x (interior_subset hk2)
        rw [hρS_on2 hnL x (interior_subset hk2),(hhf x hbox).2.1,and_iff_right hxM]
        exact log_div_zero_iff B2.radius_pos ((hhf x hbox).1.1 hxM).2.2
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · rintro x ⟨hxM,⟨hxG0,hk1 | hk2⟩,hρlt⟩
    · have hρlt' : ρS x < ε := hρlt; have hcar := (hlow_f x (hK1_box x (interior_subset hk1))).1.1 hxM
      have hρe := hρS_on1 x (interior_subset hk1); have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B1.radius_pos).2 hcar.2.2)
      have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K1 := fun s hs => interior_subset (stay_in_component Ψs hdisK hstay0 hxG0 hk1 ⟨by linarith,le_rfl⟩
        (fun u hu => ⟨by linarith [hu.1,hρlt',hε_0],by linarith [hu.2,hε0]⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
      have hsum_pos : 0 < sum1 x := by change 0 < ridgeDepth O i j1.1 x - B1.depths.cut x; linarith [hcar.2.2,B1.radius_pos]
      have hexp : Real.exp (-ρS x) = B1.radius / sum1 x := by rw [hρe,Real.exp_neg,Real.exp_log (div_pos hsum_pos B1.radius_pos),inv_div]
      have hsum_t : ridgeDepth O i j1.1 (Ψs.flow (-ρS x,x)) - B1.depths.cut (Ψs.flow (-ρS x,x)) = B1.radius := by rw [hg_t,hf_t,← mul_sub,hexp]; exact div_mul_cancel₀ _ hsum_pos.ne'
      exact (hlow_f _ (hK1_box _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).2.1.2 ⟨(hlow_f _ (hK1_box _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).1.2
        ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL; have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hρlt' : ρS x < ε := hρlt; have hcar := (hhf x (hK2_box hnL x (interior_subset hk2))).1.1 hxM
        have hρe := hρS_on2 hnL x (interior_subset hk2); have hρnn : 0 ≤ ρS x := by rw [hρe]; exact Real.log_nonneg ((one_le_div B2.radius_pos).2 hcar.2.2)
        have hst : ∀ s ∈ Icc (-ρS x) 0, Ψs.flow (s,x) ∈ K2 := fun s hs => interior_subset (stay_in_component Ψs hdisK.symm hstay0_swap hxG0 hk2 ⟨by linarith,le_rfl⟩
          (fun u hu => ⟨by linarith [hu.1,hρlt',hε_0],by linarith [hu.2,hε0]⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨by linarith,le_rfl⟩ hst (-ρS x) ⟨le_rfl,by linarith⟩
        have hsum_pos : 0 < ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x := by linarith [hcar.2.2,B2.radius_pos]
        have hexp : Real.exp (-ρS x) = B2.radius / (ridgeDepth O i (!S.lowerEnd) x + B2.depths.cut x) := by rw [hρe,Real.exp_neg,Real.exp_log (div_pos hsum_pos B2.radius_pos),inv_div]
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (-ρS x,x)) + B2.depths.cut (Ψs.flow (-ρS x,x)) = B2.radius := by rw [hg_t,hf_t,← mul_add,hexp]; exact div_mul_cancel₀ _ hsum_pos.ne'
        exact (hhf _ (hK2_box hnL _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).2.1.2 ⟨(hhf _ (hK2_box hnL _ (hst (-ρS x) ⟨le_rfl,by linarith⟩))).1.2
          ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,hsum_t.ge⟩,hsum_t⟩
      · exact (hK2_empty hnL x (interior_subset hk2)).elim
  · intro a ha t ht
    have hst_G : Ψs.flow (t,a) ∈ G0 ∩ (interior K1 ∪ interior K2) := hstay1 ⟨⟨by linarith [ht.1,hε1],ht.2.le.trans hε_1⟩,hS_G1 ha⟩
    rcases (hdec.2.2.2 ▸ ha : a ∈ S1 ∪ S2) with h1 | h2
    · have hcar := (hlow_f a (hdec.1 h1)).1.1 (M.side_in ha); have hsum_a : sum1 a = B1.radius := ((hlow_f a (hdec.1 h1)).2.1.1 ha).2
      have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K1 := fun s hs => interior_subset (stay_in_component Ψs hdisK hstay0 (hS_G0 ha) (hS1_K1 h1) ⟨le_rfl,ht.1⟩
        (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans hε_0)⟩) s hs)
      have hf_t := nativeFlow_deriv_linear Ψs B1.depths.smooth hdf1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i j1.1) hdg1 ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
      have hsum_t : sum1 (Ψs.flow (t,a)) = Real.exp t * B1.radius := by dsimp only [sum1]; rw [hg_t,hf_t,← mul_sub]; exact congrArg (Real.exp t * ·) hsum_a
      have hρ_t : ρS (Ψs.flow (t,a)) = t := by rw [hρS_on1 _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B1.radius_pos.ne',Real.log_exp]
      have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hlow_f _ (hK1_box _ (hst t ⟨ht.1,le_rfl⟩))).1.2
        ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,by rw [hf_t]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hcar.2.1,
         by change B1.radius ≤ sum1 _; rw [hsum_t]; exact le_mul_of_one_le_left B1.radius_pos.le (Real.one_le_exp ht.1)⟩
      exact ⟨⟨hcar_t,hst_G,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
    · by_cases hnL : 0 < cutIndex O i S.lowerCut
      · let B2 := chosenBox O i (!S.lowerEnd,S.lowerCut) hnL; have hhf := chamber_highBand_faces O i S hnL (hcrossL hnL) (hrawL hnL)
        have hcar := (hhf a (hdec.2.1 hnL h2)).1.1 (M.side_in ha); have hsum_a : ridgeDepth O i (!S.lowerEnd) a + B2.depths.cut a = B2.radius := ((hhf a (hdec.2.1 hnL h2)).2.1.1 ha).2
        have hst : ∀ s ∈ Icc 0 t, Ψs.flow (s,a) ∈ K2 := fun s hs => interior_subset (stay_in_component Ψs hdisK.symm hstay0_swap (hS_G0 ha) (hS2_K2 h2) ⟨le_rfl,ht.1⟩
          (fun u hu => ⟨by linarith [hu.1,hε0],hu.2.trans (ht.2.le.trans hε_0)⟩) s hs)
        have hf_t := nativeFlow_deriv_linear Ψs B2.depths.smooth (hdf2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hg_t := nativeFlow_deriv_linear Ψs (ridgeDepth_smooth O i (!S.lowerEnd)) (hdg2 hnL) ⟨le_rfl,ht.1⟩ hst t ⟨ht.1,le_rfl⟩
        have hsum_t : ridgeDepth O i (!S.lowerEnd) (Ψs.flow (t,a)) + B2.depths.cut (Ψs.flow (t,a)) = Real.exp t * B2.radius := by rw [hg_t,hf_t,← mul_add,hsum_a]
        have hρ_t : ρS (Ψs.flow (t,a)) = t := by rw [hρS_on2 hnL _ (hst t ⟨ht.1,le_rfl⟩),hsum_t,mul_div_cancel_right₀ _ B2.radius_pos.ne',Real.log_exp]
        have hcar_t : Ψs.flow (t,a) ∈ M.carrier := (hhf _ (hK2_box hnL _ (hst t ⟨ht.1,le_rfl⟩))).1.2
          ⟨by rw [hg_t]; exact mul_nonneg (Real.exp_pos _).le hcar.1,by rw [hf_t]; exact mul_nonneg (Real.exp_pos _).le hcar.2.1,
           by rw [hsum_t]; exact le_mul_of_one_le_left B2.radius_pos.le (Real.one_le_exp ht.1)⟩
        exact ⟨⟨hcar_t,hst_G,by change ρS _ < ε; rw [hρ_t]; exact ht.2⟩,hρ_t⟩
      · rw [hdec.2.2.1 hnL] at h2; exact h2.elim

end Poincare4D.H2N
