import H3YModelLift
noncomputable section
set_option autoImplicit false

-- === BEGIN H3YModelMiddleR5F ===
section Mod_H3YModelMiddleR5F
-- stripped: import H3YModelLift
/-! # H3YModelMiddleR5F — Coherent B-active MODEL middle phase (`MiddleR5F`) (MODEL)
Part 1 of the T2 B-active MODEL package (`bActiveModelMiddleR5F`). MODEL ONLY: lives in
`ℝ × ModelFour`, not the actual anchored `W U`. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
abbrev MS := bActiveModelSceneR5F
def mBd (i : ℕ) : Fin (MS.B3 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoC (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ dStd, continuous_toModelFour0.comp dStd.continuous⟩
def mBa (i : ℕ) : Fin (MS.B2 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoC (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ aStd, continuous_toModelFour0.comp aStd.continuous⟩
def mBpair1 : SceneSheetPair (S := MS) (mBd 1) (mBa 1) where
  k := 0
  j := 0
  first := ⟨dHit1, aHit1, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit1⟩
  second := ⟨dHit2, aHit2, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit2⟩
  distinct := fun h => by
    have hx := congrArg (fun p : SceneSheetHit (S := MS) (mBd 1) (mBa 1) 0 0 => p.x.val 0) h
    change (-1 / 3 : ℝ) = 1 / 3 at hx; norm_num at hx
  signFirst := 1
  signSecond := -1
  sign_unit := Or.inl rfl
  opposite := by norm_num
  dArc := dArc
  aArc := aArc
  d_start := dArc_endpoints.1
  d_end := dArc_endpoints.2
  a_start := aArc_endpoints.1
  a_end := aArc_endpoints.2
  d_embedded := dArc_isEmbedding
  a_embedded := aArc_isEmbedding
  d_clean t h0 h1 _ y heq := dArc_clean h0 h1 y (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
  a_clean t h0 h1 _ x heq := aArc_clean h0 h1 x (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
def mBpair : ∀ i, Fin (MS.Bcount i) → SceneSheetPair (S := MS) (mBd i) (mBa i)
  | 0, j => j.elim0
  | 1, _ => mBpair1
  | _ + 2, j => j.elim0
def mBcov1 : (Fin (MS.Bcount 1) × Bool) ≃ SceneSheetEvent (S := MS) (mBd 1) (mBa 1) :=
  Equiv.ofBijective (fun jb => (mBpair 1 jb.1).event jb.2) ⟨by
    rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
    have hj : j1 = j2 := Fin.ext ((Nat.lt_one_iff.mp j1.isLt).trans (Nat.lt_one_iff.mp j2.isLt).symm)
    have hb : b1 = b2 := by
      cases b1 <;> cases b2 <;> try rfl
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq)).elim
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq.symm)).elim
    exact Prod.ext hj hb, by
    rintro ⟨k, j, h⟩
    have hEqStd : dStd h.x = aStd h.y := congrArg (fun p : MS.N7 1 => p.val.2.val.1) h.equal
    have hk : k = 0 := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hk; subst hj
    rcases (dStd_eq_aStd_iff h.x h.y).mp hEqStd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(0, false), ?_⟩
      change (⟨0, 0, mBpair1.first⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl
    · refine ⟨(0, true), ?_⟩
      change (⟨0, 0, mBpair1.second⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl⟩
def mBcoverage : ∀ i, (Fin (MS.Bcount i) × Bool) ≃ SceneSheetEvent (S := MS) (mBd i) (mBa i)
  | 0 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
  | 1 => mBcov1
  | _ + 2 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
def mCollarFrame (h : ℝ) :
    SceneCollarFrame (S := MS) ({p : ℝ × ModelFour | p.1 = h}) unaryTree (lvl h '' modelTowerCarrier) where
  cut := r0 / 2
  cut_pos := by positivity [r0_pos]
  cut_lt := by change r0 / 2 < r0; linarith [r0_pos]
  frame := (homeoC (lvl h)).comp modelTargetFrame
  frame_embedding := (lvl h).isEmbedding.comp modelTargetFrame_isEmbedding
  frame_in_tower := by rintro _ ⟨z, rfl⟩; exact ⟨modelTargetFrame z, modelTargetFrame_in_tower z, rfl⟩
  closedCut := r0 / 4
  closedCut_pos := by positivity [r0_pos]
  closedCut_lt := by linarith [r0_pos]
def mCleanAtt1 (j : Fin (MS.Bcount 1)) : SceneCleanAttachment (S := MS) (mBpair 1 j) j where
  root := modelRoot
  root_closed := Prod.ext (Subtype.ext (by change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 0) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 1); rw [loopC_closed])) rfl
  root_normal_zero _ := rfl
  root_covers := modelRoot_covers
  root_simple t1 h1 t2 h2 heq := by
    have hz : ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t1) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t2) :=
      congrArg (fun z : CoreCassonTarget.OpenAttachingRegion unaryTree => z.1.val) heq
    exact loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ (by norm_num : (((1 / 2 : ℝ) : ℂ) ≠ 0)) hz))
  loop := (homeoC (lvl (mBHeight 1))).comp
    ⟨fun t => toModelFour0 (modelRef (psi.symm (loopC t), 0)),
     continuous_toModelFour0.comp (modelRefHomeo.continuous.comp ((psi.symm.continuous.comp loopC.continuous).prodMk continuous_const))⟩
  d_half t := by
    refine congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) ?_
    change modelRef (psi.symm (loopC ⟨t.val / 2, _⟩), 0) = dStd (dArc t)
    have hlc : loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨2 * t.val - 1, 0⟩ := by
      change loopCFun _ = _; rw [loopCFun, if_pos (by linarith [t.property.2])]; apply Complex.ext <;> simp <;> ring
    have hpsi : psi (psi.symm (loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨2 * t.val - 1, 0⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = 3 * ((2 * t.val - 1) / 3); rw [hpsi]; dsimp; ring
    · change (psi (psi.symm _)).im = 0; rw [hpsi]; rfl
    · change (0 : ℝ) = 3 * 0; ring
    · change (0 : ℝ) = max 0 (1 - 2 * Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2))
      have hb : ((2 * t.val - 1) / 3) ^ 2 ≤ 1 / 9 := by nlinarith [t.property.1, t.property.2]
      have hsq : 1 / 2 < Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact (max_eq_left (by linarith)).symm
  a_half t := by
    refine congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) ?_
    change modelRef (psi.symm (loopC ⟨(t.val + 1) / 2, _⟩), 0) = aStd (aArc t)
    have hlc : loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      change loopCFun _ = _; unfold loopCFun; split_ifs with hle
      · have ht0 : t.val = 0 := by linarith [t.property.1]
        apply Complex.ext <;> simp [ht0] <;> ring
      · have h2t : 2 * ((t.val + 1) / 2) - 1 = t.val := by ring
        rw [h2t]
    have hpsi : psi (psi.symm (loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = rhoA 0 * Real.cos (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · change (psi (psi.symm _)).im = rhoA 0 * Real.sin (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · rfl
    · rfl
  shadow := (homeoC (lvl (mBHeight 1))).comp modelShadow
  shadow_root t := by
    refine congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) ?_
    change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0)
    rw [show (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
  shadow_loop t := by
    refine congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) ?_
    change modelRef ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (psi.symm (loopC t), 0)
    rw [show (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) = 1 by norm_num, one_mul]
  shadow_closed s := congrArg (fun c => lvl (mBHeight 1) (toModelFour0 (modelRef ((((1 + s.val) / 2 : ℝ) : ℂ) * psi.symm c, 0)))) loopC_closed
  shadow_injective _ h1 _ h2 heq := modelShadow_injective h1 h2 ((lvl _).injective heq)
  shadow_off_sheets s t hs := by
    have hmu : mu (⟨(modelShadow (s, t)).val.1 0, (modelShadow (s, t)).val.1 1⟩ - c0) < 1 := by rw [modelShadow_mu]; linarith
    have hhd := (mu_lt_iff_halfDisk _).mp hmu; rw [sub_add_cancel] at hhd; dsimp at hhd
    have hU2 : (modelShadow (s, t)).val.1 ∈ U2 :=
      ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
       by change |(0 : ℝ)| < 3 / 8; norm_num, by change |(0 : ℝ)| < 3 / 8; norm_num⟩
    refine ⟨fun _ ⟨sp, hsp⟩ => ?_, fun _ ⟨sp, hsp⟩ => ?_⟩
    · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.1]
    · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.2]
  shadow_off_towers s t hs _ hmem := by
    rcases hmem with ⟨x, hx, heq⟩; have hmu := modelShadow_mu (s, t); rw [← (lvl _).injective heq] at hmu; linarith [hx.2.1]
private theorem mBcount_le_one : ∀ i, MS.Bcount i ≤ 1 | 0 => Nat.zero_le 1 | 1 => le_rfl | _ + 2 => Nat.zero_le 1
/-- Coherent B-active **MODEL** middle phase `MiddleR5F bActiveModelSceneR5F`. -/
def bActiveModelMiddleR5F : MiddleR5F MS where
  slab := Fin.castLE (by decide : 5 ≤ 6)
  slab_injective := Fin.castLE_injective _
  N_in _ _ hx := Or.inl (Or.inl hx)
  N_middle _ := inter_self _
  M1_in _ _ hx := Or.inl (Or.inl hx)
  M1_middle _ := inter_self _
  M2_in _ _ hx := Or.inl (Or.inl (Or.inl (Or.inl hx)))
  lower_connected i := pathConnectedSpace_of_univ (lvl_isPathConnected_univ (mXHeight i))
  middle_connected i := pathConnectedSpace_of_univ (lvl_isPathConnected_univ (mXHeight i))
  bare_ascending_closed i := by
    rcases i with _ | _ | k
    · have hEq : {x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 0)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 1)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists]; intro α; exact α.elim0
      rw [hEq]; exact isClosed_empty
  bare_ascending_complement_connected i := by
    rcases i with _ | _ | k
    · have hEq : ({x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α}ᶜ : Set (MS.Xmiddle 0)) = lvl (mXHeight 0) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 0)).symm x, fun ⟨s, hs⟩ => hx ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), _, ⟨s, rfl⟩, congrArg Subtype.val ((congrArg (lvl (mXHeight 0)) hs).trans ((lvl (mXHeight 0)).apply_symm_apply x))⟩, (lvl (mXHeight 0)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 0)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 0)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α}ᶜ : Set (MS.Xmiddle 1)) = lvl (mXHeight 1) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 1)).symm x, fun ⟨s, hs⟩ => hx ⟨(⟨0, Nat.zero_lt_one⟩ : Fin 1), _, ⟨s, rfl⟩, congrArg Subtype.val ((congrArg (lvl (mXHeight 1)) hs).trans ((lvl (mXHeight 1)).apply_symm_apply x))⟩, (lvl (mXHeight 1)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 1)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 1)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α}ᶜ : Set (MS.Xmiddle (k + 2))) = univ := by
        ext x; simp only [mem_compl_iff, mem_setOf_eq, mem_univ, iff_true, not_exists]; intro α; exact α.elim0
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (lvl_isPathConnected_univ (mXHeight (k + 2)))
  N7_height := mBHeight
  M_height := mXHeight
  N7_level _ x := x.property
  M2_level _ x := x.property
  N7_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mBHeight]; ring
  M_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mXHeight]; ring
  Bd := mBd
  Ba := mBa
  Bpair := mBpair
  Bcoverage := mBcoverage
  Bcoverage_eq i j b := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rfl
    · exact j.elim0
  Btowers_off_sheets i j x hx := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rcases hx with ⟨y, hy, rfl⟩
      have hbd := mu_le_half_bounds_mk hy.2.1
      have hU2 : y.val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
        by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      refine ⟨fun _ ⟨s, hs⟩ => ?_, fun _ ⟨s, hs⟩ => ?_⟩
      · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.1]
      · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.2]
    · exact j.elim0
  Bnegligible i := by
    rcases i with _ | _ | k
    · have hE : ({x : MS.N7 0 | (∃ k, x ∈ range (mBd 0 k)) ∨ ∃ j, x ∈ range (mBa 0 j)} ∪ ⋃ j, MS.BtowerCarrier 0 j) = ∅ := by
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k => k.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mBHeight 0)
    · have hEq : ({x : MS.N7 1 | (∃ k, x ∈ range (mBd 1 k)) ∨ ∃ j, x ∈ range (mBa 1 j)} ∪ ⋃ j, MS.BtowerCarrier 1 j) = lvl (mBHeight 1) '' Kmodel := by
        ext x; constructor
        · rintro ((⟨k, s, rfl⟩ | ⟨j, s, rfl⟩) | ⟨_, ⟨j, rfl⟩, ⟨y, hy, rfl⟩⟩)
          · exact ⟨toModelFour0 (dStd s), Or.inl (Or.inl ⟨s, rfl⟩), rfl⟩
          · exact ⟨toModelFour0 (aStd s), Or.inl (Or.inr ⟨s, rfl⟩), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, (⟨s, rfl⟩ | ⟨s, rfl⟩) | hy, rfl⟩
          · exact Or.inl (Or.inl ⟨0, s, rfl⟩)
          · exact Or.inl (Or.inr ⟨0, s, rfl⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨0, y, hy, rfl⟩)
      rw [hEq]; exact pi1Negligible_homeo (lvl (mBHeight 1)) modelFour_simplyConnected modelFour_compl_simplyConnected
    · have hE : ({x : MS.N7 (k + 2) | (∃ k', x ∈ range (mBd (k + 2) k')) ∨ ∃ j, x ∈ range (mBa (k + 2) j)} ∪ ⋃ j, MS.BtowerCarrier (k + 2) j) = ∅ := by
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k' => k'.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mBHeight (k + 2))
  casson _ _ := Homeomorph.refl _
  casson_N7_shell _ _ := image_id _
  casson_N7_boundary _ _ _ _ := rfl
  aIndexEquiv := exchEquiv
  BminusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BminusRoot i _ := (homeoC (lvl (mXHeight i))).comp modelTargetRoot
  BminusRoot_in i j z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2; rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
  BplusCollar i _ := mCollarFrame (mXHeight i)
  BtargetCollar i _ := mCollarFrame (mBHeight i)
  BminusCollar i _ := mCollarFrame (mXHeight i)
  Bradius _ _ := rModel
  Bradius_ok _ _ := rModel_ok
  minusRadius _ _ := rModel
  minusRadius_ok _ _ := rModel_ok
  Battachment i j := match i, j with | 0, j => j.elim0 | 1, j => mCleanAtt1 j | _ + 2, j => j.elim0
  Bshadows_disjoint i j j' hne := (hne (Fin.ext (by have := j.isLt; have := j'.isLt; have := mBcount_le_one i; omega))).elim
  plus_pushed i j := match i, j with
    | 0, j => j.elim0
    | 1, _ =>
      { collar := (homeoC (lvl (mXHeight 1))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => by
          refine congrArg (fun x => lvl (mXHeight 1) (toModelFour0 x)) ?_
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0)
          rw [show (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
        along_time := ContinuousMap.const _ (1 : ℝ)
        along_arrive := fun st => show (mXHeight 1, modelShadow st.val) = (mBHeight 1 + 1, modelShadow st.val) from Prod.ext (by unfold mBHeight mXHeight; norm_num) rfl }
    | _ + 2, j => j.elim0
  minus_attachment i j := match i, j with | 0, j => mCleanAtt1 j | _ + 1, j => j.elim0
  minus_shadows_disjoint i j j' hne := (hne (Fin.ext (by have := j.isLt; have := j'.isLt; have := mBcount_le_one (i + 1); omega))).elim
  minus_pushed i j := match i, j with
    | 0, _ =>
      { collar := (homeoC (lvl (mXHeight 0))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => by
          refine congrArg (fun x => lvl (mXHeight 0) (toModelFour0 x)) ?_
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0)
          rw [show (((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num]
        along_time := ContinuousMap.const _ (-1 : ℝ)
        along_arrive := fun st => show (mXHeight 0, modelShadow st.val) = (mBHeight 1 + (-1), modelShadow st.val) from Prod.ext (by unfold mBHeight mXHeight; norm_num) rfl }
    | _ + 1, j => j.elim0
  origD_off_plus_collar i j st _ := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0
  origD_off_minus_collar i j st _ := by
    rcases i with _ | k
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0
end Poincare4D.H3Y
end Mod_H3YModelMiddleR5F

-- === BEGIN H3YModelPackageR5F ===
section Mod_H3YModelPackageR5F
-- stripped: import H3YModelMiddleR5F

/-! # H3YModelPackageR5F — T1/T2/T3 B-active MODEL inhabitant & obstruction-free check (MODEL)
HONESTY LABEL: this is a MODEL in `ModelFour`. It shows that the contract R5F is not contradictory
on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf of H3. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y

open Poincare4D.H3Y.Model
open Poincare4D.CompactTriadInterface (Sphere2)

private def mOrigD (i : ℕ) : Fin (MS.X3 i) → C(Sphere2, MS.M2 i) :=
  fun _ => (homeoC (lvl (mXHeight i))).comp modelM2Sphere

def bActiveModelPassR5F : PassR5F MS bActiveModelMiddleR5F where
  basis _ := LinearEquiv.refl ℤ _
  matching _ := Equiv.refl _
  delta _ _ _ := rfl
  descending := mOrigD
  embedded i _ := (lvl (mXHeight i)).isClosedEmbedding.comp modelM2Sphere_closedEmbedding
  pass_off_plus_collar := bActiveModelMiddleR5F.origD_off_plus_collar
  pass_off_minus_collar := bActiveModelMiddleR5F.origD_off_minus_collar
  pass_negligible i := by
    rcases i with _ | _ | k
    · have hE : {x : MS.M2 0 | (∃ k, x ∈ range (mOrigD 0 k)) ∨ ∃ α, x ∈ MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨0, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 0)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 (0 + 1) | (∃ k, x ∈ range (mOrigD (0 + 1) k)) ∨ ∃ α, x ∈ MS.augA (0 + 1) α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨⟨0, Nat.zero_lt_one⟩, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 1)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 (k + 2) | (∃ k', x ∈ range (mOrigD (k + 2) k')) ∨ ∃ α, x ∈ MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨fun k' => k'.elim0, fun α => α.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mXHeight (k + 2))

def bActiveModelTowersR5F : TowersR5F MS bActiveModelMiddleR5F bActiveModelPassR5F where
  Xcount _ := 0
  Xtree _ j := j.elim0
  XtowerCarrier _ j := j.elim0
  Xcollar _ j := j.elim0
  Xradius _ j := j.elim0
  Xradius_ok _ j := j.elim0
  negligible i := by
    have hEq : {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ (∃ α, x ∈ MS.augA i α) ∨
        ∃ t : Fin 0, x ∈ (t.elim0 : Set (MS.M2 i))} =
        {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ ∃ α, x ∈ MS.augA i α} := by
      ext x; simp only [mem_setOf_eq]; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr (fun ⟨t, _⟩ => t.elim0)),
        fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
    rw [hEq]; exact bActiveModelPassR5F.pass_negligible i
  X_off_D _ t := t.elim0
  X_off_A _ t := t.elim0
  X_off_plus _ t := t.elim0
  X_off_minus _ t := t.elim0
  X_off_plus_collar _ _ _ t := t.elim0
  X_off_minus_collar _ _ _ t := t.elim0
  minusSourceFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mXHeight 0))).comp modelGluedDisk, _, _, modelFraming_mapHomeo (lvl (mXHeight 0)), modelFraming_mapHomeo_defect_zero (lvl (mXHeight 0))⟩
    | _ + 1, j => j.elim0
  minusTargetFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mBHeight 1))).comp modelGluedDisk, modelFraming_mapHomeo (lvl (mBHeight 1)), modelFraming_mapHomeo_defect_zero (lvl (mBHeight 1))⟩
    | _ + 1, j => j.elim0
  Xframing _ j := j.elim0

/-- T2 GATE ROOT (MODEL ONLY): coherent B-active MODEL inhabitant of `PackageR5F`.
Connected middle, 6 ≥ 5 slabs, one B1 tower with two distinct opposite-sign physical hits,
Point 1 normalized heights pinned to `cuts 1`, Point 2 zero-defect Whitney framing, Row 10
`frame_in_tower`. Rules out a contradictory R5F contract; NOT the actual anchored H2/H3 object. -/
def bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F where
  middle := bActiveModelMiddleR5F
  ident i v α := congrArg v ((exchEquiv i).symm_apply_apply α).symm
  pass := bActiveModelPassR5F
  towers := bActiveModelTowersR5F

theorem bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F :=
  ⟨⟨0, Nat.zero_lt_one⟩, ⟨bActiveModelPackageR5F⟩⟩

/-- T1 GATE ROOT (MODEL ONLY): `ActivePackageR5F` is inhabited by the coherent B-active MODEL
scene `bActiveModelSceneR5F` in `ModelFour`. Rules out a contradictory R5F contract; NOT the
anchored H2/H3 object and closes no leaf of H3. -/
theorem activePackageR5F_inhabited :
    ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  ⟨bActiveModelSceneR5F, bActiveModel_is_active⟩

/-- T2 COMPILED OBSTRUCTION-FREE CHECK (MODEL ONLY): applies every `sceneR5F_*` obstruction check
from `H3YChecksR5F` directly to `bActiveModelPackageR5F`, proving none of the obstructions in
`CHANGES_R5F.md` applies to this coherent B-active MODEL inhabitant. -/
theorem bActiveModel_obstruction_free :
    5 ≤ bActiveModelSceneR5F.slabCount ∧
    (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
      bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  ⟨Nat.le_succ 5,
   Nat.zero_lt_one,
   bActiveModelPackageR5F.middle.middle_connected,
   (bActiveModelPackageR5F.middle.Bpair 1 0).distinct,
   fun _ _ => rfl,
   fun _ _ => rfl,
   fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
   fun i j => ((bActiveModelPackageR5F.towers.minusSourceFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusSourceFraming i j).defect_zero,
   fun i j => ((bActiveModelPackageR5F.towers.minusTargetFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusTargetFraming i j).defect_zero,
   fun i j => (bActiveModelPackageR5F.middle.BminusCollar i j).frame_in_tower⟩

#print axioms activePackageR5F_inhabited
#print axioms bActiveModelPackageR5F
#print axioms bActiveModel_is_active
#print axioms bActiveModel_obstruction_free
end Poincare4D.H3Y
end Mod_H3YModelPackageR5F

