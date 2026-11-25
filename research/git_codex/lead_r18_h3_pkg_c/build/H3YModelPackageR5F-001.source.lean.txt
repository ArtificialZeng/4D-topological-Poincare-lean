import H3YModelMiddleR5F
import H3YChecksR5F
/-! # H3YModelPackageR5F — B-active MODEL inhabitant & obstruction-free check (MODEL)
HONESTY LABEL: this is a MODEL in `ModelFour` (`ℝ × ModelFour`). It shows that the contract R5F is
not contradictory on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf of H3. -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
abbrev MS := bActiveModelSceneR5F
def mBd (i : ℕ) : Fin (MS.B3 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoCM (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ dStd, continuous_toModelFour0.comp dStd.continuous⟩
def mBa (i : ℕ) : Fin (MS.B2 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoCM (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ aStd, continuous_toModelFour0.comp aStd.continuous⟩
def mBpair1 : SceneSheetPair (S := MS) (mBd 1) (mBa 1) :=
  { k := 0, j := 0
    first := ⟨dHit1, aHit1, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit1⟩
    second := ⟨dHit2, aHit2, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit2⟩
    distinct := fun h => by
      have hx := congrArg (fun p : SceneSheetHit (S := MS) (mBd 1) (mBa 1) 0 0 => p.x.val 0) h
      change (-1 / 3 : ℝ) = 1 / 3 at hx; norm_num at hx
    signFirst := 1, signSecond := -1, sign_unit := Or.inl rfl, opposite := by norm_num
    dArc := dArc, aArc := aArc, d_start := dArc_endpoints.1, d_end := dArc_endpoints.2
    a_start := aArc_endpoints.1, a_end := aArc_endpoints.2
    d_embedded := dArc_isEmbedding, a_embedded := aArc_isEmbedding
    d_clean := fun _ h0 h1 _ y heq => dArc_clean h0 h1 y (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
    a_clean := fun _ h0 h1 _ x heq => aArc_clean h0 h1 x (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq) }
def mBpair : ∀ i, Fin (MS.Bcount i) → SceneSheetPair (S := MS) (mBd i) (mBa i)
  | 0, j => j.elim0 | 1, _ => mBpair1 | _ + 2, j => j.elim0
def mBcov1 : (Fin (MS.Bcount 1) × Bool) ≃ SceneSheetEvent (S := MS) (mBd 1) (mBa 1) :=
  Equiv.ofBijective (fun jb => (mBpair 1 jb.1).event jb.2) ⟨by
    rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
    refine Prod.ext (Subsingleton.elim _ _) ?_
    cases b1 <;> cases b2 <;> try rfl
    · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq)).elim
    · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq.symm)).elim, by
    rintro ⟨k, j, h⟩
    have hEqStd : dStd h.x = aStd h.y := congrArg (fun p : MS.N7 1 => p.val.2.val.1) h.equal
    rcases k with ⟨k', hk'⟩; rcases j with ⟨j', hj'⟩
    have hk0 : k' = 0 := Nat.lt_one_iff.mp hk'; have hj0 : j' = 0 := Nat.lt_one_iff.mp hj'
    subst hk0; subst hj0
    rcases (dStd_eq_aStd_iff h.x h.y).mp hEqStd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(0, false), ?_⟩; change (⟨0, 0, mBpair1.first⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl
    · refine ⟨(0, true), ?_⟩; change (⟨0, 0, mBpair1.second⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl⟩
def mBcoverage : ∀ i, (Fin (MS.Bcount i) × Bool) ≃ SceneSheetEvent (S := MS) (mBd i) (mBa i)
  | 0 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
  | 1 => mBcov1
  | _ + 2 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
def mCollarFrame (h : ℝ) : SceneCollarFrame (S := MS) ({p : ℝ × ModelFour | p.1 = h}) unaryTree (lvl h '' modelTowerCarrier) :=
  { cut := r0 / 2, cut_pos := by positivity [r0_pos], cut_lt := by change r0 / 2 < r0; linarith [r0_pos]
    frame := (homeoCM (lvl h)).comp modelTargetFrame, frame_embedding := (lvl h).isEmbedding.comp modelTargetFrame_isEmbedding
    frame_in_tower := by rintro _ ⟨z, rfl⟩; exact ⟨modelTargetFrame z, modelTargetFrame_in_tower z, rfl⟩
    closedCut := r0 / 4, closedCut_pos := by positivity [r0_pos], closedCut_lt := by linarith [r0_pos] }
def mCleanAtt1 (j : Fin (MS.Bcount 1)) : SceneCleanAttachment (S := MS) (mBpair 1 j) j where
  root := modelRoot
  root_closed := Prod.ext (Subtype.ext (by change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 0) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 1); rw [loopC_closed])) rfl
  root_normal_zero _ := rfl
  root_covers := modelRoot_covers
  root_simple t1 h1 t2 h2 heq := by
    have hz : ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t1) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t2) := congrArg (fun z : CoreCassonTarget.OpenAttachingRegion unaryTree => z.1.val) heq
    exact loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ (by norm_num : (((1 / 2 : ℝ) : ℂ) ≠ 0)) hz))
  loop := (homeoCM (lvl (mBHeight 1))).comp ⟨fun t => toModelFour0 (modelRef (psi.symm (loopC t), 0)),
    continuous_toModelFour0.comp (modelRefHomeo.continuous.comp ((psi.symm.continuous.comp loopC.continuous).prodMk continuous_const))⟩
  d_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨t.val / 2, _⟩), 0) = dStd (dArc t)
    have hle : (⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ : unitInterval).val ≤ 1 / 2 := by dsimp; linarith [t.property.2]
    have hlc : loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨2 * t.val - 1, 0⟩ := by
      change loopCFun _ = _; rw [loopCFun, ite_eq_left_iff.mpr (fun h => absurd hle h)]; apply Complex.ext <;> simp <;> ring
    have hpsi : psi (psi.symm (loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨2 * t.val - 1, 0⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = 3 * ((2 * t.val - 1) / 3); rw [hpsi]; dsimp; ring
    · change (psi (psi.symm _)).im = 0; rw [hpsi]
    · change (0 : ℝ) = 3 * 0; ring
    · change (0 : ℝ) = max 0 (1 - 2 * Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2))
      have hb : ((2 * t.val - 1) / 3) ^ 2 ≤ 1 / 9 := by nlinarith [t.property.1, t.property.2]
      have hsq : 1 / 2 < Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact (max_eq_left (by linarith)).symm
  a_half t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef (psi.symm (loopC ⟨(t.val + 1) / 2, _⟩), 0) = aStd (aArc t)
    have hlc : loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      change loopCFun _ = _; unfold loopCFun; split_ifs with hle
      · have ht0 : t.val = 0 := by linarith [t.property.1]
        apply Complex.ext <;> simp [ht0] <;> ring
      · rw [show 2 * ((t.val + 1) / 2) - 1 = t.val by ring]
    have hpsi : psi (psi.symm (loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = rhoA 0 * Real.cos (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · change (psi (psi.symm _)).im = rhoA 0 * Real.sin (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · rfl
    · rfl
  shadow := (homeoCM (lvl (mBHeight 1))).comp modelShadow
  shadow_root t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
  shadow_loop t := congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) <| by
    change modelRef ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (psi.symm (loopC t), 0); norm_num
  shadow_closed s := congrArg (fun c => lvl (mBHeight 1) (toModelFour0 (modelRef ((((1 + s.val) / 2 : ℝ) : ℂ) * psi.symm c, 0)))) loopC_closed
  shadow_injective _ h1 _ h2 heq := modelShadow_injective h1 h2 ((lvl _).injective heq)
  shadow_off_sheets s t hs := by
    have hmu : mu (⟨(modelShadow (s, t)).val.1 0, (modelShadow (s, t)).val.1 1⟩ - c0) < 1 := by rw [modelShadow_mu]; linarith
    have hhd := (mu_lt_iff_halfDisk _).mp hmu; rw [sub_add_cancel] at hhd; dsimp at hhd
    have hU2 : (modelShadow (s, t)).val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
      by simp [modelShadow, toModelFour0, modelRef, modelRefHomeo, complexToStd], by simp [modelShadow, toModelFour0, modelRef, modelRefHomeo, complexToStd]⟩
    refine ⟨fun _ ⟨sp, hsp⟩ => ?_, fun _ ⟨sp, hsp⟩ => ?_⟩
    · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩); linarith [hm.1, hhd.1]
    · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩); linarith [hm.1, hhd.2]
  shadow_off_towers s t hs _ := by rintro ⟨x, hx, heq⟩; have hmu := modelShadow_mu (s, t); rw [← (lvl (mBHeight 1)).injective heq] at hmu; dsimp at hmu; linarith [hx.2.1, hs]
def bActiveModelMiddleR5F : MiddleR5F MS where
  slab := Fin.castLE (by decide : 5 ≤ 6)
  slab_injective := Fin.castLE_injective _
  N_in _ _ hx := Or.inl (Or.inl hx)
  N_middle _ := inter_self _
  M1_in _ _ hx := Or.inl (Or.inl hx)
  M1_middle _ := inter_self _
  M2_in _ _ hx := Or.inl (Or.inl (Or.inl (Or.inl hx)))
  lower_connected i := lvl_pathConnected (mXHeight i)
  middle_connected i := lvl_pathConnected (mXHeight i)
  bare_ascending_closed i := by
    rcases i with _ | _ | k
    · have hEq : {x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; exact ⟨fun ⟨_, _, ⟨s, rfl⟩, he⟩ => ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩,
          fun ⟨_, ⟨s, rfl⟩, hxl⟩ => ⟨⟨0, by decide⟩, lvl (mXHeight 0) (modelM2Sphere s), ⟨s, rfl⟩, congrArg Subtype.val hxl⟩⟩
      rw [hEq]; exact (lvl (mXHeight 0)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; exact ⟨fun ⟨_, _, ⟨s, rfl⟩, he⟩ => ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩,
          fun ⟨_, ⟨s, rfl⟩, hxl⟩ => ⟨⟨0, by decide⟩, lvl (mXHeight 1) (modelM2Sphere s), ⟨s, rfl⟩, congrArg Subtype.val hxl⟩⟩
      rw [hEq]; exact (lvl (mXHeight 1)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α} = ∅ := by
        ext x; exact ⟨fun ⟨α, _⟩ => α.elim0, False.elim⟩
      rw [hEq]; exact isClosed_empty
  bare_ascending_complement_connected i := by
    rcases i with _ | _ | k
    · have hEq : ({x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α}ᶜ : Set (MS.Xmiddle 0)) = lvl (mXHeight 0) '' (range modelM2Sphere)ᶜ := by
        ext x; exact ⟨fun hx => ⟨(lvl (mXHeight 0)).symm x, fun ⟨s, hs⟩ => hx ⟨⟨0, by decide⟩, lvl (mXHeight 0) (modelM2Sphere s), ⟨s, rfl⟩,
            congrArg Subtype.val ((congrArg (lvl (mXHeight 0)) hs).trans ((lvl (mXHeight 0)).apply_symm_apply x))⟩, (lvl (mXHeight 0)).apply_symm_apply x⟩,
          fun ⟨y, hy, hxy⟩ ⟨_, _, ⟨s, rfl⟩, he⟩ => hy ⟨s, (lvl (mXHeight 0)).injective (Subtype.ext (he.trans (congrArg Subtype.val hxy).symm))⟩⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 0)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α}ᶜ : Set (MS.Xmiddle 1)) = lvl (mXHeight 1) '' (range modelM2Sphere)ᶜ := by
        ext x; exact ⟨fun hx => ⟨(lvl (mXHeight 1)).symm x, fun ⟨s, hs⟩ => hx ⟨⟨0, by decide⟩, lvl (mXHeight 1) (modelM2Sphere s), ⟨s, rfl⟩,
            congrArg Subtype.val ((congrArg (lvl (mXHeight 1)) hs).trans ((lvl (mXHeight 1)).apply_symm_apply x))⟩, (lvl (mXHeight 1)).apply_symm_apply x⟩,
          fun ⟨y, hy, hxy⟩ ⟨_, _, ⟨s, rfl⟩, he⟩ => hy ⟨s, (lvl (mXHeight 1)).injective (Subtype.ext (he.trans (congrArg Subtype.val hxy).symm))⟩⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 1)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α}ᶜ : Set (MS.Xmiddle (k + 2))) = lvl (mXHeight (k + 2)) '' univ := by
        ext x; exact ⟨fun _ => ⟨(lvl (mXHeight (k + 2))).symm x, trivial, (lvl (mXHeight (k + 2))).apply_symm_apply x⟩, fun _ ⟨α, _⟩ => α.elim0⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight (k + 2))) modelFour_simplyConnected).1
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
  Bcoverage_eq i j _ := by rcases i with _ | _ | k; exact j.elim0; rfl; exact j.elim0
  Btowers_off_sheets i j x hx := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rcases hx with ⟨y, hy, rfl⟩; have hbd := mu_half_pair hy.2.1
      have hU2 : y.val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      exact ⟨fun _ ⟨s, hs⟩ => by have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩); linarith [hm.1, hbd.1],
             fun _ ⟨s, hs⟩ => by have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩); linarith [hm.1, hbd.2]⟩
    · exact j.elim0
  Bnegligible i := by
    rcases i with _ | _ | k
    · have hE : ({x : MS.N7 0 | (∃ k, x ∈ range (mBd 0 k)) ∨ ∃ j, x ∈ range (mBa 0 j)} ∪ ⋃ j, MS.BtowerCarrier 0 j) = ∅ := by
        ext x; exact ⟨fun h => h.elim (fun h1 => h1.elim (fun ⟨k, _⟩ => k.elim0) (fun ⟨j, _⟩ => j.elim0)) (fun h2 => by obtain ⟨_, ⟨j, _⟩, _⟩ := h2; exact j.elim0), False.elim⟩
      rw [hE]; exact pi1Negligible_empty_homeo (lvl (mBHeight 0)) modelFour_simplyConnected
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
        ext x; exact ⟨fun h => h.elim (fun h1 => h1.elim (fun ⟨k', _⟩ => k'.elim0) (fun ⟨j, _⟩ => j.elim0)) (fun h2 => by obtain ⟨_, ⟨j, _⟩, _⟩ := h2; exact j.elim0), False.elim⟩
      rw [hE]; exact pi1Negligible_empty_homeo (lvl (mBHeight (k + 2))) modelFour_simplyConnected
  casson _ _ := Homeomorph.refl _
  casson_N7_shell _ _ := image_id _
  casson_N7_boundary _ _ _ _ := rfl
  aIndexEquiv := exchEquiv
  BminusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BminusRoot i _ := (homeoCM (lvl (mXHeight i))).comp modelTargetRoot
  BminusRoot_in _ _ z := ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩
  BplusCollar i _ := mCollarFrame (mXHeight i)
  BtargetCollar i _ := mCollarFrame (mBHeight i)
  BminusCollar i _ := mCollarFrame (mXHeight i)
  Bradius _ _ := rModel
  Bradius_ok _ _ := rModel_ok
  minusRadius _ _ := rModel
  minusRadius_ok _ _ := rModel_ok
  Battachment i j := match i, j with | 0, j => j.elim0 | 1, j => mCleanAtt1 j | _ + 2, j => j.elim0
  Bshadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  plus_pushed i j := match i, j with
    | 0, j => j.elim0
    | 1, _ =>
      { collar := (homeoCM (lvl (mXHeight 1))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 1) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 1 = mBHeight 1 + 1; unfold mBHeight mXHeight; push_cast; ring) rfl }
    | _ + 2, j => j.elim0
  minus_attachment i j := match i, j with | 0, j => mCleanAtt1 j | _ + 1, j => j.elim0
  minus_shadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  minus_pushed i j := match i, j with
    | 0, _ =>
      { collar := (homeoCM (lvl (mXHeight 0))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => congrArg (fun x => lvl (mXHeight 0) (toModelFour0 x)) <| by
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (-1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 0 = mBHeight 1 + (-1); unfold mBHeight mXHeight; push_cast; ring) rfl }
    | _ + 1, j => j.elim0
  origD_off_plus_collar i j st _ := by
    rcases i with _ | _ | k; · exact j.elim0
    · rintro ⟨_, ⟨s, rfl⟩, he⟩; have hx0 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2, hx0]
    · exact j.elim0
  origD_off_minus_collar i j st _ := by
    rcases i with _ | k
    · rintro ⟨_, ⟨s, rfl⟩, he⟩; have hx0 : (modelM2Sphere s).val.1 0 = (modelShadow st.val).val.1 0 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2, hx0]
    · exact j.elim0
def bActiveModelPassR5F : PassR5F MS bActiveModelMiddleR5F :=
  { basis := fun _ => LinearEquiv.refl ℤ _, matching := fun _ => Equiv.refl _, delta := fun _ _ _ => rfl
    descending := MS.origD, embedded := fun i _ => (lvl (mXHeight i)).isClosedEmbedding.comp modelM2Sphere_closedEmbedding
    pass_off_plus_collar := bActiveModelMiddleR5F.origD_off_plus_collar, pass_off_minus_collar := bActiveModelMiddleR5F.origD_off_minus_collar
    pass_negligible := fun i => by
      rcases i with _ | _ | k
      · have hE : {x : MS.M2 0 | (∃ k, x ∈ range (MS.origD 0 k)) ∨ ∃ α, x ∈ MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
          ext x; exact ⟨fun h => h.elim (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩) (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩),
            fun ⟨_, ⟨s, rfl⟩, hxl⟩ => hxl ▸ Or.inl ⟨0, s, rfl⟩⟩
        rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 0)) modelFour_simplyConnected modelM2_compl_simplyConnected
      · have hE : {x : MS.M2 1 | (∃ k, x ∈ range (MS.origD 1 k)) ∨ ∃ α, x ∈ MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
          ext x; exact ⟨fun h => h.elim (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩) (fun ⟨_, s, hs⟩ => hs ▸ ⟨modelM2Sphere s, mem_range_self s, rfl⟩),
            fun ⟨_, ⟨s, rfl⟩, hxl⟩ => hxl ▸ Or.inl ⟨0, s, rfl⟩⟩
        rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 1)) modelFour_simplyConnected modelM2_compl_simplyConnected
      · have hE : {x : MS.M2 (k + 2) | (∃ k', x ∈ range (MS.origD (k + 2) k')) ∨ ∃ α, x ∈ MS.augA (k + 2) α} = ∅ := by
          ext x; exact ⟨fun h => h.elim (fun ⟨k', _⟩ => k'.elim0) (fun ⟨α, _⟩ => α.elim0), False.elim⟩
        rw [hE]; exact pi1Negligible_empty_homeo (lvl (mXHeight (k + 2))) modelFour_simplyConnected }
def bActiveModelTowersR5F : TowersR5F MS bActiveModelMiddleR5F bActiveModelPassR5F :=
  { Xcount := fun _ => 0, Xtree := fun _ j => j.elim0, XtowerCarrier := fun _ j => j.elim0
    Xcollar := fun _ j => j.elim0, Xradius := fun _ j => j.elim0, Xradius_ok := fun _ j => j.elim0
    negligible := fun i => by
      have hEq : {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ (∃ α, x ∈ MS.augA i α) ∨ ∃ t : Fin 0, x ∈ (t.elim0 : Set (MS.M2 i))} =
          {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ ∃ α, x ∈ MS.augA i α} := by
        ext x; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr (fun ⟨t, _⟩ => t.elim0)), fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
      rw [hEq]; exact bActiveModelPassR5F.pass_negligible i
    X_off_D := fun _ t => t.elim0, X_off_A := fun _ t => t.elim0, X_off_plus := fun _ t => t.elim0
    X_off_minus := fun _ t => t.elim0, X_off_plus_collar := fun _ _ _ t => t.elim0, X_off_minus_collar := fun _ _ _ t => t.elim0
    minusSourceFraming := fun i j => match i, j with
      | 0, _ => ⟨(homeoCM (lvl (mXHeight 0))).comp modelGluedDisk, _, _, modelFraming_mapHomeo (lvl (mXHeight 0)), modelFraming_mapHomeo_defect_zero (lvl (mXHeight 0))⟩
      | _ + 1, j => j.elim0
    minusTargetFraming := fun i j => match i, j with
      | 0, _ => ⟨(homeoCM (lvl (mBHeight 1))).comp modelGluedDisk, modelFraming_mapHomeo (lvl (mBHeight 1)), modelFraming_mapHomeo_defect_zero (lvl (mBHeight 1))⟩
      | _ + 1, j => j.elim0
    Xframing := fun _ j => j.elim0 }
def bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F :=
  { middle := bActiveModelMiddleR5F, ident := fun i v α => by change v α = v ((exchEquiv i).symm ((exchEquiv i) α)); rw [Equiv.symm_apply_apply]
    pass := bActiveModelPassR5F, towers := bActiveModelTowersR5F }
theorem bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F := ⟨⟨0, by decide⟩, ⟨bActiveModelPackageR5F⟩⟩
theorem activePackageR5F_inhabited : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  ⟨bActiveModelSceneR5F, bActiveModel_is_active⟩
theorem bActiveModel_obstruction_free :
    5 ≤ bActiveModelSceneR5F.slabCount ∧ (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _) (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆ bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  ⟨sceneR5F_slabCount_ge_five bActiveModelPackageR5F.middle, by decide, bActiveModelPackageR5F.middle.middle_connected,
   (bActiveModelPackageR5F.middle.Bpair 1 0).distinct, sceneR5F_blocks_nonconstant_characteristic_B bActiveModelPackageR5F.middle,
   sceneR5F_blocks_nonconstant_characteristic_X bActiveModelPackageR5F.middle, sceneR5F_nonsingular_of_ident bActiveModelPackageR5F,
   (sceneR5F_framing_gauge_extension bActiveModelPackageR5F).1, (sceneR5F_framing_gauge_extension bActiveModelPackageR5F).2.1,
   (sceneR5F_blocks_offTower_frames bActiveModelPackageR5F).2.1⟩
end Poincare4D.H3Y
