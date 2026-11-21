import I4CDiskReflect
import Mathlib.Analysis.Convex.Contractible

/-! Path lifting rel endpoints for disk attachment along a simply connected sphere (`I4CDiskLift`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped unitInterval

namespace Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

private lemma homotopy_of_pi1_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(X, Y)) {x₀ x₁ : X} (α : Path x₀ x₁)
    (hsurj : Surjective (FundamentalGroup.map j x₀))
    (γ : Path (j x₀) (j x₁)) :
    ∃ δ : Path x₀ x₁, Path.Homotopic (δ.map j.continuous) γ := by
  let ℓ : Path (j x₀) (j x₀) := γ.trans (α.map j.continuous).symm
  obtain ⟨u, hu⟩ := hsurj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))
  obtain ⟨p, hp⟩ := Quotient.exists_rep u.toPath
  have hp_hom : Path.Homotopic (p.map j.continuous) ℓ := by
    have hq : Path.Homotopic.Quotient.mk (p.map j.continuous) = Path.Homotopic.Quotient.mk ℓ := by
      have h1 : (FundamentalGroup.map j x₀ u).toPath = Path.Homotopic.Quotient.mk (p.map j.continuous) := by
        have : u = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
          congrArg FundamentalGroup.fromPath hp.symm
        rw [this]; rfl
      rw [← h1, hu]
    exact Path.Homotopic.Quotient.eq.mp hq
  refine ⟨p.trans α, ?_⟩
  have h1 : Path.Homotopic ((p.trans α).map j.continuous) (ℓ.trans (α.map j.continuous)) := by
    rw [Path.map_trans]; exact hp_hom.hcomp (Path.Homotopic.refl _)
  have h2 : Path.Homotopic (ℓ.trans (α.map j.continuous)) γ :=
    (Path.Homotopic.trans_assoc _ _ _).trans
      (((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _)).trans (Path.Homotopic.trans_refl _))
  exact h1.trans h2

/-- Path lifting rel endpoints for attaching a disk along a simply connected sphere. -/
theorem diskAttachment_lifts_paths {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {Y : Set X} [LocallyPathConnectedSpace Y] (hY : IsClosed Y)
    (f : E → X) (hf : Continuous f) (hinj : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ Y) (hd : f '' ball 0 1 ⊆ Yᶜ)
    [SimplyConnectedSpace (sphere (0 : E) 1)] :
    let K : Set X := Y ∪ f '' closedBall 0 1
    let incY : C(Y, K) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
    ∀ (x y : Y) (γ : Path (incY x) (incY y)), ∃ δ : Path x y, Path.Homotopic (δ.map incY.continuous) γ := by
  classical
  intro K incY
  have hcompD : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  let w₀ : sphere (0 : E) 1 := Classical.choice inferInstance
  let y₀ : Y := ⟨f w₀.val, hb ⟨w₀.val, w₀.property, rfl⟩⟩
  let P₀ : Set Y := connectedComponent y₀
  have hP₀_clopen : IsClopen P₀ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let : LocallyPathConnectedSpace P₀ := hP₀_clopen.isOpen.locallyPathConnectedSpace
  let : ConnectedSpace P₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace P₀ := PathConnectedSpace.of_locallyPathConnectedSpace
  have hS_in_P₀ : ∀ (w : E) (hw : w ∈ sphere (0 : E) 1), (⟨f w, hb ⟨w, hw, rfl⟩⟩ : Y) ∈ P₀ := fun w hw => by
    let g : C(sphere (0 : E) 1, Y) :=
      ⟨fun v => ⟨f v.val, hb ⟨v.val, v.property, rfl⟩⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
    exact pathComponent_subset_component y₀ ((PathConnectedSpace.joined w₀ ⟨w, hw⟩).map g.continuous)
  let K₀ : Set K := {z : K | z.val ∈ (Subtype.val '' P₀) ∪ f '' closedBall 0 1}
  have hK₀_compl : K₀ᶜ = {z : K | z.val ∈ Subtype.val '' P₀ᶜ} := by
    ext z; constructor
    · intro hz
      rcases z.property with hy | hd'
      · exact ⟨⟨z.val, hy⟩, fun hp => hz (Or.inl ⟨_, hp, rfl⟩), rfl⟩
      · exact False.elim (hz (Or.inr hd'))
    · rintro ⟨a, ha, haz⟩ (⟨b, hb', hbz⟩ | ⟨v, hv, hvz⟩)
      · exact ha (Subtype.ext (hbz.trans haz.symm) ▸ hb')
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
        · have heq : (⟨f v, hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩⟩ : Y) = a :=
            Subtype.ext (hvz.trans haz.symm)
          exact ha (heq ▸ hS_in_P₀ v (mem_sphere_zero_iff_norm.mpr h1))
        · exact hd ⟨v, mem_ball_zero_iff.mpr hlt, hvz.trans haz.symm⟩ a.property
  have hK₀_clopen : IsClopen K₀ := by
    refine ⟨((hY.isClosedMap_subtype_val _ hP₀_clopen.isClosed).union (hcompD.image hf).isClosed).preimage
      continuous_subtype_val, isClosed_compl_iff.mp ?_⟩
    rw [hK₀_compl]
    exact (hY.isClosedMap_subtype_val _ hP₀_clopen.isOpen.isClosed_compl).preimage continuous_subtype_val
  have hinc_mem_P₀ (a : Y) (ha : incY a ∈ K₀) : a ∈ P₀ := by
    by_contra hna; exact (hK₀_compl.symm.subset ⟨a, hna, rfl⟩) ha
  let eD : closedBall (0 : E) 1 ≃ₜ (f '' closedBall 0 1 : Set X) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun v : closedBall (0 : E) 1 => (⟨f v.val, ⟨v.val, v.property, rfl⟩⟩ : (f '' closedBall 0 1 : Set X)))
      ⟨fun a b hab => Subtype.ext (hinj a.property b.property (congrArg Subtype.val hab)), fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩)
      ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set X)) : f (eD.symm z).val = z.val := congrArg Subtype.val (eD.apply_symm_apply z)
  let A₀ : Set K₀ := {z : K₀ | z.val.val ∉ f '' closedBall 0 (1 / 2)}
  let B₀ : Set K₀ := {z : K₀ | z.val.val ∈ f '' ball 0 1}
  have hA₀_open : IsOpen A₀ := ((isCompact_closedBall (0 : E) (1 / 2)).image hf).isClosed.isOpen_compl.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hB₀_open : IsOpen B₀ := by
    have hEq : B₀ = {z : K₀ | z.val.val ∈ (Y ∪ f '' sphere 0 1)ᶜ} := by
      ext z; simp only [B₀, mem_ofPred_eq, mem_compl_iff, mem_union, not_or]; constructor
      · rintro ⟨v, hv, hfv⟩
        exact ⟨fun hy => hd ⟨v, hv, hfv⟩ hy, fun ⟨w, hw, hfw⟩ => by
          have heq := hinj (ball_subset_closedBall hv) (sphere_subset_closedBall hw) (hfv.trans hfw.symm)
          have h1 := mem_ball_zero_iff.mp hv; have h2 := mem_sphere_zero_iff_norm.mp hw; rw [heq] at h1; linarith⟩
      · rintro ⟨hny, hns⟩; rcases z.val.property with hy | ⟨v, hv, hfv⟩
        · exact False.elim (hny hy)
        · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
          · exact False.elim (hns ⟨v, mem_sphere_zero_iff_norm.mpr h1, hfv⟩)
          · exact ⟨v, mem_ball_zero_iff.mpr hlt, hfv⟩
    rw [hEq]; exact (hY.union ((isCompact_sphere (0 : E) 1).image hf).isClosed).isOpen_compl.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hAB_cover : A₀ ∪ B₀ = univ := by
    apply eq_univ_of_forall; intro z
    by_cases h : z.val.val ∈ f '' closedBall 0 (1 / 2)
    · right; obtain ⟨v, hv, hfv⟩ := h
      exact ⟨v, mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), hfv⟩
    · left; exact h
  let eB : ball (0 : E) 1 ≃ₜ B₀ :=
    { toFun := fun v => ⟨⟨⟨f v.val, Or.inr ⟨v.val, ball_subset_closedBall v.property, rfl⟩⟩,
        Or.inr ⟨v.val, ball_subset_closedBall v.property, rfl⟩⟩, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun z => ⟨(eD.symm ⟨z.val.val.val, image_mono ball_subset_closedBall z.property⟩).val, by
        obtain ⟨v, hv, hfv⟩ := z.property
        have heq := hinj (eD.symm ⟨z.val.val.val, image_mono ball_subset_closedBall z.property⟩).property
          (ball_subset_closedBall hv) ((heD_symm _).trans hfv.symm)
        exact heq ▸ hv⟩
      left_inv := fun v => Subtype.ext (hinj (eD.symm _).property (ball_subset_closedBall v.property) (heD_symm _))
      right_inv := fun z => Subtype.ext (Subtype.ext (Subtype.ext (heD_symm _)))
      continuous_toFun := (((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (eD.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)) }
  have : ContractibleSpace (ball (0 : E) 1) :=
    (convex_ball (0 : E) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have : SimplyConnectedSpace B₀ := eB.symm.toHomotopyEquiv.simplyConnectedSpace
  let Ann := {v : E | (1 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 1}
  let eAB : Ann ≃ₜ (A₀ ∩ B₀ : Set K₀) :=
    { toFun := fun v => ⟨eB ⟨v.val, mem_ball_zero_iff.mpr v.property.2⟩,
        fun ⟨u, hu, hfu⟩ => by
          have heq := hinj (ball_subset_closedBall (mem_ball_zero_iff.mpr v.property.2))
            (closedBall_subset_closedBall (by norm_num) hu) hfu.symm
          have h1 := v.property.1
          have h2 := mem_closedBall_zero_iff.mp hu
          rw [heq] at h1; linarith, (eB _).property⟩
      invFun := fun z => ⟨(eB.symm ⟨z.val, z.property.2⟩).val, by
        refine ⟨?_, mem_ball_zero_iff.mp (eB.symm ⟨z.val, z.property.2⟩).property⟩
        by_contra hle; push Not at hle
        exact z.property.1 ⟨_, mem_closedBall_zero_iff.mpr hle,
          congrArg (fun w : B₀ => w.val.val.val) (eB.apply_symm_apply ⟨z.val, z.property.2⟩)⟩⟩
      left_inv := fun v => Subtype.ext (congrArg (fun w : ball (0 : E) 1 => w.val)
        (eB.left_inv ⟨v.val, mem_ball_zero_iff.mpr v.property.2⟩))
      right_inv := fun z => Subtype.ext (congrArg (fun w : B₀ => w.val)
        (eB.apply_symm_apply ⟨z.val, z.property.2⟩))
      continuous_toFun := (continuous_subtype_val.comp (eB.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (eB.symm.continuous.comp (continuous_subtype_val.subtype_mk _)) }
  have : SimplyConnectedSpace (A₀ ∩ B₀ : Set K₀) := by
    have : SimplyConnectedSpace Ann := simplyConnectedSpace_annulus (by norm_num) (by norm_num)
    exact eAB.symm.toHomotopyEquiv.simplyConnectedSpace
  let iPA : C(P₀, A₀) :=
    ⟨fun a => ⟨⟨incY a.val, Or.inl ⟨a.val, a.property, rfl⟩⟩, fun ⟨v, hv, hfv⟩ =>
      hd ⟨v, mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), hfv⟩ a.val.property⟩,
      ((incY.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hnorm_pos (z : A₀) (hz : z.val.val.val ∈ f '' closedBall 0 1) : 0 < ‖(eD.symm ⟨z.val.val.val, hz⟩).val‖ := by
    by_contra hle; push Not at hle
    exact z.property ⟨_, mem_closedBall_zero_iff.mpr (le_trans hle (by norm_num)), heD_symm _⟩
  let rA_fun (z : A₀) : P₀ :=
    if hz : z.val.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨z.val.val.val, hz⟩).val
      have hvS : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (hnorm_pos z hz).ne']
      ⟨⟨f (‖v‖⁻¹ • v), hb ⟨_, hvS, rfl⟩⟩, hS_in_P₀ _ hvS⟩
    else ⟨⟨z.val.val.val, z.val.val.property.resolve_right hz⟩, hinc_mem_P₀ _ z.val.property⟩
  have hrA_on_Y (z : A₀) (hy : z.val.val.val ∈ Y) : (rA_fun z).val.val = z.val.val.val := by
    dsimp only [rA_fun]; split_ifs with hz
    · let v := (eD.symm ⟨z.val.val.val, hz⟩).val
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm _).property) with h1 | hlt
      · change f (‖v‖⁻¹ • v) = z.val.val.val; rw [h1, inv_one, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨v, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hy)
    · rfl
  have hrA_cont : Continuous rA_fun := by
    let S1 : Set A₀ := {z | z.val.val.val ∈ f '' closedBall 0 1}
    let S2 : Set A₀ := {z | z.val.val.val ∈ Y}
    have hS1 : IsClosed S1 := (hcompD.image hf).isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hS2 : IsClosed S2 := hY.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    refine continuousOn_univ.mp ((eq_univ_of_forall fun z => z.val.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hv_c : Continuous (fun z : S1 => (eD.symm ⟨z.val.val.val.val, z.property⟩).val) :=
        continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _))
      refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ((hf.comp (((continuous_norm.comp hv_c).inv₀
        fun z => (hnorm_pos z.val z.property).ne').smul hv_c)).congr fun z => by
        change f _ = (rA_fun z.val).val.val; dsimp only [rA_fun]
        split_ifs with h <;> [rfl; exact False.elim (h z.property)]))
    · rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr (continuous_induced_rng.mpr
        ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          continuous_subtype_val))).congr fun z => (hrA_on_Y z.val z.property).symm))
  let rA : C(A₀, P₀) := ⟨rA_fun, hrA_cont⟩
  have hrA_fix (a : P₀) : rA (iPA a) = a := Subtype.ext (Subtype.ext (hrA_on_Y (iPA a) a.val.property))
  let HA_fun (p : unitInterval × A₀) : A₀ :=
    if hz : p.2.val.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨p.2.val.val.val, hz⟩).val
      let c : ℝ := (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖v‖⁻¹
      have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (eD.symm _).property
      have hv_pos : 0 < ‖v‖ := hnorm_pos p.2 hz
      have ht1 : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
      have hc_nn : 0 ≤ c := add_nonneg ht1 (mul_nonneg p.1.property.1 (inv_nonneg.mpr hv_pos.le))
      have hcv_eq : c * ‖v‖ = (1 - (p.1 : ℝ)) * ‖v‖ + (p.1 : ℝ) := by dsimp [c]; field_simp
      have hcv_le : ‖c • v‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hc_nn, hcv_eq]; linarith [mul_le_mul_of_nonneg_left hv_le ht1]
      have hcv_gt : (1 / 2 : ℝ) < ‖c • v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc_nn, hcv_eq]
        have hv_gt : (1 / 2 : ℝ) < ‖v‖ := by
          by_contra hle; push Not at hle; exact p.2.property ⟨v, mem_closedBall_zero_iff.mpr hle, heD_symm _⟩
        rcases eq_or_lt_of_le ht1 with h1 | h1pos
        · have : (p.1 : ℝ) = 1 := by linarith
          rw [← h1, zero_mul, zero_add, this]; norm_num
        · linarith [mul_lt_mul_of_pos_left hv_gt h1pos, p.1.property.1]
      ⟨⟨⟨f (c • v), Or.inr ⟨c • v, mem_closedBall_zero_iff.mpr hcv_le, rfl⟩⟩,
        Or.inr ⟨c • v, mem_closedBall_zero_iff.mpr hcv_le, rfl⟩⟩,
        fun ⟨u, hu, hfu⟩ => by
          have heq := hinj (mem_closedBall_zero_iff.mpr hcv_le) (closedBall_subset_closedBall (by norm_num) hu) hfu.symm
          have h2 := mem_closedBall_zero_iff.mp hu; rw [← heq] at h2; linarith⟩
    else p.2
  have hHA_on_Y (t : unitInterval) (z : A₀) (hy : z.val.val.val ∈ Y) : HA_fun (t, z) = z := by
    dsimp only [HA_fun]; split_ifs with hz
    · let v := (eD.symm ⟨z.val.val.val, hz⟩).val
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm _).property) with h1 | hlt
      · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
        change f (((1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹) • v) = z.val.val.val
        rw [h1, inv_one, mul_one, sub_add_cancel, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨v, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hy)
    · rfl
  have hHA_zero (z : A₀) : HA_fun (0, z) = z := by
    dsimp only [HA_fun]; split_ifs with hz
    · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      change f (((1 - (0 : ℝ)) + (0 : ℝ) * _) • _) = z.val.val.val
      simp only [sub_zero, zero_mul, add_zero, one_smul]; exact heD_symm _
    · rfl
  have hHA_one (z : A₀) : HA_fun (1, z) = iPA (rA z) := by
    dsimp only [HA_fun]; split_ifs with hz
    · refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
      change f (((1 - (1 : ℝ)) + (1 : ℝ) * _) • _) = (rA_fun z).val.val
      simp only [sub_self, one_mul, zero_add, rA_fun, dite_eq_left hz]
    · exact Subtype.ext (Subtype.ext (Subtype.ext (hrA_on_Y z (z.val.val.property.resolve_right hz)).symm))
  have hHA_cont : Continuous HA_fun := by
    let S1 : Set (unitInterval × A₀) := {p | p.2.val.val.val ∈ f '' closedBall 0 1}
    let S2 : Set (unitInterval × A₀) := {p | p.2.val.val.val ∈ Y}
    have hS1 : IsClosed S1 := (hcompD.image hf).isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    have hS2 : IsClosed S2 := hY.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.val.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr fun p hp => hHA_on_Y p.1 p.2 hp) hS1 hS2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hv_c : Continuous (fun p : S1 => (eD.symm ⟨p.val.2.val.val.val, p.property⟩).val) :=
      continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))).subtype_mk _))
    have ht_c : Continuous (fun p : S1 => (p.val.1 : ℝ)) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hcv_c := (((continuous_const (y := (1 : ℝ))).sub ht_c).add (ht_c.mul ((continuous_norm.comp hv_c).inv₀ fun p => (hnorm_pos p.val.2 p.property).ne'))).smul hv_c
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_induced_rng.mpr ((hf.comp hcv_c).congr fun p => ?_)))
    change f _ = (HA_fun p.val).val.val.val; dsimp only [HA_fun]
    split_ifs with h <;> [rfl; exact False.elim (h p.property)]
  have : PathConnectedSpace A₀ := by
    refine ⟨⟨iPA ⟨y₀, mem_connectedComponent⟩⟩, fun a b => ?_⟩
    have hjoin (z : A₀) : Joined z (iPA (rA z)) :=
      ⟨⟨⟨fun t => HA_fun (t, z), hHA_cont.comp (continuous_id.prodMk continuous_const)⟩, hHA_zero z, hHA_one z⟩⟩
    exact (hjoin a).trans (((PathConnectedSpace.joined (rA a) (rA b)).map iPA.continuous).trans (hjoin b).symm)
  let z₀ : K₀ := (eAB ⟨(3 / 4 : ℝ) • w₀.val, by
    change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • w₀.val‖ ∧ ‖(3 / 4 : ℝ) • w₀.val‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mem_sphere_zero_iff_norm.mp w₀.property, mul_one]; norm_num⟩).val
  have hz₀ : z₀ ∈ A₀ ∩ B₀ := (eAB _).property
  intro x y γ
  by_cases hx : x ∈ P₀
  · have hγK₀ : ∀ t, γ t ∈ K₀ := clopen_continuous_mem hK₀_clopen γ.continuous
      (by rw [γ.source]; exact Or.inl ⟨x, hx, rfl⟩)
    have hy : y ∈ P₀ := hinc_mem_P₀ y (γ.target ▸ hγK₀ 1)
    let jA := singularSubspaceInclusion A₀
    let γK₀ : Path (jA (iPA ⟨x, hx⟩)) (jA (iPA ⟨y, hy⟩)) :=
      ⟨⟨fun t => ⟨γ t, hγK₀ t⟩, γ.continuous.subtype_mk hγK₀⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
    obtain ⟨α⟩ := PathConnectedSpace.joined (⟨x, hx⟩ : P₀) ⟨y, hy⟩
    have hsurj := (pi1_open_left_bijective A₀ B₀ hA₀_open hB₀_open hAB_cover z₀ hz₀ (iPA ⟨x, hx⟩)).2
    obtain ⟨δA, hδA⟩ := homotopy_of_pi1_surj jA (α.map iPA.continuous) hsurj γK₀
    let δP : Path (⟨x, hx⟩ : P₀) ⟨y, hy⟩ := (δA.map rA.continuous).cast (hrA_fix _).symm (hrA_fix _).symm
    let Hhom : Path.Homotopy δA (δP.map iPA.continuous) :=
      { toFun := fun p => HA_fun (p.1, δA p.2)
        continuous_toFun := hHA_cont.comp (continuous_fst.prodMk (δA.continuous.comp continuous_snd))
        map_zero_left := fun t => hHA_zero (δA t)
        map_one_left := fun t => hHA_one (δA t)
        prop' := fun t u hu => by
          rcases hu with rfl | rfl
          · exact hHA_on_Y t (δA 0) (by rw [δA.source]; exact x.property)
          · exact hHA_on_Y t (δA 1) (by rw [δA.target]; exact y.property) }
    have hδP_hom_A : Path.Homotopic (δP.map iPA.continuous) δA := ⟨Hhom.symm⟩
    exact ⟨δP.map continuous_subtype_val, ((hδP_hom_A.map jA).trans hδA).map ⟨Subtype.val, continuous_subtype_val⟩⟩
  · have hγK₁ : ∀ t, γ t ∈ K₀ᶜ := clopen_continuous_mem hK₀_clopen.compl γ.continuous (by rw [γ.source, hK₀_compl]; exact ⟨x, hx, rfl⟩)
    have hγY : ∀ t, (γ t).val ∈ Y := fun t => by have ht := hγK₁ t; rw [hK₀_compl] at ht; rcases ht with ⟨u, -, hu⟩; exact hu ▸ u.property
    exact ⟨⟨⟨fun t => ⟨(γ t).val, hγY t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : K => w.val) γ.source), Subtype.ext (congrArg (fun w : K => w.val) γ.target)⟩, Path.Homotopic.refl _⟩

end Poincare4D.H1.Handle.I4C
