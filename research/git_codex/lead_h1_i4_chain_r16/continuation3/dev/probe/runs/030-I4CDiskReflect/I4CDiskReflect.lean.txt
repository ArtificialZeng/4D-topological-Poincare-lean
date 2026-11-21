import I4CSphereCD
/-! Disk-attachment `π₀` and path-homotopy reflection without global connectedness (`I4CDiskReflect`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [SimplyConnectedSpace (sphere (0 : E) 1)] [TopologicalSpace Z] [T2Space Z]

/-- Attaching a disk along a simply connected boundary sphere (`S²` or `S³`) to a closed locally
path-connected space `Y`: bijection on `π₀` and faithful path homotopy, with NO global connectedness
hypothesis on `Y`. -/
theorem diskAttachment_reflects {Y : Set Z} (hY : IsClosed Y) [LocallyPathConnectedSpace Y]
    (f : E → Z) (hf : Continuous f) (hi : InjOn f (closedBall 0 1))
    (hb : f '' sphere 0 1 ⊆ Y) (hd : f '' ball 0 1 ⊆ Yᶜ) :
    let K := Y ∪ f '' closedBall 0 1
    let incY : C(Y, K) := ⟨fun y => ⟨y.val, Or.inl y.property⟩, continuous_subtype_val.subtype_mk _⟩
    (∀ z : K, ∃ y : Y, Joined (incY y) z) ∧
    (∀ x y : Y, Joined (incY x) (incY y) → Joined x y) ∧
    (∀ x y : Y, ∀ p q : Path x y,
      Path.Homotopic (p.map incY.continuous) (q.map incY.continuous) → Path.Homotopic p q) := by
  classical
  intro K incY
  let w₀ : sphere (0 : E) 1 := Classical.choice inferInstance
  let y₀ : Y := ⟨f w₀.val, hb ⟨w₀.val, w₀.property, rfl⟩⟩
  let P₀ : Set Y := connectedComponent y₀
  have hP₀_clopen : IsClopen P₀ := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let : LocallyPathConnectedSpace P₀ := hP₀_clopen.isOpen.locallyPathConnectedSpace
  let : ConnectedSpace P₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : PathConnectedSpace P₀ := PathConnectedSpace.of_locallyPathConnectedSpace
  have hS_in_P₀ : ∀ (w : E) (hw : w ∈ sphere (0 : E) 1), (⟨f w, hb ⟨w, hw, rfl⟩⟩ : Y) ∈ P₀ := fun w hw => by
    let gS : C(sphere (0 : E) 1, Y) :=
      ⟨fun u => ⟨f u.val, hb ⟨u.val, u.property, rfl⟩⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
    exact pathComponent_subset_component y₀ ((PathConnectedSpace.joined w₀ ⟨w, hw⟩).map gS.continuous)
  have hcompD : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  let : CompactSpace (closedBall (0 : E) 1) := isCompact_iff_compactSpace.mp hcompD
  let fD : closedBall (0 : E) 1 → (f '' closedBall 0 1 : Set Z) :=
    fun v => ⟨f v.val, mem_image_of_mem f v.property⟩
  have hfD_bij : Bijective fD :=
    ⟨fun u v h => Subtype.ext (hi u.property v.property (congrArg Subtype.val h)),
      fun ⟨_, v, hv, hfv⟩ => ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩
  let eD : closedBall (0 : E) 1 ≃ₜ (f '' closedBall 0 1 : Set Z) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fD hfD_bij)
      ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set Z)) : f (eD.symm z).val = z.val :=
    congrArg Subtype.val (eD.apply_symm_apply z)
  let K₀ : Set K := {z : K | z.val ∈ (Subtype.val '' P₀) ∪ f '' closedBall 0 1}
  have hK₀_closed : IsClosed K₀ :=
    ((hY.isClosedMap_subtype_val _ isClosed_connectedComponent).union
      (hcompD.image hf).isClosed).preimage continuous_subtype_val
  have hK₀_compl : K₀ᶜ = {z : K | z.val ∈ Subtype.val '' P₀ᶜ} := by
    ext z; constructor
    · intro hz
      rcases z.property with hzY | hzD
      · refine ⟨⟨z.val, hzY⟩, fun h => hz (Or.inl ⟨_, h, rfl⟩), rfl⟩
      · exact False.elim (hz (Or.inr hzD))
    · rintro ⟨y, hy, hzy⟩ (⟨u, hu, huy⟩ | ⟨v, hv, hfv⟩)
      · exact hy (Subtype.ext (huy.trans hzy.symm) ▸ hu)
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
        · have heq : (⟨f v, hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩⟩ : Y) = y := Subtype.ext (hfv.trans hzy.symm)
          exact hy (heq ▸ hS_in_P₀ v (mem_sphere_zero_iff_norm.mpr h1))
        · exact hd ⟨v, mem_ball_zero_iff.mpr hlt, hfv.trans hzy.symm⟩ y.property
  have hK₀_clopen : IsClopen K₀ := ⟨hK₀_closed, isClosed_compl_iff.mp (by
    rw [hK₀_compl]
    exact (hY.isClosedMap_subtype_val _ isOpen_connectedComponent.isClosed_compl).preimage continuous_subtype_val)⟩
  have hinc_mem_P₀ (y : Y) (hy : incY y ∈ K₀) : y ∈ P₀ := by
    by_contra hny; exact (hK₀_compl.symm.subset ⟨y, hny, rfl⟩ : incY y ∈ K₀ᶜ) hy
  let A₀ : Set K₀ := {z : K₀ | z.val.val ∉ f '' closedBall 0 (1 / 2 : ℝ)}
  let B₀ : Set K₀ := {z : K₀ | z.val.val ∈ f '' ball 0 1}
  have hA₀_open : IsOpen A₀ :=
    ((isCompact_closedBall (0 : E) (1 / 2 : ℝ)).image hf).isClosed.isOpen_compl.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hB₀_compl : B₀ᶜ = {z : K₀ | z.val.val ∈ Y} := by
    ext z; constructor
    · intro hz; rcases z.val.property with h | ⟨v, hv, hfv⟩
      · exact h
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
        · change z.val.val ∈ Y; rw [← hfv]; exact hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩
        · exact False.elim (hz ⟨v, mem_ball_zero_iff.mpr hlt, hfv⟩)
    · rintro hzY ⟨v, hv, hfv⟩; exact hd ⟨v, hv, hfv⟩ hzY
  have hB₀_open : IsOpen B₀ := isClosed_compl_iff.mp (by
    rw [hB₀_compl]; exact hY.preimage (continuous_subtype_val.comp continuous_subtype_val))
  have hAB_cover : A₀ ∪ B₀ = univ := eq_univ_of_forall fun z => by
    by_cases h : z.val.val ∈ f '' closedBall 0 (1 / 2 : ℝ)
    · rcases h with ⟨v, hv, hfv⟩
      exact Or.inr ⟨v, mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), hfv⟩
    · exact Or.inl h
  have hf_mem_K₀ (v : E) (hv : v ∈ closedBall 0 1) : (⟨f v, Or.inr ⟨v, hv, rfl⟩⟩ : K) ∈ K₀ :=
    Or.inr ⟨v, hv, rfl⟩
  let eB : ball (0 : E) 1 ≃ₜ B₀ :=
    { toFun := fun v => ⟨⟨⟨f v.val, Or.inr ⟨v.val, ball_subset_closedBall v.property, rfl⟩⟩,
        hf_mem_K₀ v.val (ball_subset_closedBall v.property)⟩, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun z => ⟨(eD.symm ⟨z.val.val.val, image_mono ball_subset_closedBall z.property⟩).val, by
        obtain ⟨v, hv, hfv⟩ := z.property
        have heq := hi (eD.symm ⟨z.val.val.val, image_mono ball_subset_closedBall z.property⟩).property
          (ball_subset_closedBall hv) ((heD_symm ⟨z.val.val.val, image_mono ball_subset_closedBall z.property⟩).trans hfv.symm)
        rwa [heq]⟩
      left_inv := fun v => Subtype.ext (hi (eD.symm _).property (ball_subset_closedBall v.property) (heD_symm _))
      right_inv := fun z => Subtype.ext (Subtype.ext (Subtype.ext (heD_symm _)))
      continuous_toFun := (((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have h0 : Continuous (fun z : B₀ => z.val.val.val) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
        exact (continuous_subtype_val.comp (eD.symm.continuous.comp (h0.subtype_mk _))).subtype_mk _ }
  let : ContractibleSpace (ball (0 : E) 1) := (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have : SimplyConnectedSpace B₀ := eB.symm.toHomotopyEquiv.simplyConnectedSpace
  let Shell := {v : E | (1 / 2 : ℝ) < ‖v‖ ∧ ‖v‖ < 1}
  let eAB : Shell ≃ₜ (↑(A₀ ∩ B₀) : Type) :=
    { toFun := fun v => ⟨⟨⟨f v.val, Or.inr ⟨v.val, mem_closedBall_zero_iff.mpr v.property.2.le, rfl⟩⟩,
        hf_mem_K₀ v.val (mem_closedBall_zero_iff.mpr v.property.2.le)⟩,
        fun ⟨u, hu, hfu⟩ => by
          have heq := hi (mem_closedBall_zero_iff.mpr (le_trans (mem_closedBall_zero_iff.mp hu) (by norm_num)))
            (mem_closedBall_zero_iff.mpr v.property.2.le) hfu
          rw [heq] at hu
          linarith [mem_closedBall_zero_iff.mp hu, v.property.1],
        ⟨v.val, mem_ball_zero_iff.mpr v.property.2, rfl⟩⟩
      invFun := fun z => ⟨(eB.symm ⟨z.val, z.property.2⟩).val, by
        have hv := (eB.symm ⟨z.val, z.property.2⟩).property
        refine ⟨lt_of_not_ge fun hle => z.property.1 ⟨_, mem_closedBall_zero_iff.mpr hle, ?_⟩,
          mem_ball_zero_iff.mp hv⟩
        exact congrArg (fun w : B₀ => w.val.val.val) (eB.apply_symm_apply ⟨z.val, z.property.2⟩)⟩
      left_inv := fun v => Subtype.ext (congrArg (fun w : ball (0 : E) 1 => w.val)
        (eB.left_inv ⟨v.val, mem_ball_zero_iff.mpr v.property.2⟩))
      right_inv := fun z => Subtype.ext (congrArg (fun w : B₀ => w.val)
        (eB.apply_symm_apply ⟨z.val, z.property.2⟩))
      continuous_toFun := (((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun z : (↑(A₀ ∩ B₀) : Type) => (⟨z.val, z.property.2⟩ : B₀)) := continuous_induced_rng.mpr continuous_subtype_val
        have h2 : Continuous (fun z : (↑(A₀ ∩ B₀) : Type) => (eB.symm (⟨z.val, z.property.2⟩ : B₀)).val) := continuous_subtype_val.comp (eB.symm.continuous.comp h1)
        exact continuous_induced_rng.mpr h2 }
  have : SimplyConnectedSpace Shell := simplyConnectedSpace_annulus (by norm_num) (by norm_num)
  have : SimplyConnectedSpace (↑(A₀ ∩ B₀) : Type) := eAB.symm.toHomotopyEquiv.simplyConnectedSpace
  have hnorm_pos (z : A₀) (hz : z.val.val.val ∈ f '' closedBall 0 1) :
      (1 / 2 : ℝ) < ‖(eD.symm ⟨z.val.val.val, hz⟩).val‖ :=
    lt_of_not_ge fun hle => z.property ⟨_, mem_closedBall_zero_iff.mpr hle, heD_symm _⟩
  let rA_fun (z : A₀) : P₀ :=
    if hz : z.val.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨z.val.val.val, hz⟩).val
      have hpos : 0 < ‖v‖ := lt_trans (by norm_num) (hnorm_pos z hz)
      have hvS : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']
      ⟨⟨f (‖v‖⁻¹ • v), hb ⟨_, hvS, rfl⟩⟩, hS_in_P₀ _ hvS⟩
    else
      have hY0 : z.val.val.val ∈ Subtype.val '' P₀ := z.val.property.resolve_right hz
      ⟨⟨z.val.val.val, by rcases hY0 with ⟨u, -, hzu⟩; exact hzu ▸ u.property⟩, by
        rcases hY0 with ⟨u, hu, hzu⟩
        have heq : u = ⟨z.val.val.val, hzu ▸ u.property⟩ := Subtype.ext hzu
        exact heq ▸ hu⟩
  have hrA_on_Y (z : A₀) (hzY : z.val.val.val ∈ Y) : (rA_fun z).val.val = z.val.val.val := by
    dsimp only [rA_fun]; split_ifs with hz
    · have hv := (eD.symm ⟨z.val.val.val, hz⟩).property
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
      · change f (‖(eD.symm ⟨z.val.val.val, hz⟩).val‖⁻¹ • (eD.symm ⟨z.val.val.val, hz⟩).val) = z.val.val.val
        rw [h1, inv_one, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hzY)
    · rfl
  have hrA_cont : Continuous rA_fun := by
    let S1 : Set A₀ := {z | z.val.val.val ∈ f '' closedBall 0 1}
    let S2 : Set A₀ := {z | z.val.val.val ∈ Y}
    have hS1 : IsClosed S1 := (hcompD.image hf).isClosed.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    have hS2 : IsClosed S2 := hY.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    refine continuousOn_univ.mp ((eq_univ_of_forall fun z => z.val.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ hS1 hS2)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hvc : Continuous (fun z : S1 => (eD.symm ⟨z.val.val.val.val, z.property⟩).val) :=
        continuous_subtype_val.comp (eD.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _))
      have hne : ∀ z : S1, ‖(eD.symm ⟨z.val.val.val.val, z.property⟩).val‖ ≠ 0 :=
        fun z => (lt_trans (by norm_num) (hnorm_pos z.val z.property)).ne'
      refine continuous_induced_rng.mpr (continuous_induced_rng.mpr
        ((hf.comp (((continuous_norm.comp hvc).inv₀ hne).smul hvc)).congr fun z => ?_))
      change f _ = (rA_fun z.val).val.val
      dsimp only [rA_fun]; rw [dite_eq_left (show z.val.val.val.val ∈ f '' closedBall 0 1 from z.property)]; rfl
    · rw [continuousOn_iff_continuous_domRestrict]
      have hc : Continuous (fun z : S2 => z.val.val.val.val) :=
        continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_subtype_val))
      have hmemP : ∀ z : S2, (⟨z.val.val.val.val, z.property⟩ : Y) ∈ P₀ := fun z =>
        hinc_mem_P₀ ⟨z.val.val.val.val, z.property⟩ z.val.val.property
      refine ((hc.subtype_mk _).subtype_mk hmemP).congr fun z => ?_
      exact Subtype.ext (Subtype.ext (hrA_on_Y z.val z.property).symm)
  let rA : C(A₀, P₀) := ⟨rA_fun, hrA_cont⟩
  let iPA : C(P₀, A₀) := ⟨fun y => ⟨⟨incY y.val, Or.inl ⟨y.val, y.property, rfl⟩⟩, fun ⟨v, hv, hfv⟩ =>
    hd ⟨v, mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hv) (by norm_num)), hfv⟩ y.val.property⟩,
    (((incY.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _)⟩
  have hrA_fix (y : P₀) : rA (iPA y) = y := Subtype.ext (Subtype.ext (hrA_on_Y (iPA y) y.val.property))
  have hA₀_conn : PathConnectedSpace A₀ := by
    refine ⟨⟨iPA ⟨y₀, mem_connectedComponent⟩⟩, fun a b => ?_⟩
    have hjoin_r (z : A₀) : Joined z (iPA (rA z)) := by
      by_cases hz : z.val.val.val ∈ f '' closedBall 0 1
      · let v := (eD.symm ⟨z.val.val.val, hz⟩).val
        have hnv : (1 / 2 : ℝ) < ‖v‖ := hnorm_pos z hz
        have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (eD.symm ⟨z.val.val.val, hz⟩).property
        have hpos : 0 < ‖v‖ := lt_trans (by norm_num) hnv
        let c (t : unitInterval) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹
        have hc_norm (t : unitInterval) : ‖c t • v‖ = (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) := by
          have hc0 : 0 ≤ c t := add_nonneg (sub_nonneg.mpr t.property.2)
            (mul_nonneg t.property.1 (inv_nonneg.mpr hpos.le))
          rw [norm_smul, Real.norm_of_nonneg hc0, add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        have hmem_cb (t : unitInterval) : c t • v ∈ closedBall 0 1 := by
          rw [mem_closedBall_zero_iff, hc_norm]; nlinarith [t.property.1, t.property.2]
        have hgt_half (t : unitInterval) : (1 / 2 : ℝ) < ‖c t • v‖ := by
          rw [hc_norm]; nlinarith [t.property.1, t.property.2]
        refine ⟨⟨⟨fun t => ⟨⟨⟨f (c t • v), Or.inr ⟨_, hmem_cb t, rfl⟩⟩, hf_mem_K₀ _ (hmem_cb t)⟩,
          fun ⟨u, hu, hfu⟩ => by
            have heq := hi (mem_closedBall_zero_iff.mpr (le_trans (mem_closedBall_zero_iff.mp hu) (by norm_num)))
              (hmem_cb t) hfu
            rw [heq] at hu
            linarith [mem_closedBall_zero_iff.mp hu, hgt_half t]⟩, ?_⟩, ?_, ?_⟩⟩
        · have hcc : Continuous c := (continuous_const.sub continuous_subtype_val).add
            (continuous_subtype_val.mul continuous_const)
          exact (((hf.comp (hcc.smul continuous_const)).subtype_mk _).subtype_mk _).subtype_mk _
        · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          change f (((1 - (0 : ℝ)) + (0 : ℝ) * ‖v‖⁻¹) • v) = z.val.val.val
          simp only [sub_zero, zero_mul, add_zero, one_smul]; exact heD_symm _
        · apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          change f (((1 - (1 : ℝ)) + (1 : ℝ) * ‖v‖⁻¹) • v) = (rA_fun z).val.val
          simp only [sub_self, one_mul, zero_add, rA_fun, dite_eq_left hz]; rfl
      · have heq : iPA (rA z) = z := Subtype.ext (Subtype.ext (Subtype.ext
          (hrA_on_Y z (z.val.val.property.resolve_right hz))))
        rw [heq]
    exact (hjoin_r a).trans (((PathConnectedSpace.joined (rA a) (rA b)).map iPA.continuous).trans (hjoin_r b).symm)
  let z₀ : K₀ := (eAB ⟨(3 / 4 : ℝ) • w₀.val, by
    have hnw : ‖w₀.val‖ = 1 := mem_sphere_zero_iff_norm.mp w₀.property
    change (1 / 2 : ℝ) < ‖(3 / 4 : ℝ) • w₀.val‖ ∧ ‖(3 / 4 : ℝ) • w₀.val‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnw, mul_one]; norm_num⟩).val
  have hz₀ : z₀ ∈ A₀ ∩ B₀ := (eAB _).property
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rcases z.property with h | ⟨v, hv, hfv⟩
    · exact ⟨⟨z.val, h⟩, Joined.refl _⟩
    · let seg (t : unitInterval) : E := (1 - (t : ℝ)) • w₀.val + (t : ℝ) • v
      have hseg (t : unitInterval) : seg t ∈ closedBall (0 : E) 1 :=
        convex_closedBall (0 : E) 1 (sphere_subset_closedBall w₀.property) hv
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      refine ⟨y₀, ⟨⟨⟨fun t => ⟨f (seg t), Or.inr ⟨seg t, hseg t, rfl⟩⟩,
        (hf.comp hseg_cont).subtype_mk _⟩, Subtype.ext (by simp [seg, incY, y₀]),
        Subtype.ext (by simp [seg, hfv])⟩⟩⟩
  · intro x y ⟨p⟩
    by_cases hx : x ∈ P₀
    · have hpK₀ : ∀ t, p t ∈ K₀ := clopen_continuous_mem hK₀_clopen p.continuous
        (by rw [p.source]; exact Or.inl ⟨x, hx, rfl⟩)
      have hy : y ∈ P₀ := hinc_mem_P₀ y (p.target ▸ hpK₀ 1)
      exact (PathConnectedSpace.joined (⟨x, hx⟩ : P₀) ⟨y, hy⟩).map continuous_subtype_val
    · have hpK₁ : ∀ t, p t ∈ K₀ᶜ := clopen_continuous_mem hK₀_clopen.compl p.continuous
        (by rw [p.source, hK₀_compl]; exact ⟨x, hx, rfl⟩)
      have hpY : ∀ t, (p t).val ∈ Y := fun t => by
        have ht := hpK₁ t; rw [hK₀_compl] at ht; rcases ht with ⟨u, -, hu⟩; exact hu ▸ u.property
      exact ⟨⟨⟨fun t => ⟨(p t).val, hpY t⟩, (continuous_subtype_val.comp p.continuous).subtype_mk _⟩,
        Subtype.ext (congrArg (fun w : K => w.val) p.source),
        Subtype.ext (congrArg (fun w : K => w.val) p.target)⟩⟩
  · intro x y p q ⟨H⟩
    by_cases hx : x ∈ P₀
    · have hH_K₀ : ∀ w, H w ∈ K₀ := clopen_continuous_mem hK₀_clopen H.continuous (t₀ := (0, 0))
        (by rw [H.apply_zero 0]; exact Or.inl ⟨x, hx, by simp [incY]⟩)
      have hy : y ∈ P₀ := hinc_mem_P₀ y (by simpa [H.apply_zero 1] using hH_K₀ (0, 1))
      have hpP : ∀ t, p t ∈ P₀ := fun t => hinc_mem_P₀ (p t) (by simpa [H.apply_zero t] using hH_K₀ (0, t))
      have hqP : ∀ t, q t ∈ P₀ := fun t => hinc_mem_P₀ (q t) (by simpa [H.apply_one t] using hH_K₀ (1, t))
      let pP : Path (⟨x, hx⟩ : P₀) ⟨y, hy⟩ :=
        ⟨⟨fun t => ⟨p t, hpP t⟩, p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩
      let qP : Path (⟨x, hx⟩ : P₀) ⟨y, hy⟩ :=
        ⟨⟨fun t => ⟨q t, hqP t⟩, q.continuous.subtype_mk _⟩, Subtype.ext q.source, Subtype.ext q.target⟩
      let jA := singularSubspaceInclusion A₀
      have hHK₀ : Path.Homotopic ((pP.map iPA.continuous).map jA.continuous)
          ((qP.map iPA.continuous).map jA.continuous) :=
        ⟨{ toFun := fun w => ⟨H w, hH_K₀ w⟩
           continuous_toFun := H.continuous.subtype_mk hH_K₀
           map_zero_left := fun t => Subtype.ext (H.apply_zero t)
           map_one_left := fun t => Subtype.ext (H.apply_one t)
           prop' := fun t u hu => Subtype.ext (H.eq_fst t hu) }⟩
      have hinj := (pi1_open_left_bijective A₀ B₀ hA₀_open hB₀_open hAB_cover z₀ hz₀ (iPA ⟨x, hx⟩)).1
      have hA_hom := homotopy_reflected_of_pi1_injective jA (pP.map iPA.continuous) (qP.map iPA.continuous) hinj hHK₀
      have hP_hom := (hA_hom.map rA).pathCast (hrA_fix ⟨x, hx⟩).symm (hrA_fix ⟨y, hy⟩).symm
      have hp_eq : ((pP.map iPA.continuous).map rA.continuous).cast (hrA_fix _).symm (hrA_fix _).symm = pP :=
        Path.ext (funext fun t => hrA_fix (pP t))
      have hq_eq : ((qP.map iPA.continuous).map rA.continuous).cast (hrA_fix _).symm (hrA_fix _).symm = qP :=
        Path.ext (funext fun t => hrA_fix (qP t))
      rw [hp_eq, hq_eq] at hP_hom
      exact hP_hom.map ⟨Subtype.val, continuous_subtype_val⟩
    · have hH_K₁ : ∀ w, H w ∈ K₀ᶜ := clopen_continuous_mem hK₀_clopen.compl H.continuous (t₀ := (0, 0))
        (by rw [H.apply_zero 0, hK₀_compl]; exact ⟨x, hx, by simp [incY]⟩)
      have hHY : ∀ w, (H w).val ∈ Y := fun w => by
        have hw := hH_K₁ w; rw [hK₀_compl] at hw; rcases hw with ⟨u, -, hu⟩; exact hu ▸ u.property
      exact ⟨{ toFun := fun w => ⟨(H w).val, hHY w⟩
               continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
               map_zero_left := fun t => Subtype.ext (congrArg (fun z : K => z.val) (H.apply_zero t))
               map_one_left := fun t => Subtype.ext (congrArg (fun z : K => z.val) (H.apply_one t))
               prop' := fun t u hu => Subtype.ext (congrArg (fun z : K => z.val) (H.eq_fst t hu)) }⟩

end Poincare4D.H1.Handle.I4C
