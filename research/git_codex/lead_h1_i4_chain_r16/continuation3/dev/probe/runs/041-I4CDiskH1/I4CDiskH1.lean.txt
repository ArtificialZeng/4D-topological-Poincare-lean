import I4CBridge
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import H1HandleTargetR2

/-!
# Relative `H₁` vanishing for a single 2-disk attachment and deformation retracts (`I4CDiskH1`)

Self-contained homology lemmas (zero `I5X` imports):
- `SetRetract`, `setRetract_union_closed`, `relativeSubsingleton_of_setRetract`
- `relativeH1_of_contractible_connected_base`, `puncturedBall2_relativeH1`
- `diskAttachment_relativeH1`: `Subsingleton (H₁(M ∪ f(D²), M; ℤ))` for a closed `M` and embedded 2-disk `f`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle DifferentialGeometry.Topology

/-- Relative strong deformation retraction of `T` onto `K`. -/
def SetRetract {Z : Type} [TopologicalSpace Z] (T K : Set Z) : Prop :=
  ∃ (_hK : K ⊆ T) (H : C(unitInterval × T, T)),
    (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x)).val ∈ K) ∧
    (∀ t x, x.val ∈ K → H (t, x) = x)

theorem setRetract_union_closed {Z : Type} [TopologicalSpace Z] {T K S : Set Z}
    (hT : IsClosed T) (hS : IsClosed S) (hinter : T ∩ S ⊆ K)
    (h : SetRetract T K) : SetRetract (T ∪ S) (K ∪ S) := by
  classical
  let Y := T ∪ S
  obtain ⟨hK, H, hzero, hone, hfix⟩ := h
  let j : C(T, Y) := ⟨fun z => ⟨z.val, Or.inl z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let Zt : Set (unitInterval × Y) := {z | z.2.val ∈ T}
  let Zs : Set (unitInterval × Y) := {z | z.2.val ∈ S}
  have ht : IsClosed Zt := hT.preimage (continuous_subtype_val.comp continuous_snd)
  have hs : IsClosed Zs := hS.preimage (continuous_subtype_val.comp continuous_snd)
  let F : unitInterval × Y → Y := fun z =>
    if h : z.2.val ∈ T then j (H (z.1, ⟨z.2.val, h⟩)) else z.2
  have hFt (z : unitInterval × Y) (hz : z.2.val ∈ T) : F z = j (H (z.1, ⟨z.2.val, hz⟩)) := dite_eq_left hz
  have hFs (z : unitInterval × Y) (hz : z.2.val ∈ S) : F z = z.2 := by
    dsimp only [F]; split_ifs with hy
    · rw [hfix z.1 ⟨z.2.val, hy⟩ (hinter ⟨hy, hz⟩)]; rfl
    · rfl
  have hFtc : ContinuousOn F Zt := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hmap : Continuous (fun z : Zt => (z.val.1, (⟨z.val.2.val, z.property⟩ : T))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    exact (j.continuous.comp (H.continuous.comp hmap)).congr fun z => (hFt z.val z.property).symm
  have hFc : Continuous F :=
    continuousOn_univ.mp ((eq_univ_of_forall fun z => z.2.property : Zt ∪ Zs = univ) ▸
      hFtc.union_of_isClosed (continuous_snd.continuousOn.congr hFs) ht hs)
  refine ⟨union_subset_union_left S hK, ⟨F, hFc⟩, ?_, ?_, ?_⟩
  · intro y; rcases y.property with hy | hy
    · change F (0, y) = y; rw [hFt _ hy, hzero]; rfl
    · exact hFs _ hy
  · intro y; rcases y.property with hy | hy
    · change (F (1, y)).val ∈ K ∪ S; rw [hFt _ hy]; exact Or.inl (hone ⟨y.val, hy⟩)
    · change (F (1, y)).val ∈ K ∪ S; rw [hFs _ hy]; exact Or.inr hy
  · rintro t y (hy | hy)
    · change F (t, y) = y; rw [hFt _ (hK hy), hfix t ⟨y.val, hK hy⟩ hy]; rfl
    · exact hFs _ hy

theorem relativeSubsingleton_of_setRetract {Z : Type} [TopologicalSpace Z] {T K A : Set Z}
    (h : SetRetract T K) (hA : A ⊆ K) (k : ℕ)
    (hrel : Subsingleton (integralRelativeHomology k ({z : K | z.val ∈ A} : Set K))) :
    Subsingleton (integralRelativeHomology k ({z : T | z.val ∈ A} : Set T)) := by
  obtain ⟨hK, H, h0, h1, hfix⟩ := h
  let f : C(K, T) := ⟨fun z => ⟨z.val, hK z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(T, K) := ⟨fun t => ⟨(H (1, t)).val, h1 t⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr : r.comp f = ContinuousMap.id K := ContinuousMap.ext fun x =>
    Subtype.ext (congrArg (fun z : T => z.val) (hfix 1 (f x) x.property))
  let HH : ContinuousMap.Homotopy (ContinuousMap.id T) (f.comp r) :=
    { toFun := H, continuous_toFun := H.continuous, map_zero_left := h0, map_one_left := fun _ => rfl }
  let e : K ≃ₕ T := ⟨f, r, by rw [hr], ⟨HH.symm⟩⟩
  let a : Set K := {z | z.val ∈ A}
  let b : Set T := {z | z.val ∈ A}
  let e' : a ≃ₜ b :=
    { toFun := fun u => ⟨f u.val, u.property⟩
      invFun := fun v => ⟨⟨v.val.val, hA v.property⟩, v.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have : Subsingleton (integralRelativeHomology k a) := hrel
  exact (integralRelativeHomologyMap_bijective_of_homotopyEquiv f (A := a) (B := b) (fun _ hz => hz)
    ⟨e, rfl⟩ ⟨e'.toHomotopyEquiv, rfl⟩ k).2.subsingleton

theorem relativeH1_of_contractible_connected_base (Z : Type) [TopologicalSpace Z]
    [ContractibleSpace Z] (A : Set Z) [PathConnectedSpace A] :
    Subsingleton (integralRelativeHomology 1 A) := by
  let i := singularSubspaceInclusion A
  have hinj : Injective (integralSingularHomologyMap 0 i) :=
    (integralSingularHomologyZeroMapEquiv i).injective
  have hZ := integralSingularHomology_subsingleton_of_contractible 1 (by decide) Z
  have hz (x : integralRelativeHomology 1 A) : x = 0 := by
    have hδ : integralRelativeConnecting 0 A x = 0 := by
      apply hinj; rw [map_zero]; exact (integralRelative_exact_subspace 0 A _).mpr ⟨x, rfl⟩
    obtain ⟨a, h⟩ := (integralRelative_exact_relative 0 A x).mp hδ
    rw [hZ.allEq a 0, map_zero] at h; exact h.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem puncturedBall2_relativeH1 :
    Subsingleton (integralRelativeHomology 1 ({z : ball (0 : Disk 2) 1 | z.val ≠ 0} : Set (ball (0 : Disk 2) 1))) := by
  let B := ball (0 : Disk 2) 1
  let A : Set B := {z | z.val ≠ 0}
  let : ContractibleSpace B := (convex_ball 0 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
  have hS : IsPathConnected (sphere (0 : Disk 2) 1) :=
    isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by norm_num [Disk])) 0 zero_le_one
  let : PathConnectedSpace (sphere (0 : Disk 2) 1) := isPathConnected_iff_pathConnectedSpace.mp hS
  have hA_pc : PathConnectedSpace A := by
    let halfS : C(sphere (0 : Disk 2) 1, A) :=
      ⟨fun w => ⟨⟨(1 / 2 : ℝ) • w.val, by
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num),
            mem_sphere_zero_iff_norm.mp w.property]; norm_num⟩, by
          intro h; have hn := congrArg norm h
          rw [norm_smul, Real.norm_of_nonneg (by norm_num),
            mem_sphere_zero_iff_norm.mp w.property, norm_zero] at hn; norm_num at hn⟩,
        continuous_induced_rng.mpr (continuous_induced_rng.mpr ((continuous_const_smul (1 / 2 : ℝ)).comp continuous_subtype_val))⟩
    let w₀ : sphere (0 : Disk 2) 1 := Classical.choice inferInstance
    refine ⟨⟨halfS w₀⟩, fun x y => ?_⟩
    have hrad (z : A) : ∃ w : sphere (0 : Disk 2) 1, Joined z (halfS w) := by
      have hpos : 0 < ‖z.val.val‖ := norm_pos_iff.mpr z.property
      have hlt : ‖z.val.val‖ < 1 := mem_ball_zero_iff.mp z.val.property
      let w : sphere (0 : Disk 2) 1 := ⟨‖z.val.val‖⁻¹ • z.val.val, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
          inv_mul_cancel₀ hpos.ne']⟩
      let c (t : unitInterval) : ℝ := (1 - (t : ℝ)) + (t : ℝ) * (2 * ‖z.val.val‖)⁻¹
      have hc0 (t : unitInterval) : 0 < c t := by
        have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
        rcases eq_or_lt_of_le t.property.1 with ht | ht
        · dsimp only [c]; rw [← ht]; norm_num
        · have : 0 < (t : ℝ) * (2 * ‖z.val.val‖)⁻¹ := mul_pos ht (by positivity); linarith
      have hc_norm (t : unitInterval) : ‖c t • z.val.val‖ = (1 - (t : ℝ)) * ‖z.val.val‖ + (t : ℝ) / 2 := by
        rw [norm_smul, Real.norm_of_nonneg (hc0 t).le, add_mul]; congr 1; field_simp [hpos.ne']
      have hmem (t : unitInterval) : c t • z.val.val ∈ B := by
        rw [mem_ball_zero_iff, hc_norm]; nlinarith [t.property.1, t.property.2]
      have hne (t : unitInterval) : c t • z.val.val ≠ 0 :=
        norm_pos_iff.mp (by rw [norm_smul, Real.norm_of_nonneg (hc0 t).le]; exact mul_pos (hc0 t) hpos)
      have hcc : Continuous c := (continuous_const.sub continuous_subtype_val).add
        (continuous_subtype_val.mul continuous_const)
      refine ⟨w, ⟨⟨⟨fun t => ⟨⟨c t • z.val.val, hmem t⟩, hne t⟩,
        ((hcc.smul continuous_const).subtype_mk _).subtype_mk _⟩, ?_, ?_⟩⟩⟩
      · apply Subtype.ext; apply Subtype.ext; simp [c]
      · apply Subtype.ext; apply Subtype.ext
        change (((1 - (1 : ℝ)) + (1 : ℝ) * (2 * ‖z.val.val‖)⁻¹) • z.val.val) = (1 / 2 : ℝ) • (‖z.val.val‖⁻¹ • z.val.val)
        rw [sub_self, one_mul, zero_add, smul_smul]; congr 1; field_simp [hpos.ne']
    obtain ⟨wx, hwx⟩ := hrad x; obtain ⟨wy, hwy⟩ := hrad y
    exact hwx.trans (((PathConnectedSpace.joined wx wy).map halfS.continuous).trans hwy.symm)
  exact relativeH1_of_contractible_connected_base B A

theorem diskAttachment_relativeH1 {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {M : Set Z} (hM : IsClosed M) (f : Disk 2 → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ M) (hd : f '' ball 0 1 ⊆ Mᶜ) :
    Subsingleton (integralRelativeHomology 1 ({z : (M ∪ f '' closedBall 0 1 : Set Z) | z.val ∈ M} :
      Set (M ∪ f '' closedBall 0 1 : Set Z))) := by
  classical
  let K := M ∪ f '' closedBall 0 1
  let M' : Set K := {z | z.val ∈ M}
  have hcompD : IsCompact (closedBall (0 : Disk 2) 1) := isCompact_closedBall 0 1
  let : CompactSpace (closedBall (0 : Disk 2) 1) := isCompact_iff_compactSpace.mp hcompD
  let fD : closedBall (0 : Disk 2) 1 → (f '' closedBall 0 1 : Set Z) := fun v => ⟨f v.val, mem_image_of_mem f v.property⟩
  have hfD_bij : Bijective fD :=
    ⟨fun u v h => Subtype.ext (hi u.property v.property (congrArg Subtype.val h)),
      fun ⟨_, v, hv, hfv⟩ => ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩
  let eD : closedBall (0 : Disk 2) 1 ≃ₜ (f '' closedBall 0 1 : Set Z) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fD hfD_bij) ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set Z)) : f (eD.symm z).val = z.val :=
    congrArg Subtype.val (eD.apply_symm_apply z)
  let U : Set K := {z | z.val ∈ f '' ball 0 1}
  let V : Set K := {z | z.val ≠ f 0}
  have hU_compl : Uᶜ = M' := by
    ext z; constructor
    · intro hz; rcases z.property with h | ⟨v, hv, hfv⟩
      · exact h
      · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
        · change z.val ∈ M; rw [← hfv]; exact hb ⟨v, mem_sphere_zero_iff_norm.mpr h1, rfl⟩
        · exact False.elim (hz ⟨v, mem_ball_zero_iff.mpr hlt, hfv⟩)
    · rintro hzM ⟨v, hv, hfv⟩; exact hd ⟨v, hv, hfv⟩ hzM
  have hU_open : IsOpen U := isClosed_compl_iff.mp (by rw [hU_compl]; exact hM.preimage continuous_subtype_val)
  have hV_open : IsOpen V := isOpen_ne.preimage continuous_subtype_val
  have hcov : interior U ∪ interior V = univ := by
    rw [hU_open.interior_eq, hV_open.interior_eq]
    exact eq_univ_of_forall fun z => if h : z.val = f 0
      then Or.inl ⟨0, mem_ball_self zero_lt_one, h.symm⟩ else Or.inr h
  have hMV : M' ⊆ V := fun z hz h0 => hd ⟨0, mem_ball_self zero_lt_one, h0.symm⟩ hz
  let eU : ball (0 : Disk 2) 1 ≃ₜ U :=
    { toFun := fun v => ⟨⟨f v.val, Or.inr ⟨v.val, ball_subset_closedBall v.property, rfl⟩⟩, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun z => ⟨(eD.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).val, by
        obtain ⟨v, hv, hfv⟩ := z.property
        have heq := hi (eD.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).property
          (ball_subset_closedBall hv) ((heD_symm _).trans hfv.symm)
        rwa [heq]⟩
      left_inv := fun v => Subtype.ext (hi (eD.symm _).property (ball_subset_closedBall v.property) (heD_symm _))
      right_inv := fun z => Subtype.ext (Subtype.ext (heD_symm _))
      continuous_toFun := ((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := by
        have h0 : Continuous (fun z : U => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
        exact (continuous_subtype_val.comp (eD.symm.continuous.comp (h0.subtype_mk _))).subtype_mk _ }
  let A_ball : Set (ball (0 : Disk 2) 1) := {v | v.val ≠ 0}
  let fU : C(ball (0 : Disk 2) 1, U) := ⟨eU, eU.continuous⟩
  have heU_maps : MapsTo fU A_ball {z : U | z.val ∈ V} := fun v hv h0 =>
    hv (hi (ball_subset_closedBall v.property) (mem_closedBall_self zero_le_one) h0)
  let eUV : A_ball ≃ₜ ({z : U | z.val ∈ V} : Set U) :=
    { toFun := fun v => ⟨eU v.val, heU_maps v.property⟩
      invFun := fun z => ⟨eU.symm z.val, fun h0 => z.property (by
        have h1 := congrArg (fun w : U => w.val.val) (eU.apply_symm_apply z.val)
        change f (eU.symm z.val).val = z.val.val at h1; rw [h0] at h1; exact h1.symm)⟩
      left_inv := fun v => Subtype.ext (eU.left_inv v.val)
      right_inv := fun z => Subtype.ext (eU.apply_symm_apply z.val)
      continuous_toFun := (eU.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eU.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have : Subsingleton (integralRelativeHomology 1 A_ball) := puncturedBall2_relativeH1
  have hUV_sub : Subsingleton (integralRelativeHomology 1 ({z : U | z.val ∈ V} : Set U)) :=
    (integralRelativeHomologyMap_bijective_of_homotopyEquiv fU heU_maps
      ⟨eU.toHomotopyEquiv, rfl⟩ ⟨eUV.toHomotopyEquiv, rfl⟩ 1).2.subsingleton
  have hKV_sub : Subsingleton (integralRelativeHomology 1 V) :=
    (integralRelativeHomologyMap_bijective_of_interior_cover U V hcov 1).2.subsingleton
  have hne0 (z : V) (hz : z.val.val ∈ f '' closedBall 0 1) : (eD.symm ⟨z.val.val, hz⟩).val ≠ 0 := by
    intro h0; exact z.property (by rw [← heD_symm ⟨z.val.val, hz⟩, h0])
  let H_fun (p : unitInterval × V) : V :=
    if hz : p.2.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨p.2.val.val, hz⟩).val
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr (hne0 p.2 hz)
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (eD.symm ⟨p.2.val.val, hz⟩).property
      let c : ℝ := (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖v‖⁻¹
      have hc0 : 0 < c := by
        rcases eq_or_lt_of_le p.1.property.1 with ht | ht
        · dsimp only [c]; rw [← ht]; norm_num
        · have : 0 < (p.1 : ℝ) * ‖v‖⁻¹ := mul_pos ht (inv_pos.mpr hpos); linarith [sub_nonneg.mpr p.1.property.2]
      have hcn : ‖c • v‖ = (1 - (p.1 : ℝ)) * ‖v‖ + (p.1 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le, add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      have hcb : c • v ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, hcn]; nlinarith [p.1.property.1, p.1.property.2]
      have hnz : f (c • v) ≠ f 0 := fun h => by
        have hn := congrArg norm (hi hcb (mem_closedBall_self zero_le_one) h)
        rw [norm_smul, Real.norm_of_nonneg hc0.le, norm_zero] at hn; exact (mul_pos hc0 hpos).ne' hn
      ⟨⟨f (c • v), Or.inr ⟨_, hcb, rfl⟩⟩, hnz⟩
    else p.2
  have hH_on_M (p : unitInterval × V) (hm : p.2.val.val ∈ M) : H_fun p = p.2 := by
    dsimp only [H_fun]; split_ifs with hz
    · have hv := (eD.symm ⟨p.2.val.val, hz⟩).property
      rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hv) with h1 | hlt
      · apply Subtype.ext; apply Subtype.ext
        change f (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(eD.symm ⟨p.2.val.val, hz⟩).val‖⁻¹) • (eD.symm ⟨p.2.val.val, hz⟩).val) = p.2.val.val
        rw [h1, inv_one, mul_one, sub_add_cancel, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hm)
    · rfl
  have hH_cont : Continuous H_fun := by
    let S1 : Set (unitInterval × V) := {p | p.2.val.val ∈ f '' closedBall 0 1}
    let S2 : Set (unitInterval × V) := {p | p.2.val.val ∈ M}
    have hS1 : IsClosed S1 := (hcompD.image hf).isClosed.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hS2 : IsClosed S2 := hM.preimage
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr hH_on_M) hS1 hS2)
    rw [continuousOn_iff_continuous_domRestrict]
    have hv_c : Continuous (fun p : S1 => (eD.symm ⟨p.val.2.val.val, p.property⟩).val) :=
      continuous_subtype_val.comp (eD.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    have ht_c : Continuous (fun p : S1 => (p.val.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hne : ∀ p : S1, ‖(eD.symm ⟨p.val.2.val.val, p.property⟩).val‖ ≠ 0 :=
      fun p => norm_ne_zero_iff.mpr (hne0 p.val.2 p.property)
    have hc_c : Continuous (fun p : S1 => ((1 - (p.val.1 : ℝ)) + (p.val.1 : ℝ) * ‖(eD.symm ⟨p.val.2.val.val, p.property⟩).val‖⁻¹) •
        (eD.symm ⟨p.val.2.val.val, p.property⟩).val) :=
      ((continuous_const.sub ht_c).add (ht_c.mul ((continuous_norm.comp hv_c).inv₀ hne))).smul hv_c
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ((hf.comp hc_c).congr fun p => ?_))
    change f _ = (H_fun p.val).val.val
    dsimp only [H_fun]; rw [dite_eq_left (show p.val.2.val.val ∈ f '' closedBall 0 1 from p.property)]
  let incMV : C(M', V) := ⟨fun m => ⟨m.val, hMV m.property⟩, continuous_subtype_val.subtype_mk _⟩
  let rVM : C(V, M') := ⟨fun z => ⟨(H_fun (1, z)).val, by
    dsimp only [H_fun]; split_ifs with hz
    · have hpos : 0 < ‖(eD.symm ⟨z.val.val, hz⟩).val‖ := norm_pos_iff.mpr (hne0 z hz)
      have hvS : ‖(eD.symm ⟨z.val.val, hz⟩).val‖⁻¹ • (eD.symm ⟨z.val.val, hz⟩).val ∈ sphere (0 : Disk 2) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      change f (((1 - (1 : ℝ)) + (1 : ℝ) * ‖(eD.symm ⟨z.val.val, hz⟩).val‖⁻¹) • (eD.symm ⟨z.val.val, hz⟩).val) ∈ M
      rw [sub_self, one_mul, zero_add]; exact hb ⟨_, hvS, rfl⟩
    · exact z.val.property.resolve_right hz⟩,
    by have hc : Continuous (fun z : V => (H_fun (1, z)).val) := continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id)); exact hc.subtype_mk _⟩
  have hr_inc : rVM.comp incMV = ContinuousMap.id M' := ContinuousMap.ext fun m =>
    Subtype.ext (congrArg (fun z : V => z.val) (hH_on_M (1, incMV m) m.property))
  let HH : ContinuousMap.Homotopy (ContinuousMap.id V) (incMV.comp rVM) :=
    { toFun := H_fun, continuous_toFun := hH_cont
      map_zero_left := fun z => by
        dsimp only [H_fun]; split_ifs with hz
        · apply Subtype.ext; apply Subtype.ext
          change f (((1 - (0 : ℝ)) + (0 : ℝ) * _) • _) = z.val.val
          simp only [sub_zero, zero_mul, add_zero, one_smul]; exact heD_symm _
        · rfl
      map_one_left := fun _ => rfl }
  let eqv : M' ≃ₕ V := ⟨incMV, rVM, by rw [hr_inc], ⟨HH.symm⟩⟩
  exact (integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id K) hMV
    ⟨ContinuousMap.HomotopyEquiv.refl K, rfl⟩ ⟨eqv, rfl⟩ 1).1.subsingleton

end Poincare4D.H1.Handle.I4C
