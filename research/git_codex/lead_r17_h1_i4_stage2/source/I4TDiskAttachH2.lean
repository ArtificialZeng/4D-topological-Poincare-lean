import I4TTruthCore
import I4CH0Injective

/-! Relative `H₂` excision for attaching a `k`-disk (`k = 1, 2`) to a closed base (`I4TDiskAttachH2`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.H1.Handle.I4T
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open DifferentialGeometry.Topology

/-- `H₂(closedBall (0 : Disk 1) 1, sphere 0 1; ℤ) = 0`. -/
theorem disk1_relativeH2_subsingleton :
    Subsingleton (integralRelativeHomology 2
      ({x : closedBall (0 : Disk 1) 1 | x.val ∈ sphere (0 : Disk 1) 1} :
        Set (closedBall (0 : Disk 1) 1))) := by
  let D1 := closedBall (0 : Disk 1) 1
  let S0 : Set D1 := {x | x.val ∈ sphere (0 : Disk 1) 1}
  let : ContractibleSpace D1 :=
    (convex_closedBall (0 : Disk 1) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hH2D : Subsingleton (integralSingularHomology 2 D1) :=
    integralSingularHomology_subsingleton_of_contractible 2 (by decide) D1
  -- Split `S0` into two clopen singletons `{+1}` and `{-1}` so `H₁(S0) = 0`
  let C1 : Set S0 := {x | 0 ≤ x.val.val 0}
  have hnorm1 (x : S0) : |x.val.val 0| = 1 := by
    have h := mem_sphere_zero_iff_norm.mp x.property
    rw [EuclideanSpace.norm_eq] at h
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs] at h
    exact h
  have hC1_cl : IsClosed C1 :=
    isClosed_le continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hC1_eq : C1 = {x | 0 < x.val.val 0} := by
    ext x; simp only [C1, mem_ofPred_eq]
    have h1 := hnorm1 x
    constructor
    · intro h0; rcases eq_or_lt_of_le h0 with h | h
      · rw [← h, abs_zero] at h1; norm_num at h1
      · exact h
    · exact le_of_lt
  have hC1_op : IsOpen C1 := by
    rw [hC1_eq]
    exact isOpen_lt continuous_const ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hC1_clopen : IsClopen C1 := ⟨hC1_cl, hC1_op⟩
  have hC1_sub : Subsingleton C1 := ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
    change a.val.val.val 0 = b.val.val.val 0
    have ha := hnorm1 a.val; have hb := hnorm1 b.val
    rw [abs_of_nonneg a.property] at ha; rw [abs_of_nonneg b.property] at hb; linarith⟩
  have hC2_sub : Subsingleton (C1ᶜ : Set S0) := ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i
    change a.val.val.val 0 = b.val.val.val 0
    have ha := hnorm1 a.val; have hb := hnorm1 b.val
    rw [abs_of_neg (not_le.mp (show ¬ (0 ≤ a.val.val.val 0) from a.property))] at ha
    rw [abs_of_neg (not_le.mp (show ¬ (0 ≤ b.val.val.val 0) from b.property))] at hb; linarith⟩
  have hcs : ∀ (A : Type) [TopologicalSpace A] [Subsingleton A] (a₀ : A), ContractibleSpace A :=
    fun A _ _ a₀ => ⟨⟨⟨ContinuousMap.const A (), ContinuousMap.const Unit a₀,
      by rw [show (ContinuousMap.const Unit a₀).comp (ContinuousMap.const A ()) = ContinuousMap.id A from
        ContinuousMap.ext fun _ => Subsingleton.elim _ _],
      by rw [show (ContinuousMap.const A ()).comp (ContinuousMap.const Unit a₀) = ContinuousMap.id Unit from
        ContinuousMap.ext fun _ => rfl]⟩⟩⟩
  have hH1C1 : Subsingleton (integralSingularHomology 1 C1) := by
    let p1 : C1 := ⟨⟨⟨EuclideanSpace.single 0 1, by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp⟩, by
      change (EuclideanSpace.single 0 1 : Disk 1) ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩, by
      change (0 : ℝ) ≤ (EuclideanSpace.single 0 1 : Disk 1) 0; simp⟩
    let : ContractibleSpace C1 := hcs C1 p1
    exact integralSingularHomology_subsingleton_of_contractible 1 (by decide) C1
  have hH1C2 : Subsingleton (integralSingularHomology 1 (C1ᶜ : Set S0)) := by
    let p2 : (C1ᶜ : Set S0) := ⟨⟨⟨EuclideanSpace.single 0 (-1), by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]; simp⟩, by
      change (EuclideanSpace.single 0 (-1) : Disk 1) ∈ sphere 0 1
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩, by
      change ¬ ((0 : ℝ) ≤ (EuclideanSpace.single 0 (-1) : Disk 1) 0); simp⟩
    let : ContractibleSpace (C1ᶜ : Set S0) := hcs (C1ᶜ : Set S0) p2
    exact integralSingularHomology_subsingleton_of_contractible 1 (by decide) (C1ᶜ : Set S0)
  have hExc : Bijective ((integralAbsoluteToRelative 1 (C1ᶜ : Set S0)).comp
      (integralSingularHomologyMap 1 (singularSubspaceInclusion C1))) := by
    let E := integralRelativeOpenExcisionIso 1 (C1ᶜ : Set S0) C1
      hC1_clopen.isClosed.isOpen_compl hC1_clopen.isOpen (compl_union_self C1)
    have hexc : Bijective (integralRelativeHomologyMap 1 (singularSubspaceInclusion C1)
        (subspaceIntersection_mapsTo (C1ᶜ : Set S0) C1)) :=
      ⟨(ModuleCat.mono_iff_injective E.hom).mp inferInstance,
       (ModuleCat.epi_iff_surjective E.hom).mp inferInstance⟩
    have hempty : Bijective (integralAbsoluteToRelative 1 (subspaceIntersection (C1ᶜ : Set S0) C1)) := by
      rw [show subspaceIntersection (C1ᶜ : Set S0) C1 = (∅ : Set C1) from
        ext fun x => ⟨fun hx => hx x.property, False.elim⟩]
      exact (integralAbsoluteToRelativeEmptyEquiv 1 C1).bijective
    rw [integralAbsoluteToRelative_natural 1 (singularSubspaceInclusion C1)
      (subspaceIntersection_mapsTo (C1ᶜ : Set S0) C1)]
    exact hexc.comp hempty
  have hRelC2 : Subsingleton (integralRelativeHomology 1 (C1ᶜ : Set S0)) := hExc.2.subsingleton
  have hH1S0 : Subsingleton (integralSingularHomology 1 S0) := ⟨fun a b => by
    have hz (w : integralSingularHomology 1 S0) : w = 0 := by
      obtain ⟨v, hv⟩ := (integralRelative_exact_absolute 1 (C1ᶜ : Set S0) w).mp (hRelC2.allEq _ 0)
      rw [hH1C2.allEq v 0, map_zero] at hv; exact hv.symm
    exact (hz a).trans (hz b).symm⟩
  exact ⟨fun a b => by
    have hz (w : integralRelativeHomology 2 S0) : w = 0 := by
      obtain ⟨v, hv⟩ := (integralRelative_exact_relative 1 S0 w).mp (hH1S0.allEq _ 0)
      rw [hH2D.allEq v 0, map_zero] at hv; exact hv.symm
    exact (hz a).trans (hz b).symm⟩

/-- Radial excision: `H₂(D^k, S^{k-1}; ℤ) ≃ H₂(M ∪ f(D^k), M; ℤ)` for any closed `M` and embedded `k`-disk. -/
theorem diskAttachment_relativeH2_bijective {k : ℕ} {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {M : Set Z} (hM : IsClosed M) (f : Disk k → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ M) (hd : f '' ball 0 1 ⊆ Mᶜ) :
    let D := closedBall (0 : Disk k) 1; let SD : Set D := {v | v.val ∈ sphere (0 : Disk k) 1}
    let K : Set Z := M ∪ f '' closedBall 0 1; let M' : Set K := {z | z.val ∈ M}
    let fK : C(D, K) := ⟨fun v => ⟨f v.val, Or.inr ⟨v.val, v.property, rfl⟩⟩,
      (hf.comp continuous_subtype_val).subtype_mk _⟩
    let hfK : MapsTo fK SD M' := fun v hv => hb ⟨v.val, hv, rfl⟩
    Bijective (integralRelativeHomologyMap 2 fK hfK) := by
  classical
  intro D SD K M' fK hfK
  have hcompD : IsCompact (closedBall (0 : Disk k) 1) := isCompact_closedBall 0 1
  let : CompactSpace D := isCompact_iff_compactSpace.mp hcompD
  let eD : D ≃ₜ (f '' closedBall 0 1 : Set Z) := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun v : D => (⟨f v.val, mem_image_of_mem f v.property⟩ : (f '' closedBall 0 1 : Set Z)))
      ⟨fun u v h => Subtype.ext (hi u.property v.property (congrArg Subtype.val h)),
       fun ⟨_, v, hv, hfv⟩ => ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩) ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set Z)) : f (eD.symm z).val = z.val :=
    congrArg Subtype.val (eD.apply_symm_apply z)
  let U : Set K := {z | z.val ∈ f '' ball 0 1}; let V : Set K := {z | z.val ≠ f 0}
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
    exact eq_univ_of_forall fun z => if h : z.val = f 0 then Or.inl ⟨0, mem_ball_self zero_lt_one, h.symm⟩ else Or.inr h
  have hMV : M' ⊆ V := fun z hz h0 => hd ⟨0, mem_ball_self zero_lt_one, h0.symm⟩ hz
  let BD : Set D := {v | v.val ∈ ball (0 : Disk k) 1}
  let PD : Set D := {v | v.val ≠ 0}
  have hBD_open : IsOpen BD := isOpen_ball.preimage continuous_subtype_val
  have hPD_open : IsOpen PD := isOpen_ne.preimage continuous_subtype_val
  have hcovD : interior BD ∪ interior PD = univ := by
    rw [hBD_open.interior_eq, hPD_open.interior_eq]
    exact eq_univ_of_forall fun v => if h : v.val = 0
      then Or.inl (by change v.val ∈ ball (0 : Disk k) 1; rw [h]; exact mem_ball_self zero_lt_one)
      else Or.inr h
  have hSD_PD : SD ⊆ PD := fun v hv h0 => by
    have := mem_sphere_zero_iff_norm.mp hv; rw [h0, norm_zero] at this; norm_num at this
  let eBU : BD ≃ₜ U :=
    { toFun := fun v => ⟨fK v.val, ⟨v.val.val, v.property, rfl⟩⟩
      invFun := fun z => ⟨eD.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩, by
        obtain ⟨v, hv, hfv⟩ := z.property
        have heq := hi (eD.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).property
          (ball_subset_closedBall hv) ((heD_symm _).trans hfv.symm)
        change (eD.symm _).val ∈ ball (0 : Disk k) 1; rw [heq]; exact hv⟩
      left_inv := fun v => Subtype.ext (Subtype.ext (hi (eD.symm _).property v.val.property (heD_symm _)))
      right_inv := fun z => Subtype.ext (Subtype.ext (heD_symm _))
      continuous_toFun := (fK.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := by
        have h0 : Continuous (fun z : U => z.val.val) := continuous_subtype_val.comp continuous_subtype_val
        exact (eD.symm.continuous.comp (h0.subtype_mk _)).subtype_mk _ }
  let fBU : C(BD, U) := ⟨eBU, eBU.continuous⟩
  have hmBU : MapsTo fBU {v : BD | v.val ∈ PD} {z : U | z.val ∈ V} :=
    fun v hv h0 => hv (hi v.val.property (mem_closedBall_self zero_le_one) h0)
  let eBUP : ({v : BD | v.val ∈ PD} : Set BD) ≃ₜ ({z : U | z.val ∈ V} : Set U) :=
    { toFun := fun v => ⟨eBU v.val, hmBU v.property⟩
      invFun := fun z => ⟨eBU.symm z.val, fun h0 => z.property (by
        have h1 := congrArg (fun w : U => w.val.val) (eBU.apply_symm_apply z.val)
        change f (eBU.symm z.val).val.val = z.val.val at h1; rw [h0] at h1; exact h1.symm)⟩
      left_inv := fun v => Subtype.ext (eBU.left_inv v.val), right_inv := fun z => Subtype.ext (eBU.apply_symm_apply z.val)
      continuous_toFun := (eBU.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eBU.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hBU_bij : Bijective (integralRelativeHomologyMap 2 fBU hmBU) :=
    integralRelativeHomologyMap_bijective_of_homotopyEquiv fBU hmBU
      ⟨eBU.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ ⟨eBUP.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ 2
  have hExcK := integralRelativeHomologyMap_bijective_of_interior_cover U V hcov 2
  have hExcD := integralRelativeHomologyMap_bijective_of_interior_cover BD PD hcovD 2
  let H_PD_fun (p : unitInterval × PD) : PD :=
    let v := p.2.val.val; have hpos : 0 < ‖v‖ := norm_pos_iff.mpr p.2.property
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.val.property
    let c : ℝ := (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖v‖⁻¹
    have hc0 : 0 < c := by
      rcases eq_or_lt_of_le p.1.property.1 with ht | ht
      · dsimp only [c]; rw [← ht]; norm_num
      · have : 0 < (p.1 : ℝ) * ‖v‖⁻¹ := mul_pos ht (inv_pos.mpr hpos); linarith [sub_nonneg.mpr p.1.property.2]
    have hcn : ‖c • v‖ = (1 - (p.1 : ℝ)) * ‖v‖ + (p.1 : ℝ) := by
      rw [norm_smul, Real.norm_of_nonneg hc0.le, add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
    ⟨⟨c • v, by rw [mem_closedBall_zero_iff, hcn]; nlinarith [p.1.property.1, p.1.property.2]⟩,
      fun h => by have := congrArg norm h; rw [hcn, norm_zero] at this; nlinarith [p.1.property.1, p.1.property.2]⟩
  have hHPD_cont : Continuous H_PD_fun := by
    have hv : Continuous (fun p : unitInterval × PD => p.2.val.val) := continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun p : unitInterval × PD => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    exact ((((continuous_const.sub ht).add (ht.mul ((continuous_norm.comp hv).inv₀ fun p =>
      norm_ne_zero_iff.mpr p.2.property))).smul hv).subtype_mk _).subtype_mk _
  have hPD_bij : Bijective (integralRelativeHomologyMap 2 (ContinuousMap.id D) (show MapsTo (ContinuousMap.id D) SD PD from hSD_PD)) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv _ _ (homotopyEquiv_id_witness D)
    let incSP : C(SD, PD) := ⟨fun v => ⟨v.val, hSD_PD v.property⟩, continuous_subtype_val.subtype_mk _⟩
    let rPS : C(PD, SD) := ⟨fun v => ⟨(H_PD_fun (1, v)).val, by
      have hpos : 0 < ‖v.val.val‖ := norm_pos_iff.mpr v.property
      change ((1 - (1 : ℝ)) + (1 : ℝ) * ‖v.val.val‖⁻¹) • v.val.val ∈ sphere (0 : Disk k) 1
      rw [sub_self, one_mul, zero_add, mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']⟩,
      by exact (continuous_subtype_val.comp (hHPD_cont.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id))).subtype_mk _⟩
    have hr : rPS.comp incSP = ContinuousMap.id SD := ContinuousMap.ext fun v => Subtype.ext (Subtype.ext (by
      have hv1 : ‖v.val.val‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
      change ((1 - (1 : ℝ)) + (1 : ℝ) * ‖v.val.val‖⁻¹) • v.val.val = v.val.val; rw [hv1, inv_one]; simp))
    let HH : ContinuousMap.Homotopy (ContinuousMap.id PD) (incSP.comp rPS) :=
      { toFun := H_PD_fun, continuous_toFun := hHPD_cont
        map_zero_left := fun v => Subtype.ext (Subtype.ext (by change ((1 - (0 : ℝ)) + (0 : ℝ) * _) • v.val.val = v.val.val; simp))
        map_one_left := fun _ => rfl }
    exact ⟨⟨incSP, rPS, by rw [hr], ⟨HH.symm⟩⟩, ContinuousMap.ext fun _ => rfl⟩
  have hne0 (z : V) (hz : z.val.val ∈ f '' closedBall 0 1) : (eD.symm ⟨z.val.val, hz⟩).val ≠ 0 :=
    fun h0 => z.property (by rw [← heD_symm ⟨z.val.val, hz⟩, h0])
  let H_V_fun (p : unitInterval × V) : V :=
    if hz : p.2.val.val ∈ f '' closedBall 0 1 then
      let q' := H_PD_fun (p.1, ⟨eD.symm ⟨p.2.val.val, hz⟩, hne0 p.2 hz⟩)
      ⟨fK q'.val, fun h0 => q'.property (hi q'.val.property (mem_closedBall_self zero_le_one) h0)⟩
    else p.2
  have hHV_M (p : unitInterval × V) (hm : p.2.val.val ∈ M) : H_V_fun p = p.2 := by
    dsimp only [H_V_fun]; split_ifs with hz
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm ⟨p.2.val.val, hz⟩).property) with h1 | hlt
      · apply Subtype.ext; apply Subtype.ext
        change f (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(eD.symm ⟨p.2.val.val, hz⟩).val‖⁻¹) • _) = p.2.val.val
        rw [h1, inv_one, mul_one, sub_add_cancel, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hm)
    · rfl
  have hHV_cont : Continuous H_V_fun := by
    let S1 : Set (unitInterval × V) := {p | p.2.val.val ∈ f '' closedBall 0 1}; let S2 : Set (unitInterval × V) := {p | p.2.val.val ∈ M}
    have hS1 : IsClosed S1 := (hcompD.image hf).isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hS2 : IsClosed S2 := hM.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr hHV_M) hS1 hS2)
    rw [continuousOn_iff_continuous_domRestrict]
    have h0 : Continuous (fun p : S1 => p.val.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hq : Continuous (fun p : S1 => (p.val.1, (⟨eD.symm ⟨p.val.2.val.val, p.property⟩, hne0 p.val.2 p.property⟩ : PD))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk ((eD.symm.continuous.comp (h0.subtype_mk _)).subtype_mk _)
    refine continuous_induced_rng.mpr ((fK.continuous.comp (continuous_subtype_val.comp (hHPD_cont.comp hq))).congr fun p => ?_)
    apply Subtype.ext; change f _ = (H_V_fun p.val).val.val
    dsimp only [H_V_fun]; rw [dite_eq_left (show p.val.2.val.val ∈ f '' closedBall 0 1 from p.property)]; rfl
  have hMV_bij : Bijective (integralRelativeHomologyMap 2 (ContinuousMap.id K) (show MapsTo (ContinuousMap.id K) M' V from hMV)) := by
    apply integralRelativeHomologyMap_bijective_of_homotopyEquiv _ _ (homotopyEquiv_id_witness K)
    let incMV : C(M', V) := ⟨fun m => ⟨m.val, hMV m.property⟩, continuous_subtype_val.subtype_mk _⟩
    let rVM : C(V, M') := ⟨fun z => ⟨(H_V_fun (1, z)).val, by
      dsimp only [H_V_fun]; split_ifs with hz
      · have hpos : 0 < ‖(eD.symm ⟨z.val.val, hz⟩).val‖ := norm_pos_iff.mpr (hne0 z hz)
        change f (((1 - (1 : ℝ)) + (1 : ℝ) * ‖(eD.symm ⟨z.val.val, hz⟩).val‖⁻¹) • _) ∈ M
        rw [sub_self, one_mul, zero_add]
        exact hb ⟨_, by rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'], rfl⟩
      · exact z.val.property.resolve_right hz⟩,
      by exact (continuous_subtype_val.comp (hHV_cont.comp ((continuous_const (y := (1 : unitInterval))).prodMk continuous_id))).subtype_mk _⟩
    have hr : rVM.comp incMV = ContinuousMap.id M' := ContinuousMap.ext fun m =>
      Subtype.ext (congrArg (fun z : V => z.val) (hHV_M (1, incMV m) m.property))
    let HH : ContinuousMap.Homotopy (ContinuousMap.id V) (incMV.comp rVM) :=
      { toFun := H_V_fun, continuous_toFun := hHV_cont
        map_zero_left := fun z => by
          dsimp only [H_V_fun]; split_ifs with hz
          · apply Subtype.ext; apply Subtype.ext; change f (((1 - (0 : ℝ)) + (0 : ℝ) * _) • _) = z.val.val; simp [heD_symm]
          · rfl
        map_one_left := fun _ => rfl }
    exact ⟨⟨incMV, rVM, by rw [hr], ⟨HH.symm⟩⟩, ContinuousMap.ext fun _ => rfl⟩
  let hmPD : MapsTo fK PD V := fun v hv h0 => hv (hi v.property (mem_closedBall_self zero_le_one) h0)
  let hmBD : MapsTo (singularSubspaceInclusion BD) {v : BD | v.val ∈ PD} PD := fun _ h => h
  let hmU : MapsTo (singularSubspaceInclusion U) {z : U | z.val ∈ V} V := fun _ h => h
  let hmMV : MapsTo (ContinuousMap.id K) M' V := hMV
  let hmSD : MapsTo (ContinuousMap.id D) SD PD := hSD_PD
  have hPDV_bij : Bijective (integralRelativeHomologyMap 2 fK hmPD) := by
    have hsq1 : (integralRelativeHomologyMap 2 fK hmPD) ∘
        (integralRelativeHomologyMap 2 (singularSubspaceInclusion BD) hmBD) =
        (integralRelativeHomologyMap 2 (singularSubspaceInclusion U) hmU) ∘
        (integralRelativeHomologyMap 2 fBU hmBU) := by
      ext a
      change ((integralRelativeHomologyMap 2 fK hmPD).comp _) a =
        ((integralRelativeHomologyMap 2 (singularSubspaceInclusion U) hmU).comp _) a
      rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
      exact LinearMap.congr_fun (integralRelativeHomologyMap_congr 2 _ _ (ContinuousMap.ext fun _ => rfl)) a
    exact (hExcD.of_comp_iff (integralRelativeHomologyMap 2 fK hmPD)).mp (hsq1 ▸ hExcK.comp hBU_bij)
  have hsq2 : (integralRelativeHomologyMap 2 (ContinuousMap.id K) hmMV) ∘
      (integralRelativeHomologyMap 2 fK hfK) =
      (integralRelativeHomologyMap 2 fK hmPD) ∘
      (integralRelativeHomologyMap 2 (ContinuousMap.id D) hmSD) := by
    ext a
    change ((integralRelativeHomologyMap 2 (ContinuousMap.id K) hmMV).comp _) a =
      ((integralRelativeHomologyMap 2 fK hmPD).comp _) a
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    exact LinearMap.congr_fun (integralRelativeHomologyMap_congr 2 _ _ (ContinuousMap.ext fun _ => rfl)) a
  exact bijective_of_comp_eq_comp hsq2 hPD_bij hPDV_bij hMV_bij

end Poincare4D.H1.Handle.I4T
