import I4CHalfH2Iso
import I4CPunctBall1
import I4CTraceH1Single

/-! `H2GenBound` increases by at most `2` under any single `.interior` `k = 1` subtraction (`I4CIntOneH2`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private lemma disk1_of_site (n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S0 : HandleSiteR2 X N .subtract) (hp : S0.placement = .interior) (hk : S0.k = 1) :
    ∃ f1 : Disk 1 → W U, Continuous f1 ∧ InjOn f1 (closedBall 0 1) ∧
      f1 '' sphere 0 1 ⊆ frontier X ∪ (X ∩ sideSet U (minusSide n)) ∧
      f1 '' ball 0 1 ⊆ (frontier X ∪ (X ∩ sideSet U (minusSide n)))ᶜ ∧
      S0.disk = f1 '' closedBall 0 1 := by
  revert hp hk
  cases S0 with
  | mk k h1 h2 p core hsm hinj himm hst hatt hside htr hft =>
    intro hp hk; dsimp only at hp hk; subst hp; subst hk
    refine ⟨core, hsm.continuous, hinj, hatt.trans subset_union_left, ?_, rfl⟩
    rintro w ⟨v, hv, rfl⟩ (hfr | ⟨-, hws⟩)
    · have hvb : v ∈ closedBall (0 : Disk 1) 1 \ sphere 0 1 := by rwa [closedBall_sdiff_sphere]
      exact hfr.2 (hside ⟨v, hvb, rfl⟩)
    · exact (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hws, hst ⟨v, ball_subset_closedBall hv, rfl⟩⟩

private lemma diskAttachment1_h1_embeds_int2 {Z : Type} [TopologicalSpace Z] [T2Space Z]
    {M : Set Z} (hM : IsClosed M) (f : Disk 1 → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ M) (hd : f '' ball 0 1 ⊆ Mᶜ) :
    ∃ ψ : integralRelativeHomology 1 ({z : (M ∪ f '' closedBall 0 1 : Set Z) | z.val ∈ M} :
      Set (M ∪ f '' closedBall 0 1 : Set Z)) →ₗ[ℤ] ℤ × ℤ, Injective ψ := by
  let K := M ∪ f '' closedBall 0 1
  let M' : Set K := {z | z.val ∈ M}
  have hcompD : IsCompact (closedBall (0 : Disk 1) 1) := isCompact_closedBall 0 1
  let : CompactSpace (closedBall (0 : Disk 1) 1) := isCompact_iff_compactSpace.mp hcompD
  let eD : closedBall (0 : Disk 1) 1 ≃ₜ (f '' closedBall 0 1 : Set Z) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun v : closedBall (0 : Disk 1) 1 => (⟨f v.val, mem_image_of_mem f v.property⟩ : (f '' closedBall 0 1 : Set Z)))
      ⟨fun u v h => Subtype.ext (hi u.property v.property (congrArg Subtype.val h)),
       fun ⟨_, v, hv, hfv⟩ => ⟨⟨v, hv⟩, Subtype.ext hfv⟩⟩) ((hf.comp continuous_subtype_val).subtype_mk _)
  have heD_symm (z : (f '' closedBall 0 1 : Set Z)) : f (eD.symm z).val = z.val := congrArg Subtype.val (eD.apply_symm_apply z)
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
    exact eq_univ_of_forall fun z => if h : z.val = f 0 then Or.inl ⟨0, mem_ball_self zero_lt_one, h.symm⟩ else Or.inr h
  have hMV : M' ⊆ V := fun z hz h0 => hd ⟨0, mem_ball_self zero_lt_one, h0.symm⟩ hz
  let eU : ball (0 : Disk 1) 1 ≃ₜ U :=
    { toFun := fun v => ⟨⟨f v.val, Or.inr ⟨v.val, ball_subset_closedBall v.property, rfl⟩⟩, ⟨v.val, v.property, rfl⟩⟩
      invFun := fun z => ⟨(eD.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).val, by
        obtain ⟨v, hv, hfv⟩ := z.property
        have heq := hi (eD.symm _).property (ball_subset_closedBall hv) ((heD_symm _).trans hfv.symm); rwa [heq]⟩
      left_inv := fun v => Subtype.ext (hi (eD.symm _).property (ball_subset_closedBall v.property) (heD_symm _))
      right_inv := fun z => Subtype.ext (Subtype.ext (heD_symm _))
      continuous_toFun := ((hf.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_mk _ }
  let A_ball : Set (ball (0 : Disk 1) 1) := {v | v.val ≠ 0}
  let fU : C(ball (0 : Disk 1) 1, U) := ⟨eU, eU.continuous⟩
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
  let e1 := LinearEquiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_homotopyEquiv fU heU_maps ⟨eU.toHomotopyEquiv, rfl⟩ ⟨eUV.toHomotopyEquiv, rfl⟩ 1)
  let e2 := LinearEquiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_interior_cover U V hcov 1)
  have hne0 (z : V) (hz : z.val.val ∈ f '' closedBall 0 1) : (eD.symm ⟨z.val.val, hz⟩).val ≠ 0 := by
    intro h0; exact z.property (by rw [← heD_symm ⟨z.val.val, hz⟩, h0])
  let H_fun (p : unitInterval × V) : V :=
    if hz : p.2.val.val ∈ f '' closedBall 0 1 then
      let v := (eD.symm ⟨p.2.val.val, hz⟩).val
      have hpos : 0 < ‖v‖ := norm_pos_iff.mpr (hne0 p.2 hz)
      have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp (eD.symm _).property
      let c : ℝ := (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖v‖⁻¹
      have hc0 : 0 < c := by
        rcases eq_or_lt_of_le p.1.property.1 with ht | ht
        · dsimp only [c]; rw [← ht]; norm_num
        · have : 0 < (p.1 : ℝ) * ‖v‖⁻¹ := mul_pos ht (inv_pos.mpr hpos); linarith [sub_nonneg.mpr p.1.property.2]
      have hcn : ‖c • v‖ = (1 - (p.1 : ℝ)) * ‖v‖ + (p.1 : ℝ) := by
        rw [norm_smul, Real.norm_of_nonneg hc0.le, add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      have hcb : c • v ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, hcn]; linarith [mul_le_mul_of_nonneg_left hv1 (sub_nonneg.mpr p.1.property.2)]
      ⟨⟨f (c • v), Or.inr ⟨_, hcb, rfl⟩⟩, fun h => by
        have hn := congrArg norm (hi hcb (mem_closedBall_self zero_le_one) h)
        rw [norm_smul, Real.norm_of_nonneg hc0.le, norm_zero] at hn; exact (mul_pos hc0 hpos).ne' hn⟩
    else p.2
  have hH_on_M (p : unitInterval × V) (hm : p.2.val.val ∈ M) : H_fun p = p.2 := by
    dsimp only [H_fun]; split_ifs with hz
    · rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp (eD.symm _).property) with h1 | hlt
      · refine Subtype.ext (Subtype.ext ?_)
        change f (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(eD.symm _).val‖⁻¹) • _) = p.2.val.val
        rw [h1, inv_one, mul_one, sub_add_cancel, one_smul]; exact heD_symm _
      · exact False.elim (hd ⟨_, mem_ball_zero_iff.mpr hlt, heD_symm _⟩ hm)
    · rfl
  have hH_cont : Continuous H_fun := by
    let S1 : Set (unitInterval × V) := {p | p.2.val.val ∈ f '' closedBall 0 1}
    let S2 : Set (unitInterval × V) := {p | p.2.val.val ∈ M}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun p => p.2.val.property.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_snd.continuousOn.congr hH_on_M)
        ((hcompD.image hf).isClosed.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
        (hM.preimage (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
    rw [continuousOn_iff_continuous_domRestrict]
    have hv_c : Continuous (fun p : S1 => (eD.symm ⟨p.val.2.val.val, p.property⟩).val) :=
      continuous_subtype_val.comp (eD.symm.continuous.comp ((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
    have ht_c : Continuous (fun p : S1 => (p.val.1 : ℝ)) := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hc_c := ((continuous_const.sub ht_c).add (ht_c.mul ((continuous_norm.comp hv_c).inv₀ fun p => norm_ne_zero_iff.mpr (hne0 p.val.2 p.property)))).smul hv_c
    refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ((hf.comp hc_c).congr fun p => ?_))
    change f _ = (H_fun p.val).val.val; dsimp only [H_fun]; split_ifs with h <;> [rfl; exact False.elim (h p.property)]
  let incMV : C(M', V) := ⟨fun m => ⟨m.val, hMV m.property⟩, continuous_subtype_val.subtype_mk _⟩
  let rVM : C(V, M') := ⟨fun z => ⟨(H_fun (1, z)).val, by
    dsimp only [H_fun]; split_ifs with hz
    · have hpos : 0 < ‖(eD.symm ⟨z.val.val, hz⟩).val‖ := norm_pos_iff.mpr (hne0 z hz)
      have hvS : ‖(eD.symm ⟨z.val.val, hz⟩).val‖⁻¹ • (eD.symm ⟨z.val.val, hz⟩).val ∈ sphere (0 : Disk 1) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      change f (((1 - (1 : ℝ)) + (1 : ℝ) * _) • _) ∈ M; rw [sub_self, one_mul, zero_add]; exact hb ⟨_, hvS, rfl⟩
    · exact z.val.property.resolve_right hz⟩, (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let HH : ContinuousMap.Homotopy (ContinuousMap.id V) (incMV.comp rVM) :=
    { toFun := H_fun, continuous_toFun := hH_cont
      map_zero_left := fun z => by
        dsimp only [H_fun]; split_ifs with hz
        · refine Subtype.ext (Subtype.ext ?_); change f (((1 - (0 : ℝ)) + (0 : ℝ) * _) • _) = z.val.val
          simp only [sub_zero, zero_mul, add_zero, one_smul]; exact heD_symm _
        · rfl
      map_one_left := fun _ => rfl }
  let eqv : M' ≃ₕ V := ⟨incMV, rVM, by rw [ContinuousMap.ext fun m => Subtype.ext (congrArg Subtype.val (hH_on_M (1, incMV m) m.property))], ⟨HH.symm⟩⟩
  let e3 := LinearEquiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_homotopyEquiv (ContinuousMap.id K) hMV ⟨ContinuousMap.HomotopyEquiv.refl K, rfl⟩ ⟨eqv, rfl⟩ 1)
  obtain ⟨φ, hφ⟩ := puncturedBall1_h1_embeds_int2
  exact ⟨φ.comp ((e1.trans e2).symm.toLinearMap.comp e3.toLinearMap), hφ.comp ((e1.trans e2).symm.injective.comp e3.injective)⟩

/-- Subtracting a single `.interior` `k = 1` handle increases `H2GenBound` by at most `2`. -/
theorem h2GenBound_of_single_interior_one (n r : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) (hfrY : IsCompact (frontier Res.tail))
    (hB : H2GenBound n r X) : H2GenBound n (r + 2) Res.tail := by
  let T : Set (W U) := trace .subtract X Res.tail
  let P_side : Set (W U) := X ∩ sideSet U (minusSide n)
  let M : Set (W U) := frontier X ∪ P_side
  have hTP_sub : T ∩ P_side ⊆ frontier X := fun x ⟨hxT, hxX, hxs⟩ => by
    rw [(neat_isClosed N).frontier_eq]; refine ⟨hxX, fun hxInt => hxT.2 ?_⟩
    have hxO : x ∈ (closure O)ᶜ := fun hcl => (sideSet_disjoint_interiorStratum (minusSide n)).le_bot ⟨hxs, hO_cl hcl⟩
    exact mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, fun y ⟨hyi, hyc⟩ => by
      have hy : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyc (subset_closure ho)⟩; rw [← Res.outside] at hy; exact hy.1,
      isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hxInt, hxO⟩⟩
  have hRet_T : SetRetract T (frontier X ∪ (S 0).disk) := by
    obtain ⟨hsub, H, h0, hT, h1, hfix, -, -⟩ := Res.retract_core
    have hu : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
      ext w; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
    rw [hu] at hsub h1 hfix
    exact ⟨hsub, ⟨fun p => ⟨H p, hT p.1 p.2⟩, H.continuous.subtype_mk _⟩,
      fun x => Subtype.ext (h0 x), fun x => h1 x, fun t x hx => Subtype.ext (hfix t x hx)⟩
  have hRet_union := setRetract_union_closed ((neat_isClosed N).inter isOpen_interior.isClosed_compl)
    ((neat_isClosed N).inter (isClosed_sideSet_uncond (minusSide n))) (hTP_sub.trans subset_union_left) hRet_T
  obtain ⟨f1, hf1_cont, hf1_inj, hf1_att, hf1_disj, hdisk_eq⟩ := disk1_of_site n (S 0) hp hk
  have hK_eq : (frontier X ∪ (S 0).disk) ∪ P_side = M ∪ f1 '' closedBall (0 : Disk 1) 1 := by
    rw [hdisk_eq]; ext w; simp only [M, mem_union]; tauto
  rw [hK_eq] at hRet_union
  obtain ⟨ψ, hψ⟩ := diskAttachment1_h1_embeds_int2 (isClosed_frontier.union ((neat_isClosed N).inter (isClosed_sideSet_uncond (minusSide n))))
    f1 hf1_cont hf1_inj hf1_att hf1_disj
  obtain ⟨hK, H, h0, h1, hfix⟩ := hRet_union
  let fRet : C((M ∪ f1 '' closedBall (0 : Disk 1) 1 : Set (W U)), (T ∪ P_side : Set (W U))) :=
    ⟨fun z => ⟨z.val, hK z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let rRet : C((T ∪ P_side : Set (W U)), (M ∪ f1 '' closedBall (0 : Disk 1) 1 : Set (W U))) :=
    ⟨fun z => ⟨(H (1, z)).val, h1 z⟩, (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let eRet : (M ∪ f1 '' closedBall (0 : Disk 1) 1 : Set (W U)) ≃ₕ (T ∪ P_side : Set (W U)) :=
    ⟨fRet, rRet, by rw [ContinuousMap.ext fun x => Subtype.ext (congrArg Subtype.val (hfix 1 (fRet x) x.property))],
      ⟨({ toFun := H, continuous_toFun := H.continuous, map_zero_left := h0, map_one_left := fun _ => rfl } :
        ContinuousMap.Homotopy (ContinuousMap.id _) (fRet.comp rRet)).symm⟩⟩
  let eSubM : ({z : (M ∪ f1 '' closedBall (0 : Disk 1) 1 : Set (W U)) | z.val ∈ M} : Set _) ≃ₜ
      ({z : (T ∪ P_side : Set (W U)) | z.val ∈ M} : Set _) :=
    { toFun := fun u => ⟨fRet u.val, u.property⟩, invFun := fun v => ⟨⟨v.val.val, Or.inl v.property⟩, v.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (fRet.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let eTU : (traceMinus n X Res.tail : Set X) ≃ₜ (T ∪ P_side : Set (W U)) :=
    { toFun := fun z => ⟨z.val.val, z.property⟩, invFun := fun w => ⟨⟨w.val, w.property.elim (fun ht => ht.1) (fun hp' => hp'.1)⟩, w.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eSubTU : traceMinusSub n X Res.tail ≃ₜ ({z : (T ∪ P_side : Set (W U)) | z.val ∈ M} : Set _) :=
    { toFun := fun z => ⟨eTU z.val, z.property⟩, invFun := fun z => ⟨eTU.symm z.val, z.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (eTU.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (eTU.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let eH1_1 := LinearEquiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_homotopyEquiv fRet
    (A := {z | z.val ∈ M}) (B := {z | z.val ∈ M}) (fun _ hz => hz) ⟨eRet, rfl⟩ ⟨eSubM.toHomotopyEquiv, rfl⟩ 1)
  let eH1_2 := LinearEquiv.ofBijective _ (integralRelativeHomologyMap_bijective_of_homotopyEquiv
    (⟨eTU, eTU.continuous⟩ : C(_, _)) (A := traceMinusSub n X Res.tail) (B := {z | z.val ∈ M}) (fun _ hz => hz)
    ⟨eTU.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ ⟨eSubTU.toHomotopyEquiv, ContinuousMap.ext fun _ => rfl⟩ 1)
  let emb : integralRelativeHomology 1 (traceMinusSub n X Res.tail) →ₗ[ℤ] ℤ × ℤ :=
    ψ.comp (eH1_1.symm.toLinearMap.comp eH1_2.toLinearMap)
  have hemb : Injective emb := hψ.comp (eH1_1.symm.injective.comp eH1_2.injective)
  let g := integralTripleConnecting (minusBoundary n X) (traceMinus n X Res.tail) (subset_minusBoundary_traceMinus n Res.nested) 1
  let eR : LinearMap.range g ≃ₗ[ℤ] ((LinearMap.range g).map emb : Submodule ℤ (ℤ × ℤ)) :=
    LinearEquiv.ofBijective
      { toFun := fun w => ⟨emb w.val, Submodule.mem_map_of_mem w.property⟩
        map_add' := fun a b => Subtype.ext (map_add emb a.val b.val)
        map_smul' := fun c a => Subtype.ext (map_smul emb c a.val) }
      ⟨fun a b hab => Subtype.ext (hemb (congrArg Subtype.val hab)),
       fun ⟨_, v, hv, rfl⟩ => ⟨⟨v, hv⟩, rfl⟩⟩
  obtain ⟨t, htc, hts⟩ := submodule_int_prod_two_gen ((LinearMap.range g).map emb)
  have hR : ∃ t' : Finset (LinearMap.range g), t'.card ≤ 2 ∧ Submodule.span ℤ (t' : Set (LinearMap.range g)) = ⊤ := by
    refine ⟨t.image eR.symm, le_trans Finset.card_image_le htc, ?_⟩
    rw [Finset.coe_image, ← Submodule.map_span, hts, Submodule.map_top, LinearMap.range_eq_top]; exact eR.symm.surjective
  obtain ⟨u, huc, hus⟩ := genBound_of_exact _ g
    (integralTriple_exact_right (minusBoundary n X) (traceMinus n X Res.tail) (subset_minusBoundary_traceMinus n Res.nested) 1) hB hR
  let eExc := LinearEquiv.ofBijective _ (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY)
  refine ⟨u.image eExc.symm, le_trans Finset.card_image_le huc, ?_⟩
  rw [Finset.coe_image, ← Submodule.map_span, hus, Submodule.map_top, LinearMap.range_eq_top]; exact eExc.symm.surjective

end Poincare4D.H1.Handle.I4C