import I4CDisk1H1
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

private lemma int_prod_two_lincomb (M : Submodule ℤ (ℤ × ℤ)) :
    ∃ x₁ x₂ : ℤ × ℤ, x₁ ∈ M ∧ x₂ ∈ M ∧ ∀ y ∈ M, ∃ c d : ℤ, y = c • x₁ + d • x₂ := by
  let I1 : Ideal ℤ := M.map (LinearMap.fst ℤ ℤ ℤ)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I1).principal
  have h1 : ∃ x₁ ∈ M, x₁.1 = a := by
    have : a ∈ I1 := by rw [ha]; exact Ideal.subset_span (mem_singleton a)
    exact Submodule.mem_map.mp this
  obtain ⟨x₁, hx₁M, hx₁⟩ := h1
  let K : Submodule ℤ (ℤ × ℤ) := M ⊓ LinearMap.ker (LinearMap.fst ℤ ℤ ℤ)
  let I2 : Ideal ℤ := K.map (LinearMap.snd ℤ ℤ ℤ)
  obtain ⟨b, hb⟩ := (IsPrincipalIdealRing.principal I2).principal
  have h2 : ∃ x₂ ∈ M, x₂.1 = 0 ∧ x₂.2 = b := by
    have : b ∈ I2 := by rw [hb]; exact Ideal.subset_span (mem_singleton b)
    obtain ⟨v, ⟨hvM, hvK⟩, hvs⟩ := Submodule.mem_map.mp this
    exact ⟨v, hvM, hvK, hvs⟩
  obtain ⟨x₂, hx₂M, hx₂1, hx₂2⟩ := h2
  refine ⟨x₁, x₂, hx₁M, hx₂M, fun y hy => ?_⟩
  have hy1 : y.1 ∈ I1 := Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  rw [ha, Ideal.mem_span_singleton] at hy1
  obtain ⟨c, hc⟩ := hy1
  have hzM : y - c • x₁ ∈ M := M.sub_mem hy (M.smul_mem c hx₁M)
  have hz1 : (y - c • x₁).1 = 0 := by change y.1 - c * x₁.1 = 0; rw [hx₁, hc, mul_comm, sub_self]
  have hz2 : (y - c • x₁).2 ∈ I2 := Submodule.mem_map.mpr ⟨y - c • x₁, ⟨hzM, hz1⟩, rfl⟩
  rw [hb, Ideal.mem_span_singleton] at hz2
  obtain ⟨d, hd⟩ := hz2
  refine ⟨c, d, Prod.ext ?_ ?_⟩
  · change y.1 = c * x₁.1 + d * x₂.1; rw [hx₁, hx₂1, mul_zero, add_zero, hc, mul_comm]
  · change y.2 = c * x₁.2 + d * x₂.2; have : y.2 - c * x₁.2 = b * d := hd; rw [hx₂2]; linarith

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
    ⟨fRet, rRet, by
      have h : rRet.comp fRet = ContinuousMap.id _ :=
        ContinuousMap.ext fun x => Subtype.ext (congrArg (fun z : (T ∪ P_side : Set (W U)) => z.val) (hfix 1 (fRet x) x.property))
      exact h ▸ ContinuousMap.Homotopic.refl _,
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
  let emb : integralRelativeHomology 1 (subOfSubset (minusBoundary n X) (traceMinus n X Res.tail)) →ₗ[ℤ] ℤ × ℤ :=
    ψ.comp (eH1_1.symm.toLinearMap.comp eH1_2.toLinearMap)
  have hemb : Injective emb := hψ.comp (eH1_1.symm.injective.comp eH1_2.injective)
  let fMap := integralRelativeHomologyMap 2 (ContinuousMap.id X) (subset_minusBoundary_traceMinus n Res.nested)
  let g := integralTripleConnecting (minusBoundary n X) (traceMinus n X Res.tail) (subset_minusBoundary_traceMinus n Res.nested) 1
  have hex := integralTriple_exact_right (minusBoundary n X) (traceMinus n X Res.tail) (subset_minusBoundary_traceMinus n Res.nested) 1
  obtain ⟨x₁, x₂, hx₁, hx₂, hlin⟩ := int_prod_two_lincomb ((LinearMap.range g).map emb)
  obtain ⟨_, ⟨y₁, rfl⟩, hy₁⟩ := Submodule.mem_map.mp hx₁
  obtain ⟨_, ⟨y₂, rfl⟩, hy₂⟩ := Submodule.mem_map.mp hx₂
  obtain ⟨s, hsc, hss⟩ := hB
  have hu : ∃ u : Finset (integralRelativeHomology 2 (traceMinus n X Res.tail)),
      u.card ≤ r + 2 ∧ Submodule.span ℤ (u : Set (integralRelativeHomology 2 (traceMinus n X Res.tail))) = ⊤ := by
    let Ufin : Finset (integralRelativeHomology 2 (traceMinus n X Res.tail)) := s.image fMap ∪ ({y₁, y₂} : Finset _)
    refine ⟨Ufin,
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add (le_trans Finset.card_image_le hsc) Finset.card_le_two),
      top_unique fun x _ => ?_⟩
    obtain ⟨c, d, hcd⟩ := hlin (emb (g x)) (Submodule.mem_map_of_mem ⟨x, rfl⟩)
    have hge : g (x - (c • y₁ + d • y₂)) = 0 := by
      apply hemb; rw [map_zero, map_sub, map_sub, map_add, map_add, map_zsmul, map_zsmul,
        map_zsmul, map_zsmul, hy₁, hy₂, ← hcd, sub_self]
    obtain ⟨m, hm⟩ := (hex (x - (c • y₁ + d • y₂))).mp hge
    have hm_sp : m ∈ Submodule.span ℤ (s : Set (integralRelativeHomology 2 (minusBoundary n X))) := by rw [hss]; trivial
    have hfm : fMap m ∈ Submodule.span ℤ ((s.image fMap : Finset _) : Set (integralRelativeHomology 2 (traceMinus n X Res.tail))) := by
      rw [Finset.coe_image, ← Submodule.map_span]; exact Submodule.mem_map_of_mem hm_sp
    have hsub1 : ((s.image fMap : Finset _) : Set (integralRelativeHomology 2 (traceMinus n X Res.tail))) ⊆ (Ufin : Set _) :=
      fun _ hz => Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hz))
    have hy1_mem : y₁ ∈ Submodule.span ℤ (Ufin : Set (integralRelativeHomology 2 (traceMinus n X Res.tail))) :=
      Submodule.subset_span (by simp [Ufin])
    have hy2_mem : y₂ ∈ Submodule.span ℤ (Ufin : Set (integralRelativeHomology 2 (traceMinus n X Res.tail))) :=
      Submodule.subset_span (by simp [Ufin])
    have hx_eq : x = fMap m + (c • y₁ + d • y₂) := by rw [hm, sub_add_cancel]
    rw [hx_eq]
    exact Submodule.add_mem _ (Submodule.span_mono hsub1 hfm)
      (Submodule.add_mem _ (zsmul_mem hy1_mem c) (zsmul_mem hy2_mem d))
  obtain ⟨u, huc, hus⟩ := hu
  let eExc := LinearEquiv.ofBijective _ (i4SubtractionExcision_holds n 2 X Res.tail N Res.neat Res.nested hfrY)
  refine ⟨u.image eExc.symm, le_trans Finset.card_image_le huc, ?_⟩
  rw [Finset.coe_image, show (eExc.symm '' (u : Set _)) = eExc.symm.toLinearMap '' (u : Set _) from rfl,
    ← Submodule.map_span, hus, Submodule.map_top, LinearMap.range_eq_top]; exact eExc.symm.surjective

end Poincare4D.H1.Handle.I4C
