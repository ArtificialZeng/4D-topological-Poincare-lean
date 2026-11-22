import I4CBandHelpers

/-! Preserves `BandRelPi1From s B₁ B₂` across single `.half s` `k = 1` subtractions (`I4CBandRelPi1`). -/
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

private def radClamp2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
private lemma radClamp2_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : radClamp2 v ∈ closedBall (0 : E) 1 := by
  unfold radClamp2; split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (lt_trans zero_lt_one (not_le.mp h)).ne']
private lemma radClamp2_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ∈ closedBall (0 : E) 1) : radClamp2 v = v := by
  simp [radClamp2, mem_closedBall_zero_iff.mp hv]
private lemma radClamp2_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : Continuous (radClamp2 (E := E)) := by
  have hc1 : ContinuousOn (radClamp2 (E := E)) {v | ‖v‖ ≤ 1} := continuous_id.continuousOn.congr fun v hv => by simp [radClamp2, show ‖v‖ ≤ 1 from hv]
  have hc2 : ContinuousOn (radClamp2 (E := E)) {v | 1 ≤ ‖v‖} :=
    ((continuous_norm.continuousOn.inv₀ fun v hv => by linarith [show (1 : ℝ) ≤ ‖v‖ from hv]).smul continuous_id.continuousOn).congr fun v hv => by
      unfold radClamp2; split_ifs with hle
      · have h1 : ‖v‖ = 1 := le_antisymm hle hv; change v = ‖v‖⁻¹ • v; rw [h1, inv_one, one_smul]
      · rfl
  exact continuousOn_univ.mp ((eq_univ_of_forall fun v => le_total ‖v‖ 1 : {v : E | ‖v‖ ≤ 1} ∪ {v | 1 ≤ ‖v‖} = univ) ▸
    hc1.union_of_isClosed hc2 (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm))

private lemma lpc_inter_open2 {Y B : Set (W U)} (hB : IsOpen B) [LocallyPathConnectedSpace Y] :
    LocallyPathConnectedSpace ({z : B | z.val ∈ Y} : Set B) := by
  let YB : Set B := {z : B | z.val ∈ Y}
  let eYB : YB ≃ₜ ({y : Y | y.val ∈ B} : Set Y) :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have : LocallyPathConnectedSpace ({y : Y | y.val ∈ B} : Set Y) :=
    (hB.preimage continuous_subtype_val).locallyPathConnectedSpace
  exact eYB.symm.isQuotientMap.locallyPathConnectedSpace

/-- Preserves `BandRelPi1From s B₁ B₂` across ANY single `.half s` `k = 1` subtraction inside `B₁`. -/
theorem bandRelPi1From_of_single_half_one {s : Side} {X B₁ B₂ : Set (W U)} (N : NeatFrontier U X)
    (hB₂ : IsOpen B₂) (hfrX : frontier X ⊆ B₁) (hBand : BandRelPi1From s B₁ B₂ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₁)
    (Res : HandleResultR2 X N .subtract S O) :
    BandRelPi1From s B₁ B₂ Res.tail := by
  obtain ⟨hB12, hrel⟩ := hBand
  refine ⟨hB12, fun x y γ => ?_⟩
  let T := trace .subtract X Res.tail
  have hT_sub : T ⊆ B₂ := (trace_subset_of_closure_subset N hfrX hO_cl Res).trans hB12
  have hfrY_sub : frontier Res.tail ⊆ B₂ := fun w hw => hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  let xX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨x.val, ⟨Res.nested x.property.1.1, x.property.1.2⟩, x.property.2⟩
  let yX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨y.val, ⟨Res.nested y.property.1.1, y.property.1.2⟩, y.property.2⟩
  let γX : Path (⟨xX.val, xX.property.1⟩ : (X ∩ B₁ : Set (W U))) ⟨yX.val, yX.property.1⟩ :=
    γ.map (continuous_subtype_val.subtype_mk fun z => ⟨Res.nested z.property.1, z.property.2⟩)
  obtain ⟨_, δX, ⟨H⟩⟩ := hrel xX yX γX
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, -, hTc, hc1, hcfix, hcbot, hctop⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  let rC (w : (X ∩ B₂ : Set (W U))) : W U := if hw : w.val ∈ T then Hc (1, ⟨w.val, hw⟩) else w.val
  have hrC_Y (w : (X ∩ B₂ : Set (W U))) (hy : w.val ∈ Res.tail) : rC w = w.val := by
    dsimp only [rC]; split_ifs with ht
    · exact hcfix 1 ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hrC_cont : Continuous rC := by
    let E1 : Set (X ∩ B₂ : Set (W U)) := {w | w.val ∈ T}
    let E2 : Set (X ∩ B₂ : Set (W U)) := {w | w.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w => if hy : w.val ∈ Res.tail then Or.inr hy else Or.inl ⟨w.property.1, fun hi => hy (interior_subset hi)⟩ : E1 ∪ E2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_subtype_val.continuousOn.congr hrC_Y)
        (((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val) (Res.closed.preimage continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
        change Hc (1, ⟨w.val.val, w.property⟩) = rC w.val; dsimp only [rC]
        split_ifs with ht <;> [rfl; exact False.elim (ht w.property)]
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hf_in_B : ∀ q ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {z | 0 ≤ z.2}, f q ∈ B₂ := fun q hq =>
    hB12 (hO_cl (subset_closure ((Res.cocore 0).in_support (hset.symm ▸ ⟨q, hq, rfl⟩))))
  let Dset : Set (W U) := f '' (closedBall 0 1 ∩ {z | 0 ≤ z.2})
  have hDcomp : IsCompact Dset :=
    ((isCompact_closedBall (0 : Disk 3 × ℝ) 1).inter_right (isClosed_le continuous_const continuous_snd)).image hf
  -- Apply `half_cocore_strong_retract` to `frontier Res.tail ∪ Dset`, then glue to `id` on `Res.tail ∩ B₂`!
  obtain ⟨Hsc, _, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier f hf hinj hbF (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  let CB : Set (W U) := (Res.tail ∪ Dset) ∩ B₂
  let rB_fun (w : CB) : (Res.tail ∩ B₂ : Set (W U)) :=
    if hD : w.val ∈ Dset then
      ⟨(Hsc (1, ⟨w.val, Or.inr hD⟩)).val, Res.closed.frontier_subset (hHsc1 _), hfrY_sub (hHsc1 _)⟩
    else ⟨w.val, w.property.1.resolve_right hD, w.property.2⟩
  have hrB_on_Y (w : CB) (hy : w.val ∈ Res.tail) : (rB_fun w).val = w.val := by
    dsimp only [rB_fun]; split_ifs with hD
    · have hfr : w.val ∈ frontier Res.tail := by
        obtain ⟨q, hq, hfq⟩ := hD
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h1 | hlt
        · exact hfq ▸ hbF ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h1, hq⟩, rfl⟩
        · exact False.elim (hdY ⟨q, ⟨mem_ball_zero_iff.mpr hlt, hq⟩, hfq⟩ hy)
      exact congrArg Subtype.val (hHscfix 1 ⟨w.val, Or.inr hD⟩ hfr)
    · rfl
  have hrB_cont : Continuous rB_fun := by
    let S1 : Set CB := {w | w.val ∈ Dset}
    let S2 : Set CB := {w | w.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w => w.property.1.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ (hDcomp.isClosed.preimage continuous_subtype_val)
        (Res.closed.preimage continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ((continuous_subtype_val.comp (Hsc.continuous.comp
        (continuous_const.prodMk ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun w => Or.inr w.property)))).congr fun w => ?_)
      change _ = (rB_fun w.val).val; dsimp only [rB_fun]; split_ifs with h <;> [rfl; exact False.elim (h w.property)]
    · rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_subtype_val).congr fun w => (hrB_on_Y w.val w.property).symm)
  let rB : C(CB, (Res.tail ∩ B₂ : Set (W U))) := ⟨rB_fun, hrB_cont⟩
  have hrC_mem (w : (X ∩ B₂ : Set (W U))) : rC w ∈ CB := by
    dsimp only [rC]; split_ifs with ht
    · refine ⟨?_, hT_sub (hTc 1 ⟨w.val, ht⟩)⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr (hset ▸ hcoc)
    · exact ⟨Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩), w.property.2⟩
  -- Lift `rC ∘ δX` in `(Res.tail ∩ B₂ ∩ V_s) ∪ fFlat '' D³` to `Res.tail ∩ B₂ ∩ V_s` via `diskAttachment_lifts_paths`!
  let YsB : Set B₂ := {z : B₂ | z.val ∈ Res.tail ∩ sideSet U s}
  let fB : Disk 3 → B₂ := fun v => ⟨f (radClamp2 v, 0), hf_in_B _ ⟨mem_closedBall_zero_iff.mpr
    (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact mem_closedBall_zero_iff.mp (radClamp2_mem v)), le_rfl⟩⟩
  let : LocallyPathConnectedSpace (Res.tail ∩ sideSet U s : Set (W U)) :=
    I3A.side_tail_locallyPathConnected Res.neat s
  let : LocallyPathConnectedSpace YsB := lpc_inter_open2 hB₂
  have : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := simplyConnectedSpace_sphere_disk3
  have hrC_side (w : (X ∩ B₂ ∩ sideSet U s : Set (W U))) :
      (⟨rC ⟨w.val, w.property.1⟩, (hrC_mem ⟨w.val, w.property.1⟩).2⟩ : B₂) ∈ YsB ∪ fB '' closedBall 0 1 := by
    have hw_cb := hrC_mem ⟨w.val, w.property.1⟩
    have hws : rC ⟨w.val, w.property.1⟩ ∈ sideSet U s := by
      dsimp only [rC]; split_ifs with ht
      · cases s with | bottom => exact hcbot 1 ⟨w.val, ht⟩ w.property.2 | top => exact hctop 1 ⟨w.val, ht⟩ w.property.2
      · exact w.property.2
    rcases hw_cb.1 with hY' | ⟨q, hq, hfq⟩
    · exact Or.inl ⟨hY', hws⟩
    · obtain ⟨-, hq2⟩ := hsideRead q hq s (hfq.symm ▸ hws)
      have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 :=
        mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1))
      exact Or.inr ⟨q.1, hq1, Subtype.ext (by change f (radClamp2 q.1, 0) = _; rw [radClamp2_eq hq1, ← hq2]; exact hfq)⟩
  let xYsB : YsB := ⟨⟨x.val, hB12 x.property.1.2⟩, x.property.1.1, x.property.2⟩
  let yYsB : YsB := ⟨⟨y.val, hB12 y.property.1.2⟩, y.property.1.1, y.property.2⟩
  let δK : Path (⟨xYsB.val, Or.inl xYsB.property⟩ : (YsB ∪ fB '' closedBall 0 1 : Set B₂)) ⟨yYsB.val, Or.inl yYsB.property⟩ :=
    ⟨⟨fun t => ⟨⟨rC ⟨(δX t).val, (δX t).property.1⟩, (hrC_mem _).2⟩, hrC_side (δX t)⟩,
      ((hrC_cont.comp ((continuous_subtype_val.comp δX.continuous).subtype_mk fun t => (δX t).property.1)).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by change rC ⟨(δX 0).val, _⟩ = x.val; rw [hrC_Y _ (by rw [congrArg Subtype.val δX.source]; exact x.property.1.1)]; exact congrArg Subtype.val δX.source)),
      Subtype.ext (Subtype.ext (by change rC ⟨(δX 1).val, _⟩ = y.val; rw [hrC_Y _ (by rw [congrArg Subtype.val δX.target]; exact y.property.1.1)]; exact congrArg Subtype.val δX.target))⟩
  obtain ⟨δYsB, hδ_hom⟩ := diskAttachment_lifts_paths
    ((Res.closed.inter (isClosed_sideSet_uncond s)).preimage continuous_subtype_val) fB
    ((hf.comp (radClamp2_cont.prodMk continuous_const)).subtype_mk _)
    (fun u hu v hv huv => congrArg Prod.fst (hinj
      ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]; exact mem_closedBall_zero_iff.mp hu), le_rfl⟩
      ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), le_rfl⟩
      (by simpa only [fB, Subtype.ext_iff, radClamp2_eq hu, radClamp2_eq hv] using huv)))
    (by rintro _ ⟨v, hv, rfl⟩; change f (radClamp2 v, 0) ∈ Res.tail ∩ sideSet U s; rw [radClamp2_eq (sphere_subset_closedBall hv)]
        have hs : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
        exact ⟨Res.closed.frontier_subset (hbF ⟨(v, 0), ⟨hs, sphere_subset_closedBall hs, le_rfl⟩, rfl⟩), hflatSide v (sphere_subset_closedBall hv)⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hys; change f (radClamp2 v, 0) ∈ Res.tail ∩ sideSet U s at hys; rw [radClamp2_eq (ball_subset_closedBall hv)] at hys
        have hb' : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 :=
          mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
        exact hdY ⟨(v, 0), ⟨hb', ball_subset_closedBall hb', le_rfl⟩, rfl⟩ hys.1) xYsB yYsB δK
  let toCB : C((YsB ∪ fB '' closedBall 0 1 : Set B₂), CB) :=
    ⟨fun z => ⟨z.val.val, by
      rcases z.property with hys | ⟨v, hv, hfv⟩
      · exact Or.inl hys.1
      · refine Or.inr ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), le_rfl⟩, ?_⟩
        have := congrArg Subtype.val hfv; dsimp only [fB] at this; rwa [radClamp2_eq hv] at this, z.val.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let δY : Path (⟨x.val, ⟨x.property.1.1, hB12 x.property.1.2⟩, x.property.2⟩ : (Res.tail ∩ B₂ ∩ sideSet U s : Set (W U)))
      ⟨y.val, ⟨y.property.1.1, hB12 y.property.1.2⟩, y.property.2⟩ :=
    ⟨⟨fun t => ⟨(δYsB t).val.val, ⟨(δYsB t).property.1, (δYsB t).val.property⟩, (δYsB t).property.2⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).comp δYsB.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : YsB => w.val.val) δYsB.source),
      Subtype.ext (congrArg (fun w : YsB => w.val.val) δYsB.target)⟩
  refine ⟨hB12, δY, ?_⟩
  -- Homotopy in `CB` from `γ` to `δK.map toCB`, then `hδ_hom.symm.map toCB` to `δY`, then apply `rB`!
  let γCB : Path (⟨x.val, Or.inl x.property.1.1, hB12 x.property.1.2⟩ : CB) ⟨y.val, Or.inl y.property.1.1, hB12 y.property.1.2⟩ :=
    ⟨⟨fun t => ⟨(γ t).val, Or.inl (γ t).property.1, hB12 (γ t).property.2⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg Subtype.val γ.source), Subtype.ext (congrArg Subtype.val γ.target)⟩
  have h1 : Path.Homotopic γCB (δK.map toCB.continuous) :=
    ⟨{ toFun := fun q => ⟨rC (H q), hrC_mem (H q)⟩
       continuous_toFun := (hrC_cont.comp H.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by change rC (H (0, t)) = (γ t).val; rw [H.apply_zero t]; exact hrC_Y _ (γ t).property.1)
       map_one_left := fun t => Subtype.ext (by change rC (H (1, t)) = rC ⟨(δX t).val, (δX t).property.1⟩; rw [H.apply_one t]; rfl)
       prop' := fun t u hu => Subtype.ext (by change rC (H (t, u)) = (γ u).val; rw [H.eq_fst t hu]; exact hrC_Y _ (γ u).property.1) }⟩
  have h2 := (h1.trans (hδ_hom.symm.map toCB)).map rB
  have hL : γCB.map rB.continuous = γ.map (continuous_subtype_val.subtype_mk fun z => ⟨z.property.1, hB12 z.property.2⟩) :=
    Path.ext (funext fun t => Subtype.ext (hrB_on_Y (γCB t) (γ t).property.1))
  have hR : ((δYsB.map (continuous_subtype_val.subtype_mk fun z : YsB => Or.inl z.property)).map toCB.continuous).map rB.continuous =
      δY.map (continuous_subtype_val.subtype_mk fun z => z.property.1) :=
    Path.ext (funext fun t => Subtype.ext (hrB_on_Y _ (δYsB t).property.1))
  exact hL ▸ hR ▸ h2

end Poincare4D.H1.Handle.I4C