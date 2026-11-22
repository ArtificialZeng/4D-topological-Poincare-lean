import I4CBandHelpers

/-! Preserves `BandRelPi1From s B₁ B₂` across single `.half s` `k = 1` subtractions (`I4DBandRelPi1`). -/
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

lemma i4d_flat_mem_halfBall {v : Disk 3} (hv : v ∈ closedBall (0 : Disk 3) 1) :
    ((v, (0 : ℝ)) : Disk 3 × ℝ) ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {q | 0 ≤ q.2} :=
  ⟨mem_closedBall_zero_iff.mpr (by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]
    exact mem_closedBall_zero_iff.mp hv), (le_rfl : (0 : ℝ) ≤ 0)⟩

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
    hB12 (hO_cl (subset_closure ((Res.cocore 0).in_support (by
      have h' : f q ∈ (Res.cocore 0).set := hset ▸ ⟨q, hq, rfl⟩
      exact h'))))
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
      exact congrArg (fun z : (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)) => z.val) (hHscfix 1 ⟨w.val, Or.inr hD⟩ hfr)
    · rfl
  have hrB_cont : Continuous rB_fun := by
    let S1 : Set CB := {w | w.val ∈ Dset}
    let S2 : Set CB := {w | w.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w => w.property.1.symm : S1 ∪ S2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ (hDcomp.isClosed.preimage continuous_subtype_val)
        (Res.closed.preimage continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hin : Continuous (fun w : S1 => (⟨w.val.val, Or.inr w.property⟩ :
          (frontier Res.tail ∪ f '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)))) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      have hc : Continuous (fun w : S1 => (Hsc (1, ⟨w.val.val, Or.inr w.property⟩)).val) :=
        continuous_subtype_val.comp (Hsc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk hin))
      refine continuous_induced_rng.mpr (hc.congr fun w => ?_)
      change _ = (rB_fun w.val).val; dsimp only [rB_fun]; split_ifs with h <;> [rfl; exact False.elim (h w.property)]
    · rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_subtype_val).congr fun w => (hrB_on_Y w.val w.property).symm)
  let rB : C(CB, (Res.tail ∩ B₂ : Set (W U))) := ⟨rB_fun, hrB_cont⟩
  have hrC_mem (w : (X ∩ B₂ : Set (W U))) : rC w ∈ CB := by
    dsimp only [rC]; split_ifs with ht
    · refine ⟨?_, hT_sub (hTc 1 ⟨w.val, ht⟩)⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr (by rw [hset] at hcoc; exact hcoc)
    · exact ⟨Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩), w.property.2⟩
  -- Lift `rC ∘ δX` in `(Res.tail ∩ B₂ ∩ V_s) ∪ fFlat '' D³` to `Res.tail ∩ B₂ ∩ V_s` via `diskAttachment_lifts_paths`!
  let YsB : Set B₂ := {z : B₂ | z.val ∈ Res.tail ∩ sideSet U s}
  let fB : Disk 3 → B₂ := fun v => ⟨f (radClamp' v, 0), hf_in_B _ ⟨mem_closedBall_zero_iff.mpr
    (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]; exact mem_closedBall_zero_iff.mp (radClamp'_mem v)), (le_rfl : (0 : ℝ) ≤ 0)⟩⟩
  let : LocallyPathConnectedSpace (Res.tail ∩ sideSet U s : Set (W U)) :=
    I3A.side_tail_locallyPathConnected Res.neat s
  let : LocallyPathConnectedSpace YsB := lpc_inter_open hB₂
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
      exact Or.inr ⟨q.1, hq1, Subtype.ext (by change f (radClamp' q.1, 0) = _; rw [radClamp'_eq hq1, ← hq2]; exact hfq)⟩
  let xYsB : YsB := ⟨⟨x.val, hB12 x.property.1.2⟩, x.property.1.1, x.property.2⟩
  let yYsB : YsB := ⟨⟨y.val, hB12 y.property.1.2⟩, y.property.1.1, y.property.2⟩
  let δK : Path (⟨xYsB.val, Or.inl xYsB.property⟩ : (YsB ∪ fB '' closedBall 0 1 : Set B₂)) ⟨yYsB.val, Or.inl yYsB.property⟩ :=
    ⟨⟨fun t => ⟨⟨rC ⟨(δX t).val, (δX t).property.1⟩, (hrC_mem _).2⟩, hrC_side (δX t)⟩,
      ((hrC_cont.comp ((continuous_subtype_val.comp δX.continuous).subtype_mk fun t => (δX t).property.1)).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by change rC ⟨(δX 0).val, _⟩ = x.val; rw [hrC_Y _ (by change (δX 0).val ∈ Res.tail; rw [congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.source]; exact x.property.1.1)]; exact congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.source)),
      Subtype.ext (Subtype.ext (by change rC ⟨(δX 1).val, _⟩ = y.val; rw [hrC_Y _ (by change (δX 1).val ∈ Res.tail; rw [congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.target]; exact y.property.1.1)]; exact congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.target))⟩
  obtain ⟨δYsB, hδ_hom⟩ := diskAttachment_lifts_paths (Y := YsB)
    ((Res.closed.inter (isClosed_sideSet_uncond s)).preimage continuous_subtype_val) fB
    ((hf.comp (radClamp'_cont.prodMk continuous_const)).subtype_mk _)
    (fun u hu v hv huv => congrArg Prod.fst (hinj
      (i4d_flat_mem_halfBall hu) (i4d_flat_mem_halfBall hv)
      (by simpa only [fB, Subtype.ext_iff, radClamp'_eq hu, radClamp'_eq hv] using huv)))
    (by rintro _ ⟨v, hv, rfl⟩; change f (radClamp' v, 0) ∈ Res.tail ∩ sideSet U s; rw [radClamp'_eq (sphere_subset_closedBall hv)]
        have hs : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
        exact ⟨Res.closed.frontier_subset (hbF ⟨(v, 0), ⟨hs, sphere_subset_closedBall hs, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩), hflatSide v (sphere_subset_closedBall hv)⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hys; change f (radClamp' v, 0) ∈ Res.tail ∩ sideSet U s at hys; rw [radClamp'_eq (ball_subset_closedBall hv)] at hys
        have hb' : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 :=
          mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
        exact hdY ⟨(v, 0), ⟨hb', ball_subset_closedBall hb', (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩ hys.1) xYsB yYsB δK
  let toCB : C((YsB ∪ fB '' closedBall 0 1 : Set B₂), CB) :=
    ⟨fun z => ⟨z.val.val, by
      rcases z.property with hys | ⟨v, hv, hfv⟩
      · exact Or.inl hys.1
      · refine Or.inr ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), (le_rfl : (0 : ℝ) ≤ 0)⟩, ?_⟩
        have := congrArg (fun z : B₂ => z.val) hfv; dsimp only [fB] at this; rwa [radClamp'_eq hv] at this, z.val.property⟩,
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
      Subtype.ext (congrArg (fun z : (Res.tail ∩ B₁ : Set (W U)) => z.val) γ.source),
      Subtype.ext (congrArg (fun z : (Res.tail ∩ B₁ : Set (W U)) => z.val) γ.target)⟩
  have h1 : Path.Homotopic γCB (δK.map toCB.continuous) :=
    ⟨{ toFun := fun q => ⟨rC (H q), hrC_mem (H q)⟩
       continuous_toFun := (hrC_cont.comp H.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by change rC (H (0, t)) = (γ t).val; rw [H.apply_zero t]; exact hrC_Y _ (γ t).property.1)
       map_one_left := fun t => Subtype.ext (by change rC (H (1, t)) = rC ⟨(δX t).val, (δX t).property.1⟩; rw [H.apply_one t]; rfl)
       prop' := fun t u hu => Subtype.ext (by change rC (H (t, u)) = (γ u).val; rw [H.eq_fst t hu]; exact hrC_Y _ (γ u).property.1) }⟩
  obtain ⟨H2⟩ := h1.trans (hδ_hom.symm.map toCB)
  exact ⟨{ toFun := fun q => rB (H2 q)
           continuous_toFun := rB.continuous.comp H2.continuous
           map_zero_left := fun t => Subtype.ext (by
             change (rB (H2 (0, t))).val = (γ t).val; rw [H2.apply_zero t]; exact hrB_on_Y (γCB t) (γ t).property.1)
           map_one_left := fun t => Subtype.ext (by
             change (rB (H2 (1, t))).val = (δYsB t).val.val; rw [H2.apply_one t]; exact hrB_on_Y _ (δYsB t).property.1)
           prop' := fun t u hu => Subtype.ext (by
             change (rB (H2 (t, u))).val = (γ u).val; rw [H2.eq_fst t hu]; exact hrB_on_Y (γCB u) (γ u).property.1) }⟩

lemma h2GenBound_mono {n r₁ r₂ : ℕ} {Y : Set (W U)} (hle : r₁ ≤ r₂) (h : H2GenBound n r₁ Y) :
    H2GenBound n r₂ Y := let ⟨s, hc, hs⟩ := h; ⟨s, le_trans hc hle, hs⟩

lemma componentsMeetFrontier_of_nonempty_frontierSide (R : OriginalRealization U)
    {n b : ℕ} {Y : Set (W U)} (NY : NeatFrontier U Y) (hInv : InvUpTo 3 n Y)
    (hdp : {x | R.inputs.level b ≤ R.function x} ⊆ Y)
    (hne : (frontierSide (minusSide n) Y).Nonempty) :
    ComponentsMeetFrontier U (minusSide n) Y := by
  obtain ⟨y0, hy0fr, hy0s⟩ := hne
  have hy0Y : y0 ∈ Y := (neat_isClosed NY).frontier_subset hy0fr
  have hjoinY := H1I2.neat_all_joined R NY (hInv.1 (by decide)) b hdp
  have hEnd : EndComponents (sideSet U (minusSide n)) Y := by
    cases h : minusSide n
    · exact (hInv.2.1 (by decide)).1
    · exact (hInv.2.1 (by decide)).2
  intro x hx
  have hj : Joined (⟨⟨x, hx.1⟩, hx.2⟩ : {w : Y | w.val ∈ sideSet U (minusSide n)}) ⟨⟨y0, hy0Y⟩, hy0s⟩ :=
    hEnd.2 _ _ (hjoinY ⟨x, hx.1⟩ ⟨y0, hy0Y⟩)
  obtain ⟨p⟩ := hj
  let pS : Path (⟨x, hx⟩ : (Y ∩ sideSet U (minusSide n) : Set (W U))) ⟨y0, hy0Y, hy0s⟩ :=
    ⟨⟨fun t => ⟨(p t).val.val, (p t).val.property, (p t).property⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).comp p.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : {z : Y | z.val ∈ sideSet U (minusSide n)} => w.val.val) p.source),
      Subtype.ext (congrArg (fun w : {z : Y | z.val ∈ sideSet U (minusSide n)} => w.val.val) p.target)⟩
  exact ⟨y0, (connectedComponentIn_eq_image hx).symm.subset ⟨⟨y0, hy0Y, hy0s⟩, pathComponent_subset_component _ ⟨pS⟩, rfl⟩, hy0fr⟩

lemma diff_eq_step {X Y Z O B : Set (W U)} (hOB : O ⊆ B) (hYX : Y \ B = X \ B)
    (hout : Z \ O = Y \ O) : Z \ B = X \ B := by
  rw [← hYX]; ext w; constructor
  · rintro ⟨hwZ, hwB⟩; have hwO : w ∈ Z \ O := ⟨hwZ, fun ho => hwB (hOB ho)⟩; rw [hout] at hwO; exact ⟨hwO.1, hwB⟩
  · rintro ⟨hwY, hwB⟩; have hwO : w ∈ Y \ O := ⟨hwY, fun ho => hwB (hOB ho)⟩; rw [← hout] at hwO; exact ⟨hwO.1, hwB⟩

end Poincare4D.H1.Handle.I4C