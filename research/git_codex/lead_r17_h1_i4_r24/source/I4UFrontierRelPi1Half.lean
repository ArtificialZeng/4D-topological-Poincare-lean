import I4UFrontierRelPi1
import I4UDisk1Straighten

/-! Step-1 preservation of `FrontierRelPi1InBand` under single `.half s` `k = 1` handles (`I4UFrontierRelPi1Half`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4U
open Poincare4D.H1 Poincare4D.H1.Handle I4C I4S I4T
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Step 1 preservation: ANY single `.half s` `k = 1` subtraction with `closure O ⊆ B₂`
preserves `FrontierRelPi1InBand s B₂`. -/
theorem frontierRelPi1InBand_of_single_half_one {s : Side} {X B₂ : Set (W U)}
    (N : NeatFrontier U X) (hB₂ : IsOpen B₂) (hF : FrontierRelPi1InBand s B₂ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₂)
    (Res : HandleResultR2 X N .subtract S O) :
    FrontierRelPi1InBand s B₂ Res.tail := by
  let Y := Res.tail
  let T := trace .subtract X Y
  have hT_sub : T ⊆ B₂ := trace_subset_of_closure_subset N hF.1 hO_cl Res
  have hfrY_sub : frontier Y ⊆ B₂ := fun w hw =>
    hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  refine ⟨hfrY_sub, fun x y γ hγF => ?_⟩
  let XB := (X ∩ B₂ : Set (W U))
  let XS : Set XB := {z | z.val ∈ sideSet U s}
  let FX : Set XB := {z | z.val ∈ frontier X}
  -- Step 1: retract `γ` onto `frontier X ∪ (S 0).disk` via `Res.retract_core`, keeping endpoints in `XS`
  have huD : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨hcore_sub, Hcore, hcore0, hcoreT, hcore1, _, hcbot_c, hctop_c⟩ := Res.retract_core
  rw [huD] at hcore_sub hcore1
  have hcoreSide (u : unitInterval) (z : T) (hz : z.val ∈ sideSet U s) : Hcore (u, z) ∈ sideSet U s := by
    cases s with | bottom => exact hcbot_c u z hz | top => exact hctop_c u z hz
  have hγT (t : unitInterval) : (γ t).val ∈ T := ⟨Res.nested (Res.closed.frontier_subset (hγF t)), (hγF t).2⟩
  let Hsq : C(unitInterval × unitInterval, XB) :=
    ⟨fun q => ⟨Hcore (q.1, ⟨(γ q.2).val, hγT q.2⟩), (hcoreT q.1 _).1, hT_sub (hcoreT q.1 _)⟩,
      (Hcore.continuous.comp (continuous_fst.prodMk
        ((continuous_subtype_val.comp (γ.continuous.comp continuous_snd)).subtype_mk fun q => hγT q.2))).subtype_mk _⟩
  have hx0_s : (γ 0).val ∈ sideSet U s := by rw [congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.source]; exact x.property.2
  have hy0_s : (γ 1).val ∈ sideSet U s := by rw [congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.target]; exact y.property.2
  let x1 : XS := ⟨Hsq (1, 0), hcoreSide 1 _ hx0_s⟩
  let y1 : XS := ⟨Hsq (1, 1), hcoreSide 1 _ hy0_s⟩
  let γ1 : Path x1.val y1.val :=
    ⟨⟨fun t => Hsq (1, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩
  -- Step 2: straighten `γ1` into `XS` via `disk1_attachment_straightens_paths`
  have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
  have harc : attachArc (S 0).placement (S 0).k = sphere (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
  have hstr : (S 0).disk ⊆ sideSet U s := by
    have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
  let e1 : Disk 1 ≃ₗᵢ[ℝ] Disk (S 0).k := diskIso hk
  let fD : Disk 1 → XB := fun v =>
    ⟨(S 0).core (e1 (clampUnit v)),
      (hcore_sub (Or.inr ⟨_, hdom.symm ▸ (by simpa [e1.norm_map] using clampUnit_mem v), rfl⟩)).1,
      hT_sub (hcore_sub (Or.inr ⟨_, hdom.symm ▸ (by simpa [e1.norm_map] using clampUnit_mem v), rfl⟩))⟩
  have hγ1_mem (t : unitInterval) : γ1 t ∈ FX ∪ fD '' closedBall 0 1 := by
    rcases hcore1 ⟨(γ t).val, hγT t⟩ with hfr | ⟨v, hv, hfv⟩
    · exact Or.inl hfr
    · have hv' : v ∈ closedBall (0 : Disk (S 0).k) 1 := hdom ▸ hv
      have hvb : e1.symm v ∈ closedBall (0 : Disk 1) 1 := by
        simpa [mem_closedBall_zero_iff, e1.symm.norm_map] using hv'
      refine Or.inr ⟨e1.symm v, hvb, Subtype.ext ?_⟩
      change (S 0).core (e1 (clampUnit (e1.symm v))) = _
      rw [clampUnit_eq hvb, e1.apply_symm_apply]; exact hfv
  obtain ⟨δ1, hδ1⟩ := disk1_attachment_straightens_paths (F := FX) (S := XS)
    (isClosed_frontier.preimage continuous_subtype_val) fD
    (((S 0).smooth.continuous.comp (e1.continuous.comp clampUnit_cont)).subtype_mk _)
    (fun u hu v hv huv => e1.injective ((hdom ▸ (S 0).injOn)
      (by simpa [mem_closedBall_zero_iff, e1.norm_map] using hu)
      (by simpa [mem_closedBall_zero_iff, e1.norm_map] using hv)
      (by simpa only [fD, Subtype.ext_iff, clampUnit_eq hu, clampUnit_eq hv] using huv)))
    (by rintro _ ⟨v, hv, rfl⟩
        have hvb : e1 v ∈ closedBall (0 : Disk (S 0).k) 1 := by
          simpa [mem_closedBall_zero_iff, e1.norm_map] using sphere_subset_closedBall hv
        refine ⟨?_, ?_⟩
        · change (S 0).core (e1 (clampUnit v)) ∈ frontier X; rw [clampUnit_eq (sphere_subset_closedBall hv)]
          exact (S 0).attaching ⟨e1 v, harc.symm ▸ (by simpa [mem_sphere_zero_iff_norm, e1.norm_map] using hv), rfl⟩
        · change (S 0).core (e1 (clampUnit v)) ∈ sideSet U s; rw [clampUnit_eq (sphere_subset_closedBall hv)]
          exact hstr ⟨e1 v, hdom.symm ▸ hvb, rfl⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hfr
        change (S 0).core (e1 (clampUnit v)) ∈ frontier X at hfr
        rw [clampUnit_eq (ball_subset_closedBall hv)] at hfr
        have hv_in : e1 v ∈ coreDom (S 0).placement (S 0).k \ attachArc (S 0).placement (S 0).k := by
          rw [hdom, harc]; exact ⟨by simpa [mem_closedBall_zero_iff, e1.norm_map] using ball_subset_closedBall hv,
            fun hs => (mem_ball_zero_iff.mp hv).ne (by simpa [mem_sphere_zero_iff_norm, e1.norm_map] using hs)⟩
        exact hfr.2 ((S 0).side ⟨e1 v, hv_in, rfl⟩))
    (by rintro _ ⟨v, hv, rfl⟩
        change (S 0).core (e1 (clampUnit v)) ∈ sideSet U s; rw [clampUnit_eq hv]
        exact hstr ⟨e1 v, hdom.symm ▸ (by simpa [mem_closedBall_zero_iff, e1.norm_map] using hv), rfl⟩)
    (fun a b p hpF => by
      obtain ⟨δ, hδ⟩ := hF.2 ⟨a.val.val, a.val.property, a.property⟩ ⟨b.val.val, b.val.property, b.property⟩ p hpF
      exact ⟨δ.map (⟨fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩,
        (continuous_subtype_val.subtype_mk _).subtype_mk _⟩ : C((X ∩ B₂ ∩ sideSet U s : Set (W U)), XS)).continuous, hδ⟩)
    x1 y1 γ1 hγ1_mem
  -- Step 3: combine `square_edges_homotopic Hsq` with `hδ1` to get `δX` in `X ∩ B₂ ∩ sideSet U s`
  let xX : (X ∩ B₂ ∩ sideSet U s : Set (W U)) := ⟨x.val, ⟨Res.nested x.property.1.1, x.property.1.2⟩, x.property.2⟩
  let yX : (X ∩ B₂ ∩ sideSet U s : Set (W U)) := ⟨y.val, ⟨Res.nested y.property.1.1, y.property.1.2⟩, y.property.2⟩
  let xXS : XS := ⟨⟨x.val, Res.nested x.property.1.1, x.property.1.2⟩, x.property.2⟩
  let yXS : XS := ⟨⟨y.val, Res.nested y.property.1.1, y.property.1.2⟩, y.property.2⟩
  let pX : Path xXS x1 :=
    ⟨⟨fun u => ⟨Hsq (u, 0), hcoreSide u _ hx0_s⟩,
      (Hsq.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext (Subtype.ext ((hcore0 _).trans (congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.source))), rfl⟩
  let pY : Path yXS y1 :=
    ⟨⟨fun u => ⟨Hsq (u, 1), hcoreSide u _ hy0_s⟩,
      (Hsq.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext (Subtype.ext ((hcore0 _).trans (congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.target))), rfl⟩
  let δX : Path xX yX := ((pX.trans δ1).trans pY.symm).map
    (⟨fun z => ⟨z.val.val, z.val.property, z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩ :
      C(XS, (X ∩ B₂ ∩ sideSet U s : Set (W U)))).continuous
  let γX : Path (⟨xX.val, xX.property.1⟩ : XB) ⟨yX.val, yX.property.1⟩ :=
    γ.map (continuous_subtype_val.subtype_mk fun z => ⟨Res.nested z.property.1, z.property.2⟩)
  have h00 : (⟨xX.val, xX.property.1⟩ : XB) = Hsq (0, 0) :=
    Subtype.ext ((hcore0 _).trans (congrArg (fun w : (Y ∩ B₂ : Set (W U)) => w.val) γ.source)).symm
  have hsq_hom : Path.Homotopic ((pX.map continuous_subtype_val).trans γ1)
      (γX.trans (pY.map continuous_subtype_val)) := by
    have hcast := (square_edges_homotopic Hsq).pathCast h00 rfl
    have hL : ((⟨⟨fun t => Hsq (t, 0), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ :
        Path (Hsq (0, 0)) (Hsq (1, 0))).trans
        ⟨⟨fun t => Hsq (1, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩).cast h00 rfl =
        (pX.map continuous_subtype_val).trans γ1 := by
      apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs <;> rfl
    have hR : ((⟨⟨fun t => Hsq (0, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ :
        Path (Hsq (0, 0)) (Hsq (0, 1))).trans
        ⟨⟨fun t => Hsq (t, 1), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩).cast h00 rfl =
        γX.trans (pY.map continuous_subtype_val) := by
      apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
      · exact Subtype.ext (hcore0 _)
      · rfl
    rwa [hL, hR] at hcast
  have hγ_δX : Path.Homotopic γX (δX.map (⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩ :
      C((X ∩ B₂ ∩ sideSet U s : Set (W U)), XB)).continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    have hA := Path.Homotopic.Quotient.eq.mpr hsq_hom
    have hB := Path.Homotopic.Quotient.eq.mpr hδ1
    have hinv := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_symm (pY.map continuous_subtype_val))
    have href := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_refl γX)
    have heq : δX.map (⟨fun z => ⟨z.val, z.property.1⟩, continuous_subtype_val.subtype_mk _⟩ :
        C((X ∩ B₂ ∩ sideSet U s : Set (W U)), XB)).continuous =
        ((pX.map continuous_subtype_val).trans (δ1.map continuous_subtype_val)).trans
          (pY.map continuous_subtype_val).symm := by
      apply Path.ext; funext t; simp only [δX, Path.map_trans, Path.map_symm, Path.trans_apply]
      split_ifs <;> rfl
    rw [heq]; simp only [Path.Homotopic.Quotient.mk_trans] at hA hB hinv href ⊢
    rw [← href, ← hinv, ← Path.Homotopic.Quotient.trans_assoc, ← hA, hB]
  -- Step 4: retract homotopy `γX ≃ δX` into `Y ∩ B₂` via `Res.retract_cocore` + `D³` lift + `half_cocore_strong_retract`
  obtain ⟨H⟩ := hγ_δX
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, -, hTc, hc1, hcfix, hcbot, hctop⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  let rC (w : XB) : W U := if hw : w.val ∈ T then Hc (1, ⟨w.val, hw⟩) else w.val
  have hrC_Y (w : XB) (hy : w.val ∈ Y) : rC w = w.val := by
    dsimp only [rC]; split_ifs with ht
    · exact hcfix 1 ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hrC_cont : Continuous rC := by
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w : XB =>
      if hy : w.val ∈ Y then Or.inr hy else Or.inl ⟨w.property.1, fun hi => hy (interior_subset hi)⟩ :
      {w : XB | w.val ∈ T} ∪ {w : XB | w.val ∈ Y} = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_subtype_val.continuousOn.congr hrC_Y)
        (((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val)
        (Res.closed.preimage continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
      change Hc (1, ⟨w.val.val, w.property⟩) = rC w.val; dsimp only [rC]
      rw [dite_eq_left (show w.val.val ∈ T from w.property)]
  obtain ⟨fc, hfc, hinjC, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hfc_B : ∀ q ∈ closedBall (0 : Disk 3 × ℝ) 1 ∩ {z | 0 ≤ z.2}, fc q ∈ B₂ := fun q hq => by
    have h' : fc q ∈ (Res.cocore 0).set := hset.symm ▸ ⟨q, hq, rfl⟩
    exact hO_cl (subset_closure ((Res.cocore 0).in_support h'))
  let Dset : Set (W U) := fc '' (closedBall 0 1 ∩ {z | 0 ≤ z.2})
  have hDcomp : IsCompact Dset :=
    ((isCompact_closedBall (0 : Disk 3 × ℝ) 1).inter_right (isClosed_le continuous_const continuous_snd)).image hfc
  obtain ⟨Hsc, _, hHsc1, hHscfix⟩ :=
    half_cocore_strong_retract isClosed_frontier fc hfc hinjC hbF
      (hdY.trans fun _ hw hf' => hw (Res.closed.frontier_subset hf'))
  let CB : Set (W U) := (Y ∪ Dset) ∩ B₂
  let rB_fun (w : CB) : (Y ∩ B₂ : Set (W U)) :=
    if hD : w.val ∈ Dset then
      ⟨(Hsc (1, ⟨w.val, Or.inr hD⟩)).val, Res.closed.frontier_subset (hHsc1 _), hfrY_sub (hHsc1 _)⟩
    else ⟨w.val, w.property.1.resolve_right hD, w.property.2⟩
  have hrB_on_Y (w : CB) (hy : w.val ∈ Y) : (rB_fun w).val = w.val := by
    dsimp only [rB_fun]; split_ifs with hD
    · have hfr : w.val ∈ frontier Y := by
        obtain ⟨q, hq, hfq⟩ := hD
        rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hq.1) with h1 | hlt
        · exact hfq ▸ hbF ⟨q, ⟨mem_sphere_zero_iff_norm.mpr h1, hq⟩, rfl⟩
        · exact False.elim (hdY ⟨q, ⟨mem_ball_zero_iff.mpr hlt, hq⟩, hfq⟩ hy)
      exact congrArg (fun z : (frontier Y ∪ Dset : Set (W U)) => z.val) (hHscfix 1 ⟨w.val, Or.inr hD⟩ hfr)
    · rfl
  have hrB_cont : Continuous rB_fun := by
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w : CB => w.property.1.symm :
      {w : CB | w.val ∈ Dset} ∪ {w : CB | w.val ∈ Y} = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ (hDcomp.isClosed.preimage continuous_subtype_val)
        (Res.closed.preimage continuous_subtype_val))
    · rw [continuousOn_iff_continuous_domRestrict]
      have hin : Continuous (fun w : {w : CB | w.val ∈ Dset} =>
          (⟨w.val.val, Or.inr w.property⟩ : (frontier Y ∪ fc '' (closedBall 0 1 ∩ {q | 0 ≤ q.2}) : Set (W U)))) :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      exact continuous_induced_rng.mpr ((continuous_subtype_val.comp (Hsc.continuous.comp
        ((continuous_const (y := (1 : unitInterval))).prodMk hin))).congr fun w => by
          change _ = (rB_fun w.val).val; dsimp only [rB_fun]
          rw [dite_eq_left (show w.val.val ∈ Dset from w.property)]; rfl)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_subtype_val).congr
        fun w => (hrB_on_Y w.val w.property).symm)
  let rB : C(CB, (Y ∩ B₂ : Set (W U))) := ⟨rB_fun, hrB_cont⟩
  have hrC_mem (w : XB) : rC w ∈ CB := by
    dsimp only [rC]; split_ifs with ht
    · refine ⟨?_, hT_sub (hTc 1 ⟨w.val, ht⟩)⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr (by rw [hset] at hcoc; exact hcoc)
    · exact ⟨Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩), w.property.2⟩
  let YsB : Set B₂ := {z : B₂ | z.val ∈ Y ∩ sideSet U s}
  let fB : Disk 3 → B₂ := fun v => ⟨fc (clampUnit v, 0), hfc_B _ (i4d_flat_mem_halfBall (clampUnit_mem v))⟩
  let : LocallyPathConnectedSpace (Y ∩ sideSet U s : Set (W U)) := I3A.side_tail_locallyPathConnected Res.neat s
  let : LocallyPathConnectedSpace YsB := lpc_inter_open hB₂
  have : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := simplyConnectedSpace_sphere_disk3
  have hrC_side (w : (X ∩ B₂ ∩ sideSet U s : Set (W U))) :
      (⟨rC ⟨w.val, w.property.1⟩, (hrC_mem ⟨w.val, w.property.1⟩).2⟩ : B₂) ∈ YsB ∪ fB '' closedBall 0 1 := by
    have hws : rC ⟨w.val, w.property.1⟩ ∈ sideSet U s := by
      dsimp only [rC]; split_ifs with ht
      · cases s with | bottom => exact hcbot 1 ⟨w.val, ht⟩ w.property.2 | top => exact hctop 1 ⟨w.val, ht⟩ w.property.2
      · exact w.property.2
    rcases (hrC_mem ⟨w.val, w.property.1⟩).1 with hY' | ⟨q, hq, hfq⟩
    · exact Or.inl ⟨hY', hws⟩
    · obtain ⟨-, hq2⟩ := hsideRead q hq s (hfq.symm ▸ hws)
      have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 :=
        mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1))
      exact Or.inr ⟨q.1, hq1, Subtype.ext (by change fc (clampUnit q.1, 0) = _; rw [clampUnit_eq hq1, ← hq2]; exact hfq)⟩
  let xYsB : YsB := ⟨⟨x.val, x.property.1.2⟩, x.property.1.1, x.property.2⟩
  let yYsB : YsB := ⟨⟨y.val, y.property.1.2⟩, y.property.1.1, y.property.2⟩
  let δK : Path (⟨xYsB.val, Or.inl xYsB.property⟩ : (YsB ∪ fB '' closedBall 0 1 : Set B₂)) ⟨yYsB.val, Or.inl yYsB.property⟩ :=
    ⟨⟨fun t => ⟨⟨rC ⟨(δX t).val, (δX t).property.1⟩, (hrC_mem _).2⟩, hrC_side (δX t)⟩,
      ((hrC_cont.comp ((continuous_subtype_val.comp δX.continuous).subtype_mk fun t => (δX t).property.1)).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by
        have hs : (δX 0).val = x.val := congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.source
        exact (hrC_Y _ (hs.symm ▸ x.property.1.1)).trans hs)),
      Subtype.ext (Subtype.ext (by
        have ht : (δX 1).val = y.val := congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.target
        exact (hrC_Y _ (ht.symm ▸ y.property.1.1)).trans ht))⟩
  obtain ⟨δYsB, hδ_hom⟩ := diskAttachment_lifts_paths (Y := YsB)
    ((Res.closed.inter (isClosed_sideSet_uncond s)).preimage continuous_subtype_val) fB
    ((hfc.comp (clampUnit_cont.prodMk continuous_const)).subtype_mk _)
    (fun u hu v hv huv => congrArg Prod.fst (hinjC (i4d_flat_mem_halfBall hu) (i4d_flat_mem_halfBall hv)
      (by simpa only [fB, Subtype.ext_iff, clampUnit_eq hu, clampUnit_eq hv] using huv)))
    (by rintro _ ⟨v, hv, rfl⟩; change fc (clampUnit v, 0) ∈ Y ∩ sideSet U s; rw [clampUnit_eq (sphere_subset_closedBall hv)]
        have hs : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 := mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
        exact ⟨Res.closed.frontier_subset (hbF ⟨(v, 0), ⟨hs, sphere_subset_closedBall hs, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩), hflatSide v (sphere_subset_closedBall hv)⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hys; change fc (clampUnit v, 0) ∈ Y ∩ sideSet U s at hys; rw [clampUnit_eq (ball_subset_closedBall hv)] at hys
        have hb' : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 := mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
        exact hdY ⟨(v, 0), ⟨hb', ball_subset_closedBall hb', (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩ hys.1) xYsB yYsB δK
  let toCB : C((YsB ∪ fB '' closedBall 0 1 : Set B₂), CB) :=
    ⟨fun z => ⟨z.val.val, z.property.elim (fun hys => Or.inl hys.1) fun ⟨v, hv, hfv⟩ =>
      Or.inr ⟨(v, 0), i4d_flat_mem_halfBall hv, by have := congrArg (fun w : B₂ => w.val) hfv; dsimp only [fB] at this; rwa [clampUnit_eq hv] at this⟩, z.val.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let δY : Path x y :=
    ⟨⟨fun t => ⟨(δYsB t).val.val, ⟨(δYsB t).property.1, (δYsB t).val.property⟩, (δYsB t).property.2⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).comp δYsB.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun w : YsB => w.val.val) δYsB.source), Subtype.ext (congrArg (fun w : YsB => w.val.val) δYsB.target)⟩
  refine ⟨δY, ?_⟩
  let γCB : Path (⟨x.val, Or.inl x.property.1.1, x.property.1.2⟩ : CB) ⟨y.val, Or.inl y.property.1.1, y.property.1.2⟩ :=
    ⟨⟨fun t => ⟨(γ t).val, Or.inl (γ t).property.1, (γ t).property.2⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : (Y ∩ B₂ : Set (W U)) => z.val) γ.source), Subtype.ext (congrArg (fun z : (Y ∩ B₂ : Set (W U)) => z.val) γ.target)⟩
  have h1 : Path.Homotopic γCB (δK.map toCB.continuous) :=
    ⟨{ toFun := fun q => ⟨rC (H q), hrC_mem (H q)⟩, continuous_toFun := (hrC_cont.comp H.continuous).subtype_mk _
       map_zero_left := fun t => Subtype.ext (by change rC (H (0, t)) = (γ t).val; rw [H.apply_zero t]; exact hrC_Y _ (γ t).property.1)
       map_one_left := fun t => Subtype.ext (by change rC (H (1, t)) = rC ⟨(δX t).val, (δX t).property.1⟩; rw [H.apply_one t]; rfl)
       prop' := fun t u hu => Subtype.ext (by change rC (H (t, u)) = (γ u).val; rw [H.eq_fst t hu]; exact hrC_Y _ (γ u).property.1) }⟩
  obtain ⟨H2⟩ := h1.trans (hδ_hom.symm.map toCB)
  exact ⟨{ toFun := fun q => rB (H2 q), continuous_toFun := rB.continuous.comp H2.continuous
           map_zero_left := fun t => Subtype.ext (by change (rB (H2 (0, t))).val = (γ t).val; rw [H2.apply_zero t]; exact hrB_on_Y (γCB t) (γ t).property.1)
           map_one_left := fun t => Subtype.ext (by change (rB (H2 (1, t))).val = (δYsB t).val.val; rw [H2.apply_one t]; exact hrB_on_Y _ (δYsB t).property.1)
           prop' := fun t u hu => Subtype.ext (by change (rB (H2 (t, u))).val = (γ u).val; rw [H2.eq_fst t hu]; exact hrB_on_Y (γCB u) (γ u).property.1) }⟩

end Poincare4D.H1.Handle.I4U
