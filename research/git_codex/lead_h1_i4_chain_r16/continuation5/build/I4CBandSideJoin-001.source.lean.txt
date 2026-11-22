import I4CHalfMeetSide
import I4CHalfH2Iso
import I4CTunnelBand

/-! Band side-connectivity under single `.half s` `k = 1` subtractions (`I4CBandSideJoin`). -/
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

def radClamp' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
lemma radClamp'_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : radClamp' v ∈ closedBall (0 : E) 1 := by
  unfold radClamp'; split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (lt_trans zero_lt_one (not_le.mp h)).ne']
lemma radClamp'_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E} (hv : v ∈ closedBall (0 : E) 1) : radClamp' v = v := by
  simp [radClamp', mem_closedBall_zero_iff.mp hv]
lemma radClamp'_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] : Continuous (radClamp' (E := E)) := by
  have hc1 : ContinuousOn (radClamp' (E := E)) {v | ‖v‖ ≤ 1} := continuous_id.continuousOn.congr fun v hv => by simp [radClamp', show ‖v‖ ≤ 1 from hv]
  have hc2 : ContinuousOn (radClamp' (E := E)) {v | 1 ≤ ‖v‖} :=
    ((continuous_norm.continuousOn.inv₀ fun v hv => by linarith [show (1 : ℝ) ≤ ‖v‖ from hv]).smul continuous_id.continuousOn).congr fun v hv => by
      unfold radClamp'; split_ifs with hle
      · have h1 : ‖v‖ = 1 := le_antisymm hle hv; change v = ‖v‖⁻¹ • v; rw [h1, inv_one, one_smul]
      · rfl
  exact continuousOn_univ.mp ((eq_univ_of_forall fun v => le_total ‖v‖ 1 : {v : E | ‖v‖ ≤ 1} ∪ {v | 1 ≤ ‖v‖} = univ) ▸
    hc1.union_of_isClosed hc2 (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm))

lemma lpc_inter_open {Y B : Set (W U)} (hB : IsOpen B) [LocallyPathConnectedSpace Y] :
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

/-- Trace subset property: if `frontier X ⊆ B` and `closure O ⊆ B`, then `trace .subtract X Res.tail ⊆ B`. -/
lemma trace_subset_of_closure_subset {X B O : Set (W U)} (N : NeatFrontier U X)
    (hfrX : frontier X ⊆ B) (hO_cl : closure O ⊆ B)
    {j : ℕ} {S : Fin j → HandleSiteR2 X N .subtract} (Res : HandleResultR2 X N .subtract S O) :
    trace .subtract X Res.tail ⊆ B := fun w ⟨hwX, hwNint⟩ => by
  by_cases hwO : w ∈ closure O
  · exact hO_cl hwO
  · by_cases hwInt : w ∈ interior X
    · exfalso; apply hwNint
      have hV : interior X ∩ (closure O)ᶜ ⊆ Res.tail := fun y ⟨hyi, hyc⟩ => by
        have hy : y ∈ X \ O := ⟨interior_subset hyi, fun ho => hyc (subset_closure ho)⟩
        rw [← Res.outside] at hy; exact hy.1
      exact mem_interior.mpr ⟨interior X ∩ (closure O)ᶜ, hV,
        isOpen_interior.inter isClosed_closure.isOpen_compl, ⟨hwInt, hwO⟩⟩
    · exact hfrX ((neat_isClosed N).frontier_eq.symm ▸ ⟨hwX, hwInt⟩)

/-- Preserves `frontier Y ⊆ B` and `∀ a b : frontierSide s Y, JoinedIn (Y ∩ sideSet U s ∩ B) a b`
under any single `.half s` `k = 1` subtraction with `closure O ⊆ B`. -/
theorem band_side_joined_of_single_half_one {s : Side} {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (hfrX : frontier X ⊆ B)
    (hJ : ∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ B) a.val b.val)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .half s) (hk : (S 0).k = 1)
    {O : Set (W U)} (hO_cl : closure O ⊆ B)
    (Res : HandleResultR2 X N .subtract S O) :
    frontier Res.tail ⊆ B ∧
      ∀ a b : frontierSide s Res.tail, JoinedIn (Res.tail ∩ sideSet U s ∩ B) a.val b.val := by
  let T := trace .subtract X Res.tail
  have hT_sub : T ⊆ B := trace_subset_of_closure_subset N hfrX hO_cl Res
  have hfrY : frontier Res.tail ⊆ B := fun w hw => hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  refine ⟨hfrY, fun a b => ?_⟩
  have hstr : (S 0).disk ⊆ sideSet U s := by
    have h := (S 0).in_stratum; unfold HandleSiteR2.disk; rw [hp] at h ⊢; exact h
  have hto_fr (w : frontierSide s Res.tail) : ∃ x : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ B) w.val x.val := by
    have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
      ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
    obtain ⟨hsub, H, h0, hT, h1, -, hbot, htop⟩ := Res.retract_core
    rw [huS] at hsub h1
    let wT : T := ⟨w.val, ⟨Res.nested (Res.closed.frontier_subset w.property.1), w.property.1.2⟩⟩
    have hHs (t : unitInterval) : H (t, wT) ∈ sideSet U s := by
      cases s with | bottom => exact hbot t wT w.property.2 | top => exact htop t wT w.property.2
    have hj1 : JoinedIn (X ∩ sideSet U s ∩ B) w.val (H (1, wT)) :=
      ⟨⟨⟨fun t => H (t, wT), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h0 wT, rfl⟩,
        fun t => ⟨⟨(hT t wT).1, hHs t⟩, hT_sub (hT t wT)⟩⟩
    rcases h1 wT with hfr | ⟨v, hv, hfv⟩
    · exact ⟨⟨H (1, wT), hfr, hHs 1⟩, hj1⟩
    · have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
      let e0 : Disk (S 0).k := PiLp.single 2 ⟨0, (S 0).one_le⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk (S 0).k) 1 := by simp [e0, PiLp.norm_single]
      have hatt : (S 0).core e0 ∈ frontierSide s X :=
        ⟨by have h := (S 0).attaching; rw [hp] at h; exact h ⟨e0, he0S, rfl⟩,
          hstr ⟨e0, hdom.symm ▸ sphere_subset_closedBall he0S, rfl⟩⟩
      let seg (t : unitInterval) : Disk (S 0).k := (1 - (t : ℝ)) • v + (t : ℝ) • e0
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
        convex_closedBall 0 1 (hdom ▸ hv) (sphere_subset_closedBall he0S)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hj2 : JoinedIn (X ∩ sideSet U s ∩ B) (H (1, wT)) ((S 0).core e0) :=
        ⟨⟨⟨fun t => (S 0).core (seg t), (S 0).smooth.continuous.comp
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))⟩, by simp [seg, hfv], by simp [seg]⟩,
          fun t =>
            have hd' : (S 0).core (seg t) ∈ (S 0).disk := ⟨seg t, hdom.symm ▸ hseg t, rfl⟩
            have ht : (S 0).core (seg t) ∈ T := hsub (Or.inr hd')
            ⟨⟨ht.1, hstr hd'⟩, hT_sub ht⟩⟩
      exact ⟨⟨(S 0).core e0, hatt⟩, hj1.trans hj2⟩
  obtain ⟨xa, hxa⟩ := hto_fr a; obtain ⟨xb, hxb⟩ := hto_fr b
  obtain ⟨γXB, hγXB⟩ := hxa.trans ((hJ xa xb).trans hxb.symm)
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, -, hTc, hc1, hcfix, hcbot, hctop⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  let rC (w : (X ∩ sideSet U s ∩ B : Set (W U))) : W U := if hw : w.val ∈ T then Hc (1, ⟨w.val, hw⟩) else w.val
  have hrC_Y (w : (X ∩ sideSet U s ∩ B : Set (W U))) (hy : w.val ∈ Res.tail) : rC w = w.val := by
    dsimp only [rC]; split_ifs with ht
    · exact hcfix 1 ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hrC_cont : Continuous rC := by
    let E1 : Set (X ∩ sideSet U s ∩ B : Set (W U)) := {w | w.val ∈ T}
    let E2 : Set (X ∩ sideSet U s ∩ B : Set (W U)) := {w | w.val ∈ Res.tail}
    have hcov : E1 ∪ E2 = univ := eq_univ_of_forall fun w =>
      if hy : w.val ∈ Res.tail then Or.inr hy else Or.inl ⟨w.property.1.1, fun hi => hy (interior_subset hi)⟩
    refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_
      (continuous_subtype_val.continuousOn.congr hrC_Y)
      (((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val)
      (Res.closed.preimage continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
        change Hc (1, ⟨w.val.val, w.property⟩) = rC w.val; dsimp only [rC]
        split_ifs with ht <;> [rfl; exact False.elim (ht w.property)]
  obtain ⟨f, hf, hinj, hset, hbF, hdY, hsideRead, hflatSide⟩ :=
    cocore_half1_data Res.closed hp hk (Res.cocore 0)
  have hf_in_B : ∀ v ∈ closedBall (0 : Disk 3) 1, f (v, 0) ∈ B := fun v hv => by
    have hmem : f (v, 0) ∈ (Res.cocore 0).set := hset.symm ▸ ⟨(v, 0), ⟨mem_closedBall_zero_iff.mpr
      (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩
    exact hO_cl (subset_closure ((Res.cocore 0).in_support hmem))
  let YsB : Set B := {z : B | z.val ∈ Res.tail ∩ sideSet U s}
  let fB : Disk 3 → B := fun v => ⟨f (radClamp' v, 0), hf_in_B _ (radClamp'_mem v)⟩
  let : LocallyPathConnectedSpace (Res.tail ∩ sideSet U s : Set (W U)) :=
    I3A.side_tail_locallyPathConnected Res.neat s
  let : LocallyPathConnectedSpace YsB := lpc_inter_open hB
  have : SimplyConnectedSpace (sphere (0 : Disk 3) 1) := simplyConnectedSpace_sphere_disk3
  obtain ⟨_, hrefj, _⟩ := diskAttachment_reflects (Y := YsB)
    ((Res.closed.inter (isClosed_sideSet_uncond s)).preimage continuous_subtype_val) fB
    ((hf.comp (radClamp'_cont.prodMk continuous_const)).subtype_mk _)
    (fun u hu v hv huv => by
      have h1 : f (u, 0) = f (v, 0) := by simpa only [fB, Subtype.ext_iff, radClamp'_eq hu, radClamp'_eq hv] using huv
      exact congrArg Prod.fst (hinj
        ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg u)]; exact mem_closedBall_zero_iff.mp hu), (le_rfl : (0 : ℝ) ≤ 0)⟩
        ⟨mem_closedBall_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_closedBall_zero_iff.mp hv), (le_rfl : (0 : ℝ) ≤ 0)⟩ h1))
    (by rintro _ ⟨v, hv, rfl⟩
        change f (radClamp' v, 0) ∈ Res.tail ∩ sideSet U s; rw [radClamp'_eq (sphere_subset_closedBall hv)]
        have hs : (v, (0 : ℝ)) ∈ sphere (0 : Disk 3 × ℝ) 1 :=
          mem_sphere_zero_iff_norm.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_sphere_zero_iff_norm.mp hv)
        exact ⟨Res.closed.frontier_subset (hbF ⟨(v, 0), ⟨hs, sphere_subset_closedBall hs, (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩), hflatSide v (sphere_subset_closedBall hv)⟩)
    (by rintro _ ⟨v, hv, rfl⟩ hys
        change f (radClamp' v, 0) ∈ Res.tail ∩ sideSet U s at hys; rw [radClamp'_eq (ball_subset_closedBall hv)] at hys
        have hb' : (v, (0 : ℝ)) ∈ ball (0 : Disk 3 × ℝ) 1 :=
          mem_ball_zero_iff.mpr (by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact mem_ball_zero_iff.mp hv)
        exact hdY ⟨(v, 0), ⟨hb', ball_subset_closedBall hb', (le_rfl : (0 : ℝ) ≤ 0)⟩, rfl⟩ hys.1)
  have hrC_mem (w : (X ∩ sideSet U s ∩ B : Set (W U))) : rC w ∈ B ∧
      (⟨rC w, by dsimp only [rC]; split_ifs with ht; exact hT_sub (hTc 1 ⟨w.val, ht⟩); exact w.property.2⟩ : B) ∈
        YsB ∪ fB '' closedBall 0 1 := by
    dsimp only [rC]; split_ifs with ht
    · have hws : Hc (1, ⟨w.val, ht⟩) ∈ sideSet U s := by
        cases s with | bottom => exact hcbot 1 ⟨w.val, ht⟩ w.property.1.2 | top => exact hctop 1 ⟨w.val, ht⟩ w.property.1.2
      refine ⟨hT_sub (hTc 1 ⟨w.val, ht⟩), ?_⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | hcoc
      · exact Or.inl ⟨Res.closed.frontier_subset hfr, hws⟩
      · obtain ⟨q, hq, hfq⟩ := hset ▸ hcoc
        obtain ⟨-, hq2⟩ := hsideRead q hq s (hfq.symm ▸ hws)
        have hq1 : q.1 ∈ closedBall (0 : Disk 3) 1 :=
          mem_closedBall_zero_iff.mpr (le_trans (le_max_left _ _) (by simpa [Prod.norm_def] using mem_closedBall_zero_iff.mp hq.1))
        exact Or.inr ⟨q.1, hq1, Subtype.ext (by change f (radClamp' q.1, 0) = _; rw [radClamp'_eq hq1, ← hq2]; exact hfq)⟩
    · have hy : w.val ∈ Res.tail := by by_contra hn; exact ht ⟨w.property.1.1, fun hi => hn (interior_subset hi)⟩
      exact ⟨w.property.2, Or.inl ⟨hy, w.property.1.2⟩⟩
  let aY : YsB := ⟨⟨a.val, hfrY a.property.1⟩, Res.closed.frontier_subset a.property.1, a.property.2⟩
  let bY : YsB := ⟨⟨b.val, hfrY b.property.1⟩, Res.closed.frontier_subset b.property.1, b.property.2⟩
  let γK : Path (⟨aY.val, Or.inl aY.property⟩ : (YsB ∪ fB '' closedBall 0 1 : Set B)) ⟨bY.val, Or.inl bY.property⟩ :=
    ⟨⟨fun t => ⟨⟨rC ⟨γXB t, hγXB t⟩, (hrC_mem _).1⟩, (hrC_mem _).2⟩,
      ((hrC_cont.comp (γXB.continuous.subtype_mk hγXB)).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext ((hrC_Y _ (by change γXB 0 ∈ Res.tail; rw [γXB.source]; exact Res.closed.frontier_subset a.property.1)).trans γXB.source)),
      Subtype.ext (Subtype.ext ((hrC_Y _ (by change γXB 1 ∈ Res.tail; rw [γXB.target]; exact Res.closed.frontier_subset b.property.1)).trans γXB.target))⟩
  obtain ⟨γYB⟩ := hrefj aY bY ⟨γK⟩
  exact ⟨γYB.map (continuous_subtype_val.comp continuous_subtype_val),
    fun t => ⟨(γYB t).property, (γYB t).val.property⟩⟩

end Poincare4D.H1.Handle.I4C
