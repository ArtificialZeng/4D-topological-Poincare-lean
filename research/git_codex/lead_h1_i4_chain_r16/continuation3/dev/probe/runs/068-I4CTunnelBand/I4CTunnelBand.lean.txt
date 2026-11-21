import I4CSingleInv3
import I4CInteriorArc

/-!
# Band preservation of frontier connectivity under single interior subtraction (`I4CTunnelBand`)

Proves unconditionally that if `frontier X ⊆ B` (open `B`) and all points of `frontier X` are
joined in `X ∩ B`, then after ANY single interior handle subtraction with `closure O ⊆ B`,
`frontier Res.tail ⊆ B` and all points of `frontier Res.tail` remain joined in `Res.tail ∩ B`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

lemma isOpen_band (R : OriginalRealization U) (m b : ℕ) : IsOpen (band R m b) :=
  (isOpen_lt continuous_const R.data.smooth.continuous).inter
    (isOpen_lt R.data.smooth.continuous continuous_const)

lemma exists_level_gt_on_compact (R : OriginalRealization U) {K : Set (W U)}
    (hK : IsCompact K) (h : ℕ) : ∃ b : ℕ, h ≤ b ∧ ∀ w ∈ K, R.function w < R.inputs.level b := by
  have hcov : K ⊆ ⋃ b : ℕ, {w | R.function w < R.inputs.level b} := fun w _ => by
    have hb := R.exhaustion.mem_find w; rw [R.exhaustion_eq] at hb
    exact mem_iUnion.mpr ⟨R.exhaustion.find w + 1, lt_of_le_of_lt hb ((R.inputs.lower _).trans (R.inputs.upper _))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun b : ℕ => {w | R.function w < R.inputs.level b})
    (fun _ => isOpen_lt R.data.smooth.continuous continuous_const) hcov
  have hmono : StrictMono R.inputs.level :=
    strictMono_nat_of_lt_succ (fun k => (R.inputs.lower k).trans (R.inputs.upper k))
  let b := max h (s.sup id)
  refine ⟨b, le_max_left _ _, fun w hw => ?_⟩
  have hw' := hs hw; simp only [mem_iUnion] at hw'
  obtain ⟨k, hks, hwk⟩ := hw'
  exact lt_of_lt_of_le hwk (hmono.monotone (le_trans (Finset.le_sup (f := id) hks) (le_max_right _ _)))

private def radClamp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v

private lemma radClamp_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    radClamp v ∈ closedBall (0 : E) 1 := by
  unfold radClamp; split_ifs with h
  · exact mem_closedBall_zero_iff.mpr h
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (lt_trans zero_lt_one (not_le.mp h)).ne']

private lemma radClamp_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ∈ closedBall (0 : E) 1) : radClamp v = v := by
  simp [radClamp, mem_closedBall_zero_iff.mp hv]

private lemma radClamp_cont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (radClamp (E := E)) := by
  have hc1 : ContinuousOn (radClamp (E := E)) {v | ‖v‖ ≤ 1} :=
    continuous_id.continuousOn.congr fun v hv => by simp [radClamp, show ‖v‖ ≤ 1 from hv]
  have hc2 : ContinuousOn (radClamp (E := E)) {v | 1 ≤ ‖v‖} :=
    ((continuous_norm.continuousOn.inv₀ fun v hv => by linarith [show (1 : ℝ) ≤ ‖v‖ from hv]).smul
      continuous_id.continuousOn).congr fun v hv => by
        unfold radClamp; split_ifs with hle
        · have h1 : ‖v‖ = 1 := le_antisymm hle hv; change v = ‖v‖⁻¹ • v; rw [h1, inv_one, one_smul]
        · rfl
  exact continuousOn_univ.mp ((eq_univ_of_forall fun v => le_total ‖v‖ 1 : {v : E | ‖v‖ ≤ 1} ∪ {v | 1 ≤ ‖v‖} = univ) ▸
    hc1.union_of_isClosed hc2 (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm))

/-- Preservation of `frontier Y ⊆ B` and `∀ a b : frontier Y, JoinedIn (Y ∩ B) a b`
under a single interior subtraction with `closure O ⊆ B`. -/
theorem band_frontier_joined_of_single_interior {X B : Set (W U)} (N : NeatFrontier U X)
    (hB : IsOpen B) (hfrX : frontier X ⊆ B) (hJ : ∀ a b : frontier X, JoinedIn (X ∩ B) a.val b.val)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (hO_cl : closure O ⊆ B)
    (Res : HandleResultR2 X N .subtract S O) :
    frontier Res.tail ⊆ B ∧ ∀ a b : frontier Res.tail, JoinedIn (Res.tail ∩ B) a.val b.val := by
  classical
  let T := trace .subtract X Res.tail
  have hT_sub : T ⊆ B := fun w ⟨hwX, hwNint⟩ => by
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
  have hfrY : frontier Res.tail ⊆ B := fun w hw => hT_sub ⟨Res.nested (Res.closed.frontier_subset hw), hw.2⟩
  refine ⟨hfrY, fun a b => ?_⟩
  have hto_fr (w : frontier Res.tail) : ∃ x : frontier X, JoinedIn (X ∩ B) w.val x.val := by
    have huS : (⋃ i : Fin 1, (S i).disk) = (S 0).disk := by
      ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
    obtain ⟨hsub, H, h0, hT, h1, -, -, -⟩ := Res.retract_core
    rw [huS] at hsub h1
    let wT : T := ⟨w.val, ⟨Res.nested (Res.closed.frontier_subset w.property), w.property.2⟩⟩
    have hj1 : JoinedIn (X ∩ B) w.val (H (1, wT)) :=
      ⟨⟨⟨fun t => H (t, wT), H.continuous.comp (continuous_id.prodMk continuous_const)⟩, h0 wT, rfl⟩,
        fun t => ⟨(hT t wT).1, hT_sub (hT t wT)⟩⟩
    rcases h1 wT with hfr | ⟨v, hv, hfv⟩
    · exact ⟨⟨H (1, wT), hfr⟩, hj1⟩
    · have hdom : coreDom (S 0).placement (S 0).k = closedBall (0 : Disk (S 0).k) 1 := by rw [hp]; rfl
      let e0 : Disk (S 0).k := PiLp.single 2 ⟨0, (S 0).one_le⟩ (1 : ℝ)
      have he0S : e0 ∈ sphere (0 : Disk (S 0).k) 1 := by simp [e0, PiLp.norm_single]
      have hatt : (S 0).core e0 ∈ frontier X := by have h := (S 0).attaching; rw [hp] at h; exact h ⟨e0, he0S, rfl⟩
      let seg (t : unitInterval) : Disk (S 0).k := (1 - (t : ℝ)) • v + (t : ℝ) • e0
      have hseg (t : unitInterval) : seg t ∈ closedBall 0 1 :=
        convex_closedBall 0 1 (hdom ▸ hv) (sphere_subset_closedBall he0S)
          (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
      have hj2 : JoinedIn (X ∩ B) (H (1, wT)) ((S 0).core e0) :=
        ⟨⟨⟨fun t => (S 0).core (seg t), (S 0).smooth.continuous.comp
          (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
            (continuous_subtype_val.smul continuous_const))⟩, by simp [seg, hfv], by simp [seg]⟩,
          fun t => have ht : (S 0).core (seg t) ∈ T := hsub (Or.inr ⟨seg t, hdom.symm ▸ hseg t, rfl⟩); ⟨ht.1, hT_sub ht⟩⟩
      exact ⟨⟨(S 0).core e0, hatt⟩, hj1.trans hj2⟩
  obtain ⟨xa, hxa⟩ := hto_fr a; obtain ⟨xb, hxb⟩ := hto_fr b
  obtain ⟨γXB, hγXB⟩ := hxa.trans ((hJ xa xb).trans hxb.symm)
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨hsubC, Hc, -, hTc, hc1, hcfix, -, -⟩ := Res.retract_cocore
  rw [huC] at hsubC hc1 hcfix
  let rC (w : (X ∩ B : Set (W U))) : W U := if hw : w.val ∈ T then Hc (1, ⟨w.val, hw⟩) else w.val
  have hrC_Y (w : (X ∩ B : Set (W U))) (hy : w.val ∈ Res.tail) : rC w = w.val := by
    dsimp only [rC]; split_ifs with ht
    · exact hcfix 1 ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hrC_cont : Continuous rC := by
    let E1 : Set (X ∩ B : Set (W U)) := {w | w.val ∈ T}
    let E2 : Set (X ∩ B : Set (W U)) := {w | w.val ∈ Res.tail}
    have hE1 : IsClosed E1 := ((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val
    have hE2 : IsClosed E2 := Res.closed.preimage continuous_subtype_val
    have hcov : E1 ∪ E2 = univ := eq_univ_of_forall fun w =>
      if hy : w.val ∈ Res.tail then Or.inr hy else Or.inl ⟨w.property.1, fun hi => hy (interior_subset hi)⟩
    refine continuousOn_univ.mp (hcov ▸ ContinuousOn.union_of_isClosed ?_
      (continuous_subtype_val.continuousOn.congr hrC_Y) hE1 hE2)
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
        change Hc (1, ⟨w.val.val, w.property⟩) = rC w.val
        dsimp only [rC]
        split_ifs with ht
        · rfl
        · exact False.elim (ht w.property)
  let c := Res.cocore 0
  have hdom : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by rw [hp]; rfl
  let YB : Set B := {z : B | z.val ∈ Res.tail}
  let fB : CD (S 0).k → B := fun v => ⟨c.map (radClamp v),
    hO_cl (subset_closure (c.in_support ⟨radClamp v, hdom.symm ▸ radClamp_mem v, rfl⟩))⟩
  have hfB_cont : Continuous fB := (c.continuous.comp radClamp_cont).subtype_mk _
  have hfB_inj : InjOn fB (closedBall 0 1) := fun u hu v hv huv =>
    (hdom ▸ c.injOn) hu hv (by simpa only [fB, Subtype.ext_iff, radClamp_eq hu, radClamp_eq hv] using huv)
  have hfB_att : fB '' sphere 0 1 ⊆ YB := by
    rintro _ ⟨v, hv, rfl⟩
    change c.map (radClamp v) ∈ Res.tail
    rw [radClamp_eq (sphere_subset_closedBall hv)]
    exact Res.closed.frontier_subset (c.boundary ⟨v, ⟨hv, hdom.symm ▸ sphere_subset_closedBall hv⟩, rfl⟩)
  have hfB_disj : fB '' ball 0 1 ⊆ YBᶜ := by
    rintro _ ⟨v, hv, rfl⟩ hy
    change c.map (radClamp v) ∈ Res.tail at hy
    rw [radClamp_eq (ball_subset_closedBall hv)] at hy
    have hin := c.inside ⟨v, ⟨hv, hdom.symm ▸ ball_subset_closedBall hv⟩, rfl⟩
    exact hin.2 (Res.closed.frontier_eq.symm ▸ ⟨hy, hin.1.2⟩)
  let : LocallyPathConnectedSpace Res.tail := H1I2.neat_locallyPathConnected Res.neat
  let eYB : YB ≃ₜ ({y : Res.tail | y.val ∈ B} : Set Res.tail) :=
    { toFun := fun z => ⟨⟨z.val.val, z.property⟩, z.val.property⟩
      invFun := fun y => ⟨⟨y.val.val, y.property⟩, y.val.property⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let : LocallyPathConnectedSpace YB := by
    have hO : LocallyPathConnectedSpace ({y : Res.tail | y.val ∈ B} : Set Res.tail) :=
      (hB.preimage continuous_subtype_val).locallyPathConnectedSpace
    refine ⟨fun x => Filter.hasBasis_iff.mpr fun s => ⟨fun hs => ?_, fun ⟨t, ⟨ht, _⟩, hts⟩ => Filter.mem_of_superset ht hts⟩⟩
    obtain ⟨U0, ⟨hU0_nhds, hU0_pc⟩, hU0_sub⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis (eYB x)).mem_iff.mp
        (eYB.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs))
    refine ⟨eYB ⁻¹' U0, ⟨eYB.continuous.continuousAt.preimage_mem_nhds hU0_nhds, ?_⟩, fun z hz => by
      have h := hU0_sub hz; simp only [mem_preimage, eYB.symm_apply_apply] at h; exact h⟩
    have himg : eYB.symm '' U0 = eYB ⁻¹' U0 := by
      ext z; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨u, hu, huz⟩ => by rw [← huz, eYB.apply_symm_apply]; exact hu,
        fun hz => ⟨eYB z, hz, eYB.symm_apply_apply z⟩⟩
    rw [← himg]; exact hU0_pc.image eYB.symm.continuous
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) :=
    simplyConnectedSpace_cdSphere (S 0).k (S 0).one_le (S 0).le_two
  have hYB_closed : IsClosed YB := Res.closed.preimage continuous_subtype_val
  obtain ⟨_, hrefj, _⟩ := diskAttachment_reflects hYB_closed fB hfB_cont hfB_inj hfB_att hfB_disj
  have hrC_in_K (w : (X ∩ B : Set (W U))) : rC w ∈ B ∧
      (⟨rC w, by dsimp only [rC]; split_ifs with ht; exact hT_sub (hTc 1 ⟨w.val, ht⟩); exact w.property.2⟩ : B) ∈
        YB ∪ fB '' closedBall 0 1 := by
    dsimp only [rC]; split_ifs with ht
    · refine ⟨hT_sub (hTc 1 ⟨w.val, ht⟩), ?_⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | ⟨v, hv, hfv⟩
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr ⟨v, hdom ▸ hv, Subtype.ext (by change c.map (radClamp v) = _; rw [radClamp_eq (hdom ▸ hv), hfv])⟩
    · have hy : w.val ∈ Res.tail := by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (interior_subset hi)⟩
      exact ⟨w.property.2, Or.inl hy⟩
  let aY : YB := ⟨⟨a.val, hfrY a.property⟩, Res.closed.frontier_subset a.property⟩
  let bY : YB := ⟨⟨b.val, hfrY b.property⟩, Res.closed.frontier_subset b.property⟩
  let γK : Path (⟨aY.val, Or.inl aY.property⟩ : (YB ∪ fB '' closedBall 0 1 : Set B)) ⟨bY.val, Or.inl bY.property⟩ :=
    ⟨⟨fun t => ⟨⟨rC ⟨γXB t, hγXB t⟩, (hrC_in_K _).1⟩, (hrC_in_K _).2⟩,
      ((hrC_cont.comp (γXB.continuous.subtype_mk hγXB)).subtype_mk _).subtype_mk _⟩,
      Subtype.ext (Subtype.ext (by
        have h0 := hrC_Y ⟨γXB 0, hγXB 0⟩ (show γXB 0 ∈ Res.tail by rw [γXB.source]; exact Res.closed.frontier_subset a.property)
        exact h0.trans γXB.source)),
      Subtype.ext (Subtype.ext (by
        have h1 := hrC_Y ⟨γXB 1, hγXB 1⟩ (show γXB 1 ∈ Res.tail by rw [γXB.target]; exact Res.closed.frontier_subset b.property)
        exact h1.trans γXB.target))⟩
  obtain ⟨γYB⟩ := hrefj aY bY ⟨γK⟩
  exact ⟨γYB.map (continuous_subtype_val.comp continuous_subtype_val),
    fun t => ⟨(γYB t).property, (γYB t).val.property⟩⟩

end Poincare4D.H1.Handle.I4C
