import I4VChartMoveHomotopy

/-!
# Homotopy-Retaining Path Transport by Convex-Ball `ChartMove`s (`I4VPathTransport`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `local_convex_ball_moves`: around any `x ∈ exterior A`, an open neighborhood `V` inside a single
   closed Euclidean ball `closedBall c r ⊆ e.target` (mapping into `exterior A`) in which every `y ∈ V`
   is reached from `x` by a `ChartMove` supported in that ball.
2. `path_convex_transport`: given ANY continuous path `η : Path p q` inside `exterior A`, produces
   `ms : List (ChartMove A)` with `composite ms p.val = q.val` such that for EVERY curve `α : Path a p`
   in `Dom N A` with `a.val ∉ exterior A`, `composite ms ∘ α` is path-homotopic rel `{a, q}` in
   `Dom N A` to `α.trans η`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4U Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Like `chartMove_of_supported`, additionally exposing `∀ w, w ∉ e.symm '' K → m.homeo w = w`. -/
theorem chartMove_of_supported_exact {X : Set (W U)} {A : ArcRequest X} {n : ℕ}
    (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hv : ContDiff ℝ ∞ (v : _ → _)) (hvi : ContDiff ℝ ∞ (v.symm : _ → _))
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hKt : K ⊆ d.data.chart.target)
    (hKO : ∀ z ∈ K, d.data.chart.symm z ∈ exterior A)
    (hoff : ∀ z, z ∉ K → v z = z) :
    ∃ m : ChartMove A,
      (∀ x ∈ d.data.chart.source, m.homeo x = d.data.chart.symm (v (d.data.chart x))) ∧
      (∀ x, x ∉ d.data.chart.symm '' K → m.homeo x = x) := by
  let e := d.data.chart
  obtain ⟨H, hL, hLs, hc, hci, hf, hfi⟩ := ARC.extend_supported_conjugation e v hK hKt hoff
  have htarget := ARC.mapsTo_of_fixed_outside v hKt hoff
  have htargeti := ARC.mapsTo_of_fixed_outside v.symm hKt (ARC.symm_fixed_outside v hoff)
  have hg := move_ambient_germ d v hv htarget H hL hLs hc hf
  have hgi := move_ambient_germ d v.symm hvi htargeti H.symm hL hLs hci hfi
  exact ⟨{
    dim := n, chart := e, euclidean := v, smooth := hv, smooth_symm := hvi
    local_support := ⟨K, hK, hKt, hoff⟩, homeo := H, conjugate := hc, conjugate_symm := hci
    support_set := e.symm '' K, compact_support := hL
    support_inside := fun x hx => ⟨hLs hx, by obtain ⟨z, hz, rfl⟩ := hx; exact hKO z hz⟩
    outside := hf, curve_smooth := curve_smooth_of_germs H hg
    curve_immersion := curve_immersion_of_inverse_germs H hg hgi
    curve_smooth_symm := curve_smooth_of_germs H.symm hgi
    curve_immersion_symm := curve_immersion_of_inverse_germs H.symm hgi hg }, hc, hf⟩

/-- Local convex-ball chart moves around any `x ∈ exterior A`: every `y ∈ V` is reached from `x`
by a `ChartMove` supported in the SAME closed ball `closedBall c r ⊆ e.target` with `V ⊆ e.symm '' closedBall c r`. -/
theorem local_convex_ball_moves {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (x : St A) (hx : x ∈ exterior A) :
    ∃ (V : Set (St A)) (n : ℕ) (e : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin n)))
      (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      IsOpen V ∧ x ∈ V ∧ 0 < r ∧ closedBall c r ⊆ e.target ∧
      (∀ z ∈ closedBall c r, e.symm z ∈ exterior A) ∧
      V ⊆ e.symm '' closedBall c r ∧
      ∀ y ∈ V, ∃ (m : ChartMove A) (v : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
        m.homeo x = y ∧
        (∀ z, z ∉ closedBall c r → v z = z) ∧
        (∀ w ∈ e.source, m.homeo w = e.symm (v (e w))) ∧
        (∀ w, w ∉ e.symm '' closedBall c r → m.homeo w = w) := by
  have hO := exterior_isOpen_of_neat N A
  have helper : ∀ {n : ℕ} (hn : 0 < n) (d : MoveStratumChart A (EuclideanSpace ℝ (Fin n))),
      x ∈ d.data.chart.source →
      ∃ (V : Set (St A)) (e : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin n)))
        (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
        IsOpen V ∧ x ∈ V ∧ 0 < r ∧ closedBall c r ⊆ e.target ∧
        (∀ z ∈ closedBall c r, e.symm z ∈ exterior A) ∧
        V ⊆ e.symm '' closedBall c r ∧
        ∀ y ∈ V, ∃ (m : ChartMove A) (v : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)),
          m.homeo x = y ∧
          (∀ z, z ∉ closedBall c r → v z = z) ∧
          (∀ w ∈ e.source, m.homeo w = e.symm (v (e w))) ∧
          (∀ w, w ∉ e.symm '' closedBall c r → m.homeo w = w) := by
    intro n hn d hxs
    let E := EuclideanSpace ℝ (Fin n)
    let : Nontrivial E := Module.nontrivial_of_finrank_pos (by simpa [E] using hn : 0 < Module.finrank ℝ E)
    let e := d.data.chart
    let T : Set E := e.target ∩ e.symm ⁻¹' exterior A
    have hT : IsOpen T := e.symm.continuousOn.isOpen_inter_preimage e.open_target hO
    have hxT : e x ∈ T := ⟨e.map_source hxs, by change e.symm (e x) ∈ exterior A; rwa [e.left_inv hxs]⟩
    obtain ⟨r, hr, hBall⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hT.mem_nhds hxT)
    let K : Set E := closedBall (e x) r
    have hKt : K ⊆ e.target := hBall.trans inter_subset_left
    have hKO : ∀ z ∈ K, e.symm z ∈ exterior A := fun _ hz => (hBall hz).2
    let p : E := e x + EuclideanSpace.single ⟨0, hn⟩ (r + 1)
    have hp : p ∉ K := by
      change ¬ dist p (e x) ≤ r
      rw [dist_eq_norm, show p - e x = EuclideanSpace.single ⟨0, hn⟩ (r + 1) by dsimp [p]; abel,
        show (EuclideanSpace.single ⟨0, hn⟩ (r + 1) : E) = PiLp.single 2 ⟨0, hn⟩ (r + 1) from rfl,
        PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r + 1)]
      linarith
    have hpne : e x ≠ p := fun h => hp (h ▸ mem_closedBall_self hr.le)
    obtain ⟨δ, hδ, hmove⟩ := ARC.local_ambient_move (O := ball (e x) r) isOpen_ball p (e x) (mem_ball_self hr) hpne
    let V := e.source ∩ e ⁻¹' (ball (e x) δ ∩ ball (e x) r)
    have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_ball.inter isOpen_ball)
    refine ⟨V, e, e x, r, hV, ⟨hxs, mem_ball_self hδ, mem_ball_self hr⟩, hr, hKt, hKO,
      fun y hy => ⟨e y, ball_subset_closedBall hy.2.2, e.left_inv hy.1⟩, fun y hy => ?_⟩
    obtain ⟨v, hv⟩ := hmove (e y) hy.2.1
    have hoff : ∀ z, z ∉ K → v.homeo z = z := fun z hz => v.outside z (fun h => hz (ball_subset_closedBall h))
    obtain ⟨m, hm, hout⟩ := chartMove_of_supported_exact d v.homeo v.smooth v.smooth_symm (isCompact_closedBall _ _) hKt hKO hoff
    exact ⟨m, v.homeo, by rw [hm x hxs]; change e.symm (v.homeo (e x)) = y; rw [hv, e.left_inv hy.1], hoff, hm, hout⟩
  have hp : A.placement = .interior ∨ ∃ s : Side, A.placement = .half s := by
    cases h : A.placement with
    | interior => exact Or.inl rfl
    | half s => exact Or.inr ⟨s, rfl⟩
    | mixed s => exact (A.not_mixed s h).elim
  rcases hp with hp | ⟨s, hp⟩
  · obtain ⟨d, hd⟩ := interior_move_chart hp x
    let L : (Euclidean4 × Disk 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
      (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4, Disk])).toContinuousLinearEquiv
    obtain ⟨d', hd'⟩ := d.recoord L x hd
    obtain ⟨V, e, c, r, hV, hxV, hr, hKt, hKO, hVL, hstep⟩ := helper (by decide) d' hd'
    exact ⟨V, 5, e, c, r, hV, hxV, hr, hKt, hKO, hVL, hstep⟩
  · have hs : ∃ d : MoveStratumChart A Euclidean4, x ∈ d.data.chart.source := by
      cases s with | bottom => exact bottom_move_chart hp x | top => exact top_move_chart hp x
    obtain ⟨d, hd⟩ := hs
    obtain ⟨V, e, c, r, hV, hxV, hr, hKt, hKO, hVL, hstep⟩ := helper (n := 4) (by decide) d hd
    exact ⟨V, 4, e, c, r, hV, hxV, hr, hKt, hKO, hVL, hstep⟩

/-- **HEADLINE**: Transporting along ANY path `η : Path p q` inside `exterior A` by a finite list
of convex-ball `ChartMove`s preserves the path-homotopy class `composite ms ∘ α ≃ α * η` in `Dom N A`! -/
theorem path_convex_transport {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    {p q : Dom N A} (η : Path p q) (hη : ∀ t, (η t).val ∈ exterior A) :
    ∃ (ms : List (ChartMove A)) (hq : composite ms p.val = q.val),
      ∀ (a : Dom N A) (ha : a.val ∉ exterior A) (α : Path a p),
        Path.Homotopic
          ((α.map (compositeDom N A ms).continuous).cast
            (Subtype.ext (composite_fixes_off_exterior ms ha).symm) (Subtype.ext hq.symm))
          (α.trans η) := by
  let cover (t : unitInterval) := local_convex_ball_moves N A (η t).val (hη t)
  let V (t : unitInterval) : Set (St A) := (cover t).choose
  have hV_open (t : unitInterval) : IsOpen (V t) :=
    (cover t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hV_mem (t : unitInterval) : (η t).val ∈ V t :=
    (cover t).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  obtain ⟨δ, hδ0, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := unitInterval))
    (fun t => (hV_open t).preimage (continuous_subtype_val.comp η.continuous))
    (fun t _ => mem_iUnion.mpr ⟨t, hV_mem t⟩)
  obtain ⟨M0, hM0⟩ := exists_nat_one_div_lt hδ0
  let M := M0 + 1
  have hMpos : 0 < M := Nat.succ_pos M0
  have hMreal : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hstep_in (k : ℕ) (hk : k < M) :
      ∃ t0 : unitInterval, ∀ u : unitInterval,
        (segPath η (gridPt M k) (gridPt M (k + 1)) u).val ∈ V t0 := by
    obtain ⟨t0, ht0⟩ := hleb (gridPt M k) (mem_univ _)
    refine ⟨t0, fun u => ht0 ?_⟩
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMreal).mpr (by exact_mod_cast hk.le)
    have h2 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMreal).mpr (by exact_mod_cast hk)
    change |(1 - (u : ℝ)) * min 1 ((k : ℝ) / (M : ℝ)) +
      (u : ℝ) * min 1 (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - min 1 ((k : ℝ) / (M : ℝ))| < δ
    rw [min_eq_right h1, min_eq_right h2]
    have hdiff : (1 - (u : ℝ)) * ((k : ℝ) / (M : ℝ)) +
        (u : ℝ) * (((k + 1 : ℕ) : ℝ) / (M : ℝ)) - ((k : ℝ) / (M : ℝ)) =
        (u : ℝ) * (1 / (M : ℝ)) := by push_cast; ring
    rw [hdiff, abs_of_nonneg (mul_nonneg u.property.1 (by positivity))]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) u.property.2) (by simpa [M] using hM0)
  -- Structural induction on `k ≤ M`
  have hind : ∀ k ≤ M, ∃ (ms : List (ChartMove A)) (hk : composite ms (η 0).val = (η (gridPt M k)).val),
      ∀ (a : Dom N A) (ha : a.val ∉ exterior A) (α : Path a (η 0)),
        Path.Homotopic
          ((α.map (compositeDom N A ms).continuous).cast
            (Subtype.ext (composite_fixes_off_exterior ms ha).symm) (Subtype.ext hk.symm))
          (α.trans (segPath η 0 (gridPt M k))) := by
    intro k; induction k with
    | zero =>
      intro _
      rw [gridPt_zero]
      refine ⟨[], rfl, fun a ha α => ?_⟩
      have hR : segPath η 0 0 = Path.refl (η 0) := by
        apply Path.ext; funext t; exact congrArg η (Subtype.ext (by simp [linTime]))
      rw [hR]
      convert (Path.Homotopic.trans_refl α).symm using 1
      apply Path.ext; funext t; rfl
    | succ k ih =>
      intro hkM
      obtain ⟨ms, hms_end, hms_hom⟩ := ih (Nat.le_of_succ_le hkM)
      obtain ⟨t0, ht0_seg⟩ := hstep_in k (Nat.lt_of_succ_le hkM)
      obtain ⟨n, e, c, r, _, hxV, _, hKt, hKO, hVL, hmoves⟩ := (cover t0).choose_spec
      let z : Dom N A := η t0
      let xk : Dom N A := η (gridPt M k)
      let xk1 : Dom N A := η (gridPt M (k + 1))
      have hxkV : xk.val ∈ V t0 := by simpa [segPath, linTime] using ht0_seg 0
      have hxk1V : xk1.val ∈ V t0 := by simpa [segPath, linTime] using ht0_seg 1
      obtain ⟨m1, v1, hm1, hv1off, hm1conj, hm1out⟩ := hmoves xk.val hxkV
      obtain ⟨m2, v2, hm2, hv2off, hm2conj, hm2out⟩ := hmoves xk1.val hxk1V
      have hm1s_conj : ∀ w ∈ e.source, m1.symm.homeo w = e.symm (v1.symm (e w)) := fun w hw => by
        have h1 : m1.homeo (e.symm (v1.symm (e w))) = w := by
          have hv1t : v1.symm (e w) ∈ e.target :=
            ARC.mapsTo_of_fixed_outside v1.symm hKt (ARC.symm_fixed_outside v1 hv1off) (e.map_source hw)
          rw [hm1conj _ (e.map_target hv1t), e.right_inv hv1t, v1.apply_symm_apply, e.left_inv hw]
        exact m1.homeo.symm_apply_eq.mpr h1.symm
      have hm1s_out : ∀ w, w ∉ e.symm '' closedBall c r → m1.symm.homeo w = w := fun w hw =>
        m1.homeo.symm_apply_eq.mpr (hm1out w hw).symm
      obtain ⟨H1, hH10, hH11, hH1off, _, hH1in⟩ := convex_chartMove_homotopic_id N e v1.symm hKt hKO
        (ARC.symm_fixed_outside v1 hv1off) m1.symm hm1s_conj hm1s_out
      obtain ⟨H2, hH20, hH21, hH2off, _, hH2in⟩ := convex_chartMove_homotopic_id N e v2 hKt hKO
        hv2off m2 hm2conj hm2out
      have hL_ext : e.symm '' closedBall c r ⊆ exterior A := by rintro _ ⟨u, hu, rfl⟩; exact hKO u hu
      have hm1s_eq : m1.symm.homeo xk.val = z.val := m1.homeo.symm_apply_eq.mpr hm1.symm
      have hnew_end : composite (ms ++ [m1.symm, m2]) (η 0).val = xk1.val := by
        rw [composite_append_apply, hms_end, composite_cons, composite_cons, composite_nil, hm1s_eq, hm2]
      refine ⟨ms ++ [m1.symm, m2], hnew_end, fun a ha α => ?_⟩
      let α1 : Path a xk := (α.map (compositeDom N A ms).continuous).cast
        (Subtype.ext (composite_fixes_off_exterior ms ha).symm) (Subtype.ext hms_end.symm)
      obtain ⟨hτ1_in, hhom1⟩ := chartMove_path_homotopic_trans_trace N m1.symm hL_ext H1 hH10 hH11 hH1off hH1in ha (hVL hxkV) α1
      let p1 : Dom N A := ⟨m1.symm.homeo xk.val, chartMove_preserves_dom N m1.symm xk.property⟩
      have hp1z : p1 = z := Subtype.ext hm1s_eq
      let α2 : Path a p1 := (α1.map (⟨fun w => ⟨m1.symm.homeo w.val, chartMove_preserves_dom N m1.symm w.property⟩,
        (m1.symm.homeo.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(Dom N A, Dom N A)).continuous).cast
        (Subtype.ext ((congrArg Subtype.val (hH1off 1 a fun h => ha (hL_ext h))).symm.trans (hH11 a))) rfl
      obtain ⟨hτ2_in, hhom2⟩ := chartMove_path_homotopic_trans_trace N m2 hL_ext H2 hH20 hH21 hH2off hH2in ha (hp1z ▸ hVL hxV) α2
      let q2 : Dom N A := ⟨m2.homeo p1.val, chartMove_preserves_dom N m2 p1.property⟩
      have hq2 : q2 = xk1 := Subtype.ext (by change m2.homeo (m1.symm.homeo xk.val) = xk1.val; rw [hm1s_eq, hm2])
      let τ1 : Path xk p1 := ⟨⟨fun u => H1 (u, xk), H1.continuous.comp (continuous_id.prodMk continuous_const)⟩, hH10 xk, Subtype.ext (hH11 xk)⟩
      let τ2 : Path p1 q2 := ⟨⟨fun u => H2 (u, p1), H2.continuous.comp (continuous_id.prodMk continuous_const)⟩, hH20 p1, Subtype.ext (hH21 p1)⟩
      let τ12 : Path xk xk1 := (τ1.trans τ2).cast rfl hq2.symm
      have hτ_seg : Path.Homotopic τ12 (segPath η (gridPt M k) (gridPt M (k + 1))) :=
        convex_ball_paths_homotopic N e hKt hKO τ12 _
          (fun u => by change ((τ1.trans τ2) u).val ∈ _; rw [Path.trans_apply]; split_ifs; exact hτ1_in _; exact hτ2_in _)
          (fun u => hVL (ht0_seg u))
      have hLHS_eq : (α.map (compositeDom N A (ms ++ [m1.symm, m2])).continuous).cast
          (Subtype.ext (composite_fixes_off_exterior (ms ++ [m1.symm, m2]) ha).symm) (Subtype.ext hnew_end.symm) =
          ((α2.map (⟨fun w => ⟨m2.homeo w.val, chartMove_preserves_dom N m2 w.property⟩,
            (m2.homeo.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(Dom N A, Dom N A)).continuous).cast
            (Subtype.ext ((congrArg Subtype.val (hH2off 1 a fun h => ha (hL_ext h))).symm.trans (hH21 a))) rfl).cast rfl hq2.symm := by
        apply Path.ext; funext t; apply Subtype.ext
        change composite (ms ++ [m1.symm, m2]) (α t).val = m2.homeo (m1.symm.homeo (composite ms (α t).val))
        rw [composite_append_apply, composite_cons, composite_cons, composite_nil]
      rw [hLHS_eq]
      have h2' := hhom2.pathCast rfl hq2.symm
      have h12 : Path.Homotopic ((α2.trans τ2).cast rfl hq2.symm) (α1.trans τ12) := by
        have hc : (α2.trans τ2).cast rfl hq2.symm = α2.trans (τ2.cast rfl hq2.symm) := by
          apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]
        rw [hc]
        have hc2 : α1.trans τ12 = α1.trans (τ1.trans (τ2.cast rfl hq2.symm)) := by
          apply Path.ext; funext t; simp only [τ12, Path.cast_coe, Path.trans_apply]
        rw [hc2]
        exact (hhom1.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc α1 τ1 (τ2.cast rfl hq2.symm))
      have h3 : Path.Homotopic (α1.trans τ12) ((α.trans (segPath η 0 (gridPt M k))).trans (segPath η (gridPt M k) (gridPt M (k + 1)))) :=
        (hms_hom a ha α).hcomp hτ_seg
      have h4 : Path.Homotopic ((α.trans (segPath η 0 (gridPt M k))).trans (segPath η (gridPt M k) (gridPt M (k + 1))))
          (α.trans (segPath η 0 (gridPt M (k + 1)))) :=
        (Path.Homotopic.trans_assoc α _ _).trans
          ((Path.Homotopic.refl α).hcomp (segPath_concat η 0 (gridPt M k) (gridPt M (k + 1))))
      exact (h2'.trans h12).trans (h3.trans h4)
  obtain ⟨ms, hmsM, hhomM⟩ := hind M le_rfl
  have hη0 : η 0 = p := η.source
  have hη1 : η (gridPt M M) = q := by rw [gridPt_self hMpos, η.target]
  have hq_eq : composite ms p.val = q.val := by
    rw [← congrArg Subtype.val hη0, hmsM, congrArg Subtype.val hη1]
  refine ⟨ms, hq_eq, fun a ha α => ?_⟩
  let α0 : Path a (η 0) := α.cast rfl hη0
  have hh := (hhomM a ha α0).pathCast rfl hη1.symm
  have hL : ((α0.map (compositeDom N A ms).continuous).cast
      (Subtype.ext (composite_fixes_off_exterior ms ha).symm) (Subtype.ext hmsM.symm)).cast rfl hη1.symm =
      (α.map (compositeDom N A ms).continuous).cast
        (Subtype.ext (composite_fixes_off_exterior ms ha).symm) (Subtype.ext hq_eq.symm) := by
    apply Path.ext; funext t; rfl
  have hR : (α0.trans (segPath η 0 (gridPt M M))).cast rfl hη1.symm = α.trans η := by
    apply Path.ext; funext t; simp only [α0, Path.cast_coe, Path.trans_apply]; split_ifs
    · rfl
    · exact congrArg η (Subtype.ext (by change (linTime 0 (gridPt M M) _ : ℝ) = _; rw [gridPt_self hMpos]; simp [linTime]))
  rwa [hL, hR] at hh

end Poincare4D.H1.Handle.I4V
