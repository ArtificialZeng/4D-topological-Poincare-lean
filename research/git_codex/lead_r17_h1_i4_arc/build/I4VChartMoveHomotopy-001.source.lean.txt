import I4UPathSubdiv
import ARCNeatMoves

/-!
# Convex-Ball Isotopy & Homotopy for `ChartMove`s (`I4VChartMoveHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `Dom N A`: working domain `{w : St A | w.val ∈ A.support ∧ N.ρ w.val ≤ N.c}`.
2. `convex_chartMove_homotopic_id`: any `ChartMove A` supported in a closed Euclidean ball
   `closedBall c r ⊆ e.target` (mapping into `exterior A`) is homotopic to `id` inside `Dom N A`,
   fixing every point outside the ball and every fixed point of `m.homeo`.
3. `convex_ball_paths_homotopic`: any two paths in `e.symm '' closedBall c r` with the same endpoints
   are path-homotopic rel endpoints inside `Dom N A`.
4. `chartMove_path_homotopic_trans_trace`: applying a convex-ball `ChartMove` to a path `α : Path a p`
   (with `a ∉ exterior A`) gives a path homotopic to `α` concatenated with the move's trace at `p`.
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

/-- Working homotopy domain inside `St A`: points of `A.support` on the exterior side or frontier of `X`. -/
def Dom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) : Set (St A) :=
  {w | w.val ∈ A.support ∧ N.ρ w.val ≤ N.c}

theorem exterior_subset_dom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) :
    exterior A ⊆ Dom N A := fun w hw => by
  have hlt : N.ρ w.val < N.c := lt_of_not_ge (fun hge => hw.2 (N.eq.symm.subset hge))
  exact ⟨hw.1, hlt.le⟩

theorem requestSource_mem_dom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) :
    requestSource A ∈ Dom N A :=
  ⟨A.in_support ⟨0, A.path.source⟩, ((neat_frontier_eq N).subset A.source_frontier).le⟩

theorem requestTarget_mem_dom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X) :
    requestTarget A ∈ Dom N A :=
  ⟨A.in_support ⟨1, A.path.target⟩, ((neat_frontier_eq N).subset A.target_frontier).le⟩

theorem chartMove_preserves_dom {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (m : ChartMove A) : MapsTo m.homeo (Dom N A) (Dom N A) := fun w hw => by
  by_cases hs : w ∈ m.support_set
  · exact exterior_subset_dom N A (m.preserves_exterior (m.support_inside hs).2)
  · rw [m.outside w hs]; exact hw

theorem composite_preserves_dom {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (ms : List (ChartMove A)) : MapsTo (composite ms) (Dom N A) (Dom N A) := by
  induction ms with
  | nil => exact fun _ hw => hw
  | cons m ms ih => exact fun _ hw => ih (chartMove_preserves_dom N m hw)

def compositeDom {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (ms : List (ChartMove A)) : C(Dom N A, Dom N A) :=
  ⟨fun w => ⟨composite ms w.val, composite_preserves_dom N ms w.property⟩,
    ((composite ms).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem composite_fixes_off_exterior {X : Set (W U)} {A : ArcRequest X}
    (ms : List (ChartMove A)) {w : St A} (hw : w ∉ exterior A) :
    composite ms w = w := (composite_fixes_near ms w hw).self_of_nhds

/-- Straight-line isotopy inside a closed Euclidean ball `closedBall c r ⊆ e.target` for any
supported conjugation `ChartMove`. -/
theorem convex_chartMove_homotopic_id {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    {n : ℕ} (e : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hKt : closedBall c r ⊆ e.target)
    (hKO : ∀ z ∈ closedBall c r, e.symm z ∈ exterior A)
    (hoff : ∀ z, z ∉ closedBall c r → v z = z)
    (m : ChartMove A)
    (hconj : ∀ x ∈ e.source, m.homeo x = e.symm (v (e x)))
    (hout : ∀ x, x ∉ e.symm '' closedBall c r → m.homeo x = x) :
    ∃ H : C(unitInterval × Dom N A, Dom N A),
      (∀ w, H (0, w) = w) ∧
      (∀ w, (H (1, w)).val = m.homeo w.val) ∧
      (∀ u w, w.val ∉ e.symm '' closedBall c r → H (u, w) = w) ∧
      (∀ u w, m.homeo w.val = w.val → H (u, w) = w) ∧
      (∀ u w, w.val ∈ e.symm '' closedBall c r → (H (u, w)).val ∈ e.symm '' closedBall c r) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Set E := closedBall c r
  let L : Set (St A) := e.symm '' K
  have hKcomp : IsCompact K := isCompact_closedBall c r
  have hLcomp : IsCompact L := hKcomp.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hLs : L ⊆ e.source := by rintro _ ⟨u, hu, rfl⟩; exact e.map_target (hKt hu)
  have hvK : MapsTo v K K := ARC.mapsTo_of_fixed_outside v subset_rfl hoff
  have hcomb (u : unitInterval) (x : St A) (hx : x ∈ e.source) :
      (1 - (u : ℝ)) • e x + (u : ℝ) • v (e x) ∈ e.target := by
    by_cases hK' : e x ∈ K
    · exact hKt (convex_closedBall c r hK' (hvK hK') (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel 1 _))
    · rw [hoff _ hK', ← add_smul, sub_add_cancel, one_smul]; exact e.map_source hx
  let Hraw (p : unitInterval × St A) : St A :=
    if p.2 ∈ e.source then e.symm ((1 - (p.1 : ℝ)) • e p.2 + (p.1 : ℝ) • v (e p.2)) else p.2
  have hH_off (u : unitInterval) (x : St A) (hxL : x ∉ L) : Hraw (u, x) = x := by
    dsimp only [Hraw]; split_ifs with hxs
    · have hK' : e x ∉ K := fun hk => hxL ⟨e x, hk, e.left_inv hxs⟩
      rw [hoff _ hK', ← add_smul, sub_add_cancel, one_smul, e.left_inv hxs]
    · rfl
  have hH_inL (u : unitInterval) (x : St A) (hxL : x ∈ L) : Hraw (u, x) ∈ L := by
    obtain ⟨z, hzK, rfl⟩ := hxL
    have hxs : e.symm z ∈ e.source := e.map_target (hKt hzK)
    dsimp only [Hraw]; rw [ite_eq_left hxs, e.right_inv (hKt hzK)]
    exact ⟨_, convex_closedBall c r hzK (hvK hzK) (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel 1 _), rfl⟩
  have hH_cont : Continuous Hraw := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u, x⟩
    by_cases hxs : x ∈ e.source
    · have hce : ContinuousAt (fun p : unitInterval × St A => e p.2) (u, x) :=
        ContinuousAt.comp (f := Prod.snd) (g := e) (e.continuousAt hxs) continuous_snd.continuousAt
      have hcv : ContinuousAt (fun p : unitInterval × St A => v (e p.2)) (u, x) :=
        ContinuousAt.comp (f := fun p : unitInterval × St A => e p.2) (g := v) v.continuous.continuousAt hce
      have hcu : ContinuousAt (fun p : unitInterval × St A => (p.1 : ℝ)) (u, x) :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have hc1 : ContinuousAt (fun p : unitInterval × St A => (1 - (p.1 : ℝ)) • e p.2 + (p.1 : ℝ) • v (e p.2)) (u, x) :=
        ((continuousAt_const.sub hcu).smul hce).add (hcu.smul hcv)
      have hc2 : ContinuousAt (fun p : unitInterval × St A => e.symm ((1 - (p.1 : ℝ)) • e p.2 + (p.1 : ℝ) • v (e p.2))) (u, x) :=
        ContinuousAt.comp (g := e.symm) (e.symm.continuousAt (hcomb u x hxs)) hc1
      refine hc2.congr ?_
      filter_upwards [(isOpen_univ.prod e.open_source).mem_nhds ⟨mem_univ u, hxs⟩] with p hp
      exact (ite_eq_left hp.2).symm
    · have hxL : x ∉ L := fun h => hxs (hLs h)
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hLcomp.isClosed.isOpen_compl).mem_nhds ⟨mem_univ u, hxL⟩] with p hp
      exact (hH_off p.1 p.2 hp.2).symm
  have hH_dom (p : unitInterval × Dom N A) : Hraw (p.1, p.2.val) ∈ Dom N A := by
    by_cases hxL : p.2.val ∈ L
    · obtain ⟨z, hzK, heq⟩ := hH_inL p.1 p.2.val hxL
      rw [← heq]; exact exterior_subset_dom N A (hKO z hzK)
    · rw [hH_off p.1 p.2.val hxL]; exact p.2.property
  let H : C(unitInterval × Dom N A, Dom N A) :=
    ⟨fun p => ⟨Hraw (p.1, p.2.val), hH_dom p⟩,
      (hH_cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  refine ⟨H, fun w => Subtype.ext ?_, fun w => ?_, fun u w hw => Subtype.ext (hH_off u w.val hw),
    fun u w hfix => Subtype.ext ?_, fun u w hw => hH_inL u w.val hw⟩
  · change Hraw (0, w.val) = w.val; dsimp only [Hraw]; split_ifs with hxs
    · simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]; exact e.left_inv hxs
    · rfl
  · change Hraw (1, w.val) = m.homeo w.val; dsimp only [Hraw]; split_ifs with hxs
    · simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]; exact (hconj w.val hxs).symm
    · exact (hout w.val fun h => hxs (hLs h)).symm
  · change Hraw (u, w.val) = w.val
    by_cases hxL : w.val ∈ L
    · have hxs : w.val ∈ e.source := hLs hxL
      have hv_eq : v (e w.val) = e w.val := by
        obtain ⟨z, hzK, hzw⟩ := hxL
        have hew : e w.val = z := by rw [← hzw, e.right_inv (hKt hzK)]
        have h1 : e.symm (v (e w.val)) = w.val := (hconj w.val hxs).symm.trans hfix
        have h2 := congrArg e h1
        rwa [e.right_inv (hKt (hvK (hew.symm ▸ hzK)))] at h2
      dsimp only [Hraw]; rw [ite_eq_left hxs, hv_eq, ← add_smul, sub_add_cancel, one_smul, e.left_inv hxs]
    · exact hH_off u w.val hxL

/-- Any two paths with the same endpoints inside a convex chart ball `e.symm '' closedBall c r ⊆ exterior A`
are path-homotopic rel endpoints inside `Dom N A`. -/
theorem convex_ball_paths_homotopic {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    {n : ℕ} (e : OpenPartialHomeomorph (St A) (EuclideanSpace ℝ (Fin n)))
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hKt : closedBall c r ⊆ e.target) (hKO : ∀ z ∈ closedBall c r, e.symm z ∈ exterior A)
    {x y : Dom N A} (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ e.symm '' closedBall c r)
    (hq : ∀ t, (q t).val ∈ e.symm '' closedBall c r) :
    Path.Homotopic p q := by
  have hLs : e.symm '' closedBall c r ⊆ e.source := by rintro _ ⟨u, hu, rfl⟩; exact e.map_target (hKt hu)
  have he_mem (w : St A) (hw : w ∈ e.symm '' closedBall c r) : e w ∈ closedBall c r := by
    obtain ⟨z, hz, rfl⟩ := hw; rwa [e.right_inv (hKt hz)]
  have hcomb (z : unitInterval × unitInterval) :
      (1 - (z.1 : ℝ)) • e (p z.2).val + (z.1 : ℝ) • e (q z.2).val ∈ closedBall c r :=
    convex_closedBall c r (he_mem _ (hp z.2)) (he_mem _ (hq z.2))
      (sub_nonneg.mpr z.1.property.2) z.1.property.1 (sub_add_cancel 1 _)
  have hcont_p : Continuous (fun t => e (p t).val) :=
    e.continuousOn.comp_continuous (continuous_subtype_val.comp p.continuous) (fun t => hLs (hp t))
  have hcont_q : Continuous (fun t => e (q t).val) :=
    e.continuousOn.comp_continuous (continuous_subtype_val.comp q.continuous) (fun t => hLs (hq t))
  have hcont : Continuous (fun z : unitInterval × unitInterval =>
      e.symm ((1 - (z.1 : ℝ)) • e (p z.2).val + (z.1 : ℝ) • e (q z.2).val)) :=
    e.symm.continuousOn.comp_continuous
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hcont_p.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hcont_q.comp continuous_snd)))
      (fun z => hKt (hcomb z))
  exact ⟨{
    toFun := fun z => ⟨e.symm ((1 - (z.1 : ℝ)) • e (p z.2).val + (z.1 : ℝ) • e (q z.2).val),
      exterior_subset_dom N A (hKO _ (hcomb z))⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact e.left_inv (hLs (hp t)))
    map_one_left := fun t => Subtype.ext (by
      simp only [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
      exact e.left_inv (hLs (hq t)))
    prop' := fun u t ht => Subtype.ext (by
      change e.symm ((1 - (u : ℝ)) • e (p t).val + (u : ℝ) • e (q t).val) = (p t).val
      have heq : (q t).val = (p t).val := by
        rcases ht with rfl | rfl
        · rw [q.source, p.source]
        · rw [q.target, p.target]
      rw [heq, ← add_smul, sub_add_cancel, one_smul]; exact e.left_inv (hLs (hp t))) }⟩

/-- Applying a convex-ball `ChartMove` `m` to a path `α : Path a p` (with `a ∉ exterior A`)
produces a path homotopic to `α` concatenated with the move's trace on `p` inside the ball. -/
theorem chartMove_path_homotopic_trans_trace {X : Set (W U)} (N : NeatFrontier U X) {A : ArcRequest X}
    (m : ChartMove A) {L : Set (St A)} (hL_ext : L ⊆ exterior A)
    (H : C(unitInterval × Dom N A, Dom N A))
    (hH0 : ∀ w, H (0, w) = w) (hH1 : ∀ w, (H (1, w)).val = m.homeo w.val)
    (hHoff : ∀ u w, w.val ∉ L → H (u, w) = w)
    (hHin : ∀ u w, w.val ∈ L → (H (u, w)).val ∈ L)
    {a p : Dom N A} (ha : a.val ∉ exterior A) (hpL : p.val ∈ L) (α : Path a p) :
    let q : Dom N A := ⟨m.homeo p.val, chartMove_preserves_dom N m p.property⟩
    let τ : Path p q :=
      ⟨⟨fun u => H (u, p), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        hH0 p, Subtype.ext (hH1 p)⟩
    (∀ u, (τ u).val ∈ L) ∧
    Path.Homotopic
      ((α.map (⟨fun w => ⟨m.homeo w.val, chartMove_preserves_dom N m w.property⟩,
        (m.homeo.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(Dom N A, Dom N A)).continuous).cast
        (Subtype.ext ((congrArg Subtype.val (hHoff 1 a fun h => ha (hL_ext h))).symm.trans (hH1 a))) rfl)
      (α.trans τ) := by
  intro q τ
  refine ⟨fun u => hHin u p hpL, ?_⟩
  let Hsq : C(unitInterval × unitInterval, Dom N A) :=
    ⟨fun z => H (z.1, α z.2), H.continuous.comp (continuous_fst.prodMk (α.continuous.comp continuous_snd))⟩
  have h00 : a = Hsq (0, 0) := by change a = H (0, α 0); rw [hH0, α.source]
  have h11 : q = Hsq (1, 1) := Subtype.ext (by change m.homeo p.val = (H (1, α 1)).val; rw [hH1, α.target])
  have hsq := (square_edges_homotopic Hsq).pathCast h00 h11
  have hL_eq : ((⟨⟨fun t => Hsq (t, 0), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩ :
      Path (Hsq (0, 0)) (Hsq (1, 0))).trans
      ⟨⟨fun t => Hsq (1, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩).cast h00 h11 =
      (Path.refl a).trans ((α.map (⟨fun w => ⟨m.homeo w.val, chartMove_preserves_dom N m w.property⟩,
        (m.homeo.continuous.comp continuous_subtype_val).subtype_mk _⟩ : C(Dom N A, Dom N A)).continuous).cast
        (Subtype.ext ((congrArg Subtype.val (hHoff 1 a fun h => ha (hL_ext h))).symm.trans (hH1 a))) rfl) := by
    apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · exact Subtype.ext (by
        change (H (_, α 0)).val = a.val; rw [α.source, hHoff _ a (fun h => ha (hL_ext h))])
    · exact Subtype.ext (hH1 (α _))
  have hR_eq : ((⟨⟨fun t => Hsq (0, t), Hsq.continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl, rfl⟩ :
      Path (Hsq (0, 0)) (Hsq (0, 1))).trans
      ⟨⟨fun t => Hsq (t, 1), Hsq.continuous.comp (continuous_id.prodMk continuous_const)⟩, rfl, rfl⟩).cast h00 h11 =
      α.trans τ := by
    apply Path.ext; funext t; simp only [Path.cast_coe, Path.trans_apply]; split_ifs
    · exact hH0 (α _)
    · exact congrArg (fun w => H (_, w)) α.target
  rw [hL_eq, hR_eq] at hsq
  exact (Path.Homotopic.refl_trans _).symm.trans hsq

end Poincare4D.H1.Handle.I4V
