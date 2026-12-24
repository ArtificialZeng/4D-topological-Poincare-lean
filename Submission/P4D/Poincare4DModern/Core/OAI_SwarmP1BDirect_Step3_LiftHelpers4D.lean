import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6OuterContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 4C-1: Tower-to-Grope Lift Separation Helpers

Provides the self-contained topological and collar-separation helpers used by the inductive
OAI tower → `SmoothModelGrope4D` lift (`OAI_SwarmP1BDirect_Step3_LiftTowerToGrope4D`):
1. **`p1bStep3_grope_openCaps_disj_body`**: every `SmoothModelGrope4D` has `openCapsCarrier`
   disjoint from `bodyCarrier`.
2. **`p1bStep3_compact_sub_open_closure`**: compactly contained open thickening in `complexTwoSpace`.
3. **`p1bStep3_oai_tower_separatedBoxes`**: pairwise-disjoint open boxes `U_child o ⊆ U_box \ r.support`
   separating all children of an admissible `Tower.attach r h`.
4. **`p1bStep3_sameBoundaryGerm_polar_eq`** and **`p1bStep3_polarCollar_mem_open_of_support_sub`**:
   exact polar outer-collar germ agreement and open-neighborhood containment.
5. **`p1bStep3_oai_child_sideSeparatedBoxes`**: refines `U_child o` with a uniform pre-`η` signed
   normal-half-space shield `ρ_side > 0`, ensuring distinct handles AND opposite `.first`/`.second`
   sides of the same handle never enter sibling child boxes.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section LiftHelpers

/-- Every `SmoothModelGrope4D b d` has `openCapsCarrier` disjoint from `bodyCarrier`. -/
lemma p1bStep3_grope_openCaps_disj_body
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {d : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b d),
      Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G)
  | 0, _, C => C.open_disj_bdy
  | _ + 1, _, G =>
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

/-- In `complexTwoSpace`, any compact `K_c` inside an open `U` has a compactly contained open
neighborhood `O` (`K_c ⊆ O`, `IsCompact (closure O)`, `closure O ⊆ U`). -/
lemma p1bStep3_compact_sub_open_closure {K_c U : Set complexTwoSpace}
    (hKc : IsCompact K_c) (hUo : IsOpen U) (hKU : K_c ⊆ U) :
    ∃ O : Set complexTwoSpace,
      IsOpen O ∧ K_c ⊆ O ∧ IsCompact (closure O) ∧ closure O ⊆ U := by
  obtain ⟨δ, hδ0, hthick⟩ := hKc.exists_thickening_subset_open hUo hKU
  let O : Set complexTwoSpace := Metric.thickening (δ / 2) K_c
  have hOo : IsOpen O := Metric.isOpen_thickening
  have hKO : K_c ⊆ O := Metric.self_subset_thickening (by positivity) K_c
  have hcl_sub : closure O ⊆ U :=
    (Metric.closure_thickening_subset_cthickening (δ / 2) K_c).trans
      ((Metric.cthickening_subset_thickening' (by positivity) (by linarith) K_c).trans hthick)
  obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall (0 : complexTwoSpace)
  have hO_ball : O ⊆ closedBall (0 : complexTwoSpace) (R + δ / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := Metric.mem_thickening_iff.mp hx
    rw [mem_closedBall]
    have hyR : dist y 0 ≤ R := mem_closedBall.mp (hR hy)
    linarith [dist_triangle x y 0]
  have hcl_cpt : IsCompact (closure O) :=
    (isCompact_closedBall (0 : complexTwoSpace) (R + δ / 2)).of_isClosed_subset isClosed_closure
      (closure_minimal hO_ball isClosed_closedBall)
  exact ⟨O, hOo, hKO, hcl_cpt, hcl_sub⟩

/-- Pairwise-disjoint open boxes `U_child o ⊆ U_box \ r.support` separating all children of an
admissible `Tower.attach r h`. -/
lemma p1bStep3_oai_tower_separatedBoxes
    {r : TowerStage .uncapped} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible)
    {U_box : Set complexTwoSpace} (hUo : IsOpen U_box)
    (hUsub : (Tower.attach r h).interiorSupport ⊆ U_box) :
    ∃ U_child : r.Outlet → Set complexTwoSpace,
      (∀ o, IsOpen (U_child o)) ∧
      (∀ o, U_child o ⊆ U_box) ∧
      (∀ o, (h o).interiorSupport ⊆ U_child o) ∧
      (∀ o, Disjoint (U_child o) r.support) ∧
      Pairwise (fun o₁ o₂ => Disjoint (U_child o₁) (U_child o₂)) := by
  classical
  let _instF : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  have hne_supp : ∀ o : r.Outlet, ((h o).support).Nonempty := fun o =>
    ⟨(h o).attachingBoundary.chart ((1 : ℂ), (0 : ℂ)),
      (h o).inlet_subset ⟨((1 : ℂ), (0 : ℂ)), attachingCircle_iff.mpr ⟨by simp, rfl⟩, rfl⟩⟩
  let U_child : r.Outlet → Set complexTwoSpace := fun o =>
    (U_box \ r.support) ∩
      ⋂ o' : {o' : r.Outlet // o' ≠ o},
        {x : complexTwoSpace | Metric.infDist x (h o).support < Metric.infDist x (h o'.1).support}
  refine ⟨U_child, fun o => ?_, fun o x hx => hx.1.1, fun o x hx => ?_,
    fun o => Set.disjoint_left.mpr fun _ hx hr => hx.1.2 hr, fun o₁ o₂ hne => ?_⟩
  · exact (hUo.sdiff r.compact_support.isClosed).inter
      (isOpen_iInter_of_finite fun o' =>
        isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
  · have hx_int : x ∈ (Tower.attach r h).interiorSupport := (h o).nostrict.trans (hadm.inside o) hx
    refine ⟨⟨hUsub hx_int, Set.disjoint_left.mp (hadm.interior_disjoint o) hx⟩,
      mem_iInter.mpr fun ⟨o', ho'⟩ => ?_⟩
    have h0 : Metric.infDist x (h o).support = 0 := Metric.infDist_zero_of_mem ((h o).nostrict hx)
    have hnot : x ∉ (h o').support :=
      Set.disjoint_left.mp (hadm.sibling_interior_disjoint ho'.symm) hx
    have hpos : 0 < Metric.infDist x (h o').support := by
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := (h o').support)) with heq | hlt
      · exact (hnot (((h o').compact_support.isClosed.mem_iff_infDist_zero (hne_supp o')).mpr heq.symm)).elim
      · exact hlt
    change Metric.infDist x (h o).support < Metric.infDist x (h o').support
    rw [h0]; exact hpos
  · dsimp only; rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : Metric.infDist x (h o₁).support < Metric.infDist x (h o₂).support :=
      mem_iInter.mp hx1.2 ⟨o₂, hne.symm⟩
    have h2 : Metric.infDist x (h o₂).support < Metric.infDist x (h o₁).support :=
      mem_iInter.mp hx2.2 ⟨o₁, hne⟩
    exact lt_asymm h1 h2

/-- Any two `FramedCircle`s with `SameBoundaryGerm` agree on the entire polar outer collar
`1 - η / 8 ≤ ‖p.1‖ ≤ 1` for `η` and `ρ` small enough. -/
lemma p1bStep3_sameBoundaryGerm_polar_eq {g₁ g₂ : FramedCircle}
    (hgerm : SameBoundaryGerm g₁.chart g₂.chart) :
    ∃ δ_g : ℝ, 0 < δ_g ∧
      ∀ {η ρ sgn : ℝ}, 0 < η → η < δ_g → 0 < ρ → ρ < δ_g → |sgn| = 1 →
        ∀ {TW : Euc4 → Euc4},
          (∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖) →
          (∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2) →
          ∀ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ →
            g₁.chart (p1bStep3_polarCollarMap η ρ sgn (TW (handleToEuc4 p))) =
              g₂.chart (p1bStep3_polarCollarMap η ρ sgn (TW (handleToEuc4 p))) := by
  obtain ⟨V, hV_nhds, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V', hV'_o, hV'_sub, hV'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhds
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV'_o hV'_sub
  refine ⟨min (ε₀ / 4) (1 / 4), lt_min (by positivity) (by norm_num),
    fun {η ρ sgn} hη0 hη_lt hρ0 hρ_lt hsgn {TW} hTW_norm hTW_snd p hge => ?_⟩
  have hη_ε : η < ε₀ / 4 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_4 : η < 1 / 4 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hρ_ε : ρ < ε₀ / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_4 : ρ < 1 / 4 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  set u_t := (euc4ToEuc2Prod (TW (handleToEuc4 p))).1
  set v_t := (euc4ToEuc2Prod (TW (handleToEuc4 p))).2
  have hu_le : ‖u_t‖ ≤ 1 := by dsimp only [u_t]; rw [hTW_norm]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2
  have hu_lo : 1 - η / 8 ≤ ‖u_t‖ := by dsimp only [u_t]; rw [hTW_norm]; simpa [handleToEuc4] using hge
  have hv_le : ‖v_t‖ ≤ 1 := by dsimp only [v_t]; rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
  have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu_le hv_le
  set w := p1bStep3_polarCollarMap η ρ sgn (TW (handleToEuc4 p))
  have hw_eq : w = p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u_t, v_t)) := by
    simp [w, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hw2_le : ‖w.2‖ ≤ 2 * ρ := by rw [hw_eq]; exact hbd.2.1
  have hgt_euc : 1 - η / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u_t, v_t))).1‖ := by
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
  have hcos_le : Real.cos (v_t 1 / 8) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (v_t 1 / 8) := Real.neg_one_le_cos _
  have hρc : ρ * Real.cos (v_t 1 / 8) ≤ ρ := mul_le_of_le_one_right hρ0.le hcos_le
  have hρc_lo : -ρ ≤ ρ * Real.cos (v_t 1 / 8) := by nlinarith
  have hw1_eq : ‖w.1‖ = ‖u_t‖ - ρ * Real.cos (v_t 1 / 8) := by
    rw [hw_eq, p1bStep3_polarCollarMap_eq_outer hgt_euc]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep3_radNorm2D,
      p1bStep3_collarChi_one hη0 hu_lo, mul_one]
    have hr_pos : 0 < ‖u_t‖ - ρ * Real.cos (v_t 1 / 8) := by linarith
    have hu_pos : 0 < ‖u_t‖ := by linarith
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr_pos.le hu_pos.le),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hu_pos.ne']
  have h1_abs : |‖w.1‖ - 1| < ε₀ := by rw [abs_lt]; constructor <;> linarith
  have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
  have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
    rw [dist_eq_norm]
    have hsc := scale_radialDirection w.1
    have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
      rw [sub_smul, one_smul, hsc]
    rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
  have hw_V' : w ∈ V' := hε₀_thick (Metric.mem_thickening_iff.mpr
    ⟨((radialDirection w.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
      rw [Prod.dist_eq, hdist1, dist_zero_right]
      exact max_lt h1_abs (by linarith)⟩)
  exact hV_eq w (hV'_mem hw_V')

/-- For `g.support ⊆ U` (`IsOpen U`), the polar boundary `g.chart (p1bStep3_polarCollarMap ...)`
maps `attachingRegion` inside `U` for sufficiently small `ρ`. -/
lemma p1bStep3_polarCollar_mem_open_of_support_sub {g : FramedCircle} {U : Set complexTwoSpace}
    (hUo : IsOpen U) (hgU : g.support ⊆ U) :
    ∃ ρ_u : ℝ, 0 < ρ_u ∧
      ∀ {η ρ sgn : ℝ}, 0 < η → η < 1 / 2 → 0 < ρ → ρ < ρ_u → |sgn| = 1 →
        ∀ {TW : Euc4 → Euc4},
          (∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖) →
          (∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2) →
          ∀ p : attachingRegion,
            g.chart (p1bStep3_polarCollarMap η ρ sgn (TW (handleToEuc4 p.1))) ∈ U := by
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hO_open : IsOpen (e_g.source ∩ g.chart ⁻¹' U) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hUo
  have hO_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' U :=
    fun w hw => ⟨hg_src hw, hgU ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hO_open hO_sub
  refine ⟨min (ε₀ / 4) (1 / 4), lt_min (by positivity) (by norm_num),
    fun {η ρ sgn} hη0 hη1 hρ0 hρ_lt hsgn {TW} hTW_norm hTW_snd p => ?_⟩
  have hρ_ε : ρ < ε₀ / 4 := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_4 : ρ < 1 / 4 := lt_of_lt_of_le hρ_lt (min_le_right _ _)
  have hρ_rad : ρ < (1 - η / 2) / 2 := by linarith
  set u_t := (euc4ToEuc2Prod (TW (handleToEuc4 p.1))).1
  set v_t := (euc4ToEuc2Prod (TW (handleToEuc4 p.1))).2
  have hu1 : ‖u_t‖ = 1 := by dsimp only [u_t]; rw [hTW_norm]; simpa [handleToEuc4] using mem_sphere_zero_iff_norm.mp p.2
  have hv_le : ‖v_t‖ ≤ 1 := by dsimp only [v_t]; rw [hTW_snd]; simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2
  have hbd := p1bStep3_polarCollarMap_handle_bounds hη0 (by linarith) hρ0 hsgn hρ_rad hu1.le hv_le
  set w := p1bStep3_polarCollarMap η ρ sgn (TW (handleToEuc4 p.1))
  have hw_eq : w = p1bStep3_polarCollarMap η ρ sgn (euc2ProdToEuc4 (u_t, v_t)) := by
    simp [w, u_t, v_t, euc2ProdToEuc4_euc4ToEuc2Prod]
  have h1 : |‖w.1‖ - 1| ≤ ρ := by rw [hw_eq]; exact hbd.2.2 hu1
  have h2 : ‖w.2‖ ≤ 2 * ρ := by rw [hw_eq]; exact hbd.2.1
  have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
  have hdist1 : dist w.1 (radialDirection w.1).val = |‖w.1‖ - 1| := by
    rw [dist_eq_norm]
    have hsc := scale_radialDirection w.1
    have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
      rw [sub_smul, one_smul, hsc]
    rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one]
  exact (hε₀_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
    attachingCircle_iff.mpr ⟨hrad1, rfl⟩, by
      rw [Prod.dist_eq, hdist1, dist_zero_right]
      exact max_lt (by linarith) (by linarith)⟩)).2

/-- For `o : r.Outlet`, `(r.outletCircle o).support` lies inside `r.surface.image`. -/
lemma p1bStep3_outletCircle_support_sub_surface {m : StageType} (r : TowerStage m) (o : r.Outlet) :
    (r.outletCircle o).support ⊆ r.surface.image := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
  rw [TowerStage.outletCircle, r.surface.outgoingBoundary_eq o.1, r.freeFactorUntwisted o.1 o.2]
  simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
  let θw : unitCircle := ⟨w.1, mem_sphere_zero_iff_norm.mpr hw1⟩
  have hrad_eq : radialDirection w.1 = θw := by
    apply Subtype.ext; have hsc := scale_radialDirection w.1; rw [hw1, one_smul] at hsc; exact hsc
  refine ⟨r.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw),
    r.surface.sites.torus_mem_surface o.1.1.2 _
      (axes_subset_puncturedTorus (coordinateCircle_axes o.1.2 θw)), ?_⟩
  change r.surface.chart (r.surface.sites.torusInclusion o.1.1 (o.1.2.coordinateCircle θw), 0) = _
  congr 1; apply Prod.ext
  · simp only [TorusFactor.outletCoordinates, TorusFactor.coordinateCircle, hrad_eq, hw2,
      Complex.zero_re, circleParam_zero, Prod.map_apply]
  · simp only [TorusFactor.outletCoordinates, hw1, sub_self, hw2, Complex.zero_im,
      Prod.map_apply, id_eq]
    cases o.1.2 <;> simp only [TorusFactor.signedDistance, neg_zero, toComplex] <;>
      exact (show Complex.equivRealProdCLM.symm (0 : ℝ × ℝ) = 0 from map_zero _).symm

/-- Side-separated open child boxes `U_child o ⊆ U_box \ r.support` for an admissible
`Tower.attach r h`: in addition to being pairwise disjoint, there is a uniform `ρ_side > 0`
(independent of any future polar-collar width) such that every point on handle `o₂` exiting in
the signed half-space of `o₂.1.2` within normal radius `ρ_side` avoids `U_child o₁` for all
`o₁ ≠ o₂`. -/
lemma p1bStep3_oai_child_sideSeparatedBoxes
    {r : TowerStage .uncapped} {h : r.Outlet → Tower}
    (hadm : (Tower.attach r h).Admissible)
    {W U_box : Set complexTwoSpace}
    (hWo : IsOpen W) (hT_W : (Tower.attach r h).support ⊆ W)
    (hUbox_o : IsOpen U_box) (hUbox_sub : (Tower.attach r h).interiorSupport ⊆ U_box) :
    ∃ (U_child : r.Outlet → Set complexTwoSpace) (ρ_side : ℝ),
      0 < ρ_side ∧
      (∀ o, IsOpen (U_child o)) ∧
      (∀ o, U_child o ⊆ U_box) ∧
      (∀ o, (h o).interiorSupport ⊆ U_child o) ∧
      (∀ o, Disjoint (U_child o) r.support) ∧
      Pairwise (fun o₁ o₂ => Disjoint (U_child o₁) (U_child o₂)) ∧
      (∀ o₁ o₂ : r.Outlet, o₁ ≠ o₂ → ∀ (t : twoTorus) (w : ℂ),
        t ∈ puncturedTorus → ‖w‖ ≤ ρ_side →
        (o₂.1.2 = .first → 0 < w.re) → (o₂.1.2 = .second → w.re < 0) →
        r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∉ U_child o₁) := by
  classical
  let _instO : Fintype r.Outlet := Fintype.ofFinite r.Outlet
  let _instS : Fintype r.surface.sites.sites := r.surface.sites.finite.fintype
  have hr_W : r.surface.image ⊆ W := (subset_union_left.trans (Tower.stage h)).trans hT_W
  obtain ⟨U_c0, hUc0_o, hUc0_sub, hUc0_int, hUc0_disj, hUc0_pw⟩ :=
    p1bStep3_oai_tower_separatedBoxes hadm hUbox_o hUbox_sub
  obtain ⟨e_r, U_surf, _, _, ρ_tube0, hzero_src, _, he_eq, hUsurf_o, hsurf_sub, hρt0_pos, htube_sub0, _⟩ :=
    p1bStep3_oai_stage_openTube r.surface hWo hr_W
  let K_tor : r.surface.sites.sites → Set r.surface.sites.ambientSurface := fun p =>
    r.surface.sites.torusInclusion p.1 '' puncturedTorus
  let K_img : r.surface.sites.sites → Set complexTwoSpace := fun p =>
    r.surface.chart '' (K_tor p ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hKtor_cpt : ∀ p, IsCompact (K_tor p) := fun p =>
    isCompact_puncturedTorus.image_of_continuousOn
      ((r.surface.sites.diffeoOn_torusInclusion p.2).cont.mono puncturedTorus_subset_chart)
  have hKtor_sub : ∀ p, K_tor p ⊆ r.surface.sites.surface := fun p => by
    rintro _ ⟨t, ht, rfl⟩; exact r.surface.sites.torus_mem_surface p.2 t ht
  have hKimg_cpt : ∀ p, IsCompact (K_img p) := fun p =>
    ((hKtor_cpt p).prod isCompact_singleton).image_of_continuousOn
      (r.surface.diffeoOn.cont.mono fun _ hx => ⟨hKtor_sub p hx.1, hx.2⟩)
  have hKimg_ne : ∀ p, (K_img p).Nonempty := fun p =>
    ⟨r.surface.chart (r.surface.sites.torusInclusion p.1 (TorusFactor.first.coordinateCircle 1), 0),
      ⟨(r.surface.sites.torusInclusion p.1 (TorusFactor.first.coordinateCircle 1), 0),
        ⟨⟨_, axes_subset_puncturedTorus (coordinateCircle_axes .first 1), rfl⟩, rfl⟩, rfl⟩⟩
  have hKimg_pw : Pairwise (fun p q => Disjoint (K_img p) (K_img q)) := by
    intro p q hne; rw [Set.disjoint_left]
    rintro _ ⟨⟨s₁, w₁⟩, ⟨⟨t₁, ht₁, rfl⟩, hw₁⟩, rfl⟩ ⟨⟨s₂, w₂⟩, ⟨⟨t₂, ht₂, rfl⟩, hw₂⟩, hEq⟩
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    have h1 : (r.surface.sites.torusInclusion p.1 t₁, (0 : ℂ)) = (r.surface.sites.torusInclusion q.1 t₂, (0 : ℂ)) :=
      e_r.injOn
        (show (r.surface.sites.torusInclusion p.1 t₁, (0 : ℂ)) ∈ e_r.source from
          hzero_src ⟨r.surface.sites.torus_mem_surface p.2 t₁ ht₁, rfl⟩)
        (show (r.surface.sites.torusInclusion q.1 t₂, (0 : ℂ)) ∈ e_r.source from
          hzero_src ⟨r.surface.sites.torus_mem_surface q.2 t₂ ht₂, rfl⟩)
        (by rw [congrFun he_eq, congrFun he_eq]; exact hEq.symm)
    have h2 := r.surface.sites.torusInclusion_eq p.2 q.2
      (puncturedTorus_subset_chart ht₁) (puncturedTorus_subset_chart ht₂) (congrArg Prod.fst h1)
    exact hne (Subtype.ext h2.1)
  let V_img : r.surface.sites.sites → Set complexTwoSpace := fun p =>
    ⋂ q : {q : r.surface.sites.sites // q ≠ p},
      {x : complexTwoSpace | Metric.infDist x (K_img p) < Metric.infDist x (K_img q.1)}
  have hVimg_o : ∀ p, IsOpen (V_img p) := fun p =>
    isOpen_iInter_of_finite fun q => isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
  have hKimg_V : ∀ p, K_img p ⊆ V_img p := fun p x hx => mem_iInter.mpr fun ⟨q, hne⟩ => by
    change Metric.infDist x (K_img p) < Metric.infDist x (K_img q)
    rw [Metric.infDist_zero_of_mem hx]
    have hnot : x ∉ K_img q := Set.disjoint_left.mp (hKimg_pw hne.symm) hx
    rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := K_img q)) with heq | hlt
    · exact (hnot (((hKimg_cpt q).isClosed.mem_iff_infDist_zero (hKimg_ne q)).mpr heq.symm)).elim
    · exact hlt
  have hVimg_pw : Pairwise (fun p q => Disjoint (V_img p) (V_img q)) := fun p q hne =>
    Set.disjoint_left.mpr fun x h1 h2 => by
      have h1' : Metric.infDist x (K_img p) < Metric.infDist x (K_img q) := mem_iInter.mp h1 ⟨q, hne.symm⟩
      have h2' : Metric.infDist x (K_img q) < Metric.infDist x (K_img p) := mem_iInter.mp h2 ⟨p, hne⟩
      exact lt_asymm h1' h2'
  choose ρ_v hρv_pos hρv_sub using fun p : r.surface.sites.sites =>
    p1bStep3_oai_open_contains_surfaceSliceTube r.surface hWo hr_W (hKtor_cpt p) (hKtor_sub p) (hVimg_o p) (hKimg_V p)
  let A_sign : TorusFactor → Set (r.surface.sites.ambientSurface × ℂ)
    | .first => U_surf ×ˢ {w : ℂ | ‖w‖ < ρ_tube0 ∧ 0 < w.re}
    | .second => U_surf ×ˢ {w : ℂ | ‖w‖ < ρ_tube0 ∧ w.re < 0}
  have hAsign_o : ∀ f, IsOpen (A_sign f) := by
    intro f; cases f
    · exact hUsurf_o.prod ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_re))
    · exact hUsurf_o.prod ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt Complex.continuous_re continuous_const))
  have hAsign_sub : ∀ f, A_sign f ⊆ e_r.source := by
    intro f; cases f <;> exact fun _ hx => (htube_sub0 ⟨hx.1, mem_ball_zero_iff.mpr hx.2.1⟩).1
  let H_sign : TorusFactor → Set complexTwoSpace := fun f => e_r '' A_sign f
  have hHsign_o : ∀ f, IsOpen (H_sign f) := fun f => e_r.isOpen_image_of_subset_source (hAsign_o f) (hAsign_sub f)
  have hHsign_disj : ∀ f₁ f₂, f₁ ≠ f₂ → Disjoint (H_sign f₁) (H_sign f₂) := by
    intro f₁ f₂ hne; rw [Set.disjoint_left]
    rintro _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, hEq⟩
    have ha : a₁ = a₂ := e_r.injOn (hAsign_sub f₁ ha₁) (hAsign_sub f₂ ha₂) hEq.symm
    subst ha
    cases f₁ <;> cases f₂
    · exact hne rfl
    · linarith [ha₁.2.2, ha₂.2.2]
    · linarith [ha₁.2.2, ha₂.2.2]
    · exact hne rfl
  have hRem_ex : ∀ o : r.Outlet, ∃ ρ_rem > 0,
      (h o).interiorSupport ⊆
        (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_rem)))ᶜ ∪
        (V_img o.1.1 ∩ H_sign o.1.2) := by
    intro o
    cases hho : h o with
    | terminal g =>
      exact ⟨1, zero_lt_one, by rw [Tower.interior_leaf]; exact empty_subset _⟩
    | @attach m₁ r₁ h₁ =>
      have hadm₁ : (Tower.attach r₁ h₁).Admissible := hho ▸ hadm.sub o
      have hgerm : SameBoundaryGerm r₁.surface.attachingBoundary.chart (r.outletCircle o).chart := by
        have h0 := hadm.entry o; rwa [hho] at h0
      obtain ⟨Vg, hVg_nhds, hVg_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
      obtain ⟨Vg', hVg'_o, hVg'_sub, hVg'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVg_nhds
      obtain ⟨δ_g, hδg0, hδg_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVg'_o hVg'_sub
      obtain ⟨η₁, hη₁0, hη₁_half, hη₁_sites⟩ := p1bStep3_sites_exists_eta r₁.surface.sites
      let ε₁ : ℝ := min (η₁ / 2) (min (δ_g / 2) (min (ρ_tube0 / 2) (ρ_v o.1.1)))
      have hε₁0 : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (hρv_pos o.1.1)))
      have hε₁_η : ε₁ < η₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε₁_half : ε₁ < 1 / 2 := lt_trans hε₁_η hη₁_half
      have hε₁_g : ε₁ < δ_g := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
      have hε₁_t0 : ε₁ < ρ_tube0 :=
        lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
      have hε₁_v : ε₁ ≤ ρ_v o.1.1 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hε₁_sites : ∀ p ∈ r₁.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - ε₁ :=
        fun p hp => by linarith [hη₁_sites p hp]
      obtain ⟨hKs1_cpt, hKs1_sub, hKs1_disj⟩ :=
        p1bStep3_oai_surface_innerCore_compact r₁.surface hε₁0 hε₁_half hε₁_sites
      let K_s1 : Set r₁.surface.sites.ambientSurface :=
        r₁.surface.sites.planeInclusion '' (r₁.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - ε₁ / 8)) ∪
          ⋃ p ∈ r₁.surface.sites.sites, r₁.surface.sites.torusInclusion p '' puncturedTorus
      let _instS1 : Fintype r₁.surface.sites.sites := r₁.surface.sites.finite.fintype
      let _instO1 : Fintype r₁.Outlet := Fintype.ofFinite r₁.Outlet
      let K_caps : Set complexTwoSpace :=
        if m₁ = .partiallyCapped then ⋃ p : r₁.surface.sites.sites, (r₁.cap p.1).image else ∅
      let K_rem : Set complexTwoSpace :=
        r₁.surface.chart '' (K_s1 ×ˢ ({(0 : ℂ)} : Set ℂ)) ∪ K_caps ∪ ⋃ j : r₁.Outlet, (h₁ j).support
      have hKrem_cpt : IsCompact K_rem := by
        refine ((hKs1_cpt.prod isCompact_singleton).image_of_continuousOn
          (r₁.surface.diffeoOn.cont.mono fun _ hx => ⟨hKs1_sub hx.1, hx.2⟩)).union ?_ |>.union
          (isCompact_iUnion fun j => (h₁ j).compact_support)
        dsimp only [K_caps]; split_ifs
        · exact isCompact_iUnion fun p =>
            (r₁.cap p.1).sites.isCompact_surface.image_of_continuousOn (r₁.cap p.1).continuousOn_parametrization
        · exact isCompact_empty
      have hKrem_sub : K_rem ⊆ (Tower.attach r₁ h₁).interiorSupport := by
        refine union_subset (union_subset ?_ ?_) (iUnion_subset fun j x hx => ?_)
        · rintro x ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          exact Tower.stageInterior_subset h₁ (Or.inl ⟨⟨s, hKs1_sub hs, rfl⟩,
            Set.disjoint_left.mp hKs1_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
        · dsimp only [K_caps]; split_ifs with hm₁
          · refine iUnion_subset fun p => (r₁.caps hm₁ p.2).trans (Tower.stageInterior_subset h₁)
          · exact empty_subset _
        · refine ⟨Tower.child_subset h₁ j hx, fun hb => ?_⟩
          have hmem_int : x ∈ r₁.interiorSupport :=
            hadm₁.entry_interiorSupport j (hadm₁.contact j ▸ ⟨r₁.inlet_subset hb, hx⟩)
          rw [r₁.interiorSupport_eq] at hmem_int
          exact hmem_int.2 hb
      have hKrem_disj : Disjoint K_rem r.surface.image :=
        (hadm.interior_disjoint o).mono (hho ▸ hKrem_sub) r.body
      obtain ⟨ρ_rem, hρrem0, hρrem_disj⟩ :=
        p1bStep3_oai_compact_disj_surfaceTube r.surface hWo hr_W hKrem_cpt hKrem_disj
      refine ⟨ρ_rem, hρrem0, fun x hx => ?_⟩
      by_cases hxrem : x ∈ K_rem
      · exact Or.inl (Set.disjoint_left.mp hρrem_disj hxrem)
      · right
        have hx' : x ∈ (Tower.attach r₁ h₁).interiorSupport := hho ▸ hx
        rcases hx'.1 with (hx_surf | hx_cap) | hx_ch
        · rcases hx_surf with ⟨s, hs, rfl⟩
          rcases r₁.surface.sites.mem_surface_iff.mp hs with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
          · by_cases hle : ‖z‖ ≤ 1 - ε₁ / 8
            · exact (hxrem (Or.inl (Or.inl ⟨(r₁.surface.sites.planeInclusion z, 0),
                ⟨Or.inl ⟨z, ⟨hz, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩))).elim
            · push Not at hle
              have hz_le1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz.1
              have hz_lt1 : ‖z‖ < 1 := by
                rcases eq_or_lt_of_le hz_le1 with heq | hlt
                · exfalso; apply hx'.2
                  refine ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩, ?_⟩
                  rw [Tower.attachingBoundary, r₁.surface.attachingBoundary_eq]; rfl
                · exact hlt
              have hz_rad : ‖(radialDirection z).val‖ = 1 := unitSphere.unit _
              have hz_dist : dist z (radialDirection z).val = 1 - ‖z‖ := by
                rw [dist_eq_norm]
                have hsc := scale_radialDirection z
                have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
                  rw [sub_smul, one_smul, hsc]
                rw [hsub, norm_smul, Real.norm_eq_abs, hz_rad, mul_one, abs_of_neg (by linarith)]; ring
              have hz_Vg : (z, (0 : ℂ)) ∈ Vg' := hδg_thick (Metric.mem_thickening_iff.mpr
                ⟨((radialDirection z).val, 0), attachingCircle_iff.mpr ⟨hz_rad, rfl⟩, by
                  rw [Prod.dist_eq, hz_dist, dist_zero_right, norm_zero, max_eq_left (by linarith)]; linarith⟩)
              have hEq : r₁.surface.chart (r₁.surface.sites.planeInclusion z, 0) =
                  (r.outletCircle o).chart (z, 0) := by
                have h1 : r₁.surface.attachingBoundary.chart (z, 0) =
                    r₁.surface.chart (r₁.surface.sites.planeInclusion z, 0) := by
                  rw [r₁.surface.attachingBoundary_eq]; rfl
                rw [← h1]; exact hVg_eq _ (hVg'_mem hz_Vg)
              change r₁.surface.chart (r₁.surface.sites.planeInclusion z, 0) ∈ _
              rw [hEq, TowerStage.outletCircle, r.surface.outgoingBoundary_eq o.1, r.freeFactorUntwisted o.1 o.2]
              simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq,
                TorusFactor.outletCoordinates, Complex.zero_re, circleParam_zero, Complex.zero_im,
                Prod.map_apply]
              let t0 : twoTorus := o.1.2.coordinateCircle (radialDirection z)
              let w0 : ℂ := toComplex (o.1.2.signedDistance (1 - ‖z‖)) 0
              have ht0_pt : t0 ∈ puncturedTorus := axes_subset_puncturedTorus (coordinateCircle_axes _ _)
              have hnorm_w0 : ‖w0‖ = 1 - ‖z‖ := by
                have hre : w0.re = o.1.2.signedDistance (1 - ‖z‖) := toComplex_re _ _
                have him : w0.im = 0 := toComplex_im _ _
                have hsq : ‖w0‖ ^ 2 = (1 - ‖z‖) ^ 2 := by
                  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, mul_zero, add_zero]
                  cases o.1.2 <;> simp [TorusFactor.signedDistance] <;> ring
                nlinarith [norm_nonneg w0, hz_lt1]
              have h1 : r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t0, w0) ∈ V_img o.1.1 :=
                hρv_sub o.1.1 ⟨(r.surface.sites.torusInclusion o.1.1.1 t0, w0),
                  ⟨⟨t0, ht0_pt, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
              have h2_mem : (r.surface.sites.torusInclusion o.1.1.1 t0, w0) ∈ A_sign o.1.2 := by
                cases hf : o.1.2
                · refine ⟨hsurf_sub (r.surface.sites.torus_mem_surface o.1.1.2 t0 ht0_pt), by linarith, ?_⟩
                  dsimp only [w0]; rw [toComplex_re, hf]; simp [TorusFactor.signedDistance]; linarith
                · refine ⟨hsurf_sub (r.surface.sites.torus_mem_surface o.1.1.2 t0 ht0_pt), by linarith, ?_⟩
                  dsimp only [w0]; rw [toComplex_re, hf]; simp [TorusFactor.signedDistance]; linarith
              have h2 : r.surface.chart (r.surface.sites.torusInclusion o.1.1.1 t0, w0) ∈ H_sign o.1.2 := by
                rw [← congrFun he_eq]; exact ⟨_, h2_mem, rfl⟩
              exact ⟨h1, h2⟩
          · exact (hxrem (Or.inl (Or.inl ⟨(r₁.surface.sites.torusInclusion p t, 0),
              ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩))).elim
        · rcases hx_cap with ⟨hm₁, p, hp, hx_c⟩
          exact (hxrem (Or.inl (Or.inr (by
            dsimp only [K_caps]; simp only [hm₁, ↓reduceIte]; exact mem_iUnion.mpr ⟨⟨p, hp⟩, hx_c.1⟩)))).elim
        · rcases mem_iUnion.mp hx_ch with ⟨j, hj⟩
          exact (hxrem (Or.inr (mem_iUnion.mpr ⟨j, hj⟩))).elim
  choose ρ_rem hρrem_pos hρrem_sub using hRem_ex
  let S_side : Finset ℝ :=
    insert (ρ_tube0 / 4) ((Finset.univ.image ρ_v) ∪ (Finset.univ.image ρ_rem))
  have hSside_ne : S_side.Nonempty := Finset.insert_nonempty _ _
  let ρ_side : ℝ := S_side.min' hSside_ne
  have hρside_pos : 0 < ρ_side := by
    dsimp only [ρ_side]; rw [Finset.lt_min'_iff]; intro x hx
    simp only [S_side, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨p, rfl⟩ | ⟨o, rfl⟩
    · positivity
    · exact hρv_pos p
    · exact hρrem_pos o
  have hρside_t0 : ρ_side ≤ ρ_tube0 / 4 := Finset.min'_le S_side _ (by simp [S_side])
  have hρside_v : ∀ p, ρ_side ≤ ρ_v p := fun p => Finset.min'_le S_side _ (by
    simp only [S_side, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨p, rfl⟩))
  have hρside_rem : ∀ o, ρ_side ≤ ρ_rem o := fun o => Finset.min'_le S_side _ (by
    simp only [S_side, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr ⟨o, rfl⟩))
  have hClosed_tube : IsClosed (r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_side))) :=
    ((r.surface.sites.isCompact_surface.prod (isCompact_closedBall (0 : ℂ) (2 * ρ_side))).image_of_continuousOn
      ((he_eq ▸ e_r.continuousOn).mono fun _ hx =>
        (htube_sub0 ⟨hsurf_sub hx.1, mem_ball_zero_iff.mpr (by
          have := mem_closedBall_zero_iff.mp hx.2; linarith)⟩).1)).isClosed
  let U_child : r.Outlet → Set complexTwoSpace := fun o =>
    U_c0 o ∩ ((r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_side)))ᶜ ∪
      (V_img o.1.1 ∩ H_sign o.1.2))
  refine ⟨U_child, ρ_side, hρside_pos,
    fun o => (hUc0_o o).inter (hClosed_tube.isOpen_compl.union ((hVimg_o o.1.1).inter (hHsign_o o.1.2))),
    fun o => inter_subset_left.trans (hUc0_sub o),
    fun o x hx => ⟨hUc0_int o hx, ?_⟩,
    fun o => (hUc0_disj o).mono_left inter_subset_left,
    fun _ _ hne => (hUc0_pw hne).mono inter_subset_left inter_subset_left,
    fun o₁ o₂ hne t w ht hw hpos hneg hmem => ?_⟩
  · rcases hρrem_sub o hx with hnot | hvh
    · exact Or.inl fun hm => hnot (image_mono (Set.prod_mono Subset.rfl
        (closedBall_subset_closedBall (by linarith [hρside_rem o]))) hm)
    · exact Or.inr hvh
  · have hm_tube : r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∈
        r.surface.chart '' (r.surface.sites.surface ×ˢ closedBall (0 : ℂ) (2 * ρ_side)) :=
      ⟨_, ⟨r.surface.sites.torus_mem_surface o₂.1.1.2 t ht, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
    rcases hmem.2 with hnot | ⟨hV1, hH1⟩
    · exact hnot hm_tube
    · have hV2 : r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∈ V_img o₂.1.1 :=
        hρv_sub o₂.1.1 ⟨_, ⟨⟨t, ht, rfl⟩, mem_closedBall_zero_iff.mpr (by linarith [hρside_v o₂.1.1])⟩, rfl⟩
      have hH2 : r.surface.chart (r.surface.sites.torusInclusion o₂.1.1.1 t, w) ∈ H_sign o₂.1.2 := by
        rw [← congrFun he_eq]
        cases hf : o₂.1.2
        · exact ⟨_, ⟨hsurf_sub (r.surface.sites.torus_mem_surface o₂.1.1.2 t ht), by linarith, hpos hf⟩, rfl⟩
        · exact ⟨_, ⟨hsurf_sub (r.surface.sites.torus_mem_surface o₂.1.1.2 t ht), by linarith, hneg hf⟩, rfl⟩
      by_cases hp : o₁.1.1 = o₂.1.1
      · have hf : o₁.1.2 ≠ o₂.1.2 := fun hf => hne (Subtype.ext (Prod.ext hp hf))
        exact Set.disjoint_left.mp (hHsign_disj _ _ hf) hH1 hH2
      · exact Set.disjoint_left.mp (hVimg_pw hp) hV1 hV2

end LiftHelpers

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_oai_child_sideSeparatedBoxes
