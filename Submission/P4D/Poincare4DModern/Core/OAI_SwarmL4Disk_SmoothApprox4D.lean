import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4CoreCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_CapCollarExtend4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TripleFreeCaps4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_TubularBlending4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Level-4 Outlet Disks — Module 1: Smooth Relative Regularization, Joint Triple-Freeness & Collar Blending

Starting from `OAI_SwarmTower_RouteB4D.exists_secondLayer_controlledFills_v2_ST` on an actual
3-level collared tower chart `C : A8ThreeLevelCollaredChart`, this module proves:
1. `l4Disk_terminalBoundary_pairwise_disjoint`: distinct terminal `.second` outlet circles of any
   admissible `[.uncapped, .uncapped, .partiallyCapped]` tower have pairwise-disjoint supports.
2. `l4Disk_controlledFills_A8_of_threeLevel`: V2 controlled continuous disk fills in exact
   `complexToEuc2CLE_A8` coordinates (matching `SwarmLevel4OutletDisk.collar` directly).
3. `l4Disk_relative_generic_core_with_targets` and `l4Disk_actual_relative_cores_A8_of_threeLevel`:
   relative smooth approximation + Whitney general position keeping a full two-sided collar
   `{d ≤ ‖u‖ ≤ R}` (`d < 1 < R`) identically equal to the terminal outlet chart zero-slice, while
   achieving immersion, self-transversality, finite interior double points, avoidance of all other
   terminal outlet circles, and transversality/avoidance against arbitrary finite smooth surfaces,
   points, and curves.
4. `l4Disk_smoothCap_of_relative_core`: upgrades any smooth immersed core with an embedded boundary
   collar and interior double points into a genuine `SmoothCap4D b` inside any prescribed open
   neighborhood `Ω_open`, with `range b.map ⊆ Ω_bdy` for any open neighborhood `Ω_bdy ⊇ g '' S¹`,
   preserving `HasControlDiameter` and exact core agreement.
5. `l4Disk_joint_tripleFree_caps_of_threeLevel`: upgrades ALL terminal outlets simultaneously into
   a jointly transverse, jointly triple-free family of `SmoothCap4D (b j)` avoiding
   `OG.obstacleWExt` and respecting `HasControlDiameter r ε_T`.
6. `l4Disk_collar_blend_of_nullTransition`: exact annular normal-framing blending — whenever the
   relative rank-2 normal block transition along the collar annulus admits a smooth isotopy to the
   identity (vanishing relative normal Euler obstruction), smoothly blends `D.disc.extMap` on the
   collar while fixing the entire core `discCoreMap4D` identically, achieving exact germ agreement
   `ψ ∘ g.chart =ᶠ[𝓝ˢ attachingCircle] D'.disc.extMap ∘ complexTwoToEuc4CLE_A8`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Exact `A8` Boundary Identification & Terminal Outlet Disjointness -/

/-- Exact isometric identification `BoundaryS1 → unitCircle` via `complexToEuc2CLE_A8.symm`,
matching `SwarmLevel4OutletDisk.collar` (`complexTwoToEuc4CLE_A8`) directly. -/
def l4BoundaryUnit_A8 (z : BoundaryS1) : unitCircle :=
  ⟨complexToEuc2CLE_A8.symm z.1, mem_sphere_zero_iff_norm.mpr
    (by rw [complexToEuc2CLE_A8_symm_norm]; exact mem_sphere_zero_iff_norm.mp z.2)⟩

theorem continuous_l4BoundaryUnit_A8 : Continuous l4BoundaryUnit_A8 :=
  (complexToEuc2CLE_A8.symm.continuous.comp continuous_subtype_val).subtype_mk _

lemma l4BoundaryUnit_A8_circle_eq (g : FramedCircle) (z : BoundaryS1) :
    g.circle (l4BoundaryUnit_A8 z) = g.chart (complexToEuc2CLE_A8.symm z.1, 0) := rfl

private lemma isFreeFactor_partiallyCapped_eq_second {f : TorusFactor}
    (hf : IsFreeFactor .partiallyCapped f) : f = .second := by
  cases f with
  | first => exact (by cases hf with | inl h => cases h | inr h => cases h)
  | second => rfl

private lemma terminalBoundary_eq_attaching_of_nil_l4 :
    ∀ {x : Tower}, x.HasLevels [] → ∀ l : x.Terminal, x.terminalBoundary l = x.attachingBoundary
  | .terminal _, _, _ => rfl
  | .attach _ _, hx, _ => by rcases hx with ⟨_, h, _⟩; cases h

private lemma subsingleton_terminal_of_nil_l4 :
    ∀ {x : Tower}, x.HasLevels [] → Subsingleton x.Terminal
  | .terminal _, _ => ⟨fun _ _ => rfl⟩
  | .attach _ _, hx => by rcases hx with ⟨_, h, _⟩; cases h

private lemma terminalBoundary_subset_interior_of_cons_l4 :
    ∀ {x : Tower} {m' : StageType} {rest' : List StageType},
      x.Admissible → x.HasLevels (m' :: rest') →
      ∀ l : x.Terminal, (x.terminalBoundary l).support ⊆ x.interiorSupport
  | .terminal _, _, _, _, hx, _ => by cases hx
  | .attach _ _, _, _, ha, _, l => ha.prior l

/-- On any admissible tower whose last stage is `.partiallyCapped`, all terminal `.second`
outlet supports are pairwise disjoint. -/
theorem l4Disk_terminalBoundary_pairwise_disjoint_of_last
    (T : Tower) (ha : T.Admissible) (pat : List StageType)
    (hl : T.HasLevels pat) (hlast : pat = [] ∨ pat.getLast? = some .partiallyCapped) :
    Pairwise (fun i j : T.Terminal =>
      Disjoint (T.terminalBoundary i).support (T.terminalBoundary j).support) := by
  induction T generalizing pat with
  | terminal g =>
    intro ⟨⟩ ⟨⟩ hne
    exact (hne rfl).elim
  | @attach m r a ih =>
    rcases hl with ⟨rest, rfl, hsub⟩
    intro ⟨i, l⟩ ⟨j, k⟩ hne
    change Disjoint ((a i).terminalBoundary l).support ((a j).terminalBoundary k).support
    cases rest with
    | nil =>
      have hm : m = .partiallyCapped := by
        rcases hlast with hnil | hgl
        · simp at hnil
        · simpa using hgl
      subst hm
      by_cases hij : i = j
      · subst hij
        have _ : Subsingleton (a i).Terminal := subsingleton_terminal_of_nil_l4 (hsub i)
        exact (hne (by rw [Subsingleton.elim l k])).elim
      · have hsup_i : ((a i).terminalBoundary l).support = (r.outletCircle i).support := by
          rw [terminalBoundary_eq_attaching_of_nil_l4 (hsub i) l]
          exact (ha.entry i).framedCircle_image_eq
        have hsup_j : ((a j).terminalBoundary k).support = (r.outletCircle j).support := by
          rw [terminalBoundary_eq_attaching_of_nil_l4 (hsub j) k]
          exact (ha.entry j).framedCircle_image_eq
        rw [hsup_i, hsup_j]
        refine disjoint_left.mpr ?_
        rw [(r.outletCircle i).image_eq_range_circle, (r.outletCircle j).image_eq_range_circle]
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        have hfac_i : i.1.2 = .second := isFreeFactor_partiallyCapped_eq_second i.2
        have hfac_j : j.1.2 = .second := isFreeFactor_partiallyCapped_eq_second j.2
        have hov := FramedSurface.outlet_overlap hy.symm
        exact hij (Subtype.ext (Prod.ext hov.1 (hfac_i.trans hfac_j.symm)))
    | cons m' rest' =>
      have hlast' : (m' :: rest') = [] ∨ (m' :: rest').getLast? = some .partiallyCapped := by
        right
        rcases hlast with hnil | hgl
        · simp at hnil
        · simpa using hgl
      by_cases hij : i = j
      · subst hij
        exact ih i (ha.sub i) (m' :: rest') (hsub i) hlast' (fun h => hne (by rw [h]))
      · have hprior_i : ((a i).terminalBoundary l).support ⊆ (a i).interiorSupport :=
          terminalBoundary_subset_interior_of_cons_l4 (ha.sub i) (hsub i) l
        exact (ha.sibling_interior_disjoint hij).mono hprior_i ((a j).outlet_subset k)

/-- Specialization to `[.uncapped, .uncapped, .partiallyCapped]` three-level towers. -/
theorem l4Disk_terminalBoundary_pairwise_disjoint
    (T : Tower) (ha : T.Admissible)
    (hl : T.HasLevels [.uncapped, .uncapped, .partiallyCapped]) :
    Pairwise (fun i j : T.Terminal =>
      Disjoint (T.terminalBoundary i).support (T.terminalBoundary j).support) :=
  l4Disk_terminalBoundary_pairwise_disjoint_of_last T ha _ hl (Or.inr rfl)

/-! ## Section 2 — Controlled Continuous Fills & Relative Generic Cores with Extra Targets -/

/-- Exact `complexToEuc2CLE_A8`-parametrized version of
`exists_secondLayer_controlledFills_of_threeLevel_v2_ST`. -/
theorem l4Disk_controlledFills_A8_of_threeLevel
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ F : C.ct.tower.Terminal → C(ClosedD2, M),
      (∀ j z, F j (boundaryS1ToD2 z) =
        C.Φ ((C.ct.tower.terminalBoundary j).circle (l4BoundaryUnit_A8 z))) ∧
      (∀ j, range (F j) ⊆ OG.obstacleWExtᶜ) ∧
      (∀ j, HasControlDiameter r η_fill (range (F j))) ∧
      HasControlDiameter r ε_T (N_sep k ∪ ⋃ j, range (F j)) := by
  let T := C.ct.tower.Terminal
  have hγ_cont (j : T) : Continuous (C.Φ ∘ (C.ct.tower.terminalBoundary j).circle) :=
    C.Φ_smooth.continuousOn.comp_continuous
      (C.ct.tower.terminalBoundary j).continuous_circle
      (fun t => C.ct.support_subset_ambient (C.ct.outlet_subset j
        (FramedCircle.circle_mem_image _ t)))
  let γ (j : T) : C(BoundaryS1, M) :=
    ⟨(C.Φ ∘ (C.ct.tower.terminalBoundary j).circle) ∘ l4BoundaryUnit_A8,
      (hγ_cont j).comp continuous_l4BoundaryUnit_A8⟩
  have hs (j : T) : range (γ j) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨z, rfl⟩
    exact C.terminal_outlets_sub j
      (mem_image_of_mem _ (FramedCircle.circle_mem_image _ (l4BoundaryUnit_A8 z)))
  exact exists_secondLayer_controlledFills_v2_ST E ε_T hδ hη k γ
    (fun j => (hs j).trans (inter_subset_left.trans interior_subset))
    (fun j => (hs j).trans inter_subset_right)

/-- Relative smooth regularization + Whitney general position against arbitrary finite smooth
2D surfaces `surf`, finite forbidden points `P_pts`, and compact smooth 1D curves `curve`,
keeping `dist (g x) (col x) < ε` on `{c ≤ ‖x‖ ≤ 1}` and preserving the literal two-sided collar
`{d ≤ ‖u‖ ≤ R}` (`d < 1 < R`) identically. -/
theorem l4Disk_relative_generic_core_with_targets
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {a b c d R S : ℝ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd : d < 1) (hR : 1 < R) (hRS : R < S)
    (col : Euc2 → M)
    (colCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖})
    (colSmooth : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S})
    (colImm : ∀ u : Euc2, c ≤ ‖u‖ → ‖u‖ ≤ 1 → IsManifoldImmersionAt 2 4 col u)
    (colInj : InjOn col {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (F : C(ClosedD2, M))
    (seam : ∀ z : BoundaryS1, F (boundaryS1ToD2 z) = col z.1)
    (clear : Disjoint (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) K)
    (control : HasControlDiameter r δ (range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}))
    {B : ℕ} {surf : Fin B → Euc2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ i, IsCompact (K_c i))
    (hcurve_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc2 → M) (V : Set Euc2),
      IsOpen V ∧ ClosedD2 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ R → g u = col u) ∧
      (∀ u : Euc2, c ≤ ‖u‖ → ‖u‖ ≤ 1 → dist (g u) (col u) < ε) ∧
      Disjoint (g '' ClosedD2) K ∧
      HasControlDiameter r δ (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ (j : Fin B), ∀ x ∈ Metric.closedBall (0 : Euc2) c,
        ∀ y ∈ ClosedD2, IsManifoldTransverseAt 4 g (surf j) x y) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc2) c, g x ∉ P_pts) ∧
      (∀ (i : Fin C), ∀ x ∈ Metric.closedBall (0 : Euc2) c, ∀ t ∈ K_c i, g x ≠ curve i t) := by
  obtain ⟨G, hG, hGsub⟩ := swarm_level4_fill_inner_circle ha
    (hab.trans (hbc.trans (hcd.trans hd))) col (colCont.mono fun _ h => h.1) F seam
  have hSubG : range G ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆
      range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
    union_subset hGsub subset_union_right
  let Aset : Set Euc2 := {u | ‖u‖ ≤ a}
  let Bset : Set Euc2 := {u | a ≤ ‖u‖}
  let inn (u : Aset) : ClosedD2 :=
    ⟨a⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]
      exact u.2)⟩
  have hInn : Continuous inn := (continuous_subtype_val.const_smul a⁻¹).subtype_mk _
  let D : Euc2 → M := fun u => if h : u ∈ Aset then G (inn ⟨u, h⟩) else col u
  have eqSeam (u : Euc2) (hA : u ∈ Aset) (hB : u ∈ Bset) : G (inn ⟨u, hA⟩) = col u := by
    have hn : ‖u‖ = a := le_antisymm hA hB
    let z : BoundaryS1 := ⟨a⁻¹ • u, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), hn, inv_mul_cancel₀ ha.ne'])⟩
    have he : inn ⟨u, hA⟩ = boundaryS1ToD2 z := rfl
    rw [he, hG z]
    exact congrArg col (smul_inv_smul₀ ha.ne' u)
  have eqA : ∀ u (hu : u ∈ Aset), D u = G (inn ⟨u, hu⟩) := fun _ hu => dite_eq_left hu
  have eqB : EqOn D col Bset := fun u hu => by
    by_cases h : u ∈ Aset
    · rw [eqA u h, eqSeam u h hu]
    · exact dite_eq_right h
  have hDcont : Continuous D := by
    have hDA : ContinuousOn D Aset := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : Aset.domRestrict D = G ∘ inn := funext fun u => eqA _ u.2
      rw [he]; exact G.continuous.comp hInn
    have hDB : ContinuousOn D Bset := colCont.congr (fun _ hu => eqB hu)
    have unionAB : Aset ∪ Bset = univ := by
      ext u; simp only [mem_union, mem_univ, iff_true, Aset, Bset, mem_ofPred_eq]; exact le_total _ _
    exact continuousOn_univ.mp (unionAB ▸ hDA.union_of_isClosed hDB
      (isClosed_le continuous_norm continuous_const)
      (isClosed_le continuous_const continuous_norm))
  have hsub : D '' ClosedD2 ⊆ range F ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    refine (?_ : D '' ClosedD2 ⊆ range G ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}).trans hSubG
    rintro _ ⟨u, hu, rfl⟩
    by_cases h : u ∈ Aset
    · exact Or.inl ⟨_, (eqA u h).symm⟩
    · have hB : u ∈ Bset := by change a ≤ ‖u‖; exact le_of_lt (lt_of_not_ge (show ¬ ‖u‖ ≤ a from h))
      exact Or.inr ⟨u, ⟨hB, mem_closedBall_zero_iff.mp hu⟩, (eqB hB).symm⟩
  let Cset : Set Euc2 := {u | b ≤ ‖u‖ ∧ ‖u‖ ≤ R}
  let Uset : Set Euc2 := {u | a < ‖u‖ ∧ ‖u‖ < S}
  have hUset : IsOpen Uset :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hCset : IsClosed Cset :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hCU : Cset ⊆ Uset := fun _ h => ⟨hab.trans_le h.1, h.2.trans_lt hRS⟩
  have hDsmooth : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ D Uset :=
    colSmooth.congr (fun _ hu => eqB hu.1.le)
  obtain ⟨f, V, hV, hDV, _, _, hfsmooth, hfix, hfclear, hfctrl, _⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK hDcont
      (clear.mono_left hsub) (control.mono hsub) hCset hUset hCU hDsmooth zero_lt_one
  have hfc (u : Euc2) (hu : u ∈ Cset) : f u = col u :=
    (hfix _ hu).trans (eqB (hab.le.trans hu.1))
  have hfcolImm (u : Euc2) (hu : u ∈ ClosedD2) (hcu : c ≤ ‖u‖) :
      IsManifoldImmersionAt 2 4 f u := by
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hO : IsOpen {v : Euc2 | b < ‖v‖ ∧ ‖v‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huO : u ∈ {v : Euc2 | b < ‖v‖ ∧ ‖v‖ < R} := ⟨hbc.trans_le hcu, hu1.trans_lt hR⟩
    have ev : f =ᶠ[𝓝 u] col :=
      Filter.eventually_of_mem (hO.mem_nhds huO) (fun _ h => hfc _ ⟨h.1.le, h.2.le⟩)
    have huEq : f u = col u := ev.self_of_nhds
    have ev' : chartAt Euc4 (f u) ∘ f =ᶠ[𝓝 u] chartAt Euc4 (col u) ∘ col := by
      rw [huEq]; exact ev.mono fun _ e => congrArg (chartAt Euc4 (col u)) e
    change Function.Injective (fderiv ℝ (chartAt Euc4 (f u) ∘ f) u)
    rw [ev'.fderiv_eq]
    exact colImm u hcu hu1
  have hfcolInj : InjOn f {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv he =>
    colInj hu hv ((hfc u ⟨hbc.le.trans hu.1, hu.2.trans hR.le⟩).symm.trans
      (he.trans (hfc v ⟨hbc.le.trans hv.1, hv.2.trans hR.le⟩)))
  have hcpos : 0 < c := ha.trans (hab.trans hbc)
  obtain ⟨g, hg, heq, hclose, hgclear, hgctrl, himm, htrans, hfin, hinter, hsurf, hpts, hcrv⟩ :=
    exists_rel_generic_immersion_2_4 hr hK hcpos hcd hd hV hDV hfsmooth
      hfclear hfctrl hfcolImm hfcolInj hsurf_sm hP_fin hKc_cpt hcurve_sm hε
  refine ⟨g, V, hV, hDV, hg, ?_, ?_, hgclear, hgctrl, himm, htrans, hfin, hinter, hsurf, hpts, hcrv⟩
  · intro u hud huR
    exact (heq u hud).trans (hfc u ⟨(hbc.trans hcd).le.trans hud, huR⟩)
  · intro u hcu hu1
    have h1 := hclose u (mem_closedBall_zero_iff.mpr hu1)
    rwa [hfc u ⟨hbc.le.trans hcu, hu1.trans hR.le⟩] at h1

/-- For an actual 3-level collared tower chart `C`, regularizes EVERY terminal `.second` outlet
continuous fill into a smooth self-transverse immersed core matching the literal two-sided outlet
collar `{d ≤ ‖u‖ ≤ R}` (`d < 1 < R`) in exact `complexToEuc2CLE_A8` coordinates, avoiding
`OG.obstacleWExt`, respecting `HasControlDiameter r ε_T`, AND avoiding EVERY other terminal outlet
circle `j' ≠ j` as well as arbitrary finite extra surfaces/points/curves. -/
theorem l4Disk_actual_relative_cores_A8_of_threeLevel
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t)
    {N_surf : ℕ} {surf : Fin N_surf → Euc2 → M}
    (hsurf_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (surf i))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {N_crv : ℕ} {K_c : Fin N_crv → Set (Euc 1)} {curve : Fin N_crv → Euc 1 → M}
    (hKc_cpt : ∀ i, IsCompact (K_c i))
    (hcurve_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve i)) :
    ∀ j : C.ct.tower.Terminal,
    ∃ (g : Euc2 → M) (V : Set Euc2) (c d R : ℝ),
      IsOpen V ∧ ClosedD2 ⊆ V ∧ 0 < c ∧ c < d ∧ d < 1 ∧ 1 < R ∧
      ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ R →
        g u = C.Φ ((C.ct.tower.terminalBoundary j).chart (complexToEuc2CLE_A8.symm u, 0))) ∧
      InjOn g {u : Euc2 | d ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ∧
      Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
      HasControlDiameter r ε_T (g '' ClosedD2) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ j' : C.ct.tower.Terminal, j' ≠ j →
        Disjoint (g '' ClosedD2) (C.Φ '' (C.ct.tower.terminalBoundary j').support)) ∧
      (∀ (i : Fin N_surf), ∀ x ∈ Metric.closedBall (0 : Euc2) c,
        ∀ y ∈ ClosedD2, IsManifoldTransverseAt 4 g (surf i) x y) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc2) c, g x ∉ P_pts) ∧
      (∀ (i : Fin N_crv), ∀ x ∈ Metric.closedBall (0 : Euc2) c, ∀ t ∈ K_c i, g x ≠ curve i t) := by
  classical
  let _ : Fintype C.ct.tower.Terminal := Fintype.ofFinite C.ct.tower.Terminal
  obtain ⟨F, hFb, hFobs, _, hFcontrol⟩ :=
    l4Disk_controlledFills_A8_of_threeLevel E k C ε_T hδ hη
  have hPhiInj : InjOn C.Φ C.W := by
    intro x hx y hy he
    have hh : C.chart.symm ⟨x, hx⟩ = C.chart.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      rw [← C.Φ_eq_chart_symm ⟨x, hx⟩, ← C.Φ_eq_chart_symm ⟨y, hy⟩, he]
    exact congrArg Subtype.val (C.chart.symm.injective hh)
  have hTermPW := l4Disk_terminalBoundary_pairwise_disjoint C.ct.tower C.ct.admissible C.levels
  intro j
  let bc := C.ct.tower.terminalBoundary j
  obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let OtherOutlets : Set M :=
    ⋃ j' : {j' : C.ct.tower.Terminal // j' ≠ j}, C.Φ '' (C.ct.tower.terminalBoundary j'.1).support
  have hOtherClosed : IsClosed OtherOutlets := by
    refine isClosed_iUnion_of_finite fun j' => ?_
    have hcomp : IsCompact (C.Φ '' (C.ct.tower.terminalBoundary j'.1).support) :=
      (FramedCircle.isCompact_image _).image_of_continuousOn
        (C.Φ_smooth.continuousOn.mono
          ((C.ct.outlet_subset j'.1).trans C.ct.support_subset_ambient))
    exact hcomp.isClosed
  let O := C.W ∩ C.Φ ⁻¹' ((interior (N_sep k) ∩ OG.obstacleWExtᶜ) \ OtherOutlets)
  have hO : IsOpen O := C.Φ_smooth.continuousOn.isOpen_inter_preimage C.openW
    ((isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff hOtherClosed)
  let U := H ∩ bc.chart ⁻¹' O
  have hU : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hO
  have hUa : attachingCircle ⊆ U := by
    intro z hz
    have hb : bc.chart z ∈ bc.support := mem_image_of_mem _ hz
    have hWmem : bc.chart z ∈ C.W := C.ct.support_subset_ambient (C.ct.outlet_subset j hb)
    refine ⟨hHcont hz, hWmem, C.terminal_outlets_sub j (mem_image_of_mem _ hb), ?_⟩
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨⟨j', hne⟩, y, hy, heq⟩
    have hyW : y ∈ C.W := C.ct.support_subset_ambient (C.ct.outlet_subset j' hy)
    have hEq := hPhiInj hyW hWmem heq
    exact disjoint_left.mp (hTermPW hne) hy (hEq ▸ hb)
  have hNear : (fun z : complexTwoSpace => z ∈ U) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
    filter_upwards [hU.mem_nhdsSet.mpr hUa] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq, hq4, hs, _, hbox⟩ :=
    exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  let L : Euc2 →L[ℝ] complexTwoSpace :=
    complexToEuc2CLE_A8.symm.toContinuousLinearMap.prod 0
  have hL (u : Euc2) : L u = (complexToEuc2CLE_A8.symm u, 0) := rfl
  have hLi : Injective L := fun x y he =>
    complexToEuc2CLE_A8.symm.injective (congrArg Prod.fst he)
  have hband (u : Euc2) (h1 : 1 - q < ‖u‖) (h2 : ‖u‖ < 1 + q) : L u ∈ U := by
    apply (hbox (L u) ?_ ?_ ?_).mpr trivial
    · rwa [hL, complexToEuc2CLE_A8_symm_norm]
    · rwa [hL, complexToEuc2CLE_A8_symm_norm]
    · rw [hL]; simpa using hs
  let V₀ : Set Euc2 := {u | 1 - q < ‖u‖ ∧ ‖u‖ < 1 + q}
  have hLU : MapsTo L V₀ U := fun u hu => hband u hu.1 hu.2
  let raw : Euc2 → M := C.Φ ∘ bc.chart ∘ L
  have hbcCD : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc.chart H :=
    fun x hx => (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hRawCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw V₀ :=
    C.Φ_smooth.comp (hbcCD.comp L.contDiff.contMDiff.contMDiffOn
      (fun u hu => (hLU hu).1)) (fun u hu => (hLU hu).2.1)
  have hRawInj : InjOn raw V₀ := fun u hu v hv he =>
    hLi (hHd.injOn (hLU hu).1 (hLU hv).1 (hPhiInj (hLU hu).2.1 (hLU hv).2.1 he))
  have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
    let x := L u
    let y := bc.chart x
    have hx := hLU hu
    have hy : y ∈ C.W := hx.2.1
    have hbc : DifferentiableAt ℝ bc.chart x :=
      (hHd.smoothAt x hx.1).contDiffAt.differentiableAt (by simp)
    have hφ : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ C.Φ y :=
      C.Φ_smooth.contMDiffAt (C.openW.mem_nhds hy)
    have hchart : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (C.Φ y)) (C.Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hchart.comp y hφ)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc.hasFDerivAt).comp u L.hasFDerivAt
    change Injective (fderiv ℝ (chartAt Euc4 (C.Φ (bc.chart (L u))) ∘ raw) u)
    have he : chartAt Euc4 (C.Φ (bc.chart (L u))) ∘ raw =
        ((chartAt Euc4 (C.Φ y) ∘ C.Φ) ∘ bc.chart) ∘ L := rfl
    rw [he, hcomp.fderiv]
    have hbcinj : Injective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]
      exact (hHd.localDiffeoAt x hx.1).iso.injective
    exact ((C.Φ_bij y hy).injective.comp hbcinj).comp hLi
  let a := 1 - q / 2
  let b := 1 - q / 3
  let c := 1 - q / 4
  let d := 1 - q / 8
  let R := 1 + q / 4
  let S := 1 + q / 2
  let T := 1 + 3 * q / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hbc : b < c := by dsimp [b, c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hd : d < 1 := by dsimp [d]; linarith
  have hR : 1 < R := by dsimp [R]; linarith
  have hRS : R < S := by dsimp [R, S]; linarith
  have hST : S < T := by dsimp [S, T]; linarith
  let clip (u : Euc2) := (min 1 (T / ‖u‖)) • u
  have hclipEq (u : Euc2) (hu : ‖u‖ ≤ T) (hpos : 0 < ‖u‖) : clip u = u := by
    dsimp [clip]
    rw [min_eq_left ((le_div_iff₀ hpos).mpr (by simpa using hu)), one_smul]
  have hclipCont : ContinuousOn clip {u : Euc2 | a ≤ ‖u‖} :=
    ((ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
      (fun u hu => (ha.trans_le hu).ne'))).smul continuousOn_id)
  have hclipV : MapsTo clip {u : Euc2 | a ≤ ‖u‖} V₀ := by
    intro u hu
    have hu0 : 0 < ‖u‖ := ha.trans_le hu
    have hnorm : ‖clip u‖ = min ‖u‖ T := by
      dsimp [clip]
      rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (by dsimp [T]; linarith) hu0.le)),
        min_mul_of_nonneg _ _ hu0.le, one_mul, div_mul_cancel₀ _ hu0.ne']
    change 1 - q < ‖clip u‖ ∧ ‖clip u‖ < 1 + q
    rw [hnorm]
    exact ⟨lt_min (by dsimp [a] at hu; linarith) (by dsimp [T]; linarith),
      (min_le_right _ _).trans_lt (by dsimp [T]; linarith)⟩
  let col := raw ∘ clip
  have hColCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖} := hRawCD.continuousOn.comp hclipCont hclipV
  have hColEq (u : Euc2) (hu : a ≤ ‖u‖) (hv : ‖u‖ ≤ T) : col u = raw u :=
    congrArg raw (hclipEq u hv (ha.trans_le hu))
  have hColCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S} := by
    apply (hRawCD.mono ?_).congr
    · intro u hu; exact hColEq u hu.1.le (hu.2.trans hST).le
    · intro u hu; exact ⟨by dsimp [a] at hu; linarith [hu.1], by dsimp [S] at hu; linarith [hu.2]⟩
  have hColImm (u : Euc2) (hu : c ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : IsManifoldImmersionAt 2 4 col u := by
    have hO : IsOpen {v : Euc2 | a < ‖v‖ ∧ ‖v‖ < T} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have huO : u ∈ {v : Euc2 | a < ‖v‖ ∧ ‖v‖ < T} :=
      ⟨(hab.trans hbc).trans_le hu, h1.trans_lt (by dsimp [T]; linarith)⟩
    have he : col =ᶠ[𝓝 u] raw :=
      Filter.eventually_of_mem (hO.mem_nhds huO) (fun v hv => hColEq v hv.1.le hv.2.le)
    have he' : chartAt Euc4 (col u) ∘ col =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
      rw [he.eq_of_nhds]; exact he.fun_comp _
    unfold IsManifoldImmersionAt
    rw [he'.fderiv_eq]
    exact hRawImm u ⟨by dsimp [c] at hu; linarith, h1.trans_lt (by linarith)⟩
  have hColInj : InjOn col {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := by
    intro u hu v hv he
    have hT : 1 ≤ T := by dsimp [T]; linarith
    rw [hColEq u ((hab.trans hbc).le.trans hu.1) (hu.2.trans hT),
        hColEq v ((hab.trans hbc).le.trans hv.1) (hv.2.trans hT)] at he
    exact hRawInj ⟨by dsimp [c] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [c] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ he
  have hColSub : col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆
      (interior (N_sep k) ∩ OG.obstacleWExtᶜ) \ OtherOutlets := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hLU (hclipV hu.1)).2.2
  have hseam (z : BoundaryS1) : F j (boundaryS1ToD2 z) = col z.1 := by
    rw [hFb j z, hColEq z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [a]; linarith)
      (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [T]; linarith)]
    rfl
  have hclear : Disjoint (range (F j) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) OG.obstacleWExt :=
    disjoint_left.mpr fun x hx ho => by
      rcases hx with hf | hc
      · exact hFobs j hf ho
      · exact (hColSub hc).1.2 ho
  have hControl : HasControlDiameter r ε_T (range (F j) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    hFcontrol.mono (union_subset ((subset_iUnion (fun t => range (F t)) j).trans subset_union_right)
      (hColSub.trans (sdiff_subset.trans (inter_subset_left.trans (interior_subset.trans subset_union_left)))))
  -- Append every OTHER terminal outlet circle `j' ≠ j` as a compact smooth 1D curve!
  let OtherIdx := {j' : C.ct.tower.Terminal // j' ≠ j}
  let _ : Fintype OtherIdx := inferInstance
  let eOther := Fintype.equivFin OtherIdx
  let N_other := Fintype.card OtherIdx
  let otherCurve (i : Fin N_other) (t : Euc 1) : M :=
    let j' := (eOther.symm i).1
    C.Φ ((C.ct.tower.terminalBoundary j').chart (Complex.exp ((t 0 : ℂ) * Complex.I), 0))
  have hOtherCurve_sm (i : Fin N_other) : ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (otherCurve i) := by
    let j' := (eOther.symm i).1
    let bc' := C.ct.tower.terminalBoundary j'
    obtain ⟨H', hH'o, hH'sub, hH'd⟩ := bc'.diffeoOn.extends_to_open isCompact_attachingCircle
    let γ_c : Euc 1 → complexTwoSpace := fun t => (Complex.exp ((t 0 : ℂ) * Complex.I), 0)
    have hγc_cd : ContDiff ℝ ∞ γ_c :=
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).mul contDiff_const)).prodMk contDiff_const
    have hγc_att (t : Euc 1) : γ_c t ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨Complex.norm_exp_ofReal_mul_I (t 0), rfl⟩
    have hbc'_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc'.chart H' :=
      fun x hx => (hH'd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
    have hmap : MapsTo (bc'.chart ∘ γ_c) univ C.W := fun t _ =>
      C.ct.support_subset_ambient (C.ct.outlet_subset j' (mem_image_of_mem _ (hγc_att t)))
    exact contMDiffOn_univ.mp
      (C.Φ_smooth.comp (hbc'_cd.comp hγc_cd.contMDiff.contMDiffOn (fun t _ => hH'sub (hγc_att t))) hmap)
  let K_angle : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKangle_cpt : IsCompact K_angle := by
    have hEq : K_angle = (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
      ext v; constructor
      · intro hv; refine ⟨v 0, hv, ?_⟩; ext i; fin_cases i; rfl
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    exact isCompact_Icc.image
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i; exact continuous_id))
  let K_all : Fin (N_crv + N_other) → Set (Euc 1) := Fin.append K_c (fun _ => K_angle)
  let crv_all : Fin (N_crv + N_other) → Euc 1 → M := Fin.append curve otherCurve
  have hKall_cpt : ∀ i, IsCompact (K_all i) :=
    Fin.addCases (fun i => by simpa [K_all] using hKc_cpt i)
      (fun i => by simpa [K_all] using hKangle_cpt)
  have hcrvall_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (crv_all i) :=
    Fin.addCases (fun i => by simpa [crv_all] using hcurve_sm i)
      (fun i => by simpa [crv_all] using hOtherCurve_sm i)
  -- Positive margin `ε_other` keeping `col '' {c ≤ ‖u‖ ≤ 1}` away from `OtherOutlets`:
  have hAnn_cpt : IsCompact ({u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  have hAnn_img_cpt : IsCompact (col '' {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
    hAnn_cpt.image_of_continuousOn
      (hColCont.mono fun _ hu => (hab.trans hbc).le.trans hu.1)
  have hAnn_sub_compl : col '' {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ OtherOutletsᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    exact (hColSub ⟨u, ⟨(hab.trans hbc).le.trans hu.1, hu.2⟩, rfl⟩).2
  obtain ⟨ε_other, hε_other_pos, hε_other_sub⟩ :=
    hAnn_img_cpt.exists_thickening_subset_open hOtherClosed.isOpen_compl hAnn_sub_compl
  obtain ⟨g, V, hVo, hDV, hgCD, hgCol_raw, hgClose, hgClear, hgCtrl, hgImm, hgTr, hgFin, hgOpen,
      hgSurf, hgPts, hgCrv⟩ :=
    l4Disk_relative_generic_core_with_targets P.continuous_r OG.isClosed_obstacleWExt
      ha hab hbc hcd hd hR hRS col hColCont hColCD hColImm hColInj (F j) hseam hclear hControl
      hsurf_sm hP_fin hKall_cpt hcrvall_sm hε_other_pos
  have hgCol (u : Euc2) (hud : d ≤ ‖u‖) (huR : ‖u‖ ≤ R) : g u = raw u :=
    (hgCol_raw u hud huR).trans
      (hColEq u ((hab.trans (hbc.trans hcd)).le.trans hud) (huR.trans (hRS.trans hST).le))
  have hgColInj : InjOn g {u : Euc2 | d ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv hguv => by
    rw [hgCol u hu.1 (hu.2.trans hR.le), hgCol v hv.1 (hv.2.trans hR.le)] at hguv
    exact hRawInj ⟨by dsimp [d] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
      ⟨by dsimp [d] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ hguv
  have hgAvoidOther : ∀ j' : C.ct.tower.Terminal, j' ≠ j →
      Disjoint (g '' ClosedD2) (C.Φ '' (C.ct.tower.terminalBoundary j').support) := by
    intro j' hne
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, heqy⟩
    by_cases huc : ‖u‖ ≤ c
    · rcases hy with ⟨p, hp, rfl⟩
      rw [attachingCircle_iff] at hp
      let θ₀ : ℝ := Complex.arg p.1
      let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
      have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        dsimp only [θ]
        split_ifs with h0
        · exact ⟨h0, (Complex.arg_le_pi p.1).trans (by linarith [Real.pi_pos])⟩
        · push Not at h0
          exact ⟨by linarith [Complex.neg_pi_lt_arg p.1], by linarith⟩
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = p.1 := by
        have harg := Complex.norm_mul_exp_arg_mul_I p.1
        rw [hp.1, Complex.ofReal_one, one_mul] at harg
        dsimp only [θ, θ₀]
        split_ifs
        · exact harg
        · push_cast
          rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          exact harg
      have hp_eq : p = (Complex.exp ((θ : ℂ) * Complex.I), 0) := Prod.ext hexp.symm hp.2
      let t_vec : Euc 1 := WithLp.toLp 2 ![θ]
      let idx : Fin N_other := eOther ⟨j', hne⟩
      have hbad := hgCrv (Fin.natAdd N_crv idx) u (mem_closedBall_zero_iff.mpr huc) t_vec
        (by simpa [K_all, Fin.append_right, K_angle, t_vec] using hθ_mem)
      apply hbad
      rw [← heqy]
      simp only [crv_all, Fin.append_right, otherCurve, idx, Equiv.symm_apply_apply, t_vec,
        Matrix.cons_val_zero]
      rw [hp_eq]
    · have hu_ann : u ∈ {v : Euc2 | c ≤ ‖v‖ ∧ ‖v‖ ≤ 1} :=
        ⟨le_of_not_ge huc, mem_closedBall_zero_iff.mp hu⟩
      have hthick : g u ∈ Metric.thickening ε_other (col '' {v : Euc2 | c ≤ ‖v‖ ∧ ‖v‖ ≤ 1}) :=
        Metric.mem_thickening_iff.mpr ⟨col u, ⟨u, hu_ann, rfl⟩, hgClose u hu_ann.1 hu_ann.2⟩
      exact hε_other_sub hthick (mem_iUnion.mpr ⟨⟨j', hne⟩, ⟨y, hy, heqy⟩⟩)
  refine ⟨g, V, c, d, R, hVo, hDV, ha.trans (hab.trans hbc), hcd, hd, hR, hgCD,
    hgCol, hgColInj, hgClear, hgCtrl, hgImm, hgTr, hgFin, hgOpen, hgAvoidOther, hgSurf, hgPts,
    fun i x hx t ht => ?_⟩
  simpa [crv_all, Fin.append_left] using hgCrv (Fin.castAdd N_other i) x hx t
    (by simpa [K_all, Fin.append_left] using ht)

/-! ## Section 3 — Upgrade Relative Smooth Immersed Cores to Genuine `SmoothCap4D`s -/

/-- Any smooth immersion on `ClosedD2` extends to an open neighborhood `U ⊆ V` where it remains
an immersion at every point. -/
private lemma exists_open_immersion_nbhd_l4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V : Set Euc2} {g : Euc2 → M}
    (hV : IsOpen V) (hD2 : ClosedD2 ⊆ V)
    (hg : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g V)
    (himm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) :
    ∃ U : Set Euc2, IsOpen U ∧ ClosedD2 ⊆ U ∧ U ⊆ V ∧
      ∀ u ∈ U, IsManifoldImmersionAt 2 4 g u := by
  have hpt : ∀ a ∈ ClosedD2, ∃ r : ℝ, 0 < r ∧ Metric.ball a r ⊆ V ∧
      ∀ u ∈ Metric.ball a r, IsManifoldImmersionAt 2 4 g u := by
    intro a ha
    let ea := chartAt Euc4 (g a)
    have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g a)
    let O := V ∩ g ⁻¹' ea.source
    have hO : IsOpen O := hg.continuousOn.isOpen_inter_preimage hV ea.open_source
    have haO : a ∈ O := ⟨hD2 ha, mem_chart_source Euc4 (g a)⟩
    have hcd : ContDiffOn ℝ ∞ (ea ∘ g) O :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hea).comp (hg.mono inter_subset_left) inter_subset_right)
    have hfd_cont : ContinuousOn (fderiv ℝ (ea ∘ g)) O := hcd.continuousOn_fderiv_of_isOpen hO (by simp)
    let L : Euc2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ g) a
    have hL_inj : Injective L := himm a ha
    have hS_ne : (Metric.sphere (0 : Euc2) 1).Nonempty :=
      ⟨euc2BasisFun 0, by simp [euc2BasisFun]⟩
    obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc2) 1).exists_isMinOn hS_ne
      (continuous_norm.comp L.continuous).continuousOn
    have hm_pos : 0 < ‖L u₀‖ := norm_pos_iff.mpr fun h0 => by
      have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
      have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S
      rw [hu0, norm_zero] at h1; norm_num at h1
    have hL_lb : ∀ v : Euc2, ‖L u₀‖ * ‖v‖ ≤ ‖L v‖ := fun v => by
      by_cases hv : v = 0
      · subst hv; simp
      · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hunit : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : Euc2) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            inv_mul_cancel₀ hpos.ne']
        have h1 : ‖L u₀‖ ≤ ‖L (‖v‖⁻¹ • v)‖ := hu₀_min hunit
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div,
          le_div_iff₀ hpos] at h1
        exact h1
    let O₁ := {x ∈ O | ‖fderiv ℝ (ea ∘ g) x - L‖ < ‖L u₀‖ / 2}
    have hO₁ : IsOpen O₁ :=
      (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
        hO (isOpen_lt continuous_id continuous_const)
    have haO₁ : a ∈ O₁ := ⟨haO, by rw [sub_self, norm_zero]; positivity⟩
    obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hO₁ a haO₁
    refine ⟨r, hr, fun x hx => (hrsub hx).1.1, fun x hx => ?_⟩
    have hxO : x ∈ O := (hrsub hx).1
    rw [isManifoldImmersionAt_iff_chart (hg.contMDiffAt (hV.mem_nhds hxO.1)) hea hxO.2,
      injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hsub : L v = -(fderiv ℝ (ea ∘ g) x - L) v := by simp [hv]
    have hle : ‖L v‖ ≤ ‖fderiv ℝ (ea ∘ g) x - L‖ * ‖v‖ := by
      rw [hsub, norm_neg]; exact ContinuousLinearMap.le_opNorm _ _
    have hlt := (hrsub hx).2
    have hlb := hL_lb v
    nlinarith
  choose rad hrad using fun a : ClosedD2 => hpt a.1 a.2
  let U := ⋃ a : ClosedD2, Metric.ball a.1 (rad a)
  refine ⟨U, isOpen_iUnion fun _ => Metric.isOpen_ball, fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩,
    Metric.mem_ball_self (hrad ⟨u, hu⟩).1⟩, iUnion_subset fun a => (hrad a).2.1, fun u hu => ?_⟩
  rcases mem_iUnion.mp hu with ⟨a, ha⟩
  exact (hrad a).2.2 u ha

/-- Bijectivity of `fderiv (e ∘ E)` in ANY maximal-atlas chart implies bijectivity in `chartAt`. -/
lemma bij_chartAt_of_maxAtlas_on_l4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set Euc4} {E : Euc4 → M} (hU : IsOpen U)
    (hE : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U)
    {z : Euc4} (hzU : z ∈ U) {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hz : E z ∈ e.source) (hbij : Function.Bijective (fderiv ℝ (e ∘ E) z)) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
  let e₀ := chartAt Euc4 (E z)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z)
  have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E z := hE.contMDiffAt (hU.mem_nhds hzU)
  have htr_cd : ContDiffAt ℝ ∞ (e₀ ∘ e.symm) (e (E z)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (e.symm (e (E z))) := by
      rw [e.left_inv hz]
      exact contMDiffAt_of_mem_maximalAtlas he₀ (mem_chart_source Euc4 (E z))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (E z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hz))
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp (e (E z)) h2)
  have htr_inv_cd : ContDiffAt ℝ ∞ (e ∘ e₀.symm) (e₀ (E z)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e₀.symm (e₀ (E z))) := by
      rw [e₀.left_inv (mem_chart_source Euc4 (E z))]
      exact contMDiffAt_of_mem_maximalAtlas he hz
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (E z)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₀).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source (mem_chart_source Euc4 (E z))))
    exact contMDiffAt_iff_contDiffAt.mp (h1.comp (e₀ (E z)) h2)
  have heE_cd : ContDiffAt ℝ ∞ (e ∘ E) z :=
    contMDiffAt_iff_contDiffAt.mp ((contMDiffAt_of_mem_maximalAtlas he hz).comp z hE_at)
  have hev : (e₀ ∘ E) =ᶠ[𝓝 z] (e₀ ∘ e.symm) ∘ (e ∘ E) := by
    filter_upwards [hE_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz)] with w hw
    change e₀ (E w) = e₀ (e.symm (e (E w)))
    rw [e.left_inv hw]
  have htr_bij : Function.Bijective (fderiv ℝ (e₀ ∘ e.symm) (e (E z))) := by
    have hev_id : ((e ∘ e₀.symm) ∘ (e₀ ∘ e.symm)) =ᶠ[𝓝 (e (E z))] id := by
      let O := e.target ∩ e.symm ⁻¹' (e₀.source ∩ e.source)
      have hO : IsOpen O := e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (e₀.open_source.inter e.open_source)
      have hmem : e (E z) ∈ O := ⟨e.map_source hz, by
        rw [Set.mem_preimage, e.left_inv hz]; exact ⟨mem_chart_source Euc4 (E z), hz⟩⟩
      filter_upwards [hO.mem_nhds hmem] with w hw
      change e (e₀.symm (e₀ (e.symm w))) = w
      rw [e₀.left_inv hw.2.1, e.right_inv hw.1]
    have htr_at : (e₀ ∘ e.symm) (e (E z)) = e₀ (E z) := by
      change e₀ (e.symm (e (E z))) = e₀ (E z); rw [e.left_inv hz]
    have hinv_at : HasFDerivAt (e ∘ e₀.symm) (fderiv ℝ (e ∘ e₀.symm) ((e₀ ∘ e.symm) (e (E z))))
        ((e₀ ∘ e.symm) (e (E z))) := by
      rw [htr_at]; exact (htr_inv_cd.differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hinv_at.comp (e (E z))
      (htr_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_id.symm
    have hid := hcomp.fderiv.symm.trans fderiv_id
    have hinj : Injective (fderiv ℝ (e₀ ∘ e.symm) (e (E z))) := fun u v huv => by
      have hu := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T u) hid
      have hv := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) hid
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      exact hu.symm.trans ((congrArg _ huv).trans hv)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hchain := ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp z
    (heE_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev
  rw [hchain.fderiv]
  exact htr_bij.comp hbij

/-- Openness of regularity (`Bijective fderiv`) around any compact regular subset `K ⊆ U` of a
smooth map `E : U ⊆ Euc4 → M`. -/
lemma exists_open_bij_fderiv_of_compact_l4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U K : Set Euc4} {E : Euc4 → M}
    (hU : IsOpen U) (hKU : K ⊆ U)
    (hE : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U)
    (hbij : ∀ z ∈ K, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) :
    ∃ U_reg : Set Euc4, IsOpen U_reg ∧ K ⊆ U_reg ∧ U_reg ⊆ U ∧
      ∀ z ∈ U_reg, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
  have hpt : ∀ a ∈ K, ∃ O : Set Euc4, IsOpen O ∧ a ∈ O ∧ O ⊆ U ∧
      ∀ z ∈ O, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro a ha
    let ea := chartAt Euc4 (E a)
    have hea : ea ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E a)
    let O₀ := U ∩ E ⁻¹' ea.source
    have hO₀ : IsOpen O₀ := hE.continuousOn.isOpen_inter_preimage hU ea.open_source
    have haO₀ : a ∈ O₀ := ⟨hKU ha, mem_chart_source Euc4 (E a)⟩
    have hcd : ContDiffOn ℝ ∞ (ea ∘ E) O₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hea).comp (hE.mono inter_subset_left) inter_subset_right)
    have hfd_cont : ContinuousOn (fderiv ℝ (ea ∘ E)) O₀ := hcd.continuousOn_fderiv_of_isOpen hO₀ (by simp)
    have hdet_clm : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
      let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      have heq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
          fun L => (LinearMap.toMatrix b4 b4 L.toLinearMap).det :=
        funext fun L => (LinearMap.det_toMatrix b4 L.toLinearMap).symm
      rw [heq]
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have hentry : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix b4 b4 L.toLinearMap i j) =
          fun L => (L (b4 j)).ofLp i := funext fun L => by
        simp [b4, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
      rw [hentry]
      exact (EuclideanSpace.proj i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 (b4 j)).continuous
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (ea ∘ E) z).toLinearMap) O₀ :=
      hdet_clm.comp_continuousOn hfd_cont
    let O := O₀ ∩ (fun z => LinearMap.det (fderiv ℝ (ea ∘ E) z).toLinearMap) ⁻¹' {x : ℝ | x ≠ 0}
    have hO : IsOpen O := hdet_cont.isOpen_inter_preimage hO₀ isOpen_ne
    have haO : a ∈ O := ⟨haO₀, (bijective_iff_det_ne_zero_A8 _).mp (hbij a ha)⟩
    refine ⟨O, hO, haO, inter_subset_left.trans inter_subset_left, fun z hz => ?_⟩
    exact bij_chartAt_of_maxAtlas_on_l4 hU hE hz.1.1 hea hz.1.2
      ((bijective_iff_det_ne_zero_A8 _).mpr hz.2)
  choose O hO using fun a : K => hpt a.1 a.2
  refine ⟨⋃ a : K, O a, isOpen_iUnion fun a => (hO a).1,
    fun a ha => mem_iUnion.mpr ⟨⟨a, ha⟩, (hO ⟨a, ha⟩).2.1⟩,
    iUnion_subset fun a => (hO a).2.2.1, fun z hz => ?_⟩
  rcases mem_iUnion.mp hz with ⟨a, ha⟩
  exact (hO a).2.2.2 z ha

/-- Build a `CInfFramedDisc b` whose `extMap` is DEFINITIONALLY equal to a globally smooth `E : Euc4 → M`
(avoiding `radialHandleSquash` distortion near `attachingCircle`). -/
private def cinfFramedDisc_of_global_smooth_l4
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K)
    (E : Euc4 → M) (hE_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E)
    (hE_bdry : ∀ p : attachingRegion, E (handleToEuc4 p.1) = b.map p)
    (hE_disjK : Disjoint (E '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K)
    (hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p))) :
    CInfFramedDisc b :=
  let d₀ := cinfFramedDisc_of_bijective_normalExp_manifold b (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (2 : ℝ) < 2 ^ 2) E hE_sm.contMDiffOn hE_bdry hE_disjK
    (fun p => ⟨chartAt Euc4 (E (handleToEuc4 p)),
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _,
      mem_chart_source Euc4 _, hE_bij p⟩)
  { framing := d₀.framing
    agrees_boundary := d₀.agrees_boundary
    disjoint_K := d₀.disjoint_K
    locally_injective := d₀.locally_injective
    extMap := E
    contMDiff_extMap := hE_sm
    extMap_eq := fun _ => rfl }

/-- Upgrade ANY smooth immersed core `g : V ⊆ Euc2 → M` (with embedded boundary collar
`{c ≤ ‖u‖ ≤ 1}` and all double points strictly inside `OpenD2`) into a genuine `SmoothCap4D b`
whose full framing lies inside ANY prescribed open room `Ω_open ⊇ g '' ClosedD2`, whose boundary
map lies inside ANY prescribed open neighborhood `Ω_bdy ⊇ g '' sphere 0 1`, and which preserves
`HasControlDiameter r δ` and exact core agreement `D.disc.core x = g x.1`. -/
theorem l4Disk_smoothCap_of_relative_core
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {V : Set Euc2} {g : Euc2 → M} {c : ℝ}
    (hV : IsOpen V) (hD2 : ClosedD2 ⊆ V) (hc0 : 0 < c) (hc1 : c < 1)
    (hg : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g V)
    (himm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u)
    (hcol_inj : InjOn g {u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hdisjK : Disjoint (g '' ClosedD2) K)
    (hsmall : HasControlDiameter r δ (g '' ClosedD2))
    {Ω_open Ω_bdy : Set M} (hΩo : IsOpen Ω_open) (hΩsub : g '' ClosedD2 ⊆ Ω_open)
    (hΩbo : IsOpen Ω_bdy) (hΩbsub : g '' Metric.sphere (0 : Euc2) 1 ⊆ Ω_bdy) :
    ∃ (b : FramedDiskBoundary M K) (D : SmoothCap4D b),
      (∀ x : ClosedD2, D.disc.core x = g x.1) ∧
      range D.disc.framing ⊆ Ω_open ∧
      range b.map ⊆ Ω_bdy ∧
      HasControlDiameter r δ (range D.disc.framing) := by
  obtain ⟨U, hUo, hD2U, hUV, hUimm⟩ := exists_open_immersion_nbhd_l4 hV hD2 hg himm
  let Ω₁ := Ω_open ∩ Kᶜ
  have hΩ₁o : IsOpen Ω₁ := hΩo.inter hK.isOpen_compl
  have hΩ₁sub : g '' ClosedD2 ⊆ Ω₁ :=
    subset_inter hΩsub (subset_compl_iff_disjoint_right.mpr hdisjK)
  obtain ⟨E, hE_cd, hE_core, hE_Ω₁, hE_small, hE_imm, _⟩ :=
    exists_manifold_tubular_framing_of_immersion_2_4 hr hUo (hg.mono hUV) hUimm hD2U
      hΩ₁o hΩ₁sub hsmall
  have hE_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := fun p => by
    obtain ⟨e, he, hsrc, hbij⟩ := hE_imm p
    exact bij_chartAt_of_maxAtlas_on_l4 isOpen_univ hE_cd.contMDiffOn (mem_univ _) he hsrc hbij
  have hE_core_euc : ∀ u ∈ ClosedD2, E (euc2ProdToEuc4 (u, 0)) = g u := fun u hu => hE_core ⟨u, hu⟩
  -- 1. `E` is injective on an open neighborhood `W_ann` of compact `A_ann = {c ≤ ‖u‖ ≤ 1} × {0}`!
  let A_ann : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | c ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
  have hA_cpt : IsCompact A_ann :=
    (((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous
  have hA_inj : InjOn E A_ann := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂
    subst hw₁0; subst hw₂0
    rw [hE_core_euc u (mem_closedBall_zero_iff.mpr hu.2),
        hE_core_euc v (mem_closedBall_zero_iff.mpr hv.2)] at hEq
    have huv : u = v := hcol_inj hu hv hEq
    rw [huv]
  have hA_bij : ∀ z ∈ A_ann, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hE_bij (⟨u, mem_closedBall_zero_iff.mpr hu.2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨U_reg, hUreg_o, hA_sub_Ureg, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) hE_cd.contMDiffOn hA_bij
  obtain ⟨W_ann, _, hWann_o, hA_sub_W, _, hE_inj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hA_cpt hA_sub_Ureg
      hE_cd.contMDiffOn hUreg_bij hA_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hA_cpt.exists_thickening_subset_open hWann_o hA_sub_W
  -- 2. Separate compact `g '' closedBall 0 c` from compact `g '' sphere 0 1`!
  have hIn_cpt : IsCompact (g '' Metric.closedBall (0 : Euc2) c) :=
    (isCompact_closedBall (0 : Euc2) c).image_of_continuousOn
      (hg.continuousOn.mono ((Metric.closedBall_subset_closedBall hc1.le).trans hD2))
  have hBdy_cpt : IsCompact (g '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image_of_continuousOn
      (hg.continuousOn.mono (Metric.sphere_subset_closedBall.trans hD2))
  have hIn_disj_Bdy : Disjoint (g '' Metric.closedBall (0 : Euc2) c) (g '' Metric.sphere (0 : Euc2) 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hu1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt hc1
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have huv : u ≠ v := fun h => by rw [h, hv1] at hu1; exact lt_irrefl _ hu1
    have hlt := (hdp_open u (mem_closedBall_zero_iff.mpr hu1.le) v (Metric.sphere_subset_closedBall hv)
      huv heq.symm).2
    linarith
  obtain ⟨η, hη_pos, hη_sub⟩ :=
    hIn_cpt.exists_thickening_subset_open hBdy_cpt.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.mpr hIn_disj_Bdy)
  let O_in := Metric.thickening (η / 2) (g '' Metric.closedBall (0 : Euc2) c)
  let O_bdy := Metric.thickening (η / 2) (g '' Metric.sphere (0 : Euc2) 1) ∩ Ω_bdy
  have hOin_o : IsOpen O_in := Metric.isOpen_thickening
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening.inter hΩbo
  have hO_disj : Disjoint O_in O_bdy := by
    rw [Set.disjoint_left]
    intro x hxin hxbdy
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hxin
    obtain ⟨b, hb, hxb⟩ := Metric.mem_thickening_iff.mp hxbdy.1
    have hba : dist b a < η := calc
      dist b a ≤ dist b x + dist x a := dist_triangle b x a
      _ = dist x b + dist x a := by rw [dist_comm]
      _ < η / 2 + η / 2 := add_lt_add hxb hxa
      _ = η := add_halves η
    exact hη_sub (Metric.mem_thickening_iff.mpr ⟨a, ha, hba⟩) hb
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) c ×ˢ {(0 : Euc2)})
  let K_bdy4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKin4_cpt : IsCompact K_in4 :=
    ((isCompact_closedBall (0 : Euc2) c).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKbdy4_cpt : IsCompact K_bdy4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKin4_sub : K_in4 ⊆ E ⁻¹' O_in := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change E (euc2ProdToEuc4 (u, 0)) ∈ O_in
    rw [hE_core_euc u (Metric.closedBall_subset_closedBall hc1.le hu)]
    exact Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩
  have hKbdy4_sub : K_bdy4 ⊆ E ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change E (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
    rw [hE_core_euc u (Metric.sphere_subset_closedBall hu)]
    exact ⟨Metric.self_subset_thickening (half_pos hη_pos) _ ⟨u, hu, rfl⟩, hΩbsub ⟨u, hu, rfl⟩⟩
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ :=
    hKin4_cpt.exists_thickening_subset_open (hOin_o.preimage hE_cd.continuous) hKin4_sub
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ :=
    hKbdy4_cpt.exists_thickening_subset_open (hObdy_o.preimage hE_cd.continuous) hKbdy4_sub
  let ρ : ℝ := min 1 (min (ρ₁ / 2) (min (ρ₂ / 2) (ρ₃ / 2)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos hρ₁_pos) (lt_min (half_pos hρ₂_pos) (half_pos hρ₃_pos)))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_lt1 : ρ < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ₁_pos)
  have hρ_lt2 : ρ < ρ₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₂_pos)
  have hρ_lt3 : ρ < ρ₃ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (half_lt_self hρ₃_pos)
  let Eρ : Euc4 → M := E ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ :=
    hE_cd.comp (contDiff_scaleV4D ρ).contMDiff
  have hscale_dist (u w : Euc2) (hw : ‖w‖ ≤ 1) :
      dist (scaleV4D ρ (euc2ProdToEuc4 (u, w))) (euc2ProdToEuc4 (u, 0)) ≤ ρ := by
    rw [dist_eq_norm]
    unfold scaleV4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h := norm_euc2ProdToEuc4_sub_le u (ρ • w) u 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos] at h
    nlinarith
  have hscale_mem (p : StandardHandle) :
      scaleV4D ρ (handleToEuc4 p) ∈ handleToEuc4 '' (Set.univ : Set StandardHandle) := by
    let q : StandardHandle := (p.1, ⟨ρ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    refine ⟨q, mem_univ _, ?_⟩
    unfold scaleV4D handleToEuc4 q
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_Ω₁ : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ Ω₁ := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact hE_Ω₁ ⟨scaleV4D ρ (handleToEuc4 p), hscale_mem p, rfl⟩
  have hEρ_small : HasControlDiameter r δ (Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) :=
    hE_small.mono (by rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨scaleV4D ρ (handleToEuc4 p), hscale_mem p, rfl⟩)
  have hEρ_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) := fun p => by
    let q : StandardHandle := (p.1, ⟨ρ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hsq : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 q := by
      unfold scaleV4D handleToEuc4 q; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (E (scaleV4D ρ (handleToEuc4 p))) ∘ E) (scaleV4D ρ (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        hE_cd.contMDiffAt
    have hchain := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E (scaleV4D ρ (handleToEuc4 p))) ∘ E) ∘ scaleV4D ρ) (handleToEuc4 p))
    rw [hchain.fderiv, hsq]
    exact (hE_bij q).comp (scaleV4D_bijective_fderiv hρ_pos.ne' (handleToEuc4 p))
  have hscale_in_W (p : StandardHandle) (hc : c ≤ ‖(p.1 : Euc2)‖) :
      scaleV4D ρ (handleToEuc4 p) ∈ W_ann :=
    hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨⟨hc, mem_closedBall_zero_iff.mp p.1.2⟩, rfl⟩, rfl⟩,
      (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt1⟩)
  have hEρ_bdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := by
    intro p q hEq
    have hpW := hscale_in_W p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hc1.le)
    have hqW := hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hc1.le)
    have hsc := hE_inj_W hpW hqW hEq
    have h1 := congrArg (scaleV4D ρ⁻¹) hsc
    rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
    exact Subtype.ext (isEmbedding_handleToEuc4.injective h1)
  have hAtt_cpt : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b : FramedDiskBoundary M K :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hEρ_bdy_inj).isEmbedding
      disjoint_obstacle := disjoint_left.mpr fun _ ⟨p, hp⟩ hk =>
        (hEρ_Ω₁ ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, hp⟩).2 hk }
  have hEρ_disjK : Disjoint (Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K :=
    disjoint_left.mpr fun _ hx hk => (hEρ_Ω₁ hx).2 hk
  let disc : CInfFramedDisc b :=
    cinfFramedDisc_of_global_smooth_l4 b Eρ hEρ_cd (fun _ => rfl) hEρ_disjK hEρ_bij
  have hBdy_O : ∀ p : attachingRegion, Eρ (handleToEuc4 p.1) ∈ O_bdy := fun p =>
    hρ₃_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
      ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩,
      (hscale_dist p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hρ_lt3⟩)
  have hOpen_disj : Disjoint (disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q.1) := hq.symm
    by_cases hpc : ‖(p.1 : Euc2)‖ ≤ c
    · have hp_in : Eρ (handleToEuc4 p) ∈ O_in :=
        hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpc, rfl⟩, rfl⟩,
          (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt2⟩)
      exact disjoint_left.mp hO_disj hp_in (hEq ▸ hBdy_O q)
    · have hpW := hscale_in_W p (le_of_not_ge hpc)
      have hqW := hscale_in_W q.1 (by rw [mem_sphere_zero_iff_norm.mp q.2]; exact hc1.le)
      have hsc := hE_inj_W hpW hqW hEq
      have h1 := congrArg (scaleV4D ρ⁻¹) hsc
      rw [scaleV4D_leftInv hρ_pos.ne', scaleV4D_leftInv hρ_pos.ne'] at h1
      have hpq := isEmbedding_handleToEuc4.injective h1
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [hpq, heq1] at hlt
      exact lt_irrefl _ hlt
  let D : SmoothCap4D b := ⟨disc, hEρ_bij, hOpen_disj⟩
  have hRange : range D.disc.framing = Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  refine ⟨b, D, fun x => ?_, hRange ▸ hEρ_Ω₁.trans inter_subset_left, ?_, hRange ▸ hEρ_small⟩
  · change E (scaleV4D ρ (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) = g x.1
    have h0 : scaleV4D ρ (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0]; exact hE_core x
  · rintro _ ⟨p, rfl⟩; exact (hBdy_O p).2

/-! ## Section 4 — Joint Transverse Triple-Free Framed Cap Family for All Level-3 Terminal Outlets -/

/-- Produces simultaneously for EVERY terminal `.second` outlet `j : C.ct.tower.Terminal` of an
actual 3-level collared tower chart `C` a genuine `SmoothCap4D (b j)` such that:
1. every core fills the exact terminal outlet circle in `A8` coordinates,
2. every framing avoids `OG.obstacleWExt` and satisfies `HasControlDiameter r ε_T`,
3. distinct boundaries avoid each other's framings,
4. all self- and cross-double points lie strictly inside `OpenD2`, are finitely many, are mutually
   transverse (`manifoldTransverseSign4D ≠ 0`), and are **jointly triple-free** across ALL
   terminal outlets `j₁, j₂, j₃ : C.ct.tower.Terminal`. -/
theorem l4Disk_joint_tripleFree_caps_of_threeLevel
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    {U_body Ω : Set M} {B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body}
    (C : A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N_sep k) ∩ OG.obstacleWExtᶜ) B)
    (ε_T : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ (b : C.ct.tower.Terminal → FramedDiskBoundary M OG.obstacleWExt)
      (D : ∀ j, SmoothCap4D (b j)),
      (∀ j (z : BoundaryS1), (D j).disc.core (boundaryS1ToD2 z) =
        C.Φ ((C.ct.tower.terminalBoundary j).circle (l4BoundaryUnit_A8 z))) ∧
      (∀ j, HasControlDiameter r ε_T (range (D j).disc.framing)) ∧
      (∀ i j, i ≠ j → Disjoint (range (D i).disc.framing) (range (b j).map)) ∧
      (∀ j (x y : ClosedD2), x ≠ y → (D j).disc.core x = (D j).disc.core y →
        ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1) ∧
      (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) → (D i).disc.core x = (D j).disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D (D i).disc) (discCoreMap4D (D j).disc) x.1 y.1 ≠ 0) ∧
      (∀ i j, {p : ClosedD2 × ClosedD2 | (i, p.1) ≠ (j, p.2) ∧
        (D i).disc.core p.1 = (D j).disc.core p.2}.Finite) ∧
      (∀ i j l (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (l, z) → (j, y) ≠ (l, z) →
        (D i).disc.core x = (D j).disc.core y → (D i).disc.core x ≠ (D l).disc.core z) := by
  classical
  let T := C.ct.tower.Terminal
  let _ : Fintype T := Fintype.ofFinite T
  let n := Fintype.card T
  let eT : T ≃ Fin n := Fintype.equivFin T
  -- Step 1: Obtain smooth relative generic cores `g j` for all `j : T`, each avoiding every other outlet circle!
  choose g V c d R hVo hDV hc0 hcd hd hR hgCD hgCol hgColInj hgClear hgCtrl hgImm hgTr _ hgOpen
      hgAvoidOther _ _ _ using
    l4Disk_actual_relative_cores_A8_of_threeLevel E k C ε_T hδ hη
      (N_surf := 0) (surf := Fin.elim0) (fun i => Fin.elim0 i)
      (P_pts := ∅) finite_empty
      (N_crv := 0) (K_c := Fin.elim0) (curve := Fin.elim0)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  -- Step 2: Uniform positive separation margin between `g i '' ClosedD2` and `C.Φ '' (terminalBoundary j).support` (`i ≠ j`).
  let S_bdy (j : T) : Set M := C.Φ '' (C.ct.tower.terminalBoundary j).support
  have hSbdy_eq (j : T) : g j '' Metric.sphere (0 : Euc2) 1 = S_bdy j := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      rw [hgCol j u (by linarith [hd j]) (by linarith [hR j])]
      refine ⟨(C.ct.tower.terminalBoundary j).chart (complexToEuc2CLE_A8.symm u, 0), ?_, rfl⟩
      exact mem_image_of_mem _ (attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩)
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [attachingCircle_iff] at hp
      let u := complexToEuc2CLE_A8 p.1
      have hu1 : ‖u‖ = 1 := by simp [u, hp.1]
      refine ⟨u, mem_sphere_zero_iff_norm.mpr hu1, ?_⟩
      rw [hgCol j u (by linarith [hd j]) (by linarith [hR j])]
      have hp_eq : (complexToEuc2CLE_A8.symm u, (0 : ℂ)) = p :=
        Prod.ext (complexToEuc2CLE_A8.symm_apply_apply p.1) hp.2.symm
      rw [hp_eq]
  have hPairMargin : ∀ p : T × T, ∃ η : ℝ, 0 < η ∧ (p.1 ≠ p.2 →
      Disjoint (Metric.thickening η (g p.1 '' ClosedD2)) (Metric.thickening η (S_bdy p.2))) := by
    rintro ⟨i, j⟩
    by_cases hne : i = j
    · exact ⟨1, zero_lt_one, fun h => (h hne).elim⟩
    · have hKi_cpt : IsCompact (g i '' ClosedD2) :=
        (isCompact_closedBall (0 : Euc2) 1).image_of_continuousOn ((hgCD i).continuousOn.mono (hDV i))
      have hSj_cl : IsClosed (S_bdy j) :=
        ((FramedCircle.isCompact_image _).image_of_continuousOn
          (C.Φ_smooth.continuousOn.mono
            ((C.ct.outlet_subset j).trans C.ct.support_subset_ambient))).isClosed
      obtain ⟨δp, hδp, hδsub⟩ :=
        hKi_cpt.exists_thickening_subset_open hSj_cl.isOpen_compl
          (subset_compl_iff_disjoint_right.mpr (hgAvoidOther i j (Ne.symm hne)))
      refine ⟨δp / 2, half_pos hδp, fun _ => disjoint_left.mpr fun x h1 h2 => ?_⟩
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp h1
      obtain ⟨b, hb, hxb⟩ := Metric.mem_thickening_iff.mp h2
      have hba : dist b a < δp := calc
        dist b a ≤ dist b x + dist x a := dist_triangle b x a
        _ = dist x b + dist x a := by rw [dist_comm]
        _ < δp / 2 + δp / 2 := add_lt_add hxb hxa
        _ = δp := add_halves δp
      exact hδsub (Metric.mem_thickening_iff.mpr ⟨a, ha, hba⟩) hb
  choose η_p hηp_pos hηp_disj using hPairMargin
  let η : ℝ := if h : (Finset.univ : Finset (T × T)).Nonempty then
      (Finset.univ : Finset (T × T)).inf' h η_p else 1
  have hη_pos : 0 < η := by
    dsimp only [η]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun p _ => hηp_pos p
    · exact zero_lt_one
  have hη_le : ∀ p : T × T, η ≤ η_p p := fun p => by
    have hne : (Finset.univ : Finset (T × T)).Nonempty := ⟨p, Finset.mem_univ p⟩
    dsimp only [η]
    split_ifs
    exact Finset.inf'_le η_p (Finset.mem_univ p)
  -- Step 3: Upgrade each `g j` to a `SmoothCap4D (b j)` inside `Metric.thickening η (g j '' ClosedD2)`
  -- with boundary inside `Metric.thickening η (S_bdy j)`!
  choose b D₀ hD₀_core hD₀_room hD₀_bdy hD₀_ctrl using fun j : T =>
    l4Disk_smoothCap_of_relative_core P.continuous_r OG.isClosed_obstacleWExt
      (hVo j) (hDV j) ((hc0 j).trans (hcd j)) (hd j) (hgCD j) (hgImm j) (hgColInj j) (hgOpen j)
      (hgClear j) (hgCtrl j)
      Metric.isOpen_thickening (Metric.self_subset_thickening hη_pos _)
      Metric.isOpen_thickening (by rw [hSbdy_eq j]; exact Metric.self_subset_thickening hη_pos _)
  have hD₀_bdy_disj : ∀ i j : T, i ≠ j → Disjoint (range (D₀ i).disc.framing) (range (b j).map) :=
    fun i j hij =>
      (hηp_disj (i, j) hij).mono
        ((hD₀_room i).trans (Metric.thickening_mono (hη_le (i, j)) _))
        ((hD₀_bdy j).trans (Metric.thickening_mono (hη_le (i, j)) _))
  have hD₀_self : ∀ (j : T) (x y : ClosedD2), x ≠ y → (D₀ j).disc.core x = (D₀ j).disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D (D₀ j).disc) (discCoreMap4D (D₀ j).disc) x.1 y.1 ≠ 0 := by
    intro j x y hne heq
    have hcore_eq (u : ClosedD2) : discCoreMap4D (D₀ j).disc u.1 = g j u.1 :=
      (discCoreMap4D_eq_core (D₀ j).disc u).trans (hD₀_core j u)
    have hEq_core : discCoreMap4D (D₀ j).disc x.1 = discCoreMap4D (D₀ j).disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact heq
    have hne_val : (x : Euc2) ≠ (y : Euc2) := fun h => hne (Subtype.ext h)
    have hopen := hgOpen j x.1 x.2 y.1 y.2 hne_val ((hD₀_core j x).symm.trans (heq.trans (hD₀_core j y)))
    have hev_x : discCoreMap4D (D₀ j).disc =ᶠ[𝓝 x.1] g j := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hopen.1)] with z hz
      exact hcore_eq ⟨z, Metric.ball_subset_closedBall hz⟩
    have hev_y : discCoreMap4D (D₀ j).disc =ᶠ[𝓝 y.1] g j := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hopen.2)] with z hz
      exact hcore_eq ⟨z, Metric.ball_subset_closedBall hz⟩
    rw [manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_core]
    have htr := hgTr j x.1 x.2 y.1 y.2 hne_val ((hD₀_core j x).symm.trans (heq.trans (hD₀_core j y)))
    intro _
    have hx_eq : discCoreMap4D (D₀ j).disc x.1 = g j x.1 := hev_x.self_of_nhds
    have hy_eq : discCoreMap4D (D₀ j).disc y.1 = g j y.1 := hev_y.self_of_nhds
    have hfdx : fderiv ℝ (chartAt Euc4 (discCoreMap4D (D₀ j).disc x.1) ∘ discCoreMap4D (D₀ j).disc) x.1 =
        fderiv ℝ (chartAt Euc4 (g j x.1) ∘ g j) x.1 := by
      rw [hx_eq]; exact (hev_x.fun_comp _).fderiv_eq
    have hfdy : fderiv ℝ (chartAt Euc4 (discCoreMap4D (D₀ j).disc x.1) ∘ discCoreMap4D (D₀ j).disc) y.1 =
        fderiv ℝ (chartAt Euc4 (g j x.1) ∘ g j) y.1 := by
      rw [hx_eq]; exact (hev_y.fun_comp _).fderiv_eq
    change (LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (D₀ j).disc x.1) ∘ discCoreMap4D (D₀ j).disc) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (D₀ j).disc x.1) ∘ discCoreMap4D (D₀ j).disc) y.1).toLinearMap) = ⊤
    rw [hfdx, hfdy]
    exact htr
  -- Step 4: Apply `exists_tripleFree_transverse_discFamily` on `Fin n` and thin back to `SmoothCap4D`!
  obtain ⟨F_fin, hFsub, hFint, hFbij, hFopen, hFsign, hFfin, hFtriple⟩ :=
    exists_tripleFree_transverse_discFamily P.orient n (fun i => b (eT.symm i))
      (fun i => (D₀ (eT.symm i)).disc)
      (fun i p => (D₀ (eT.symm i)).bij_fderiv p)
      (fun i => (D₀ (eT.symm i)).open_disj_bdy.mono_left (image_mono (by exact fun _ h => h.1)))
      (fun i j hij => hD₀_bdy_disj (eT.symm i) (eT.symm j) (fun h => hij (eT.symm.injective h)))
      (fun i x y hne heq =>
        hgOpen (eT.symm i) x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
          ((hD₀_core (eT.symm i) x).symm.trans (heq.trans (hD₀_core (eT.symm i) y))))
      (fun i => hD₀_self (eT.symm i))
  choose d_thin hdsub hdopen hdbij _ hdmap hdcore using fun i : Fin n =>
    (F_fin i).exists_coreFixed_strictNormalThinning (hFbij i)
  let D_fin (i : Fin n) : SmoothCap4D (b (eT.symm i)) :=
    ⟨d_thin i, hdbij i,
      (D₀ (eT.symm i)).open_disj_bdy.mono_left
        ((hdopen i).trans ((hFint i).trans (image_mono (by exact fun _ h => h.1))))⟩
  let D (j : T) : SmoothCap4D (b j) :=
    cast (by rw [eT.symm_apply_apply]) (D_fin (eT j))
  have hD_eq (i : Fin n) : D (eT.symm i) = D_fin i := by
    dsimp only [D]
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    rw [eT.apply_symm_apply]
  have hD_sub (j : T) : range (D j).disc.framing ⊆ range (D₀ j).disc.framing := by
    obtain ⟨i, rfl⟩ := eT.symm.surjective j
    rw [hD_eq i]
    exact (hdsub i).trans (hFsub i)
  have hD_core_eq (i : Fin n) (x : ClosedD2) : (D (eT.symm i)).disc.core x = (F_fin i).core x := by
    rw [hD_eq i]; exact hdcore i x
  have hD_map_eq (i : Fin n) : discCoreMap4D (D (eT.symm i)).disc = discCoreMap4D (F_fin i) := by
    rw [hD_eq i]; exact hdmap i
  refine ⟨b, D, ?_, fun j => (hD₀_ctrl j).mono (hD_sub j),
    fun i j hij => (hD₀_bdy_disj i j hij).mono_left (hD_sub i), ?_, ?_, ?_, ?_⟩
  · intro j z
    let p : attachingRegion := ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩
    calc (D j).disc.core (boundaryS1ToD2 z)
        = (b j).map p := (D j).disc.agrees_boundary p
      _ = (D₀ j).disc.core (boundaryS1ToD2 z) := ((D₀ j).disc.agrees_boundary p).symm
      _ = g j z.1 := hD₀_core j (boundaryS1ToD2 z)
      _ = C.Φ ((C.ct.tower.terminalBoundary j).circle (l4BoundaryUnit_A8 z)) := by
          rw [hgCol j z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; linarith [hd j])
            (by rw [mem_sphere_zero_iff_norm.mp z.2]; linarith [hR j])]; rfl
  · intro j x y hne heq
    obtain ⟨i, rfl⟩ := eT.symm.surjective j
    rw [hD_core_eq i x, hD_core_eq i y] at heq
    exact hFopen i x y hne heq
  · intro i j x y hne heq
    obtain ⟨a, rfl⟩ := eT.symm.surjective i
    obtain ⟨c, rfl⟩ := eT.symm.surjective j
    rw [hD_core_eq a x, hD_core_eq c y] at heq
    rw [hD_map_eq a, hD_map_eq c]
    exact hFsign a c x y (fun h => hne (by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (congrArg eT.symm h1) h2)) heq
  · intro i j
    obtain ⟨a, rfl⟩ := eT.symm.surjective i
    obtain ⟨c, rfl⟩ := eT.symm.surjective j
    have heq : {p : ClosedD2 × ClosedD2 | (eT.symm a, p.1) ≠ (eT.symm c, p.2) ∧
        (D (eT.symm a)).disc.core p.1 = (D (eT.symm c)).disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (c, p.2) ∧ (F_fin a).core p.1 = (F_fin c).core p.2} := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred, hD_core_eq, ne_eq, Prod.mk.injEq, eT.symm.injective.eq_iff]
    rw [heq]
    exact hFfin a c
  · intro i j l x y z h1 h2 h3 he1 he2
    obtain ⟨a, rfl⟩ := eT.symm.surjective i
    obtain ⟨c, rfl⟩ := eT.symm.surjective j
    obtain ⟨e, rfl⟩ := eT.symm.surjective l
    rw [hD_core_eq a x, hD_core_eq c y] at he1
    rw [hD_core_eq a x, hD_core_eq e z] at he2
    exact hFtriple a c e x y z
      (fun h => h1 (by cases h; rfl))
      (fun h => h2 (by cases h; rfl))
      (fun h => h3 (by cases h; rfl))
      he1 he2

/-! ## Section 5 — Annular Normal-Framing Collar Blending (`l4Disk_collar_blend_of_nullTransition`) -/

/-- Helper: `fderiv ℝ (fun u => ‖u‖)` on `Euc2 \ {0}` is smooth (`ContDiffOn ℝ ∞ norm {u | u ≠ 0}`). -/
private lemma contDiffOn_norm_euc2_ne_zero :
    ContDiffOn ℝ ∞ (fun u : Euc2 => ‖u‖) {u : Euc2 | u ≠ 0} := by
  intro u hu
  exact (contDiffAt_id.norm ℝ hu).contDiffWithinAt

/-- **Annular Normal-Framing Collar Blending (`l4Disk_collar_blend_of_nullTransition`)**:
Given a regular `SmoothCap4D b` whose core matches `Φ_col (u, 0) := ψ (g.chart (complexToEuc2CLE_A8.symm u, 0))`
on a two-sided collar annulus `{d ≤ ‖u‖ ≤ R}` (`0 < d < 1 < R`), where `ψ ∘ g.chart` is a smooth
open embedding on an open neighborhood of `attachingCircle` with smooth inverse `Φ_inv`, AND a
smooth radial isotopy `P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2)` unwinding the normal block
`A(u) := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (u, 0))` to `id` (expressing vanishing
relative normal Euler number `e(ν(D), ψ ∘ g.chart) = 0`), constructs a genuine `SmoothCap4D b_col`
inside ANY prescribed open room `Ω_open ⊇ range D.disc.core` such that:
1. **Exact collar germ**: `(ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (D'.disc.extMap ∘ complexTwoToEuc4CLE_A8)`
   (literally matching `SwarmLevel4OutletDisk.collar`!),
2. **Core identically unchanged on `ClosedD2`**: `∀ u ∈ ClosedD2, discCoreMap4D D'.disc u = discCoreMap4D D.disc u`
   (preserving every double point, transversality, triple-freeness, and `discSelfInterSignSum`!),
3. `range D'.disc.framing ⊆ Ω_open`! -/
theorem l4Disk_collar_blend_of_nullTransition
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    (g : FramedCircle) (ψ : complexTwoSpace → M)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    {d R ε_col : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R) (hεcol : 0 < ε_col)
    (hAnn_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hCore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hD_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (P : ℝ × Euc2 → (Euc2 →L[ℝ] Euc2))
    (hP_cd : ContDiffOn ℝ ∞ (fun p : (ℝ × Euc2) × Euc2 => P p.1 p.2)
      ((Set.univ ×ˢ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R}) ×ˢ Set.univ))
    (hP_zero : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≤ 0,
      P (t, u) = ContinuousLinearMap.id ℝ Euc2)
    (hP_one : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t ≥ 1,
      (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp (P (t, u)) =
        ContinuousLinearMap.id ℝ Euc2)
    (hP_bij : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R → ∀ t : ℝ, Function.Bijective (P (t, u)))
    {Ω_open : Set M} (hΩo : IsOpen Ω_open) (hΩ_disjK : Disjoint Ω_open K)
    (hΩ_core : range D.disc.core ⊆ Ω_open) :
    ∃ (b' : FramedDiskBoundary M K) (D' : SmoothCap4D b'),
      (ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (D'.disc.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ u ∈ ClosedD2, discCoreMap4D D'.disc u = discCoreMap4D D.disc u) ∧
      range D'.disc.framing ⊆ Ω_open := by
  let Φ_col : Euc4 → M := ψ ∘ g.chart ∘ complexTwoToEuc4CLE_A8.symm
  let H : Euc4 → Euc4 := Φ_inv ∘ D.disc.extMap
  -- Choose 5 strictly nested radii `d < a₀ < a₁ < a₂ < a₃ < a₄ < 1 < R₂ < R`:
  let δr : ℝ := (1 - d) / 6
  have hδr : 0 < δr := by dsimp [δr]; linarith
  let a₀ := d + δr
  let a₁ := d + 2 * δr
  let a₂ := d + 3 * δr
  let a₃ := d + 4 * δr
  let a₄ := d + 5 * δr
  let R₂ := (1 + R) / 2
  let R₃ := (1 + R₂) / 2
  have ha₀_gt : d < a₀ := by dsimp [a₀]; linarith
  have ha₀₁ : a₀ < a₁ := by dsimp [a₀, a₁]; linarith
  have ha₁₂ : a₁ < a₂ := by dsimp [a₁, a₂]; linarith
  have ha₂₃ : a₂ < a₃ := by dsimp [a₂, a₃]; linarith
  have ha₃₄ : a₃ < a₄ := by dsimp [a₃, a₄]; linarith
  have ha₄1 : a₄ < 1 := by dsimp [a₄, δr]; linarith
  have h1R₃ : 1 < R₃ := by dsimp [R₃, R₂]; linarith
  have hR₃R₂ : R₃ < R₂ := by dsimp [R₃, R₂]; linarith
  have hR₂R : R₂ < R := by dsimp [R₂]; linarith
  -- Find `ε₁ ∈ (0, ε_col]` such that `D.disc.extMap '' ({a₀ ≤ ‖u‖ ≤ R₂} × closedBall 0 ε₁) ⊆ V_col`:
  let Ann_base : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | a₀ ≤ ‖u‖ ∧ ‖u‖ ≤ R₂} ×ˢ {(0 : Euc2)})
  have hAnn_cpt : IsCompact Ann_base :=
    (((isCompact_closedBall (0 : Euc2) R₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous
  have hAnn_Vcol : Ann_base ⊆ D.disc.extMap ⁻¹' V_col := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    change D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_col
    rw [hCore_match u (ha₀_gt.trans_le hu.1) (hu.2.trans_lt hR₂R)]
    exact hΦcol_maps (hAnn_sub_U ⟨by simpa using ha₀_gt.trans_le hu.1,
      by simpa using hu.2.trans_lt hR₂R, by simpa using hεcol⟩)
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ :=
    hAnn_cpt.exists_thickening_subset_open (hVcol_o.preimage D.disc.contMDiff_extMap.continuous) hAnn_Vcol
  -- Open annular domain `W_H = {a₀ < ‖u‖ < R₂ ∧ ‖w‖ < ε₁}` where `H = Φ_inv ∘ D.disc.extMap` is `C^∞`!
  let W_H : Set Euc4 := {q : Euc4 | a₀ < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R₂ ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε₁}
  have hWH_o : IsOpen W_H :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
  have hWH_maps : MapsTo D.disc.extMap W_H V_col := fun q hq => by
    apply hε₁_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0),
      ⟨((euc4ToEuc2Prod q).1, 0), ⟨⟨hq.1.le, hq.2.1.le⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
    have h := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod q).1 (euc4ToEuc2Prod q).2 (euc4ToEuc2Prod q).1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    exact h.trans_lt hq.2.2
  have hH_cd : ContDiffOn ℝ ∞ H W_H :=
    contMDiffOn_iff_contDiffOn.mp (hΦinv_cd.comp D.disc.contMDiff_extMap.contMDiffOn hWH_maps)
  have hH_zero (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      H (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    change Φ_inv (D.disc.extMap (euc2ProdToEuc4 (u, 0))) = euc2ProdToEuc4 (u, 0)
    rw [hCore_match u h1 h2]
    exact hΦ_left _ (hAnn_sub_U ⟨by simpa using h1, by simpa using h2, by simpa using hεcol⟩)
  -- Step 1: Unwind normal block via `α₁` on `[a₁, a₂]`, then convex-blend via `α₂` on `[a₃, a₄]`:
  let α₁ (u : Euc2) : ℝ := Real.smoothTransition ((‖u‖ - a₁) / (a₂ - a₁))
  let α₂ (u : Euc2) : ℝ := Real.smoothTransition ((‖u‖ - a₃) / (a₄ - a₃))
  have hα₁_cd : ContDiffOn ℝ ∞ α₁ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      (((contDiffOn_norm_euc2_ne_zero.mono (by exact fun u hu => norm_pos_iff.mp (hd0.trans hu.1))).sub
        contDiffOn_const).div_const _)
  have hα₂_cd : ContDiffOn ℝ ∞ α₂ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R} :=
    Real.smoothTransition.contDiff.comp_contDiffOn
      (((contDiffOn_norm_euc2_ne_zero.mono (by exact fun u hu => norm_pos_iff.mp (hd0.trans hu.1))).sub
        contDiffOn_const).div_const _)
  let twistMap (q : Euc4) : Euc4 :=
    let uv := euc4ToEuc2Prod q
    euc2ProdToEuc4 (uv.1, P (α₁ uv.1, uv.1) uv.2)
  have htwist_cd : ContDiffOn ℝ ∞ twistMap {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R} := by
    have hp1 : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).1) :=
      contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have hp2 : ContDiff ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2) :=
      contDiff_snd.comp contDiff_euc4ToEuc2Prod
    have hα₁q : ContDiffOn ℝ ∞ (fun q : Euc4 => α₁ (euc4ToEuc2Prod q).1)
        {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R} :=
      hα₁_cd.comp hp1.contDiffOn (fun _ hq => hq)
    have hPq : ContDiffOn ℝ ∞ (fun q : Euc4 => P (α₁ (euc4ToEuc2Prod q).1, (euc4ToEuc2Prod q).1) (euc4ToEuc2Prod q).2)
        {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R} :=
      hP_cd.comp ((hα₁q.prodMk hp1.contDiffOn).prodMk hp2.contDiffOn)
        (fun _ hq => ⟨⟨mem_univ _, hq⟩, mem_univ _⟩)
    exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hp1.contDiffOn.prodMk hPq)
  let H₁ : Euc4 → Euc4 := H ∘ twistMap
  let H₂ : Euc4 → Euc4 := fun q =>
    let t := α₂ (euc4ToEuc2Prod q).1
    (1 - t) • H₁ q + t • q
  -- Find `ε₂ ∈ (0, ε₁]` such that on `W₂ := {a₀ < ‖u‖ < R₂ ∧ ‖w‖ < ε₂}`:
  -- (a) `twistMap '' W₂ ⊆ W_H`, and (b) `H₂ '' W₂ ⊆ U_col`!
  let Ann_open : Set Euc4 := {q : Euc4 | a₀ < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R₂}
  have hAnn_open : IsOpen Ann_open :=
    (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
      (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  have htwist_sub_W : Ann_open ∩ {q | ‖(euc4ToEuc2Prod q).2‖ = 0} ⊆ twistMap ⁻¹' W_H := by
    rintro q ⟨hq, hw0⟩
    have hw : (euc4ToEuc2Prod q).2 = 0 := norm_eq_zero.mp hw0
    change a₀ < ‖(euc4ToEuc2Prod (twistMap q)).1‖ ∧ ‖(euc4ToEuc2Prod (twistMap q)).1‖ < R₂ ∧
      ‖(euc4ToEuc2Prod (twistMap q)).2‖ < ε₁
    simp only [twistMap, euc4ToEuc2Prod_euc2ProdToEuc4, hw, map_zero, norm_zero]
    exact ⟨hq.1, hq.2, hε₁_pos⟩
  let W_tw := Ann_open ∩ twistMap ⁻¹' W_H
  have hWtw_o : IsOpen W_tw :=
    (htwist_cd.continuousOn.mono (by exact fun _ hq => ⟨ha₀_gt.trans hq.1, hq.2.trans hR₂R⟩)).isOpen_inter_preimage
      hAnn_open hWH_o
  have hH₁_cd : ContDiffOn ℝ ∞ H₁ W_tw :=
    hH_cd.comp (htwist_cd.mono (by exact fun _ hq => ⟨ha₀_gt.trans hq.1.1, hq.1.2.trans hR₂R⟩)) (fun _ hq => hq.2)
  have hH₂_cd : ContDiffOn ℝ ∞ H₂ W_tw := by
    have hα₂q : ContDiffOn ℝ ∞ (fun q : Euc4 => α₂ (euc4ToEuc2Prod q).1) W_tw :=
      hα₂_cd.comp (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
        (fun _ hq => ⟨ha₀_gt.trans hq.1.1, hq.1.2.trans hR₂R⟩)
    exact ((contDiffOn_const.sub hα₂q).smul hH₁_cd).add (hα₂q.smul contDiffOn_id)
  -- `W_H₂ := W_tw ∩ H₂ ⁻¹' U_col` is open and contains compact `Ann_sub := {a₁/2+a₀/2 ≤ ‖u‖ ≤ R₃} × {0}`!
  let a₀' := (a₀ + a₁) / 2
  have ha₀'_gt : a₀ < a₀' := by dsimp [a₀']; linarith
  have ha₀'_lt : a₀' < a₁ := by dsimp [a₀']; linarith
  let W_H₂ := W_tw ∩ H₂ ⁻¹' U_col
  have hWH₂_o : IsOpen W_H₂ := hH₂_cd.continuousOn.isOpen_inter_preimage hWtw_o hUcol_o
  let Ann_mid : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | a₀' ≤ ‖u‖ ∧ ‖u‖ ≤ R₃} ×ˢ {(0 : Euc2)})
  have hAnn_mid_cpt : IsCompact Ann_mid :=
    (((isCompact_closedBall (0 : Euc2) R₃).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image
      euc2ProdToEuc4CLM.continuous
  have hH₂_zero (u : Euc2) (h1 : d < ‖u‖) (h2 : ‖u‖ < R) :
      H₂ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    have htw0 : twistMap (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      simp [twistMap]
    dsimp only [H₂, H₁, Function.comp_apply]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, htw0, hH_zero u h1 h2, ← add_smul, sub_add_cancel, one_smul]
  have hAnn_mid_sub : Ann_mid ⊆ W_H₂ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have hu_lo : a₀ < ‖u‖ := ha₀'_gt.trans_le hu.1
    have hu_hi : ‖u‖ < R₂ := hu.2.trans_lt hR₃R₂
    refine ⟨⟨⟨by simpa using hu_lo, by simpa using hu_hi⟩, ?_⟩, ?_⟩
    · exact htwist_sub_W ⟨⟨by simpa using hu_lo, by simpa using hu_hi⟩, by simp⟩
    · change H₂ (euc2ProdToEuc4 (u, 0)) ∈ U_col
      rw [hH₂_zero u (ha₀_gt.trans hu_lo) (hu_hi.trans hR₂R)]
      exact hAnn_sub_U ⟨by simpa using ha₀_gt.trans hu_lo,
        by simpa using hu_hi.trans hR₂R, by simpa using hεcol⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hAnn_mid_cpt.exists_thickening_subset_open hWH₂_o hAnn_mid_sub
  -- Verify `fderiv ℝ H₂ (u, 0)` is bijective for ALL `a₀' < ‖u‖ < R₃`!
  have hH₂_bij0 : ∀ u : Euc2, a₀' < ‖u‖ → ‖u‖ < R₃ →
      Function.Bijective (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) := by
    intro u hu1 hu2
    have hu_d : d < ‖u‖ := ha₀_gt.trans (ha₀'_gt.trans hu1)
    have hu_R : ‖u‖ < R := hu2.trans (hR₃R₂.trans hR₂R)
    have hu_mem : euc2ProdToEuc4 (u, 0) ∈ W_H₂ :=
      hAnn_mid_sub ⟨(u, 0), ⟨⟨hu1.le, hu2.le⟩, rfl⟩, rfl⟩
    have hu_Wtw : euc2ProdToEuc4 (u, 0) ∈ W_tw := hu_mem.1
    have hH_at : DifferentiableAt ℝ H (euc2ProdToEuc4 (u, 0)) :=
      (hH_cd.contDiffAt (hWH_o.mem_nhds ⟨by simpa using ha₀'_gt.trans hu1,
        by simpa using hu2.trans hR₃R₂, by simpa using hε₁_pos⟩)).differentiableAt (by simp)
    have htw_at : DifferentiableAt ℝ twistMap (euc2ProdToEuc4 (u, 0)) :=
      (htwist_cd.contDiffAt (((isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
        (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)).mem_nhds
        ⟨by simpa using hu_d, by simpa using hu_R⟩)).differentiableAt (by simp)
    have hH₁_at : DifferentiableAt ℝ H₁ (euc2ProdToEuc4 (u, 0)) :=
      (hH₁_cd.contDiffAt (hWtw_o.mem_nhds hu_Wtw)).differentiableAt (by simp)
    have hH₂_at : DifferentiableAt ℝ H₂ (euc2ProdToEuc4 (u, 0)) :=
      (hH₂_cd.contDiffAt (hWtw_o.mem_nhds hu_Wtw)).differentiableAt (by simp)
    -- Tangent block of `fderiv ℝ H₂ (u, 0)` is `id` since `H₂ (x, 0) = (x, 0)` near `u`!
    have hH₂_tan : ∀ v : Euc2,
        fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
      intro v
      let incl : Euc2 →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
      have hev : (H₂ ∘ incl) =ᶠ[𝓝 u] incl :=
        Filter.eventually_of_mem
          (((isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu_d, hu_R⟩)
          fun x hx => hH₂_zero x hx.1 hx.2
      have hfd := (hH₂_at.hasFDerivAt.comp u incl.hasFDerivAt).congr_of_eventuallyEq hev.symm
      exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) (hfd.fderiv.symm.trans incl.fderiv)
    -- Compute normal block of `fderiv ℝ H₂ (u, 0)`!
    -- For `w ↦ H₂ (u, w)`: `H₂ (u, w) = (1 - α₂ u) • H (u, P (α₁ u, u) w) + α₂ u • (u, w)`!
    let inr4 : Euc2 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    have hH₂_vert : HasFDerivAt (fun w : Euc2 => H₂ (euc2ProdToEuc4 (u, w)))
        ((fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))).comp inr4) 0 := by
      have hshift : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (u, w)) inr4 0 := by
        have heq : (fun w : Euc2 => euc2ProdToEuc4 (u, w)) =
            fun w => euc2ProdToEuc4 (u, 0) + inr4 w := funext fun w => by
          ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
        rw [heq]
        have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add inr4.hasFDerivAt
        rwa [zero_add] at h0
      exact hH₂_at.hasFDerivAt.comp (0 : Euc2) hshift
    have hH₂_vert_form : HasFDerivAt (fun w : Euc2 => H₂ (euc2ProdToEuc4 (u, w)))
        ((1 - α₂ u) • ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))).comp (inr4.comp (P (α₁ u, u)))) +
          α₂ u • inr4) 0 := by
      have hlin : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) w))
          (inr4.comp (P (α₁ u, u))) 0 := by
        have heq : (fun w : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) w)) =
            fun w => euc2ProdToEuc4 (u, 0) + (inr4.comp (P (α₁ u, u))) w := funext fun w => by
          ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
        rw [heq]
        have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add (inr4.comp (P (α₁ u, u))).hasFDerivAt
        rwa [zero_add] at h0
      have h1 : HasFDerivAt (fun w : Euc2 => H₁ (euc2ProdToEuc4 (u, w)))
          ((fderiv ℝ H (euc2ProdToEuc4 (u, 0))).comp (inr4.comp (P (α₁ u, u)))) 0 := by
        have heq : (fun w : Euc2 => H₁ (euc2ProdToEuc4 (u, w))) =
            H ∘ (fun w : Euc2 => euc2ProdToEuc4 (u, P (α₁ u, u) w)) := by
          funext w; simp [H₁, twistMap]
        rw [heq]
        have h0 : euc2ProdToEuc4 (u, P (α₁ u, u) 0) = euc2ProdToEuc4 (u, 0) := by simp
        have hH_at0 : HasFDerivAt H (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))
            (euc2ProdToEuc4 (u, P (α₁ u, u) 0)) := by rw [h0]; exact hH_at.hasFDerivAt
        exact hH_at0.comp (0 : Euc2) hlin
      have h2 : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (u, w)) inr4 0 := by
        have heq : (fun w : Euc2 => euc2ProdToEuc4 (u, w)) =
            fun w => euc2ProdToEuc4 (u, 0) + inr4 w := funext fun w => by
          ext i; fin_cases i <;> simp [inr4, euc2ProdToEuc4CLE_A8, euc2ProdToEuc4]
        rw [heq]
        have h0 := (hasFDerivAt_const (euc2ProdToEuc4 (u, 0)) (0 : Euc2)).add inr4.hasFDerivAt
        rwa [zero_add] at h0
      have heq : (fun w : Euc2 => H₂ (euc2ProdToEuc4 (u, w))) =
          fun w => (1 - α₂ u) • H₁ (euc2ProdToEuc4 (u, w)) + α₂ u • euc2ProdToEuc4 (u, w) := by
        funext w; simp [H₂]
      rw [heq]
      exact (h1.const_smul (1 - α₂ u)).add (h2.const_smul (α₂ u))
    have hvert_eq := hH₂_vert.unique hH₂_vert_form
    -- Extract normal block of `fderiv ℝ H₂ (u, 0)`:
    have hNB_eq : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
        (1 - α₂ u) • ((normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))).comp (P (α₁ u, u))) +
          α₂ u • ContinuousLinearMap.id ℝ Euc2 := by
      apply ContinuousLinearMap.ext; intro w; ext i
      have hw := congrArg (fun L : Euc2 →L[ℝ] Euc4 => (euc4ToEuc2Prod (L w)).2 i) hvert_eq
      fin_cases i <;>
        simpa [normalBlock4D_A8_apply, inr4, euc2ProdToEuc4CLE_A8, euc4ToEuc2Prod, euc2ProdToEuc4,
          mkEuc2] using hw
    -- Show normal block is invertible in both regions `‖u‖ ≤ a₃` and `a₃ < ‖u‖`!
    have hNB_bij : Function.Bijective (normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0)))) := by
      by_cases hle : ‖u‖ ≤ a₃
      · have hα₂0 : α₂ u = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have hNB_le : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
            (normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))).comp (P (α₁ u, u)) := by
          ext w; simp [hNB_eq, hα₂0]
        rw [hNB_le]
        -- `normalBlock4D_A8 (fderiv ℝ H (u, 0))` is bijective since `H` has bijective `fderiv` and fixes `(·, 0)`!
        have hH_tan : ∀ v : Euc2,
            fderiv ℝ H (euc2ProdToEuc4 (u, 0)) (euc2ProdToEuc4 (v, 0)) = euc2ProdToEuc4 (v, 0) := by
          intro v
          let incl : Euc2 →L[ℝ] Euc4 :=
            euc2ProdToEuc4CLE_A8.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
          have hev : (H ∘ incl) =ᶠ[𝓝 u] incl :=
            Filter.eventually_of_mem
              (((isOpen_lt continuous_const continuous_norm).inter
                (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hu_d, hu_R⟩)
              fun x hx => hH_zero x hx.1 hx.2
          have hfd := (hH_at.hasFDerivAt.comp u incl.hasFDerivAt).congr_of_eventuallyEq hev.symm
          exact congrArg (fun L : Euc2 →L[ℝ] Euc4 => L v) (hfd.fderiv.symm.trans incl.fderiv)
        have hH_bij : Function.Bijective (fderiv ℝ H (euc2ProdToEuc4 (u, 0))) := by
          -- `H = Φ_inv ∘ D.disc.extMap` on `W_H`, and both `Φ_inv` and `D.disc.extMap` have bijective fderiv!
          have hD_bij_u : Function.Bijective (fderiv ℝ (chartAt Euc4 (D.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
              D.disc.extMap) (euc2ProdToEuc4 (u, 0))) := by
            -- Note `‖u‖ ≤ a₃ < 1`, so `(u, 0) ∈ StandardHandle`!
            exact D.bij_fderiv (⟨u, mem_closedBall_zero_iff.mpr (hle.trans (ha₃₄.trans ha₄1).le)⟩,
              ⟨0, mem_closedBall_self zero_le_one⟩)
          let y := D.disc.extMap (euc2ProdToEuc4 (u, 0))
          have hyV : y ∈ V_col := hWH_maps ⟨by simpa using ha₀'_gt.trans hu1,
            by simpa using hu2.trans hR₃R₂, by simpa using hε₁_pos⟩
          let ey := chartAt Euc4 y
          have hey_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y
          have hΦinv_ey_cd : ContDiffAt ℝ ∞ (Φ_inv ∘ ey.symm) (ey y) := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv (ey.symm (ey y)) := by
              rw [ey.left_inv (mem_chart_source Euc4 y)]
              exact hΦinv_cd.contMDiffAt (hVcol_o.mem_nhds hyV)
            have h2 := (contMDiffOn_symm_of_mem_maximalAtlas hey_max).contMDiffAt
              (ey.open_target.mem_nhds (ey.map_source (mem_chart_source Euc4 y)))
            exact contMDiffAt_iff_contDiffAt.mp (h1.comp (ey y) h2)
          have hΦinv_ey_bij : Function.Bijective (fderiv ℝ (Φ_inv ∘ ey.symm) (ey y)) := by
            have hqU : Φ_inv y ∈ U_col := by
              change H (euc2ProdToEuc4 (u, 0)) ∈ U_col
              rw [hH_zero u hu_d hu_R]
              exact hAnn_sub_U ⟨by simpa using hu_d, by simpa using hu_R, by simpa using hεcol⟩
            have hΦcol_eq : Φ_col (Φ_inv y) = y := hΦ_right y hyV
            have hev_id : ((ey ∘ Φ_col) ∘ (Φ_inv ∘ ey.symm)) =ᶠ[𝓝 (ey y)] id := by
              let O := ey.target ∩ ey.symm ⁻¹' (V_col ∩ ey.source)
              have hO : IsOpen O := ey.continuousOn_symm.isOpen_inter_preimage ey.open_target
                (hVcol_o.inter ey.open_source)
              have hmem : ey y ∈ O := ⟨ey.map_source (mem_chart_source Euc4 y), by
                rw [Set.mem_preimage, ey.left_inv (mem_chart_source Euc4 y)]
                exact ⟨hyV, mem_chart_source Euc4 y⟩⟩
              filter_upwards [hO.mem_nhds hmem] with w hw
              change ey (Φ_col (Φ_inv (ey.symm w))) = w
              dsimp only [Φ_col]
              rw [hΦ_right _ hw.2.1, ey.right_inv hw.1]
            have hΦcol_ey_cd : ContDiffAt ℝ ∞ (ey ∘ Φ_col) (Φ_inv y) := by
              have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ey (Φ_col (Φ_inv y)) := by
                rw [hΦcol_eq]; exact contMDiffAt_of_mem_maximalAtlas hey_max (mem_chart_source Euc4 y)
              have h2 := hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds hqU)
              exact contMDiffAt_iff_contDiffAt.mp (h1.comp (Φ_inv y) h2)
            have hΦinv_ey_eq : (Φ_inv ∘ ey.symm) (ey y) = Φ_inv y := by
              change Φ_inv (ey.symm (ey y)) = Φ_inv y
              rw [ey.left_inv (mem_chart_source Euc4 y)]
            have hΦcol_fd : HasFDerivAt (ey ∘ Φ_col) (fderiv ℝ (ey ∘ Φ_col) ((Φ_inv ∘ ey.symm) (ey y)))
                ((Φ_inv ∘ ey.symm) (ey y)) := by
              rw [hΦinv_ey_eq]; exact (hΦcol_ey_cd.differentiableAt (by simp)).hasFDerivAt
            have hcomp := (hΦcol_fd.comp (ey y)
              (hΦinv_ey_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_id.symm
            have hfd := hcomp.fderiv.symm.trans fderiv_id
            have hsurj : Surjective (fderiv ℝ (Φ_inv ∘ ey.symm) (ey y)) := by
              have hinj : Injective (fderiv ℝ (Φ_inv ∘ ey.symm) (ey y)) := fun a b hab => by
                have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
                have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
                simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
                exact ha.symm.trans ((congrArg _ hab).trans hb)
              exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
            exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
          have hev_H : H =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (Φ_inv ∘ ey.symm) ∘ (ey ∘ D.disc.extMap) := by
            filter_upwards [D.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
              (ey.open_source.mem_nhds (mem_chart_source Euc4 y))] with z hz
            change Φ_inv (D.disc.extMap z) = Φ_inv (ey.symm (ey (D.disc.extMap z)))
            rw [ey.left_inv hz]
          have hD_ey_cd : ContDiffAt ℝ ∞ (ey ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)) :=
            contMDiffAt_iff_contDiffAt.mp
              ((contMDiffAt_of_mem_maximalAtlas hey_max (mem_chart_source Euc4 y)).comp _
                D.disc.contMDiff_extMap.contMDiffAt)
          have hchain := ((hΦinv_ey_cd.differentiableAt (by simp)).hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
            (hD_ey_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_H
          rw [hchain.fderiv]
          exact hΦinv_ey_bij.comp hD_bij_u
        have hA_bij : Function.Bijective (normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))) := by
          rw [bijective_iff_det_ne_zero_A8, ← det_blockUpper_euc4_A8 _ hH_tan,
            ← bijective_iff_det_ne_zero_A8]
          exact hH_bij
        exact hA_bij.comp (hP_bij u hu_d hu_R (α₁ u))
      · push Not at hle
        have hα₁1 : α₁ u = 1 := Real.smoothTransition.one_of_one_le
          ((le_div_iff₀ (by linarith)).mpr (by linarith))
        have hNB_gt : normalBlock4D_A8 (fderiv ℝ H₂ (euc2ProdToEuc4 (u, 0))) =
            ContinuousLinearMap.id ℝ Euc2 := by
          have hP1 : (normalBlock4D_A8 (fderiv ℝ H (euc2ProdToEuc4 (u, 0)))).comp (P (1, u)) =
              ContinuousLinearMap.id ℝ Euc2 := hP_one u hu_d hu_R 1 le_rfl
          ext w; rw [hNB_eq, hα₁1, hP1]; simp [sub_smul]
        rw [hNB_gt]
        exact Function.bijective_id
    rw [bijective_iff_det_ne_zero_A8, det_blockUpper_euc4_A8 _ hH₂_tan,
      ← bijective_iff_det_ne_zero_A8]
    exact hNB_bij
  -- Step 2: Glue `D.disc.extMap` (on `‖u‖ < a₁`) and `Φ_col ∘ H₂` (on `a₀' < ‖u‖ < R₃`)!
  let U_glued : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < ε₂}
  have hUglued_o : IsOpen U_glued :=
    (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
      (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
  let F_loc : Euc4 → M := fun q =>
    if ‖(euc4ToEuc2Prod q).1‖ < a₁ then D.disc.extMap q else Φ_col (H₂ q)
  have hmem_WH₂ (q : Euc4) (h1 : a₀' ≤ ‖(euc4ToEuc2Prod q).1‖) (h2 : ‖(euc4ToEuc2Prod q).1‖ ≤ R₃)
      (hw : ‖(euc4ToEuc2Prod q).2‖ < ε₂) : q ∈ W_H₂ := by
    apply hε₂_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod q).1, 0),
      ⟨((euc4ToEuc2Prod q).1, 0), ⟨⟨h1, h2⟩, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, ← euc2ProdToEuc4_euc4ToEuc2Prod q]
    have h := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod q).1 (euc4ToEuc2Prod q).2 (euc4ToEuc2Prod q).1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    exact h.trans_lt hw
  have hOverlap (q : Euc4) (h1 : a₀' ≤ ‖(euc4ToEuc2Prod q).1‖) (h2 : ‖(euc4ToEuc2Prod q).1‖ ≤ a₁)
      (hw : ‖(euc4ToEuc2Prod q).2‖ < ε₂) : Φ_col (H₂ q) = D.disc.extMap q := by
    have hq_WH₂ := hmem_WH₂ q h1 (h2.trans (ha₁₂.trans (ha₂₃.trans (ha₃₄.trans (ha₄1.trans h1R₃)))).le) hw
    have hα₂0 : α₂ (euc4ToEuc2Prod q).1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hα₁0 : α₁ (euc4ToEuc2Prod q).1 = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have htw_id : twistMap q = q := by
      dsimp only [twistMap]
      rw [hα₁0, hP_zero _ (ha₀_gt.trans (ha₀'_gt.trans_le h1))
        (h2.trans_lt (ha₁₂.trans (ha₂₃.trans (ha₃₄.trans (ha₄1.trans (h1R₃.trans (hR₃R₂.trans hR₂R))))))) 0 le_rfl]
      exact euc2ProdToEuc4_euc4ToEuc2Prod q
    have hH₂_eq : H₂ q = H q := by
      change (1 - α₂ (euc4ToEuc2Prod q).1) • H (twistMap q) + α₂ (euc4ToEuc2Prod q).1 • q = H q
      rw [hα₂0, htw_id]
      simp
    rw [hH₂_eq]
    exact hΦ_right _ (hWH_maps (by simpa [htw_id] using hq_WH₂.1.2))
  have hFloc_eq_D (q : Euc4) (h1 : ‖(euc4ToEuc2Prod q).1‖ < a₁) : F_loc q = D.disc.extMap q :=
    ite_eq_left_iff.mpr fun h => (h h1).elim
  have hFloc_eq_col (q : Euc4) (h1 : a₀' < ‖(euc4ToEuc2Prod q).1‖) (h2 : ‖(euc4ToEuc2Prod q).1‖ < R₃)
      (hw : ‖(euc4ToEuc2Prod q).2‖ < ε₂) : F_loc q = Φ_col (H₂ q) := by
    dsimp only [F_loc]
    split_ifs with hlt
    · exact (hOverlap q h1.le hlt.le hw).symm
    · rfl
  have hFloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc U_glued := by
    intro q hq
    by_cases hlt : ‖(euc4ToEuc2Prod q).1‖ < a₁
    · have hev : F_loc =ᶠ[𝓝 q] D.disc.extMap :=
        Filter.eventually_of_mem
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).mem_nhds hlt)
          fun z hz => hFloc_eq_D z hz
      exact (D.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hgt : a₀' < ‖(euc4ToEuc2Prod q).1‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      let Oq := {z : Euc4 | a₀' < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < R₃ ∧
        ‖(euc4ToEuc2Prod z).2‖ < ε₂}
      have hOq : IsOpen Oq :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hev : F_loc =ᶠ[𝓝 q] (Φ_col ∘ H₂) :=
        Filter.eventually_of_mem (hOq.mem_nhds ⟨hgt, hq.1, hq.2⟩)
          fun z hz => hFloc_eq_col z hz.1 hz.2.1 hz.2.2
      have hcd_col : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col ∘ H₂) q :=
        (hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds (hmem_WH₂ q hgt.le hq.1.le hq.2).2)).comp q
          ((hH₂_cd.contDiffAt (hWtw_o.mem_nhds (hmem_WH₂ q hgt.le hq.1.le hq.2).1)).contMDiffAt)
      exact (hcd_col.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hFloc_core (u : Euc2) (hu : u ∈ ClosedD2) :
      F_loc (euc2ProdToEuc4 (u, 0)) = D.disc.extMap (euc2ProdToEuc4 (u, 0)) := by
    by_cases hlt : ‖u‖ < a₁
    · exact hFloc_eq_D _ (by simpa using hlt)
    · have hgt : a₀' < ‖u‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      rw [hFloc_eq_col _ (by simpa using hgt) (by simpa using hu1.trans_lt h1R₃) (by simpa using hε₂_pos),
        hH₂_zero u (ha₀_gt.trans (ha₀'_gt.trans hgt)) (hu1.trans_lt (h1R₃.trans (hR₃R₂.trans hR₂R))),
        hCore_match u (ha₀_gt.trans (ha₀'_gt.trans hgt)) (hu1.trans_lt (h1R₃.trans (hR₃R₂.trans hR₂R)))]
  have hFloc_outer (q : Euc4) (h1 : a₄ ≤ ‖(euc4ToEuc2Prod q).1‖) (h2 : ‖(euc4ToEuc2Prod q).1‖ < R₃)
      (hw : ‖(euc4ToEuc2Prod q).2‖ < ε₂) : F_loc q = Φ_col q := by
    rw [hFloc_eq_col q ((ha₀'_lt.trans (ha₁₂.trans (ha₂₃.trans ha₃₄))).trans_le h1) h2 hw]
    have hα₂1 : α₂ (euc4ToEuc2Prod q).1 = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by linarith)).mpr (by linarith))
    simp only [H₂, hα₂1, sub_self, zero_smul, zero_add, one_smul]
  have hFloc_bij0 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_loc (euc2ProdToEuc4 (u, 0))) ∘ F_loc) (euc2ProdToEuc4 (u, 0))) := by
    intro u hu
    by_cases hlt : ‖u‖ < a₁
    · have hev : F_loc =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] D.disc.extMap :=
        Filter.eventually_of_mem
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).mem_nhds
            (by simpa using hlt)) fun z hz => hFloc_eq_D z hz
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    · have hgt : a₀' < ‖u‖ := ha₀'_lt.trans_le (le_of_not_gt hlt)
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      let Oq := {z : Euc4 | a₀' < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < R₃ ∧
        ‖(euc4ToEuc2Prod z).2‖ < ε₂}
      have hOq : IsOpen Oq :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
            (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
      have hev : F_loc =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] (Φ_col ∘ H₂) :=
        Filter.eventually_of_mem (hOq.mem_nhds ⟨by simpa using hgt, by simpa using hu1.trans_lt h1R₃,
          by simpa using hε₂_pos⟩) fun z hz => hFloc_eq_col z hz.1 hz.2.1 hz.2.2
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      have hq_WH₂ := hmem_WH₂ (euc2ProdToEuc4 (u, 0)) (by simpa using hgt.le)
        (by simpa using hu1.trans h1R₃.le) (by simpa using hε₂_pos)
      have hH₂_diff : DifferentiableAt ℝ H₂ (euc2ProdToEuc4 (u, 0)) :=
        (hH₂_cd.contDiffAt (hWtw_o.mem_nhds hq_WH₂.1)).differentiableAt (by simp)
      have hΦcol_c_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (Φ_col (H₂ (euc2ProdToEuc4 (u, 0)))) ∘ Φ_col)
          (H₂ (euc2ProdToEuc4 (u, 0))) :=
        contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
            (mem_chart_source Euc4 _))).comp _ (hΦcol_cd.contMDiffAt (hUcol_o.mem_nhds hq_WH₂.2)))
      have hchain := (hΦcol_c_cd.differentiableAt (by simp)).hasFDerivAt.comp _ hH₂_diff.hasFDerivAt
      change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ_col (H₂ (euc2ProdToEuc4 (u, 0)))) ∘ Φ_col) ∘ H₂) _)
      rw [hchain.fderiv]
      exact (hΦcol_bij _ hq_WH₂.2).comp (hH₂_bij0 u hgt (hu1.trans_lt h1R₃))
  -- Step 3: Pick a single tiny `ε_tiny ∈ (0, min 1 (min ε₂ ε_col))` giving regularity, room containment,
  -- collar injectivity, and `open_disj_bdy`, then squash normal fibers by `normalSquashMap_ST` + `extendLocalSmoothToGlobal_ST`!
  let K_disk : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKdisk_cpt : IsCompact K_disk :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKdisk_sub_U : K_disk ⊆ U_glued := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact ⟨by simpa using (mem_closedBall_zero_iff.mp hu).trans_lt h1R₃, by simpa using hε₂_pos⟩
  obtain ⟨U_reg, hUreg_o, hKdisk_reg, hUreg_sub, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 hUglued_o hKdisk_sub_U hFloc_cd (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      have hw0 : w = 0 := hw; subst hw0
      exact hFloc_bij0 u hu)
  have hKdisk_Ω : K_disk ⊆ U_reg ∩ F_loc ⁻¹' Ω_open := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    refine ⟨hKdisk_reg ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    change F_loc (euc2ProdToEuc4 (u, 0)) ∈ Ω_open
    rw [hFloc_core u hu, ← discCoreMap4D, discCoreMap4D_eq_core D.disc ⟨u, hu⟩]
    exact hΩ_core (mem_range_self _)
  let O_reg := U_reg ∩ F_loc ⁻¹' Ω_open
  have hOreg_o : IsOpen O_reg :=
    (hFloc_cd.mono hUreg_sub).continuousOn.isOpen_inter_preimage hUreg_o hΩo
  obtain ⟨ε_r, hεr_pos, hεr_sub⟩ := hKdisk_cpt.exists_thickening_subset_open hOreg_o hKdisk_Ω
  -- Separate `D.disc.core '' closedBall 0 a₄` from `D.disc.core '' sphere 0 1`!
  have hIn_cpt : IsCompact (discCoreMap4D D.disc '' Metric.closedBall (0 : Euc2) a₄) :=
    (isCompact_closedBall (0 : Euc2) a₄).image
      (D.disc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
        (continuous_id.prodMk continuous_const)))
  have hBdy_cpt : IsCompact (discCoreMap4D D.disc '' Metric.sphere (0 : Euc2) 1) :=
    (isCompact_sphere (0 : Euc2) 1).image
      (D.disc.contMDiff_extMap.continuous.comp (contDiff_euc2ProdToEuc4.continuous.comp
        (continuous_id.prodMk continuous_const)))
  have hIn_disj_Bdy : Disjoint (discCoreMap4D D.disc '' Metric.closedBall (0 : Euc2) a₄)
      (discCoreMap4D D.disc '' Metric.sphere (0 : Euc2) 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, heq⟩
    have hu1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt ha₄1
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    have huv : u ≠ v := fun h => by rw [h, hv1] at hu1; exact lt_irrefl _ hu1
    linarith [(hD_dp_open u (mem_closedBall_zero_iff.mpr hu1.le) v (Metric.sphere_subset_closedBall hv)
      huv heq.symm).2]
  obtain ⟨η_s, hηs_pos, hηs_sub⟩ :=
    hIn_cpt.exists_thickening_subset_open hBdy_cpt.isClosed.isOpen_compl
      (subset_compl_iff_disjoint_right.mpr hIn_disj_Bdy)
  let O_in := Metric.thickening (η_s / 2) (discCoreMap4D D.disc '' Metric.closedBall (0 : Euc2) a₄)
  let O_bdy := Metric.thickening (η_s / 2) (discCoreMap4D D.disc '' Metric.sphere (0 : Euc2) 1)
  have hO_disj : Disjoint O_in O_bdy := by
    rw [Set.disjoint_left]; intro x h1 h2
    obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp h1
    obtain ⟨b, hb, hxb⟩ := Metric.mem_thickening_iff.mp h2
    have hba : dist b a < η_s := calc
      dist b a ≤ dist b x + dist x a := dist_triangle b x a
      _ = dist x b + dist x a := by rw [dist_comm]
      _ < η_s / 2 + η_s / 2 := add_lt_add hxb hxa
      _ = η_s := add_halves η_s
    exact hηs_sub (Metric.mem_thickening_iff.mpr ⟨a, ha, hba⟩) hb
  let K_in4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) a₄ ×ˢ {(0 : Euc2)})
  let K_bdy4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKin4_cpt : IsCompact K_in4 :=
    ((isCompact_closedBall (0 : Euc2) a₄).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKbdy4_cpt : IsCompact K_bdy4 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKin4_sub : K_in4 ⊆ U_glued ∩ F_loc ⁻¹' O_in := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have huD : u ∈ ClosedD2 := Metric.closedBall_subset_closedBall ha₄1.le hu
    refine ⟨hKdisk_sub_U ⟨(u, 0), ⟨huD, rfl⟩, rfl⟩, ?_⟩
    change F_loc (euc2ProdToEuc4 (u, 0)) ∈ O_in
    rw [hFloc_core u huD]
    exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨u, hu, rfl⟩
  have hKbdy4_sub : K_bdy4 ⊆ U_glued ∩ F_loc ⁻¹' O_bdy := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have huD : u ∈ ClosedD2 := Metric.sphere_subset_closedBall hu
    refine ⟨hKdisk_sub_U ⟨(u, 0), ⟨huD, rfl⟩, rfl⟩, ?_⟩
    change F_loc (euc2ProdToEuc4 (u, 0)) ∈ O_bdy
    rw [hFloc_core u huD]
    exact Metric.self_subset_thickening (half_pos hηs_pos) _ ⟨u, hu, rfl⟩
  obtain ⟨ε_in, hεin_pos, hεin_sub⟩ :=
    hKin4_cpt.exists_thickening_subset_open
      (hFloc_cd.continuousOn.isOpen_inter_preimage hUglued_o Metric.isOpen_thickening) hKin4_sub
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy_sub⟩ :=
    hKbdy4_cpt.exists_thickening_subset_open
      (hFloc_cd.continuousOn.isOpen_inter_preimage hUglued_o Metric.isOpen_thickening) hKbdy4_sub
  -- Pick `ε_tiny ∈ (0, 1]` strictly below `min (min ε₂ ε_col) (min ε_r (min ε_in ε_bdy))`!
  let ε_tiny : ℝ := min 1 ((min (min ε₂ ε_col) (min ε_r (min ε_in ε_bdy))) / 2)
  have hεt_pos : 0 < ε_tiny := lt_min zero_lt_one (half_pos (lt_min (lt_min hε₂_pos hεcol)
    (lt_min hεr_pos (lt_min hεin_pos hεbdy_pos))))
  have hεt_le1 : ε_tiny ≤ 1 := min_le_left _ _
  have hεt_lt_all : ε_tiny < min (min ε₂ ε_col) (min ε_r (min ε_in ε_bdy)) :=
    lt_of_le_of_lt (min_le_right _ _)
      (half_lt_self (lt_min (lt_min hε₂_pos hεcol) (lt_min hεr_pos (lt_min hεin_pos hεbdy_pos))))
  have hεt_lt_ε₂ : ε_tiny < ε₂ := lt_of_lt_of_le hεt_lt_all ((min_le_left _ _).trans (min_le_left _ _))
  have hεt_lt_εcol : ε_tiny < ε_col := lt_of_lt_of_le hεt_lt_all ((min_le_left _ _).trans (min_le_right _ _))
  have hεt_lt_εr : ε_tiny < ε_r := lt_of_lt_of_le hεt_lt_all ((min_le_right _ _).trans (min_le_left _ _))
  have hεt_lt_εin : ε_tiny < ε_in := lt_of_lt_of_le hεt_lt_all ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεt_lt_εbdy : ε_tiny < ε_bdy := lt_of_lt_of_le hεt_lt_all ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Compose `F_loc` with normal squash `w ↦ complexToEuc2CLE_A8 (normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm w))`
  -- which is `id` for `‖w‖ ≤ ε_tiny / 2` and maps `‖w‖ ≤ 1` into `ball 0 ε_tiny`!
  let nsq : Euc4 → Euc4 := fun q =>
    let uv := euc4ToEuc2Prod q
    euc2ProdToEuc4 (uv.1, complexToEuc2CLE_A8 (normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm uv.2)))
  have hnsq_cd : ContDiff ℝ ∞ nsq :=
    contDiff_euc2ProdToEuc4.comp
      ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
        (complexToEuc2CLE_A8.contDiff.comp
          ((normalSquashMap_ST_contDiff hεt_pos).comp
            (complexToEuc2CLE_A8.symm.contDiff.comp (contDiff_snd.comp contDiff_euc4ToEuc2Prod)))))
  have hnsq_bij (q : Euc4) : Function.Bijective (fderiv ℝ nsq q) := by
    let φ : Euc2 → Euc2 := fun w => complexToEuc2CLE_A8 (normalSquashMap_ST ε_tiny (complexToEuc2CLE_A8.symm w))
    have hφ_bij (w : Euc2) : Function.Bijective (fderiv ℝ φ w) := by
      have h1 : DifferentiableAt ℝ (normalSquashMap_ST ε_tiny ∘ complexToEuc2CLE_A8.symm) w :=
        ((normalSquashMap_ST_contDiff hεt_pos).differentiable (by simp) _).comp w
          complexToEuc2CLE_A8.symm.differentiableAt
      have h2 := (complexToEuc2CLE_A8.hasFDerivAt.comp w
        (((normalSquashMap_ST_contDiff hεt_pos).differentiable (by simp) _).hasFDerivAt.comp w
          complexToEuc2CLE_A8.symm.hasFDerivAt)).fderiv
      change Function.Bijective (fderiv ℝ (⇑complexToEuc2CLE_A8 ∘ normalSquashMap_ST ε_tiny ∘ ⇑complexToEuc2CLE_A8.symm) w)
      rw [h2]
      exact complexToEuc2CLE_A8.bijective.comp
        ((normalSquashMap_ST_bijective_fderiv hεt_pos hεt_le1 _).comp complexToEuc2CLE_A8.symm.bijective)
    have hnsq_eq : nsq = (euc2ProdToEuc4CLE_A8 : Euc2 × Euc2 → Euc4) ∘
        (Prod.map id φ) ∘ euc2ProdToEuc4CLE_A8.symm := by
      funext z; rfl
    have hφ_cd : ContDiff ℝ ∞ φ :=
      complexToEuc2CLE_A8.contDiff.comp
        ((normalSquashMap_ST_contDiff hεt_pos).comp complexToEuc2CLE_A8.symm.contDiff)
    have hpm_bij : Function.Bijective (fderiv ℝ (Prod.map (id : Euc2 → Euc2) φ) (euc4ToEuc2Prod q)) := by
      have hpm : HasFDerivAt (Prod.map (id : Euc2 → Euc2) φ)
          ((ContinuousLinearMap.id ℝ Euc2).prodMap (fderiv ℝ φ (euc4ToEuc2Prod q).2)) (euc4ToEuc2Prod q) :=
        HasFDerivAt.prodMap (euc4ToEuc2Prod q) (hasFDerivAt_id (euc4ToEuc2Prod q).1)
          (hφ_cd.differentiable (by simp) _).hasFDerivAt
      rw [hpm.fderiv]
      exact Function.Bijective.prodMap Function.bijective_id (hφ_bij _)
    have hchain := (euc2ProdToEuc4CLE_A8.hasFDerivAt.comp q
      (((contDiff_id.prodMap hφ_cd).differentiable (by simp) _).hasFDerivAt.comp q
        euc2ProdToEuc4CLE_A8.symm.hasFDerivAt)).fderiv
    rw [hnsq_eq, hchain]
    exact euc2ProdToEuc4CLE_A8.bijective.comp (hpm_bij.comp euc2ProdToEuc4CLE_A8.symm.bijective)
  have hnsq_norm (q : Euc4) (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ 1) :
      ‖(euc4ToEuc2Prod (nsq q)).2‖ < ε_tiny := by
    simp only [nsq, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm,
      normalSquashMap_ST_norm hεt_pos hεt_le1]
    exact normalSquash_ST_lt_of_le_one hεt_pos hεt_le1 (by rwa [complexToEuc2CLE_A8_symm_norm])
  have hnsq_eq_id (q : Euc4) (hw : ‖(euc4ToEuc2Prod q).2‖ ≤ ε_tiny / 2) : nsq q = q := by
    simp only [nsq]
    rw [normalSquashMap_ST_eq_id hεt_pos (by rwa [complexToEuc2CLE_A8_symm_norm]),
      complexToEuc2CLE_A8.apply_symm_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod q
  -- Extend `F_loc ∘ nsq` from `{‖u‖ < R₃, ‖w‖ < 3/2}` (Wait: `normalSquash_ST` maps `‖w‖ ≤ 2` into `< 2 * ε_tiny`!
  -- Let's use `b = R₃` and `d = 3/2`, ensuring `2 * ε_tiny < ε₂`! Wait: check `normalSquash_ST_lt_two_mul_of_le_two`!)
  -- Even simpler: let `ε_t2 := ε_tiny / 2`, so `2 * ε_t2 = ε_tiny < min ...`, OR just pick `c_rad = 1, d_rad = 3/2` with `normalSquashMap_ST (ε_tiny / 2)`!
  -- Actually `normalSquash_ST_lt_two_mul_of_le_two` gives `< 2 * R_w` for `r ≤ 2`, so with `R_w := ε_tiny / 2` we get `< ε_tiny` for ALL `‖w‖ ≤ 2`!
  -- Let's check: with `ε_tiny` above, we ALREADY halved once in `ε_tiny`, so `2 * ε_tiny ≤ min (min ε₂ ε_col) ...`, Wait: `ε_tiny ≤ min(...) / 2`, so for `‖w‖ < 2`, `normalSquash_ST ε_tiny ‖w‖ < 2 * ε_tiny` might equal `min(...)` — strictly `<` holds because `normalSquash_ST_lt_two_mul_of_le_two` is STRICT `< 2 * R_w`!!
  have hnsq_lt_two (q : Euc4) (hw : ‖(euc4ToEuc2Prod q).2‖ < 3 / 2) :
      ‖(euc4ToEuc2Prod (nsq q)).2‖ < ε₂ := by
    simp only [nsq, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm,
      normalSquashMap_ST_norm hεt_pos hεt_le1]
    have hlt := normalSquash_ST_lt_two_mul_of_le_two hεt_pos hεt_le1
      (r := ‖complexToEuc2CLE_A8.symm (euc4ToEuc2Prod q).2‖)
      (by rw [complexToEuc2CLE_A8_symm_norm]; linarith)
    have hle : 2 * ε_tiny ≤ ε₂ := by
      have h1 : ε_tiny ≤ min (min ε₂ ε_col) (min ε_r (min ε_in ε_bdy)) / 2 := min_le_right _ _
      have h2 : min (min ε₂ ε_col) (min ε_r (min ε_in ε_bdy)) ≤ ε₂ :=
        (min_le_left _ _).trans (min_le_left _ _)
      linarith
    exact hlt.trans_le hle
  let U_ext : Set Euc4 := {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < R₃ ∧ ‖(euc4ToEuc2Prod q).2‖ < 3 / 2}
  have hUext_maps : MapsTo nsq U_ext U_glued := fun q hq =>
    ⟨by simpa [nsq] using hq.1, hnsq_lt_two q hq.2⟩
  have hFnsq_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F_loc ∘ nsq) U_ext :=
    hFloc_cd.comp hnsq_cd.contMDiff.contMDiffOn hUext_maps
  let R_mid := (1 + R₃) / 2
  have h1Rmid : 1 < R_mid := by dsimp [R_mid]; linarith
  have hRmidR₃ : R_mid < R₃ := by dsimp [R_mid]; linarith
  -- Extend `F_loc ∘ nsq` with `c = 5/4, d = 3/2` so `StandardHandle` (`‖u‖ ≤ 1, ‖w‖ ≤ 1`)
  -- lies strictly in the interior of `{‖u‖ ≤ R_mid, ‖w‖ ≤ 5/4}`.
  obtain ⟨F_g, hFg_cd, hFg_eq⟩ := extendLocalSmoothToGlobal_ST
    (show (0 : ℝ) < R_mid by linarith) hRmidR₃ (by norm_num : (0 : ℝ) < 5 / 4) (by norm_num : (5 / 4 : ℝ) < 3 / 2)
    (Subset.refl U_ext) hFnsq_cd
  have hFg_ev (q : Euc4) (h1 : ‖(euc4ToEuc2Prod q).1‖ < R_mid) (h2 : ‖(euc4ToEuc2Prod q).2‖ < 5 / 4) :
      F_g =ᶠ[𝓝 q] F_loc ∘ nsq := by
    let O := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < R_mid ∧ ‖(euc4ToEuc2Prod z).2‖ < 5 / 4}
    have hO : IsOpen O :=
      (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨h1, h2⟩) fun z hz => hFg_eq z hz.1.le hz.2.le
  have hnsq_mem_Oreg (p : StandardHandle) : nsq (handleToEuc4 p) ∈ O_reg := by
    apply hεr_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2 p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at h
    have heq : nsq (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2) := by
      simp [nsq, handleToEuc4]
    rw [heq]
    exact h.trans_lt ((hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_εr)
  have hFg_Ω : F_g '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ Ω_open := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    rw [hFg_eq (handleToEuc4 p)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans h1Rmid.le)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))]
    exact (hnsq_mem_Oreg p).2
  have hFg_disjK : Disjoint (F_g '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K :=
    hΩ_disjK.mono_left hFg_Ω
  have hFg_bij (p : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_g (handleToEuc4 p)) ∘ F_g) (handleToEuc4 p)) := by
    have hev := hFg_ev (handleToEuc4 p)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans_lt h1Rmid)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.2.2).trans_lt (by norm_num))
    rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
    have hreg := hUreg_bij (nsq (handleToEuc4 p)) (hnsq_mem_Oreg p).1
    have hFl_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (F_loc (nsq (handleToEuc4 p))) ∘ F_loc)
        (nsq (handleToEuc4 p)) :=
      contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ (hFloc_cd.contMDiffAt (hUglued_o.mem_nhds (hUreg_sub (hnsq_mem_Oreg p).1))))
    have hchain := (hFl_cd.differentiableAt (by simp)).hasFDerivAt.comp (handleToEuc4 p)
      (hnsq_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_loc (nsq (handleToEuc4 p))) ∘ F_loc) ∘ nsq) (handleToEuc4 p))
    rw [hchain.fderiv]
    exact hreg.comp (hnsq_bij (handleToEuc4 p))
  -- Injectivity of `nsq` on all of `Euc4` (since `normalSquashMap_ST` is injective):
  have hnsq_inj : Injective nsq := fun q₁ q₂ hEq => by
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
    have h2 := congrArg (fun z => (euc4ToEuc2Prod z).2) hEq
    simp only [nsq, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have h2' := complexToEuc2CLE_A8.symm.injective
      (normalSquashMap_ST_injective hεt_pos hεt_le1 (complexToEuc2CLE_A8.injective h2))
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod q₁, ← euc2ProdToEuc4_euc4ToEuc2Prod q₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')
  have hFg_outer_eq (p : StandardHandle) (ha4 : a₄ ≤ ‖(p.1 : Euc2)‖) :
      F_g (handleToEuc4 p) = Φ_col (nsq (handleToEuc4 p)) := by
    rw [hFg_eq (handleToEuc4 p)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans h1Rmid.le)
      (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))]
    exact hFloc_outer (nsq (handleToEuc4 p))
      (by simpa [nsq, handleToEuc4] using ha4)
      (by simpa [nsq, handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans_lt h1R₃)
      ((hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_ε₂)
  have hnsq_in_Ucol (p : StandardHandle) (ha4 : a₄ ≤ ‖(p.1 : Euc2)‖) :
      nsq (handleToEuc4 p) ∈ U_col :=
    hAnn_sub_U ⟨by simpa [nsq, handleToEuc4] using (ha₀_gt.trans (ha₀₁.trans (ha₁₂.trans (ha₂₃.trans ha₃₄)))).trans_le ha4,
      by simpa [nsq, handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans_lt hR1,
      (hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_εcol⟩
  have hFg_bdy_inj : Injective (fun p : attachingRegion => F_g (handleToEuc4 p.1)) := by
    intro p q hEq
    dsimp only at hEq
    have hp4 : a₄ ≤ ‖(p.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact ha₄1.le
    have hq4 : a₄ ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; exact ha₄1.le
    rw [hFg_outer_eq p.1 hp4, hFg_outer_eq q.1 hq4] at hEq
    have hinv := congrArg Φ_inv hEq
    rw [hΦ_left _ (hnsq_in_Ucol p.1 hp4), hΦ_left _ (hnsq_in_Ucol q.1 hq4)] at hinv
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hnsq_inj hinv))
  have hAtt_cpt : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b' : FramedDiskBoundary M K :=
    { map := fun p => F_g (handleToEuc4 p.1)
      isEmbedding := ((hFg_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hFg_bdy_inj).isEmbedding
      disjoint_obstacle := hFg_disjK.mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc' : CInfFramedDisc b' :=
    cinfFramedDisc_of_global_smooth_l4 b' F_g hFg_cd (fun _ => rfl) hFg_disjK hFg_bij
  have hOpen_disj : Disjoint (disc'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b'.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : F_g (handleToEuc4 p) = F_g (handleToEuc4 q.1) := hq.symm
    by_cases hp4 : ‖(p.1 : Euc2)‖ ≤ a₄
    · have hp_in : F_g (handleToEuc4 p) ∈ O_in := by
        rw [hFg_eq (handleToEuc4 p)
          (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.1.2).trans h1Rmid.le)
          (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))]
        refine (hεin_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hp4, rfl⟩, rfl⟩, ?_⟩)).2
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le p.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2 p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h
        have heq : nsq (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 p))).2) := by
          simp [nsq, handleToEuc4]
        rw [heq]
        exact h.trans_lt ((hnsq_norm (handleToEuc4 p) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).trans hεt_lt_εin)
      have hq_bdy : F_g (handleToEuc4 q.1) ∈ O_bdy := by
        rw [hFg_eq (handleToEuc4 q.1)
          (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp q.1.1.2).trans h1Rmid.le)
          (by simpa [handleToEuc4] using (mem_closedBall_zero_iff.mp q.1.2.2).trans (by norm_num))]
        refine (hεbdy_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1.1, 0),
          ⟨(q.1.1.1, 0), ⟨q.2, rfl⟩, rfl⟩, ?_⟩)).2
        rw [dist_eq_norm]
        have h := norm_euc2ProdToEuc4_sub_le q.1.1.1 (euc4ToEuc2Prod (nsq (handleToEuc4 q.1))).2 q.1.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero] at h
        have heq : nsq (handleToEuc4 q.1) = euc2ProdToEuc4 (q.1.1.1, (euc4ToEuc2Prod (nsq (handleToEuc4 q.1))).2) := by
          simp [nsq, handleToEuc4]
        rw [heq]
        exact h.trans_lt ((hnsq_norm (handleToEuc4 q.1) (by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2.2)).trans hεt_lt_εbdy)
      exact disjoint_left.mp hO_disj hp_in (hEq ▸ hq_bdy)
    · have hp4' : a₄ ≤ ‖(p.1 : Euc2)‖ := le_of_not_ge hp4
      have hq4' : a₄ ≤ ‖(q.1.1 : Euc2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; exact ha₄1.le
      rw [hFg_outer_eq p hp4', hFg_outer_eq q.1 hq4'] at hEq
      have hinv := congrArg Φ_inv hEq
      rw [hΦ_left _ (hnsq_in_Ucol p hp4'), hΦ_left _ (hnsq_in_Ucol q.1 hq4')] at hinv
      have hpq := isEmbedding_handleToEuc4.injective (hnsq_inj hinv)
      have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have heq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
      rw [hpq, heq1] at hlt
      exact lt_irrefl _ hlt
  let D' : SmoothCap4D b' := ⟨disc', hFg_bij, hOpen_disj⟩
  refine ⟨b', D', ?_, ?_, ?_⟩
  · -- Exact collar germ `(ψ ∘ g.chart) =ᶠ[𝓝ˢ attachingCircle] (D'.disc.extMap ∘ complexTwoToEuc4CLE_A8)`!
    let O_att : Set complexTwoSpace :=
      {p : complexTwoSpace | a₄ < ‖p.1‖ ∧ ‖p.1‖ < R_mid ∧ ‖p.2‖ < ε_tiny / 2}
    have hOatt_o : IsOpen O_att :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
    have hatt_sub : attachingCircle ⊆ O_att := fun p hp => by
      rw [attachingCircle_iff] at hp
      exact ⟨by rw [hp.1]; exact ha₄1, by rw [hp.1]; exact h1Rmid,
        by rw [hp.2, norm_zero]; exact half_pos hεt_pos⟩
    refine Filter.eventually_of_mem (hOatt_o.mem_nhdsSet.mpr hatt_sub) fun p hp => ?_
    change ψ (g.chart p) = F_g (complexTwoToEuc4CLE_A8 p)
    have hp1_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ = ‖p.1‖ := by
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8_norm]
    have hp2_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).2‖ = ‖p.2‖ := by
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8_norm]
    rw [hFg_eq (complexTwoToEuc4CLE_A8 p) (by rw [hp1_n]; exact hp.2.1.le)
      (by rw [hp2_n]; linarith [hp.2.2, hεt_le1])]
    change ψ (g.chart p) = F_loc (nsq (complexTwoToEuc4CLE_A8 p))
    rw [hnsq_eq_id (complexTwoToEuc4CLE_A8 p) (by rw [hp2_n]; exact hp.2.2.le),
      hFloc_outer (complexTwoToEuc4CLE_A8 p) (by rw [hp1_n]; exact hp.1.le)
        (by rw [hp1_n]; exact hp.2.1.trans hRmidR₃) (by rw [hp2_n]; linarith [hp.2.2, hεt_lt_ε₂])]
    simp [Φ_col]
  · -- Core identically unchanged on `ClosedD2`!
    intro u hu
    change F_g (euc2ProdToEuc4 (u, 0)) = D.disc.extMap (euc2ProdToEuc4 (u, 0))
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    rw [hFg_eq (euc2ProdToEuc4 (u, 0)) (by simpa using hu1.trans h1Rmid.le) (by norm_num)]
    change F_loc (nsq (euc2ProdToEuc4 (u, 0))) = _
    rw [hnsq_eq_id _ (by simp; linarith [hεt_pos]), hFloc_core u hu]
  · -- Full framing stays inside `Ω_open`!
    rintro _ ⟨p, rfl⟩
    exact hFg_Ω ⟨handleToEuc4 p, ⟨p, mem_univ _, rfl⟩, rfl⟩

#print axioms l4BoundaryUnit_A8
#print axioms continuous_l4BoundaryUnit_A8
#print axioms l4Disk_terminalBoundary_pairwise_disjoint_of_last
#print axioms l4Disk_terminalBoundary_pairwise_disjoint
#print axioms l4Disk_controlledFills_A8_of_threeLevel
#print axioms l4Disk_relative_generic_core_with_targets
#print axioms l4Disk_actual_relative_cores_A8_of_threeLevel
#print axioms l4Disk_smoothCap_of_relative_core
#print axioms l4Disk_joint_tripleFree_caps_of_threeLevel
#print axioms l4Disk_collar_blend_of_nullTransition

end Poincare4DModern.Core
