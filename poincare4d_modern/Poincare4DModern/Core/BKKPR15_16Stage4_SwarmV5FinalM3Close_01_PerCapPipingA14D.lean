import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_06B_M3GlobalVoronoiArcsA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04B2_CapPipingAndClearance4D

/-!
# AGY #72 — Frontier #2 M3 Closer Part 01: Per-Cap Voronoi-Separated Piping on Amendment A1 (`SwarmV5FinalM3Close_01_PerCapPipingA14D`)

Direct Amendment **A1** port of `#68`'s compiled `SwarmV5FinalM3_04B2_CapPipingAndClearance4D` onto
`m2 : SwarmV5FinalM2_A1 fb pre` and `A1_06B`'s `SwarmV5FinalM3GlobalArcPlan_A1`, reusing
`swarmV5FinalM3_confined_pipe_step`, `swarmV5Seal_central_thin_avoid_closed`, `swarmV5FinalCapBdy`,
and `swarmV5FinalUDisc` verbatim from compiled `.olean`s.

Exports:
- `SwarmV5FinalM3CapDodge_A1` (+ `.ofRadii`, `.maps_closedD2`, `.norm_lt_half_iff`)
- `swarmV5FinalM3HitsOnU_A1`, `swarmV5FinalM3HitUToW'_A1`
- `SwarmV5FinalM3SingleCapData_A1`
- `swarmV5FinalM3Close_pipe_single_cap_A1`
- `swarmV5FinalM3Close_piped_caps_family_A1`
- `swarmV5FinalM3Close_weakenCapA_A1`, `swarmV5FinalM3Close_weakenCapB_A1`
- `swarmV5FinalM3Close_build_thinned28_of_transverse` (discharging ALL 15 non-transversality fields
  of `SwarmV5FinalM3Thinned28_A1`, including `cap_whitney_clear`, `D_cap_outer_eq`,
  `D_cap_inner_sub`, `D_cap_inner_core_sub`, and all `pipeSet_*` clearances!)

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section PerCapPipingA1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Inner-`ball 0 (1/2)` smooth segment-dodging diffeomorphisms plus per-hit excision radius caps
`ρ_cap_max` and inner-cap scale caps `ρ_loc_max` on Amendment **A1**. -/
structure SwarmV5FinalM3CapDodge_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  ψ : fb.B.S3.S.κ → Bool → (Euc 2 ≃ₜ Euc 2)
  ψ_cd : ∀ k b, ContDiff ℝ ∞ (ψ k b) ∧ ContDiff ℝ ∞ (ψ k b).symm
  ψ_fix_outer : ∀ k b (u : Euc 2), (1 / 2 : ℝ) ≤ ‖u‖ → ψ k b u = u ∧ (ψ k b).symm u = u
  ρ_cap_max : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ
  ρ_cap_max_pos : ∀ k b x, 0 < ρ_cap_max k b x
  ρ_loc_max : fb.B.S3.S.κ → ℝ
  ρ_loc_max_pos : ∀ l, 0 < ρ_loc_max l

/-- Identity dodge data with caller-supplied `ρ_cap_max` and `ρ_loc_max` on Amendment **A1**. -/
def SwarmV5FinalM3CapDodge_A1.ofRadii
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) (m2 : SwarmV5FinalM2_A1 fb pre)
    (ρ_cap : fb.B.S3.S.κ → Bool → ClosedD2 → ℝ) (hρc : ∀ k b x, 0 < ρ_cap k b x)
    (ρ_loc : fb.B.S3.S.κ → ℝ) (hρl : ∀ l, 0 < ρ_loc l) :
    SwarmV5FinalM3CapDodge_A1 fb pre m2 :=
  ⟨fun _ _ => Homeomorph.refl _, fun _ _ => ⟨contDiff_id, contDiff_id⟩,
   fun _ _ _ _ => ⟨rfl, rfl⟩, ρ_cap, hρc, ρ_loc, hρl⟩

lemma SwarmV5FinalM3CapDodge_A1.maps_closedD2
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (u : ClosedD2) : dodge.ψ k b u.1 ∈ ClosedD2 := by
  rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
  have hb := (dodge.ψ_fix_outer k b (dodge.ψ k b u.1) (by linarith)).2
  rw [(dodge.ψ k b).symm_apply_apply] at hb
  have hu := norm_le_one_of_closedD2 u; rw [hb] at hu; linarith

lemma SwarmV5FinalM3CapDodge_A1.norm_lt_half_iff
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) (u : Euc 2) : ‖dodge.ψ k b u‖ < 1 / 2 ↔ ‖u‖ < 1 / 2 := by
  constructor
  · intro hlt; by_contra hge; push Not at hge; rw [(dodge.ψ_fix_outer k b u hge).1] at hlt; linarith
  · intro hlt; by_contra hge; push Not at hge
    have hb := (dodge.ψ_fix_outer k b (dodge.ψ k b u) hge).2
    rw [(dodge.ψ k b).symm_apply_apply] at hb; rw [hb] at hlt; linarith

/-- Finite set of all transverse hits on a fixed meridian cap `(k, b)` (Amendment **A1**). -/
def swarmV5FinalM3HitsOnU_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    Set (fb.B.S3.S.κ × (ClosedD2 × ClosedD2)) :=
  {h | swarmV5FinalUCore fb k b h.2.1 = (m2.W' h.1).core h.2.2}

/-- Reindex a hit on cap `(k, b)` as a hit on Whitney disc `m2.W' h.1.1` (Amendment **A1**). -/
abbrev swarmV5FinalM3HitUToW'_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {k : fb.B.S3.S.κ} {b : Bool}
    (h : swarmV5FinalM3HitsOnU_A1 m2 k b) : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1 :=
  ⟨((k, b), h.1.2), h.2⟩

/-- Rich 3-zone output for a SINGLE piped & centrally-thinned meridian cap `(k, b)` on **A1**. -/
structure SwarmV5FinalM3SingleCapData_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) where
  D_cap : CInfFramedDisc (swarmV5FinalCapBdy fb k b)
  bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (D_cap.extMap (handleToEuc4 p)) ∘ D_cap.extMap) (handleToEuc4 p))
  ρ_exc : swarmV5FinalM3HitsOnU_A1 m2 k b → ℝ
  c_cap : swarmV5FinalM3HitsOnU_A1 m2 k b → ℝ
  ρ_pos : ∀ h, 0 < ρ_exc h
  ρ_lt_max : ∀ h, ρ_exc h < dodge.ρ_cap_max k b h.1.2.1
  c_pos : ∀ h, 0 < c_cap h
  c_small : ∀ h, 2 / (c_cap h * ρ_exc h) < dodge.ρ_loc_max h.1.1
  in_half : ∀ h, Metric.closedBall ((dodge.ψ k b).symm h.1.2.1.1) (ρ_exc h) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  pw : Pairwise (fun h₁ h₂ : swarmV5FinalM3HitsOnU_A1 m2 k b =>
    Disjoint (Metric.closedBall ((dodge.ψ k b).symm h₁.1.2.1.1) (ρ_exc h₁))
             (Metric.closedBall ((dodge.ψ k b).symm h₂.1.2.1.1) (ρ_exc h₂)))
  flip_b : swarmV5FinalM3HitsOnU_A1 m2 k b → Bool
  imgBall : swarmV5FinalM3HitsOnU_A1 m2 k b → Set M
  imgBall_sub_V : ∀ h, imgBall h ⊆ plan.V_open h.1.1 (swarmV5FinalM3HitUToW'_A1 h)
  imgBall_sub_W' : ∀ h, imgBall h ⊆ Set.range (m2.W' h.1.1).framing
  imgBall_avoid_bodyPunc : ∀ h m, Disjoint (imgBall h)
    ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  imgBall_avoid_collar : ∀ h m, Disjoint (imgBall h) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  imgBall_avoid_outer_meridian : ∀ h m c, Disjoint (imgBall h)
    (fb.B.S3.pkg.rawMeridianFraming m c '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖})
  imgBall_avoid_foreign_W' : ∀ h m, m ≠ h.1.1 → Disjoint (imgBall h) (Set.range (m2.W' m).core)
  imgBall_avoid_foreign_sym : ∀ h m, m ≠ h.1.1 → Disjoint (imgBall h) (Set.range (m2.sym m).sphere.framing)
  imgBall_avoid_other_g : ∀ h (h' : swarmV5FinalM3HitsOnW'_A1 m2 h.1.1),
    h' ≠ swarmV5FinalM3HitUToW'_A1 h → Disjoint (imgBall h) (Set.range (plan.gSphere h.1.1 h').core)
  imgBall_avoid_other_U : ∀ h k' b', (k', b') ≠ (k, b) →
    Disjoint (imgBall h) (Set.range (swarmV5FinalUCore fb k' b'))
  outer_eq : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ →
    D_cap.framing p = (swarmV5FinalUDisc fb k b).framing p
  inner_sub : ∀ p : StandardHandle, ‖p.1.1‖ < 1 / 2 →
    D_cap.framing p ∈
      ((swarmV5FinalUDisc fb k b).framing '' {q : StandardHandle | ‖q.1.1‖ < 1 / 2}) ∪
      (⋃ h, imgBall h) ∪ (⋃ h : swarmV5FinalM3HitsOnU_A1 m2 k b, Set.range (m2.sym h.1.1).sphere.framing)
  whitney_clear : Disjoint (Set.range D_cap.framing) (⋃ l, Set.range (m2.W' l).core)
  core_outer : ∀ x : ClosedD2, (∀ h, ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
    D_cap.core x = swarmV5FinalUCore fb k b ⟨dodge.ψ k b x.1, dodge.maps_closedD2 k b x⟩
  coreMap_outer_ev : ∀ x : ClosedD2, ‖x.1‖ < 1 →
    (∀ h, ρ_exc h < ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖) →
    discCoreMap4D D_cap =ᶠ[𝓝 x.1] fun z => discCoreMap4D (swarmV5FinalUDisc fb k b) (dodge.ψ k b z)
  core_tube_mem : ∀ h (x : ClosedD2),
    1 / 2 * ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h → D_cap.core x ∈ imgBall h
  core_tube_inj : ∀ h, Set.InjOn D_cap.core
    {x : ClosedD2 | 1 / 2 * ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ∧
      ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h}
  core_tube_disj_own_outer : ∀ h (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_exc h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h →
    (∀ h', ρ_exc h' ≤ ‖x₂.1 - (dodge.ψ k b).symm h'.1.2.1.1‖) → D_cap.core x₁ ≠ D_cap.core x₂
  core_tube_disj_own_inner : ∀ h (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_exc h ≤ ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < ρ_exc h →
    ‖x₂.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc h → D_cap.core x₁ ≠ D_cap.core x₂
  core_inner : ∀ h (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ ≤ 1 / 2 * ρ_exc h →
    D_cap.core x = (m2.sym h.1.1).sphere.parallelPushoff
      (plan.vOff h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
      (swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) (flip_b h)
        (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
          (c_cap h • (x.1 - (dodge.ψ k b).symm h.1.2.1.1))))
  coreMap_inner_ev : ∀ h (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖ < 1 / 2 * ρ_exc h →
    discCoreMap4D D_cap =ᶠ[𝓝 x.1] fun z : Euc 2 =>
      (m2.sym h.1.1).sphere.extMap
        ((swarmW12SphereFlipHomeo (plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h)) (flip_b h)
          (swarmW10StereoAtInv (plan.u_g h.1.1 (swarmV5FinalM3HitUToW'_A1 h))
            (c_cap h • (z - (dodge.ψ k b).symm h.1.2.1.1)))).1,
         (plan.vOff h.1.1 (swarmV5FinalM3HitUToW'_A1 h)).1)

/-- Compact obstacle bundle for piping cap `(k, b)` at hit `h : swarmV5FinalM3HitsOnU_A1 m2 k b`. -/
private lemma swarmV5FinalM3Close_exists_C_avoid_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (k : fb.B.S3.S.κ) (b : Bool) (h : swarmV5FinalM3HitsOnU_A1 m2 k b) :
    let l := h.1.1
    let hW := swarmV5FinalM3HitUToW'_A1 h
    ∃ C_avoid : Set M, IsCompact C_avoid ∧
      Disjoint (discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2)) C_avoid ∧
      (∀ B ⊆ Set.range (m2.W' l).framing, Disjoint B C_avoid →
        (∀ m, Disjoint B ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
          Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)) ∧
        (∀ m, Disjoint B (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
        (∀ m c, Disjoint B (fb.B.S3.pkg.rawMeridianFraming m c ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖})) ∧
        (∀ m, m ≠ l → Disjoint B (Set.range (m2.W' m).core)) ∧
        (∀ m, m ≠ l → Disjoint B (Set.range (m2.sym m).sphere.framing)) ∧
        (∀ h' : swarmV5FinalM3HitsOnW'_A1 m2 l, h' ≠ hW →
          Disjoint B (Set.range (plan.gSphere l h').core)) ∧
        (∀ k' b', (k', b') ≠ (k, b) → Disjoint B (Set.range (swarmV5FinalUCore fb k' b')))) := by
  classical
  intro l hW
  let S_bp : Set M := ⋃ m, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing
  let S_col : Set M := ⋃ m, Set.range (fb.B.S3.S.outerCollar m).collarMap
  let S_om : Set M := ⋃ m, (fb.B.S3.pkg.rawMeridianFraming m false ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖}) ∪
    (fb.B.S3.pkg.rawMeridianFraming m true '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖})
  let S_fW : Set M := ⋃ m : {m // m ≠ l}, Set.range (m2.W' m.1).core
  let S_fS : Set M := ⋃ m : {m // m ≠ l}, Set.range (m2.sym m.1).sphere.framing
  let S_og : Set M := ⋃ h' : {h' : swarmV5FinalM3HitsOnW'_A1 m2 l // h' ≠ hW},
    Set.range (plan.gSphere l h'.1).core
  let S_oU : Set M := ⋃ k' : fb.B.S3.S.κ,
    (if (k', false) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' false) else ∅) ∪
    (if (k', true) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' true) else ∅)
  have hS_bp : IsClosed S_bp :=
    (fb.B.S3.pkg.CC.locally_finite.subset fb.B.S3.pkg.body_and_puncture_subset_imgBall).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hS_col : IsClosed S_col :=
    fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hS_om : IsClosed S_om := by
    have hlf : LocallyFinite fun m =>
        (fb.B.S3.pkg.rawMeridianFraming m false '' {p | (1 / 2 : ℝ) ≤ ‖p.1.1‖}) ∪
          (fb.B.S3.pkg.rawMeridianFraming m true '' {p | (1 / 2 : ℝ) ≤ ‖p.1.1‖}) :=
      fb.B.S3.pkg.CC.locally_finite.subset fun m => Set.union_subset
        ((Set.image_subset_range _ _).trans (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall m false))
        ((Set.image_subset_range _ _).trans (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall m true))
    have hc : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact hlf.isClosed_iUnion fun m =>
      ((hc.image (fb.B.S3.pkg.rawMeridianFraming m false).continuous).union
       (hc.image (fb.B.S3.pkg.rawMeridianFraming m true).continuous)).isClosed
  have hS_fW : IsClosed S_fW :=
    ((m2.hW'_lf.comp_injective Subtype.val_injective).subset fun m => (m2.W' m.1).range_core_subset).isClosed_iUnion
      fun m => (isCompact_range (m2.W' m.1).core.continuous).isClosed
  have hS_fS : IsClosed S_fS :=
    ((swarmV5FinalM3_A1_sym_lf m2).comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (m2.sym m.1).sphere.framing.continuous).isClosed
  have hS_og : IsClosed S_og := by
    let _ : Fintype (swarmV5FinalM3HitsOnW'_A1 m2 l) := (swarmV5FinalM3_A1_hits_on_W'_finite m2 l).fintype
    exact isClosed_iUnion_of_finite fun h' => (isCompact_range (plan.gSphere l h'.1).core.continuous).isClosed
  have hS_oU : IsClosed S_oU := by
    have hlf : LocallyFinite fun k' =>
        (if (k', false) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' false) else ∅) ∪
          (if (k', true) ≠ (k, b) then Set.range (swarmV5FinalUCore fb k' true) else ∅) :=
      fb.U.transverse_lf.subset fun k' => Set.union_subset
        (by split_ifs
            · exact (fb.U.meridianA_tubed k').range_core_subset.trans (Set.subset_union_right.trans Set.subset_union_left)
            · exact Set.empty_subset _)
        (by split_ifs
            · exact (fb.U.meridianB_tubed k').range_core_subset.trans Set.subset_union_right
            · exact Set.empty_subset _)
    exact hlf.isClosed_iUnion fun k' => IsClosed.union
      (by split_ifs
          · exact (isCompact_range (swarmV5FinalUCore fb k' false).continuous).isClosed
          · exact isClosed_empty)
      (by split_ifs
          · exact (isCompact_range (swarmV5FinalUCore fb k' true).continuous).isClosed
          · exact isClosed_empty)
  let S_all : Set M := S_bp ∪ S_col ∪ S_om ∪ S_fW ∪ S_fS ∪ S_og ∪ S_oU
  have hS_cl : IsClosed S_all :=
    (((((hS_bp.union hS_col).union hS_om).union hS_fW).union hS_fS).union hS_og).union hS_oU
  refine ⟨Set.range (m2.W' l).framing ∩ S_all,
    (isCompact_range (m2.W' l).framing.continuous).inter_right hS_cl, ?_, ?_⟩
  · refine Disjoint.mono (Set.image_mono (Set.image_mono Metric.ball_subset_closedBall))
      Set.inter_subset_right ?_
    rw [Set.disjoint_left]; intro q hq
    rintro ((((((hm | hm) | hm) | hm) | hm) | hm) | hm)
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_bodyPunc l hW m) hq hm
    · obtain ⟨m, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_collar l hW m) hq hm
    · obtain ⟨m, hm | hm⟩ := mem_iUnion.mp hm
      · exact Set.disjoint_left.mp (plan.Φ_avoid_outer_meridian l hW m false) hq hm
      · exact Set.disjoint_left.mp (plan.Φ_avoid_outer_meridian l hW m true) hq hm
    · obtain ⟨⟨m, hml⟩, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_foreign_W' l hW m hml) hq hm
    · obtain ⟨⟨m, hml⟩, hm⟩ := mem_iUnion.mp hm; exact Set.disjoint_left.mp (plan.Φ_avoid_foreign_sym l hW m hml) hq hm
    · obtain ⟨⟨h', hh'⟩, w, rfl⟩ := mem_iUnion.mp hm
      rw [plan.gSphere_core] at hq; exact hh' (plan.Φ_only_g l hW h' w hq).1
    · obtain ⟨k', hm | hm⟩ := mem_iUnion.mp hm
      · split_ifs at hm with hne
        · obtain ⟨x, rfl⟩ := hm; obtain ⟨rfl, rfl, _⟩ := plan.Φ_only_U l hW k' false x hq; exact hne rfl
        · exact hm.elim
      · split_ifs at hm with hne
        · obtain ⟨x, rfl⟩ := hm; obtain ⟨rfl, rfl, _⟩ := plan.Φ_only_U l hW k' true x hq; exact hne rfl
        · exact hm.elim
  · intro B hBW hdisj
    have hBS : Disjoint B S_all := Set.disjoint_left.mpr fun q hB hS => Set.disjoint_left.mp hdisj hB ⟨hBW hB, hS⟩
    refine ⟨
      fun m => hBS.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, h⟩)))))),
      fun m => hBS.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩)))))),
      fun m c => hBS.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, by cases c; exact Or.inl h; exact Or.inr h⟩))))),
      fun m hml => hBS.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩)))),
      fun m hml => hBS.mono_right fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hml⟩, h⟩))),
      fun h' hh' => hBS.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨h', hh'⟩, h⟩)),
      fun k' b' hne => hBS.mono_right fun _ h => Or.inr (mem_iUnion.mpr ⟨k', by
        cases b'; exact Or.inl (by simp [hne, h]); exact Or.inr (by simp [hne, h])⟩)⟩

/-- Inductive prefix state for folding `n ≤ r_n` confined pipe steps on a fixed cap `(k, b)`. -/
private structure PipePrefixStateA1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool)
    {r_n : ℕ} (eU : Fin r_n ≃ swarmV5FinalM3HitsOnU_A1 m2 k b)
    (ρ_bud : Fin r_n → ℝ) (D₀ : CInfFramedDisc (swarmV5FinalCapBdy fb k b)) (n : ℕ) where
  D : CInfFramedDisc (swarmV5FinalCapBdy fb k b)
  bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))
  ρ_s : ∀ s : Fin r_n, s.1 < n → ℝ
  c_s : ∀ s : Fin r_n, s.1 < n → ℝ
  fl_s : ∀ s : Fin r_n, s.1 < n → Bool
  ib_s : ∀ s : Fin r_n, s.1 < n → Set M
  ρ_bd : ∀ s hs, 0 < ρ_s s hs ∧ ρ_s s hs < ρ_bud s
  c_bd : ∀ s hs, 0 < c_s s hs ∧ 2 / (c_s s hs * ρ_s s hs) < dodge.ρ_loc_max (eU s).1.1
  ibV : ∀ s hs, ib_s s hs ⊆ plan.V_open (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))
  ibW : ∀ s hs, ib_s s hs ⊆ Set.range (m2.W' (eU s).1.1).framing
  ibBP : ∀ s hs m, Disjoint (ib_s s hs) ((fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing)
  ibCol : ∀ s hs m, Disjoint (ib_s s hs) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  ibOM : ∀ s hs m c, Disjoint (ib_s s hs)
    (fb.B.S3.pkg.rawMeridianFraming m c '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖p.1.1‖})
  ibFW : ∀ s hs m, m ≠ (eU s).1.1 → Disjoint (ib_s s hs) (Set.range (m2.W' m).core)
  ibFS : ∀ s hs m, m ≠ (eU s).1.1 → Disjoint (ib_s s hs) (Set.range (m2.sym m).sphere.framing)
  ibOG : ∀ s hs h', h' ≠ swarmV5FinalM3HitUToW'_A1 (eU s) →
    Disjoint (ib_s s hs) (Set.range (plan.gSphere (eU s).1.1 h').core)
  ibOU : ∀ s hs k' b', (k', b') ≠ (k, b) →
    Disjoint (ib_s s hs) (Set.range (swarmV5FinalUCore fb k' b'))
  out_eq : ∀ p : StandardHandle, (∀ s (_ : s.1 < n), ρ_bud s ≤ ‖p.1.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖) →
    D.framing p = D₀.framing p
  in_sub : ∀ p : StandardHandle, ‖p.1.1‖ < 1 / 2 →
    D.framing p ∈ ((swarmV5FinalUDisc fb k b).framing '' {q : StandardHandle | ‖q.1.1‖ < 1 / 2}) ∪
      (⋃ (s : Fin r_n) (hs : s.1 < n), ib_s s hs) ∪
      (⋃ (s : Fin r_n) (_ : s.1 < n), Set.range (m2.sym (eU s).1.1).sphere.framing)
  co : ∀ x : ClosedD2, (∀ s hs, ρ_s s hs ≤ ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖) → D.core x = D₀.core x
  cmev : ∀ x : ClosedD2, ‖x.1‖ < 1 → (∀ s hs, ρ_s s hs < ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖) →
    discCoreMap4D D =ᶠ[𝓝 x.1] discCoreMap4D D₀
  tm : ∀ s hs (x : ClosedD2),
    1 / 2 * ρ_s s hs ≤ ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ →
    ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < ρ_s s hs →
    D.core x ∈ ib_s s hs ∧ D.core x ∉ Set.range (m2.W' (eU s).1.1).core
  tinj : ∀ s hs, Set.InjOn D.core {x : ClosedD2 |
    1 / 2 * ρ_s s hs ≤ ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ ∧
    ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < ρ_s s hs}
  tou : ∀ s hs (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_s s hs ≤ ‖x₁.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < ρ_s s hs →
    (∀ t ht, ρ_s t ht ≤ ‖x₂.1 - (dodge.ψ k b).symm (eU t).1.2.1.1‖) → D.core x₁ ≠ D.core x₂
  tin : ∀ s hs (x₁ x₂ : ClosedD2),
    1 / 2 * ρ_s s hs ≤ ‖x₁.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ →
    ‖x₁.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < ρ_s s hs →
    ‖x₂.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < 1 / 2 * ρ_s s hs → D.core x₁ ≠ D.core x₂
  ci : ∀ s hs (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ ≤ 1 / 2 * ρ_s s hs →
    D.core x = (plan.gSphere (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))).core
      (swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))) (fl_s s hs)
        (swarmW10StereoAtInv (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s)))
          (c_s s hs • (x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1))))
  ciev : ∀ s hs (x : ClosedD2), ‖x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1‖ < 1 / 2 * ρ_s s hs →
    discCoreMap4D D =ᶠ[𝓝 x.1] fun z : Euc 2 =>
      (plan.gSphere (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))).core
        (swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))) (fl_s s hs)
          (swarmW10StereoAtInv (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s)))
            (c_s s hs • (z - (dodge.ψ k b).symm (eU s).1.2.1.1))))

set_option maxHeartbeats 800000 in
/-- **UNCONDITIONAL Per-Cap Piping & Central Thinning on Amendment A1**:
Pipes every `U_{k,b} ∩ W'` hit along its Voronoi-separated guiding arc into its assigned constant
pushoff sphere `plan.gSphere l hW`, and applies central fiber thinning on `{‖p.1‖ < 1/2}` so the
entire framing avoids `⋃ l, Set.range (m2.W' l).core`. -/
theorem swarmV5FinalM3Close_pipe_single_cap_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2)
    (k : fb.B.S3.S.κ) (b : Bool) :
    Nonempty (SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan dodge k b) := by
  classical
  let U_kb := swarmV5FinalUDisc fb k b
  let ψ := dodge.ψ k b
  let D₀ : CInfFramedDisc (swarmV5FinalCapBdy fb k b) :=
    swarmW10_disc_precomp_diffeo U_kb ψ (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2
      (by norm_num : (1 / 2 : ℝ) ≤ 1) (dodge.ψ_fix_outer k b)
  have hD₀_bij := swarmW10_disc_precomp_diffeo_bij U_kb (swarmV5FinalUDisc_bij fb k b) ψ
    (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2 (by norm_num) (dodge.ψ_fix_outer k b)
  have hD₀_cmap : discCoreMap4D D₀ = fun z => discCoreMap4D U_kb (ψ z) := by
    funext z; change U_kb.extMap (euc2ProdToEuc4 (ψ (euc4ToEuc2Prod (euc2ProdToEuc4 (z, 0))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (z, 0))).2)) = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hD₀_core : ∀ x : ClosedD2, D₀.core x =
      swarmV5FinalUCore fb k b ⟨ψ x.1, dodge.maps_closedD2 k b x⟩ := fun _ => by
    rw [← swarmV5FinalUDisc_core fb k b]; rfl
  have hD₀_outer : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → D₀.framing p = U_kb.framing p := fun p hp => by
    change U_kb.framing (⟨ψ p.1.1, _⟩, p.2) = U_kb.framing p
    congr 1; exact Prod.ext (Subtype.ext (dodge.ψ_fix_outer k b p.1.1 hp).1) rfl
  let H := swarmV5FinalM3HitsOnU_A1 m2 k b
  let _ : Fintype H := (swarmV5FinalM3_A1_hits_on_U_finite m2 k b).fintype
  let r_n : ℕ := Fintype.card H
  let eU : Fin r_n ≃ H := (Fintype.equivFin H).symm
  let ctr : Fin r_n → Euc 2 := fun s => ψ.symm (eU s).1.2.1.1
  have hctr_lt : ∀ s, ‖ctr s‖ < 1 / 2 := fun s => by
    rw [← dodge.norm_lt_half_iff k b (ctr s), show ψ (ctr s) = (eU s).1.2.1.1 from ψ.apply_symm_apply _]
    exact m2.cap_whitney_hit_lt_half k (eU s).1.1 b (eU s).1.2.1 (eU s).1.2.2 (eU s).2
  have hctr_inj : Function.Injective ctr := fun s₁ s₂ hs => by
    apply eU.injective; apply Subtype.ext
    have hx : (eU s₁).1.2.1 = (eU s₂).1.2.1 := Subtype.ext (ψ.symm.injective hs)
    have hly : ((eU s₁).1.1, (eU s₁).1.2.2) = ((eU s₂).1.1, (eU s₂).1.2.2) := by
      by_contra hne
      exact m2.cap_avoid_W'_dp k b (eU s₁).1.2.1 (eU s₁).1.1 (eU s₂).1.1
        (eU s₁).1.2.2 (eU s₂).1.2.2 hne ((eU s₁).2.symm.trans (hx ▸ (eU s₂).2)) (eU s₁).2
    exact Prod.ext (Prod.mk.inj hly).1 (Prod.ext hx (Prod.mk.inj hly).2)
  have hbud_ex : ∀ s : Fin r_n, ∃ ρ : ℝ, 0 < ρ ∧ ρ < dodge.ρ_cap_max k b (eU s).1.2.1 ∧
      Metric.closedBall (ctr s) ρ ⊆ Metric.ball (0 : Euc 2) (1 / 2) ∧
      ∀ t : Fin r_n, t ≠ s → ρ < dist (ctr s) (ctr t) / 3 := fun s => by
    let init := min ((1 / 2 - ‖ctr s‖) / 2) (dodge.ρ_cap_max k b (eU s).1.2.1 / 2)
    obtain ⟨m, hm_pos, hm_le, hm_all⟩ := swarmV5Seal_finset_fold_min_pos init
      (fun t : {t : Fin r_n // t ≠ s} => dist (ctr s) (ctr t.1) / 4)
      (lt_min (by linarith [hctr_lt s]) (half_pos (dodge.ρ_cap_max_pos k b _)))
      (fun t => by have := dist_pos.mpr fun h => t.2 (hctr_inj h).symm; linarith)
    refine ⟨m, hm_pos, lt_of_le_of_lt (hm_le.trans (min_le_right _ _)) (half_lt_self (dodge.ρ_cap_max_pos k b _)),
      fun u hu => mem_ball_zero_iff.mpr (by
        have h1 : ‖u - ctr s‖ ≤ m := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        have h2 : m ≤ (1 / 2 - ‖ctr s‖) / 2 := hm_le.trans (min_le_left _ _)
        have h3 : ‖u‖ ≤ ‖ctr s‖ + ‖u - ctr s‖ := by simpa using norm_add_le (ctr s) (u - ctr s)
        linarith [hctr_lt s]),
      fun t hts => lt_of_le_of_lt (hm_all ⟨t, hts⟩) (by
        have := dist_pos.mpr fun h => hts (hctr_inj h).symm; linarith)⟩
  choose ρ_bud hρb_pos hρb_max hρb_half hρb_sep using hbud_ex
  have hρb_pw : Pairwise fun s₁ s₂ =>
      Disjoint (Metric.closedBall (ctr s₁) (ρ_bud s₁)) (Metric.closedBall (ctr s₂) (ρ_bud s₂)) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]; intro u h1 h2
    have d1 := Metric.mem_closedBall.mp h1; have d2 := Metric.mem_closedBall.mp h2
    have s1 := hρb_sep s₁ s₂ hne.symm; have s2 := hρb_sep s₂ s₁ hne
    rw [dist_comm (ctr s₂)] at s2
    have htri := dist_triangle (ctr s₁) u (ctr s₂); rw [dist_comm (ctr s₁) u] at htri
    linarith [hρb_pos s₁, hρb_pos s₂]
  have hfold : ∀ n, n ≤ r_n → Nonempty (PipePrefixStateA1 plan dodge k b eU ρ_bud D₀ n) := by
    intro n; induction n with
    | zero =>
      intro _
      exact ⟨{
        D := D₀, bij := hD₀_bij,
        ρ_s := fun _ h => (Nat.not_lt_zero _ h).elim, c_s := fun _ h => (Nat.not_lt_zero _ h).elim,
        fl_s := fun _ h => (Nat.not_lt_zero _ h).elim, ib_s := fun _ h => (Nat.not_lt_zero _ h).elim,
        ρ_bd := fun _ h => (Nat.not_lt_zero _ h).elim, c_bd := fun _ h => (Nat.not_lt_zero _ h).elim,
        ibV := fun _ h => (Nat.not_lt_zero _ h).elim, ibW := fun _ h => (Nat.not_lt_zero _ h).elim,
        ibBP := fun _ h => (Nat.not_lt_zero _ h).elim, ibCol := fun _ h => (Nat.not_lt_zero _ h).elim,
        ibOM := fun _ h => (Nat.not_lt_zero _ h).elim, ibFW := fun _ h => (Nat.not_lt_zero _ h).elim,
        ibFS := fun _ h => (Nat.not_lt_zero _ h).elim, ibOG := fun _ h => (Nat.not_lt_zero _ h).elim,
        ibOU := fun _ h => (Nat.not_lt_zero _ h).elim,
        out_eq := fun _ _ => rfl,
        in_sub := fun p hp => Or.inl (Or.inl ⟨(⟨ψ p.1.1, dodge.maps_closedD2 k b p.1⟩, p.2),
          (dodge.norm_lt_half_iff k b p.1.1).mpr hp, rfl⟩),
        co := fun _ _ => rfl, cmev := fun _ _ _ => Filter.EventuallyEq.rfl,
        tm := fun _ h => (Nat.not_lt_zero _ h).elim, tinj := fun _ h => (Nat.not_lt_zero _ h).elim,
        tou := fun _ h => (Nat.not_lt_zero _ h).elim, tin := fun _ h => (Nat.not_lt_zero _ h).elim,
        ci := fun _ h => (Nat.not_lt_zero _ h).elim, ciev := fun _ h => (Nat.not_lt_zero _ h).elim }⟩
    | succ n ih =>
      intro hn; obtain ⟨st⟩ := ih (Nat.le_of_succ_le hn)
      let cur : Fin r_n := ⟨n, hn⟩; let hc := eU cur; let l := hc.1.1
      let hW := swarmV5FinalM3HitUToW'_A1 hc; let g := plan.gSphere l hW
      have hcur_ev : discCoreMap4D st.D =ᶠ[𝓝 (ctr cur)] discCoreMap4D D₀ :=
        st.cmev ⟨ctr cur, mem_closedBall_zero_iff.mpr (by linarith [hctr_lt cur])⟩
          (by linarith [hctr_lt cur]) fun s hs => by
            have hne : cur ≠ s := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
            have hsep := hρb_sep s cur hne; rw [dist_comm, dist_eq_norm] at hsep
            have hpos := dist_pos.mpr fun h => hne (hctr_inj h).symm; rw [dist_comm, dist_eq_norm] at hpos
            exact (st.ρ_bd s hs).2.trans (by linarith)
      have hDF_eq : discCoreMap4D st.D (ctr cur) = discCoreMap4D (m2.W' l) (plan.Φ l hW (plan.xs_arc l hW)) := by
        rw [hcur_ev.eq_of_nhds, hD₀_cmap, plan.Φ_xs]; dsimp only
        rw [show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _,
          discCoreMap4D_eq_core U_kb hc.1.2.1, swarmV5FinalUDisc_core,
          discCoreMap4D_eq_core (m2.W' l) hc.1.2.2]; exact hc.2
      have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D st.D) (discCoreMap4D (m2.W' l))
          (ctr cur) (plan.Φ l hW (plan.xs_arc l hW)) ≠ 0 := by
        rw [swarmV5FinalM3_sign_congr_nhds P.orient hcur_ev Filter.EventuallyEq.rfl, hD₀_cmap, plan.Φ_xs]
        refine swarmV5FinalM3_transverse_precomp_left P.orient (swarmW03_contMDiff_discCoreMap4D U_kb)
          ψ (dodge.ψ_cd k b).1 (dodge.ψ_cd k b).2 (ctr cur) hc.1.2.2.1 ?_ ?_
        · rw [show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _,
            discCoreMap4D_eq_core U_kb hc.1.2.1, swarmV5FinalUDisc_core,
            discCoreMap4D_eq_core (m2.W' l) hc.1.2.2]; exact hc.2
        · rw [show ψ (ctr cur) = hc.1.2.1.1 from ψ.apply_symm_apply _, swarmV5FinalUDisc_discCoreMap]
          exact m2.cap_whitney_transverse k l b hc.1.2.1 hc.1.2.2
      have hD_only : ∀ x : ClosedD2, st.D.core x ∈ discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' OpenD2) →
          x.1 = ctr cur := fun x hx => by
        have hx_cl := Set.image_mono (Set.image_mono Metric.ball_subset_closedBall) hx
        by_cases hall : ∀ s hs, st.ρ_s s hs ≤ ‖x.1 - ctr s‖
        · rw [st.co x hall, hD₀_core] at hx_cl
          have hv : ψ x.1 = hc.1.2.1.1 := congrArg Subtype.val (plan.Φ_only_U l hW k b _ hx_cl).2.2
          calc x.1 = ψ.symm (ψ x.1) := (ψ.symm_apply_apply x.1).symm
            _ = ctr cur := congrArg ψ.symm hv
        · push Not at hall; obtain ⟨s, hs, hlt⟩ := hall
          have hne_s : s ≠ cur := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
          have hne_idx : (⟨(eU s).1.1, swarmV5FinalM3HitUToW'_A1 (eU s)⟩ : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m) ≠
              ⟨l, hW⟩ := fun he => by
            have hl : (eU s).1.1 = l := congrArg Sigma.fst he
            have hpair : (eU s).1.2 = hc.1.2 :=
              congrArg (fun p : Σ m, swarmV5FinalM3HitsOnW'_A1 m2 m => p.2.1.2) he
            exact hne_s (eU.injective (Subtype.ext (Prod.ext hl hpair)))
          by_cases ht : 1 / 2 * st.ρ_s s hs ≤ ‖x.1 - ctr s‖
          · exact (Set.disjoint_left.mp (plan.V_pw hne_idx)
              (st.ibV s hs (st.tm s hs x ht hlt).1) (plan.V_contains l hW hx_cl)).elim
          · push Not at ht; rw [st.ci s hs x ht.le, plan.gSphere_core] at hx_cl
            by_cases hll : (eU s).1.1 = l
            · let hWs : swarmV5FinalM3HitsOnW'_A1 m2 l := ⟨((k, b), (eU s).1.2), hll ▸ (eU s).2⟩
              let w_s : SphereS2 :=
                swarmW12SphereFlipHomeo (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s))) (st.fl_s s hs)
                  (swarmW10StereoAtInv (plan.u_g (eU s).1.1 (swarmV5FinalM3HitUToW'_A1 (eU s)))
                    (st.c_s s hs • (x.1 - (dodge.ψ k b).symm (eU s).1.2.1.1)))
              have hx_cl' : (m2.sym l).sphere.parallelPushoff (plan.vOff l hWs) w_s ∈
                  discCoreMap4D (m2.W' l) '' (plan.Φ l hW '' ClosedD2) := by
                have htr : ∀ (m : fb.B.S3.S.κ) (hm : m = l) (hu : swarmV5FinalM3HitsOnW'_A1 m2 m) (w : SphereS2),
                    (m2.sym m).sphere.parallelPushoff (plan.vOff m hu) w =
                    (m2.sym l).sphere.parallelPushoff (plan.vOff l ⟨hu.1, hm ▸ hu.2⟩) w := by
                  rintro m rfl hu w; rfl
                rw [htr (eU s).1.1 hll (swarmV5FinalM3HitUToW'_A1 (eU s)) w_s] at hx_cl; exact hx_cl
              have heq := (plan.Φ_only_g l hW hWs w_s hx_cl').1
              exact (hne_s (eU.injective (Subtype.ext (Prod.ext hll (congrArg (fun t => t.1.2) heq))))).elim
            · exact (Set.disjoint_left.mp (plan.Φ_avoid_foreign_sym l hW (eU s).1.1 hll) hx_cl ⟨_, rfl⟩).elim
      obtain ⟨C_av, hCav_cpt, hCav_disj, hCav_spec⟩ := swarmV5FinalM3Close_exists_C_avoid_A1 plan k b hc
      obtain ⟨D_new, ρ₀, c₀, fl, ib, hρ₀_pos, hρ₀_lt, hc₀_pos, hc₀_sm, hDn_bij,
        hImg_tube, hImg_W', hImg_Cav, hDn_out, hDn_in, hDn_co, hDn_cmev, hDn_tm, hDn_tinj,
        hDn_tdisj, hDn_ci, hDn_ciev⟩ :=
        swarmV5FinalM3_confined_pipe_step P.orient (m2.W' l) (m2.hW'_bij l) st.D st.bij
          g (plan.gSphere_bij l hW) (plan.Φ l hW) (plan.Φ_cd l hW).1 (plan.Φ_cd l hW).2
          ((plan.Φ_sub_band l hW).trans (Metric.ball_subset_ball (by norm_num)))
          (fun x₁ hx1 x₂ hx2 => by
            have hd : x₁ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
              have := mem_ball_zero_iff.mp (plan.Φ_sub_band l hW hx1); linarith)
            by_contra hne
            exact Set.disjoint_left.mp (plan.Φ_avoid_dp l hW) hx1
              ⟨hd, l, x₂, fun h => hne (congrArg (fun t => t.2.1) h).symm,
                (discCoreMap4D_eq_core (m2.W' l) ⟨x₁, hd⟩).symm.trans hx2.symm⟩)
          (plan.arc_pts_open l hW).1 (plan.arc_pts_open l hW).2.1 (plan.arc_pts_open l hW).2.2
          (mem_ball_zero_iff.mpr (by linarith [hctr_lt cur]))
          hDF_eq hDF_tr (plan.u_g l hW)
          (by rw [plan.gSphere_core, plan.Φ_xe, discCoreMap4D_eq_core (m2.W' l)]; exact (plan.gHit_eq l hW).symm)
          (by rw [plan.Φ_xe]; exact plan.gHit_transv_gSphere l hW)
          hD_only (fun w hw => by
            rw [plan.gSphere_core] at hw
            exact (plan.Φ_only_g l hW hW w (Set.image_mono (Set.image_mono Metric.ball_subset_closedBall) hw)).2)
          hCav_cpt hCav_disj (plan.r_tube_pos l hW) (hρb_pos cur) (dodge.ρ_loc_max_pos l)
          ((hρb_half cur).trans (Metric.ball_subset_ball (by norm_num)))
      have hImg_V : ib ⊆ plan.V_open l hW :=
        hImg_tube.trans ((Set.image_mono (Set.image_mono (Set.prod_mono subset_rfl
          (Metric.ball_subset_ball (min_le_right _ _))))).trans (plan.r_tube_sub_V l hW))
      obtain ⟨hBP, hCol, hOM, hFW, hFS, hOG, hOU⟩ := hCav_spec ib hImg_W' hImg_Cav
      have hdisj_prev : ∀ s (hs : s.1 < n) (u : Euc 2),
          ‖u - ctr s‖ ≤ ρ_bud s → ρ_bud cur < ‖u - ctr cur‖ := fun s hs u hu => by
        have hne : s ≠ cur := fun h => by have := congrArg Fin.val h; dsimp only [cur] at this; omega
        by_contra hle; push Not at hle
        exact Set.disjoint_left.mp (hρb_pw hne)
          (Metric.mem_closedBall.mpr ((dist_eq_norm u (ctr s)).trans_le hu))
          (Metric.mem_closedBall.mpr ((dist_eq_norm u (ctr cur)).trans_le hle))
      have hcur_eq : ∀ (s : Fin r_n) (hs : s.1 < n + 1), ¬ s.1 < n → s = cur := fun s hs h =>
        Fin.ext (by dsimp only [cur]; omega)
      let ρ' : ∀ s : Fin r_n, s.1 < n + 1 → ℝ := fun s _ => if h : s.1 < n then st.ρ_s s h else ρ₀
      let c' : ∀ s : Fin r_n, s.1 < n + 1 → ℝ := fun s _ => if h : s.1 < n then st.c_s s h else c₀
      let fl' : ∀ s : Fin r_n, s.1 < n + 1 → Bool := fun s _ => if h : s.1 < n then st.fl_s s h else fl
      let ib' : ∀ s : Fin r_n, s.1 < n + 1 → Set M := fun s _ => if h : s.1 < n then st.ib_s s h else ib
      have hlift_in : ∀ q : StandardHandle, ‖q.1.1‖ < 1 / 2 →
          st.D.framing q ∈ (U_kb.framing '' {t : StandardHandle | ‖t.1.1‖ < 1 / 2}) ∪
            (⋃ (s : Fin r_n) (hs : s.1 < n + 1), ib' s hs) ∪
            (⋃ (s : Fin r_n) (_ : s.1 < n + 1), Set.range (m2.sym (eU s).1.1).sphere.framing) := fun q hq => by
        rcases st.in_sub q hq with (hu | hi) | hs
        · exact Or.inl (Or.inl hu)
        · rcases mem_iUnion₂.mp hi with ⟨s, hs, hm⟩
          exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, by simp [ib', hs, hm]⟩))
        · rcases mem_iUnion₂.mp hs with ⟨s, hs, hm⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨s, Nat.lt_succ_of_lt hs, hm⟩)
      exact ⟨{
        D := D_new, bij := hDn_bij, ρ_s := ρ', c_s := c', fl_s := fl', ib_s := ib',
        ρ_bd := fun s hs => by dsimp only [ρ']; split_ifs with h; exact st.ρ_bd s h; rw [hcur_eq s hs h]; exact ⟨hρ₀_pos, hρ₀_lt⟩,
        c_bd := fun s hs => by dsimp only [c', ρ']; split_ifs with h; exact st.c_bd s h; rw [hcur_eq s hs h]; exact ⟨hc₀_pos, hc₀_sm⟩,
        ibV := fun s hs => by dsimp only [ib']; split_ifs with h; exact st.ibV s h; rw [hcur_eq s hs h]; exact hImg_V,
        ibW := fun s hs => by dsimp only [ib']; split_ifs with h; exact st.ibW s h; rw [hcur_eq s hs h]; exact hImg_W',
        ibBP := fun s hs m => by dsimp only [ib']; split_ifs with h; exact st.ibBP s h m; exact hBP m,
        ibCol := fun s hs m => by dsimp only [ib']; split_ifs with h; exact st.ibCol s h m; exact hCol m,
        ibOM := fun s hs m c => by dsimp only [ib']; split_ifs with h; exact st.ibOM s h m c; exact hOM m c,
        ibFW := fun s hs m hm => by dsimp only [ib']; split_ifs with h; exact st.ibFW s h m hm; rw [hcur_eq s hs h] at hm; exact hFW m hm,
        ibFS := fun s hs m hm => by dsimp only [ib']; split_ifs with h; exact st.ibFS s h m hm; rw [hcur_eq s hs h] at hm; exact hFS m hm,
        ibOG := fun s hs h' hh' => by
          dsimp only [ib']; split_ifs with h
          · exact st.ibOG s h h' hh'
          · have hsc := hcur_eq s hs h; subst hsc; exact hOG h' hh',
        ibOU := fun s hs k' b' hne => by dsimp only [ib']; split_ifs with h; exact st.ibOU s h k' b' hne; exact hOU k' b' hne,
        out_eq := fun p hp => by rw [hDn_out p (hp cur (Nat.lt_succ_self n))]; exact st.out_eq p (fun s hs => hp s (Nat.lt_succ_of_lt hs)),
        in_sub := fun p hp => by
          by_cases hpc : ρ_bud cur ≤ ‖p.1.1 - ctr cur‖
          · rw [hDn_out p hpc]; exact hlift_in p hp
          · push Not at hpc
            rcases hDn_in p hpc with (⟨q, hq, hqEq⟩ | hi) | hg
            · rw [← hqEq]; exact hlift_in q (mem_ball_zero_iff.mp (hρb_half cur (Metric.mem_closedBall.mpr (by
                rw [dist_eq_norm]; exact hq.le))))
            · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨cur, Nat.lt_succ_self n, by
                have hnot : ¬ cur.1 < n := Nat.lt_irrefl n; simp [ib', hnot, hi]⟩))
            · exact Or.inr (mem_iUnion₂.mpr ⟨cur, Nat.lt_succ_self n, plan.gSphere_range_subset l hW hg⟩),
        co := fun x hx => by
          rw [hDn_co x (by simpa [ρ', cur] using hx cur (Nat.lt_succ_self n))]
          exact st.co x fun s hs => by simpa [ρ', hs] using hx s (Nat.lt_succ_of_lt hs),
        cmev := fun x hx1 hx =>
          (hDn_cmev x hx1 (by simpa [ρ', cur] using hx cur (Nat.lt_succ_self n))).trans
            (st.cmev x hx1 fun s hs => by simpa [ρ', hs] using hx s (Nat.lt_succ_of_lt hs)),
        tm := fun s hs x h1 h2 => by
          dsimp only [ρ', ib'] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ with h
          · rw [hDn_co x (hρ₀_lt.le.trans (hdisj_prev s h x.1 (h2.le.trans (st.ρ_bd s h).2.le)).le)]
            exact st.tm s h x h1 h2
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_tm x h1 h2,
        tinj := fun s hs => by
          dsimp only [ρ']; split_ifs with h
          · intro x₁ hx1 x₂ hx2 hEq
            rw [hDn_co x₁ (hρ₀_lt.le.trans (hdisj_prev s h x₁.1 (hx1.2.le.trans (st.ρ_bd s h).2.le)).le),
                hDn_co x₂ (hρ₀_lt.le.trans (hdisj_prev s h x₂.1 (hx2.2.le.trans (st.ρ_bd s h).2.le)).le)] at hEq
            exact st.tinj s h hx1 hx2 hEq
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_tinj,
        tou := fun s hs x₁ x₂ h1 h2 hx2 => by
          dsimp only [ρ'] at h1 h2
          have hx2c : ρ₀ ≤ ‖x₂.1 - ctr cur‖ := by simpa [ρ', cur] using hx2 cur (Nat.lt_succ_self n)
          split_ifs at h1 h2 with h
          · rw [hDn_co x₁ (hρ₀_lt.le.trans (hdisj_prev s h x₁.1 (h2.le.trans (st.ρ_bd s h).2.le)).le),
                hDn_co x₂ hx2c]
            exact st.tou s h x₁ x₂ h1 h2 fun t ht => by simpa [ρ', ht] using hx2 t (Nat.lt_succ_of_lt ht)
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_tdisj x₁ x₂ h1 h2 (Or.inl hx2c),
        tin := fun s hs x₁ x₂ h1 h2 hx2 => by
          dsimp only [ρ'] at h1 h2 hx2; split_ifs at h1 h2 hx2 with h
          · rw [hDn_co x₁ (hρ₀_lt.le.trans (hdisj_prev s h x₁.1 (h2.le.trans (st.ρ_bd s h).2.le)).le),
                hDn_co x₂ (hρ₀_lt.le.trans (hdisj_prev s h x₂.1 (by linarith [(st.ρ_bd s h).1, (st.ρ_bd s h).2])).le)]
            exact st.tin s h x₁ x₂ h1 h2 hx2
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_tdisj x₁ x₂ h1 h2 (Or.inr hx2),
        ci := fun s hs x hx => by
          dsimp only [ρ', c', fl'] at hx ⊢; split_ifs at hx ⊢ with h
          · rw [hDn_co x (hρ₀_lt.le.trans (hdisj_prev s h x.1 (by linarith [(st.ρ_bd s h).1, (st.ρ_bd s h).2])).le)]
            exact st.ci s h x hx
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_ci x hx,
        ciev := fun s hs x hx => by
          dsimp only [ρ', c', fl'] at hx ⊢; split_ifs at hx ⊢ with h
          · have hx1 : ‖x.1‖ < 1 := by
              have := mem_ball_zero_iff.mp (hρb_half s (Metric.mem_closedBall.mpr (by
                rw [dist_eq_norm]; linarith [(st.ρ_bd s h).1, (st.ρ_bd s h).2])))
              linarith
            exact (hDn_cmev x hx1 (hρ₀_lt.trans (hdisj_prev s h x.1 (by
              linarith [(st.ρ_bd s h).1, (st.ρ_bd s h).2])))).trans (st.ciev s h x hx)
          · have hsc := hcur_eq s hs h; subst hsc; exact hDn_ciev x hx }⟩
  obtain ⟨st⟩ := hfold r_n le_rfl
  let W_cl : Set M := ⋃ l, Set.range (m2.W' l).core
  have hW_cl : IsClosed W_cl :=
    (m2.hW'_lf.subset fun l => (m2.W' l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (m2.W' l).core.continuous).isClosed
  have hDp_out_half : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → st.D.framing p = U_kb.framing p := fun p hp => by
    rw [st.out_eq p fun s _ => by
      by_contra hlt; push Not at hlt
      linarith [mem_ball_zero_iff.mp (hρb_half s (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)))]]
    exact hD₀_outer p hp
  have hCore_disj : Disjoint (Set.range st.D.core) W_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hw; obtain ⟨m, y, hy⟩ := mem_iUnion.mp hw
    by_cases hall : ∀ s : Fin r_n, st.ρ_s s s.2 ≤ ‖x.1 - ctr s‖
    · rw [st.co x (fun s _ => hall s), hD₀_core] at hy
      let s := eU.symm ⟨(m, ⟨ψ x.1, dodge.maps_closedD2 k b x⟩, y), hy.symm⟩
      have hxs : x.1 = ctr s := by dsimp only [ctr, s]; rw [eU.apply_symm_apply]; exact (ψ.symm_apply_apply x.1).symm
      have := hall s; rw [hxs, sub_self, norm_zero] at this; linarith [(st.ρ_bd s s.2).1]
    · push Not at hall; obtain ⟨s, hlt⟩ := hall
      by_cases ht : 1 / 2 * st.ρ_s s s.2 ≤ ‖x.1 - ctr s‖
      · by_cases hms : m = (eU s).1.1
        · subst hms; exact (st.tm s s.2 x ht hlt).2 ⟨y, hy⟩
        · exact Set.disjoint_left.mp (st.ibFW s s.2 m hms) (st.tm s s.2 x ht hlt).1 ⟨y, hy⟩
      · push Not at ht; rw [st.ci s s.2 x ht.le, plan.gSphere_core] at hy
        by_cases hms : m = (eU s).1.1
        · subst hms
          have hu := (plan.gHit_uniq _ (swarmV5FinalM3HitUToW'_A1 (eU s)) y _ hy).2
          rw [swarmW12_sphereFlipHomeo_stereoAtInv] at hu
          exact swarmW10_stereoAtInv_ne _ _ hu
        · exact Set.disjoint_left.mp (m2.sym_off_diag (eU s).1.1 m (Ne.symm hms)) ⟨_, rfl⟩ ⟨y, hy⟩
  have hHalf_clear : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖p.1.1‖ → st.D.framing p ∉ W_cl := by
    intro p hp hw; rw [hDp_out_half p hp, swarmV5FinalUDisc_framing] at hw
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp hw
    have hraw : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p =
        fb.B.S3.pkg.rawMeridianFraming k b p := by
      cases b; exact fb.U.meridianA_tubed_outer_eq k p hp; exact fb.U.meridianB_tubed_outer_eq k p hp
    exact Set.disjoint_left.mp (m2.hW'_outer_meridian_disj k m b) ⟨y, rfl⟩ ⟨p, hp, hraw.symm.trans hy.symm⟩
  obtain ⟨δ_r, hδr_pos, hδr_sub⟩ :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.exists_thickening_subset_open
      (hW_cl.isOpen_compl.preimage st.D.framing.continuous) (fun p hp => hHalf_clear p hp)
  let R_in : ℝ := max (1 / 4) (1 / 2 - δ_r / 2)
  have hOuter_Rin : ∀ p : StandardHandle, R_in ≤ ‖p.1.1‖ → st.D.framing p ∉ W_cl := fun p hp => by
    by_cases hh : (1 / 2 : ℝ) ≤ ‖p.1.1‖
    · exact hHalf_clear p hh
    · push Not at hh
      have hpos : 0 < ‖p.1.1‖ := lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hp
      let q1 : ClosedD2 := ⟨((1 / 2) / ‖p.1.1‖) • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']; norm_num)⟩
      refine hδr_sub (Metric.mem_thickening_iff.mpr ⟨(q1, p.2), by
        change (1 / 2 : ℝ) ≤ ‖((1 / 2) / ‖p.1.1‖) • p.1.1‖
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne'], ?_⟩)
      rw [Prod.dist_eq, dist_self]; refine max_lt ?_ hδr_pos
      change dist p.1.1 (((1 / 2) / ‖p.1.1‖) • p.1.1) < δ_r
      rw [dist_eq_norm, show p.1.1 - ((1 / 2) / ‖p.1.1‖) • p.1.1 = (1 - (1 / 2) / ‖p.1.1‖) • p.1.1 by module,
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by rw [sub_nonpos, one_le_div hpos]; exact hh.le)]
      have hc : -(1 - 1 / 2 / ‖p.1.1‖) * ‖p.1.1‖ = 1 / 2 - ‖p.1.1‖ := by field_simp [hpos.ne']; ring
      rw [hc]; linarith [le_max_right (1 / 4 : ℝ) (1 / 2 - δ_r / 2)]
  obtain ⟨D_cap, hDc_core, hDc_cmap, hDc_pt, _, hDc_out, hDc_wcl, hDc_bij⟩ :=
    swarmV5Seal_central_thin_avoid_closed st.D st.bij (R_out := (1 / 2 : ℝ))
      (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (max_lt (by norm_num) (by linarith))
      (by norm_num) hW_cl hCore_disj hOuter_Rin
  have hib_eq : ∀ s₁ s₂ (he : s₁ = s₂) (h1 : s₁.1 < r_n) (h2 : s₂.1 < r_n),
      st.ib_s s₁ h1 = st.ib_s s₂ h2 := by rintro s _ rfl _ _; rfl
  exact ⟨{
    D_cap := D_cap, bij := hDc_bij,
    ρ_exc := fun h => st.ρ_s (eU.symm h) (eU.symm h).2,
    c_cap := fun h => st.c_s (eU.symm h) (eU.symm h).2,
    ρ_pos := fun h => (st.ρ_bd _ _).1,
    ρ_lt_max := fun h => (st.ρ_bd _ _).2.trans (by simpa using hρb_max (eU.symm h)),
    c_pos := fun h => (st.c_bd _ _).1,
    c_small := fun h => by simpa using (st.c_bd (eU.symm h) (eU.symm h).2).2,
    in_half := fun h => (Metric.closedBall_subset_closedBall (st.ρ_bd _ _).2.le).trans (by
      simpa [ctr] using hρb_half (eU.symm h)),
    pw := fun h₁ h₂ hne => (hρb_pw (fun he => hne (eU.symm.injective he))).mono
      (by simpa [ctr] using Metric.closedBall_subset_closedBall (st.ρ_bd (eU.symm h₁) _).2.le)
      (by simpa [ctr] using Metric.closedBall_subset_closedBall (st.ρ_bd (eU.symm h₂) _).2.le),
    flip_b := fun h => st.fl_s (eU.symm h) (eU.symm h).2,
    imgBall := fun h => st.ib_s (eU.symm h) (eU.symm h).2,
    imgBall_sub_V := fun h => by
      generalize hs : eU.symm h = s; have hhs : eU s = h := by rw [← hs, eU.apply_symm_apply]
      subst hhs; exact st.ibV s s.2,
    imgBall_sub_W' := fun h => by
      generalize hs : eU.symm h = s; have hhs : eU s = h := by rw [← hs, eU.apply_symm_apply]
      subst hhs; exact st.ibW s s.2,
    imgBall_avoid_bodyPunc := fun h m => st.ibBP (eU.symm h) (eU.symm h).2 m,
    imgBall_avoid_collar := fun h m => st.ibCol (eU.symm h) (eU.symm h).2 m,
    imgBall_avoid_outer_meridian := fun h m c => st.ibOM (eU.symm h) (eU.symm h).2 m c,
    imgBall_avoid_foreign_W' := fun h m hm => st.ibFW (eU.symm h) (eU.symm h).2 m (by simpa using hm),
    imgBall_avoid_foreign_sym := fun h m hm => st.ibFS (eU.symm h) (eU.symm h).2 m (by simpa using hm),
    imgBall_avoid_other_g := fun h h' hh' => by
      generalize hs : eU.symm h = s; have hhs : eU s = h := by rw [← hs, eU.apply_symm_apply]
      subst hhs; exact st.ibOG s s.2 h' hh',
    imgBall_avoid_other_U := fun h k' b' hne => st.ibOU (eU.symm h) (eU.symm h).2 k' b' hne,
    outer_eq := fun p hp => (hDc_out p hp).trans (hDp_out_half p hp),
    inner_sub := fun p hp => by
      obtain ⟨w', hw'⟩ := hDc_pt p; rw [hw']
      rcases st.in_sub (p.1, w') hp with (hu | hi) | hs
      · exact Or.inl (Or.inl hu)
      · rcases mem_iUnion₂.mp hi with ⟨s, hs, hm⟩
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨eU s, by rwa [hib_eq (eU.symm (eU s)) s (eU.symm_apply_apply s)]⟩))
      · rcases mem_iUnion₂.mp hs with ⟨s, _, hm⟩
        exact Or.inr (mem_iUnion.mpr ⟨eU s, hm⟩),
    whitney_clear := hDc_wcl,
    core_outer := fun x hx => by rw [hDc_core, st.co x (fun s _ => by simpa [ctr] using hx (eU s)), hD₀_core],
    coreMap_outer_ev := fun x hx1 hx => by
      rw [hDc_cmap, ← hD₀_cmap]; exact st.cmev x hx1 fun s _ => by simpa [ctr] using hx (eU s),
    core_tube_mem := fun h x h1 h2 => by
      rw [hDc_core]; exact (st.tm (eU.symm h) (eU.symm h).2 x (by simpa [ctr] using h1) (by simpa [ctr] using h2)).1,
    core_tube_inj := fun h x₁ h1 x₂ h2 hEq => by
      rw [hDc_core] at hEq
      exact st.tinj (eU.symm h) (eU.symm h).2 ⟨by simpa [ctr] using h1.1, by simpa [ctr] using h1.2⟩
        ⟨by simpa [ctr] using h2.1, by simpa [ctr] using h2.2⟩ hEq,
    core_tube_disj_own_outer := fun h x₁ x₂ h1 h2 hx2 => by
      rw [hDc_core]; exact st.tou (eU.symm h) (eU.symm h).2 x₁ x₂ (by simpa [ctr] using h1)
        (by simpa [ctr] using h2) fun t _ => by simpa [ctr] using hx2 (eU t),
    core_tube_disj_own_inner := fun h x₁ x₂ h1 h2 hx2 => by
      rw [hDc_core]; exact st.tin (eU.symm h) (eU.symm h).2 x₁ x₂ (by simpa [ctr] using h1)
        (by simpa [ctr] using h2) (by simpa [ctr] using hx2),
    core_inner := fun h x hx => by
      rw [hDc_core]
      generalize hs : eU.symm h = s at hx ⊢
      have hhs : eU s = h := by rw [← hs, eU.apply_symm_apply]
      subst hhs; rw [← plan.gSphere_core]; exact st.ci s s.2 x hx,
    coreMap_inner_ev := fun h x hx => by
      rw [hDc_cmap]
      generalize hs : eU.symm h = s at hx ⊢
      have hhs : eU s = h := by rw [← hs, eU.apply_symm_apply]
      subst hhs
      refine (st.ciev s s.2 x hx).trans (Filter.Eventually.of_forall fun z => ?_)
      dsimp only; rw [plan.gSphere_core]; exact ((m2.sym _).sphere.extMap_eq _ _).symm }⟩

/-- Global family of piped & centrally-thinned meridian caps `(k, b)` on Amendment **A1**. -/
def swarmV5FinalM3Close_piped_caps_family_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre)
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    (plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole)
    (dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2) :
    ∀ k b, SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan dodge k b :=
  fun k b => Classical.choice (swarmV5FinalM3Close_pipe_single_cap_A1 fb pre m2 plan dodge k b)

/-- Forget obstacle from `stage3WhitneyObstacle` to `K` for meridian cap `A` (`b = false`),
preserving `framing`, `core`, `extMap`, and `discCoreMap4D` definitionally. -/
def swarmV5FinalM3Close_weakenCapA_A1 (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ)
    (D : CInfFramedDisc (swarmV5FinalCapBdy fb k false)) :
    CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) :=
  { framing := D.framing, agrees_boundary := D.agrees_boundary,
    disjoint_K := D.disjoint_K.mono_right (swarmW05_K_subset_obstacle fb.B.S3.S),
    locally_injective := D.locally_injective, extMap := D.extMap,
    contMDiff_extMap := D.contMDiff_extMap, extMap_eq := D.extMap_eq }

/-- Forget obstacle from `stage3WhitneyObstacle` to `K` for meridian cap `B` (`b = true`). -/
def swarmV5FinalM3Close_weakenCapB_A1 (fb : SwarmV5FinalBase η_fill P A) (k : fb.B.S3.S.κ)
    (D : CInfFramedDisc (swarmV5FinalCapBdy fb k true)) :
    CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)) :=
  { framing := D.framing, agrees_boundary := D.agrees_boundary,
    disjoint_K := D.disjoint_K.mono_right (swarmW05_K_subset_obstacle fb.B.S3.S),
    locally_injective := D.locally_injective, extMap := D.extMap,
    contMDiff_extMap := D.contMDiff_extMap, extMap_eq := D.extMap_eq }

/-- **M3.2 Discharge (`swarmV5FinalM3Close_build_thinned28_of_transverse`)**:
Discharges ALL 15 non-transversality fields of `SwarmV5FinalM3Thinned28_A1` (`D_capA`, `D_capB`,
`D_capA_bij`, `D_capB_bij`, `pipeSet`, `hitIdx`, `hitIdx_meets`, `D_cap_outer_eq`,
`D_cap_inner_sub`, `D_cap_inner_core_sub`, `pipeSet_sub_W'`, `pipeSet_avoid_bodyPunc`,
`pipeSet_avoid_collar`, `pipeSet_avoid_outer_meridian`, and **`cap_whitney_clear`**) from ANY
piped-caps family `cap`, leaving only `cap_transverse` (M3.3)! -/
def swarmV5FinalM3Close_build_thinned28_of_transverse
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    {ε_tol δ_pole : fb.B.S3.S.κ → ℝ}
    {plan : SwarmV5FinalM3GlobalArcPlan_A1 fb pre m2 ε_tol δ_pole}
    {dodge : SwarmV5FinalM3CapDodge_A1 fb pre m2}
    (cap : ∀ k b, SwarmV5FinalM3SingleCapData_A1 fb pre m2 plan dodge k b)
    (htransv : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
      IsManifoldTransverseAt 4
        (discCoreMap4D (cap k b).D_cap) (discCoreMap4D (cap l b').D_cap) x.1 y.1) :
    SwarmV5FinalM3Thinned28_A1 fb pre m2 where
  D_capA := fun k => swarmV5FinalM3Close_weakenCapA_A1 fb k (cap k false).D_cap
  D_capB := fun k => swarmV5FinalM3Close_weakenCapB_A1 fb k (cap k true).D_cap
  D_capA_bij := fun k => (cap k false).bij
  D_capB_bij := fun k => (cap k true).bij
  pipeSet := fun k b => ⋃ h : swarmV5FinalM3HitsOnU_A1 m2 k b, (cap k b).imgBall h
  hitIdx := fun k b => {l : fb.B.S3.S.κ | ∃ h : swarmV5FinalM3HitsOnU_A1 m2 k b, h.1.1 = l}
  hitIdx_meets := fun k b l ⟨h, hl⟩ => by
    subst hl
    refine ⟨swarmV5FinalUCore fb k b h.1.2.1, ?_,
      (m2.W' h.1.1).range_core_subset ⟨h.1.2.2, h.2.symm⟩⟩
    cases b
    · exact (fb.U.meridianA_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
    · exact (fb.U.meridianB_tubed k).range_core_subset ⟨h.1.2.1, rfl⟩
  D_cap_outer_eq := fun k b p hp => by
    cases b
    · exact (cap k false).outer_eq p hp
    · exact (cap k true).outer_eq p hp
  D_cap_inner_sub := fun k b p hp => by
    have hsub := (cap k b).inner_sub p hp
    have hlhs : (if b then (swarmV5FinalM3Close_weakenCapB_A1 fb k (cap k true).D_cap).framing
        else (swarmV5FinalM3Close_weakenCapA_A1 fb k (cap k false).D_cap).framing) p =
        (cap k b).D_cap.framing p := by cases b <;> rfl
    rw [hlhs]
    rcases hsub with (⟨q, hq, hqEq⟩ | hP) | hS
    · left; left; refine ⟨q, hq, ?_⟩
      cases b <;> exact hqEq
    · exact Or.inl (Or.inr hP)
    · obtain ⟨h, hm⟩ := mem_iUnion.mp hS
      exact Or.inr (mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, hm⟩)
  D_cap_inner_core_sub := fun k b x hx => by
    have hlhs : (if b then (swarmV5FinalM3Close_weakenCapB_A1 fb k (cap k true).D_cap).core
        else (swarmV5FinalM3Close_weakenCapA_A1 fb k (cap k false).D_cap).core) x =
        (cap k b).D_cap.core x := by cases b <;> rfl
    rw [hlhs]
    by_cases hall : ∀ h : swarmV5FinalM3HitsOnU_A1 m2 k b,
        (cap k b).ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖
    · left; left
      refine ⟨⟨dodge.ψ k b x.1, dodge.maps_closedD2 k b x⟩,
        (dodge.norm_lt_half_iff k b x.1).mpr hx, ((cap k b).core_outer x hall).symm⟩
    · push Not at hall; obtain ⟨h, hlt⟩ := hall
      by_cases ht : 1 / 2 * (cap k b).ρ_exc h ≤ ‖x.1 - (dodge.ψ k b).symm h.1.2.1.1‖
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨h, (cap k b).core_tube_mem h x ht hlt⟩))
      · push Not at ht
        refine Or.inr (mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, ?_⟩)
        rw [(cap k b).core_inner h x ht.le]
        exact ⟨_, rfl⟩
  pipeSet_sub_W' := fun k b => Set.iUnion_subset fun h _ hm =>
    mem_iUnion₂.mpr ⟨h.1.1, ⟨h, rfl⟩, (cap k b).imgBall_sub_W' h hm⟩
  pipeSet_avoid_bodyPunc := fun k b l => Set.disjoint_iUnion_left.mpr fun h => (cap k b).imgBall_avoid_bodyPunc h l
  pipeSet_avoid_collar := fun k b l => Set.disjoint_iUnion_left.mpr fun h => (cap k b).imgBall_avoid_collar h l
  pipeSet_avoid_outer_meridian := fun k b l b' => Set.disjoint_iUnion_left.mpr fun h => (cap k b).imgBall_avoid_outer_meridian h l b'
  cap_whitney_clear := fun k b => by cases b <;> exact (cap k _).whitney_clear
  cap_transverse := fun k l b b' x y hne => by cases b <;> cases b' <;> exact htransv k l _ _ x y hne

end PerCapPipingA1

#print axioms swarmV5FinalM3Close_pipe_single_cap_A1
#print axioms swarmV5FinalM3Close_piped_caps_family_A1
#print axioms swarmV5FinalM3Close_build_thinned28_of_transverse

end Poincare4DModern.Core
