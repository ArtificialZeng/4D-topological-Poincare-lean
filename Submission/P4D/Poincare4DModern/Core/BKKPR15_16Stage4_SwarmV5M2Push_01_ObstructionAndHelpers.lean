import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2A_LocalPatchTransportAndR2Audit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #64 — Frontier #2 M2 Prover (Module 1): Formal Seam Audit of `SwarmW13M2Hyp` & Stage 1 Helpers

1. **Section 1 — Formal Own-Body Rigidity & Transversality Obstruction on Literal `SwarmW13M2Hyp`**:
   - `swarmV5M2_smoothModelStage_core_sdiff_bdy_subset_intSet`: for ANY `SmoothModelSurfaceStage4D b`,
     every core-surface point outside `Set.range b.map` lies in the open interior `intSet ⊆ interior thickening`.
   - `swarmV5M2_pkg_q_mem_intSet` & `swarmV5M2_exists_own_body_rigidity_ball`: for every `l`,
     `base.B.S3.pkg.q l ∈ interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)`, so the
     open rigidity disc `Metric.ball (x_q l).1 δ ⊆ OpenD2` mapped by `W₀ l` into `interior thickening_l`
     is ALWAYS nonempty.
   - `swarmV5M2_own_body_rigidity`: by `hW'_q_ev` + `hW'_own_bodyPunc` + connectedness, EVERY
     `m2 : SwarmW13M2PushedWhitney base pre` is forced to satisfy
     `discCoreMap4D (m2.W' l) u = discCoreMap4D (base.B.S3.S.whitney l) u` on ANY connected open
     `U_dom ⊆ OpenD2` containing `x_q l` mapped by `W₀ l` into `interior thickening_l`.
   - `swarmV5M2_own_body_transversality_obstruction`: consequently, whenever ANY `base.U` tubed cap
     meets `W₀ l` non-transversely at ANY point `x` with `x.1 ∈ U_dom`,
     **`IsEmpty (SwarmW13M2PushedWhitney base pre)`**!
   - `swarmV5M2_U_cap_foreign_avoid_body`: for `k ≠ l`, `base.U` ALREADY rules out hits in `thickening_l`,
     pinpointing `k = l` (`SwarmV5M2OwnBodyClear base`, already proved during construction in
     `CapsAndClause64D.lean:1385-1389` via `gA/gB` avoiding `CC.chart k '' closedBall 0 4`, just not
     exposed on `SwarmW12UncondMeridianTubing` / `SwarmV5PreparedBase_R2`) as the **sole** missing
     1-line seam.
2. **Section 2 — Own-Body Uniqueness & Stage 1 Ribbon Push-Off Helpers**:
   - `swarmV5M2_W0_body_unique_preimage`: proves from `base.Q.hQNF_own_surj` that `W₀ l` has zero
     self-double points inside `thickening_l ∪ punc_l`.
   - Compact/locally-finite finiteness lemmas, `symPoleOpenNbhd`, `symCore` `ε`-threshold and
     flat-meridian separation lemmas for Module 2 (`SwarmV5M2Stage1Push`).

All declarations use strictly `[propext, Classical.choice, Quot.sound]` with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Formal Own-Body Rigidity & Transversality Obstruction on `SwarmW13M2Hyp` -/

section OwnBodyObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Every core-surface point of a `SmoothModelSurfaceStage4D b` outside `Set.range b.map` lies in
its open interior `toThickened.intSet` (hence in `interior toThickened.thickening`). -/
theorem swarmV5M2_smoothModelStage_core_sdiff_bdy_subset_intSet
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (S : SmoothModelSurfaceStage4D b) :
    S.toThickened.coreSurface \ Set.range b.map ⊆ S.toThickened.intSet := by
  intro z ⟨hzC, hzNotB⟩
  rw [S.coreSurface_eq] at hzC
  rw [S.intSet_eq]
  rcases hzC with ⟨_, ⟨p, ⟨hp_base, hp2_zero⟩, rfl⟩, rfl⟩ | hTor
  · have hp1_lt : ‖(p.1 : Euc 2)‖ < 1 := by
      rcases lt_or_eq_of_le (norm_le_one_of_closedD2 p.1) with hlt | heq
      · exact hlt
      · exfalso
        let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr heq⟩
        exact hzNotB ⟨pa, (S.agrees_b pa).symm⟩
    have hp2_open : (p.2 : Euc 2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff, hp2_zero, norm_zero]; exact zero_lt_one
    by_cases hall : ∀ j : Fin S.toThickened.genus,
        punctureRadius S.toThickened.genus < ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖
    · left; left
      exact ⟨handleToEuc4 p, ⟨p, ⟨⟨mem_ball_zero_iff.mpr hp1_lt, hp2_open⟩, hall⟩, rfl⟩, rfl⟩
    · push Not at hall
      obtain ⟨j, hj_le⟩ := hall
      have hj_eq : ‖(p.1 : Euc 2) - punctureCenter S.toThickened.genus j‖ =
          punctureRadius S.toThickened.genus :=
        le_antisymm hj_le (hp_base j)
      right
      exact mem_iUnion.mpr ⟨j, handleToEuc4 p, ⟨p, ⟨hj_eq, hp2_open⟩, rfl⟩, rfl⟩
  · obtain ⟨j, _, ⟨q, hq_punc, rfl⟩, rfl⟩ := mem_iUnion.mp hTor
    have hq_ge : (1 / 16 : ℝ) ≤ ‖(q.1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(q.2 : Euc 2) - torusBaseE0‖ ^ 2 :=
      hq_punc
    rcases lt_or_eq_of_le hq_ge with hlt | heq
    · left; right
      refine mem_iUnion.mpr ⟨j, torusThickMap q.1.1 q.2.1 0, ?_, rfl⟩
      exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩),
        ⟨hlt, show (0 : Euc 2) ∈ OpenD2 by rw [mem_ball_zero_iff]; simp⟩, rfl⟩
    · have hq_bdry : q ∈ torusPuncturedBdry := heq.symm
      let a : BoundaryS1 := (S.seamParam j).symm ⟨q, hq_bdry⟩
      let pa : attachingRegion :=
        ⟨(boundaryS1ToD2 a, ⟨0, mem_closedBall_self zero_le_one⟩), a.2⟩
      have hseam := S.seam_glue j pa
      have hparam : S.seamParam j ⟨pa.1.1.1, pa.2⟩ = ⟨q, hq_bdry⟩ := by
        have hpa : (⟨pa.1.1.1, pa.2⟩ : BoundaryS1) = a := Subtype.ext rfl
        rw [hpa]
        exact (S.seamParam j).apply_symm_apply ⟨q, hq_bdry⟩
      rw [hparam] at hseam
      let p_s : StandardHandle := punctureSeamMap S.toThickened.genus S.genus_pos j pa
      have hp_seam : p_s ∈ punctureSeam S.toThickened.genus j := by
        change ‖(punctureCenter S.toThickened.genus j +
          punctureRadius S.toThickened.genus • (pa.1.1 : Euc 2)) -
          punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos S.genus_pos).le,
          mem_sphere_zero_iff_norm.mp pa.2, mul_one]
      have hp_open : (p_s.2 : Euc 2) ∈ OpenD2 := by
        change (0 : Euc 2) ∈ OpenD2; rw [mem_ball_zero_iff, norm_zero]; exact zero_lt_one
      right
      exact mem_iUnion.mpr ⟨j, handleToEuc4 p_s, ⟨p_s, ⟨hp_seam, hp_open⟩, rfl⟩, hseam⟩

/-- For every `l`, `base.B.S3.pkg.q l` lies in the open interior `intSet` (hence in `interior thickening`)
of `(base.B.S3.pkg.lift l).model.toThickened`. -/
theorem swarmV5M2_pkg_q_mem_intSet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (l : base.B.S3.S.κ) :
    base.B.S3.pkg.q l ∈ (base.B.S3.pkg.lift l).model.toThickened.intSet := by
  apply swarmV5M2_smoothModelStage_core_sdiff_bdy_subset_intSet
  refine ⟨?_, ?_⟩
  · have hmem : base.B.S3.pkg.q l ∈ ({base.B.S3.pkg.q l} : Set M) := Set.mem_singleton _
    rw [← base.B.S3.pkg.body_hit l] at hmem
    exact hmem.1
  · rintro ⟨pa, hpa⟩
    have hmem_punc : base.B.S3.pkg.q l ∈ Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing :=
      ⟨pa.1, ((base.B.S3.pkg.lift l).punctureCap.disc.agrees_boundary pa).trans hpa⟩
    exact Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney l) hmem_punc
      (mem_iUnion.mpr ⟨l, base.B.S3.pkg.q_core l⟩)

/-- For every `l`, there exists an explicit nonempty open ball `Metric.ball (x_q l).1 δ ⊆ OpenD2`
around the unique `pkg.q l`-preimage `x_q l` mapped by `discCoreMap4D (W₀ l)` strictly into
`interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)`. -/
theorem swarmV5M2_exists_own_body_rigidity_ball
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (l : base.B.S3.S.κ) :
    ∃ (x_q : ClosedD2) (δ : ℝ),
      (base.B.S3.S.whitney l).core x_q = base.B.S3.pkg.q l ∧
      0 < δ ∧
      Metric.ball x_q.1 δ ⊆ OpenD2 ∧
      discCoreMap4D (base.B.S3.S.whitney l) '' Metric.ball x_q.1 δ ⊆
        interior ((base.B.S3.pkg.lift l).model.toThickened.thickening) := by
  obtain ⟨x_q, hx_q, _, hx_lt, _⟩ := base.B.S3.private_hit_room l
  have hq_int : base.B.S3.pkg.q l ∈
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening) :=
    interior_maximal (base.B.S3.pkg.lift l).model.toThickened.intSet_subset
      (base.B.S3.pkg.lift l).model.toThickened.isOpen_intSet
      (swarmV5M2_pkg_q_mem_intSet base l)
  have hW_cont : Continuous (discCoreMap4D (base.B.S3.S.whitney l)) :=
    (swarmW03_contMDiff_discCoreMap4D (base.B.S3.S.whitney l)).continuous
  have hopen : IsOpen (OpenD2 ∩ discCoreMap4D (base.B.S3.S.whitney l) ⁻¹'
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)) :=
    Metric.isOpen_ball.inter (isOpen_interior.preimage hW_cont)
  have hx_mem : x_q.1 ∈ OpenD2 ∩ discCoreMap4D (base.B.S3.S.whitney l) ⁻¹'
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening) := by
    refine ⟨mem_ball_zero_iff.mpr (hx_lt.trans ((base.B.S3.bandStart_lt_half l).trans (by norm_num))), ?_⟩
    change discCoreMap4D (base.B.S3.S.whitney l) x_q.1 ∈
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)
    rw [discCoreMap4D_eq_core, hx_q]
    exact hq_int
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen x_q.1 hx_mem
  exact ⟨x_q, δ, hx_q, hδ_pos, fun u hu => (hδ_sub hu).1,
    by rintro _ ⟨u, hu, rfl⟩; exact (hδ_sub hu).2⟩

/-- **Formal Own-Body Rigidity Theorem (`swarmV5M2_own_body_rigidity`)**:
Because `SwarmW13M2PushedWhitney.hW'_own_bodyPunc` forces `(W' l).core x = (W₀ l).core x` whenever
`(W' l).core x ∈ thickening_l`, while `hW'_q_ev` anchors `W' l` at `x_q l` inside `interior thickening_l`,
connectedness forces EVERY `m2 : SwarmW13M2PushedWhitney base pre` to agree identically with `W₀ l`
on EVERY connected open set `U_dom ⊆ OpenD2` containing `x_q l` mapped by `W₀ l` into `interior thickening_l`! -/
theorem swarmV5M2_own_body_rigidity
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (m2 : SwarmW13M2PushedWhitney base pre)
    (l : base.B.S3.S.κ) {x_q : ClosedD2}
    (hx_q : (base.B.S3.S.whitney l).core x_q = base.B.S3.pkg.q l)
    {U_dom : Set (Euc 2)} (hU_open : IsOpen U_dom) (hU_conn : IsConnected U_dom)
    (hU_sub : U_dom ⊆ OpenD2) (hxq_in : x_q.1 ∈ U_dom)
    (hU_body : discCoreMap4D (base.B.S3.S.whitney l) '' U_dom ⊆
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)) :
    ∀ u ∈ U_dom, discCoreMap4D (m2.W' l) u = discCoreMap4D (base.B.S3.S.whitney l) u := by
  let T_int : Set M := interior ((base.B.S3.pkg.lift l).model.toThickened.thickening)
  let f' : Euc 2 → M := discCoreMap4D (m2.W' l)
  let f₀ : Euc 2 → M := discCoreMap4D (base.B.S3.S.whitney l)
  have hf'_cont : Continuous f' := (swarmW03_contMDiff_discCoreMap4D (m2.W' l)).continuous
  have hf₀_cont : Continuous f₀ := (swarmW03_contMDiff_discCoreMap4D (base.B.S3.S.whitney l)).continuous
  let E : Set (Euc 2) := U_dom ∩ f' ⁻¹' T_int
  have hE_eq : ∀ u ∈ E, f' u = f₀ u := by
    intro u ⟨huU, huT⟩
    let x : ClosedD2 := ⟨u, ball_subset_closedBall (hU_sub huU)⟩
    have hx_th : (m2.W' l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing := by
      left
      rw [show (m2.W' l).core x = f' u from (discCoreMap4D_eq_core (m2.W' l) x).symm]
      exact interior_subset huT
    have h := m2.hW'_own_bodyPunc l x hx_th
    exact (discCoreMap4D_eq_core (m2.W' l) x).trans (h.trans (discCoreMap4D_eq_core (base.B.S3.S.whitney l) x).symm)
  have hE_ne : E.Nonempty := by
    refine ⟨x_q.1, hxq_in, ?_⟩
    change discCoreMap4D (m2.W' l) x_q.1 ∈ T_int
    rw [(m2.hW'_q_ev l x_q hx_q).self_of_nhds]
    exact hU_body ⟨x_q.1, hxq_in, rfl⟩
  have hE_open : IsOpen E := hU_open.inter (isOpen_interior.preimage hf'_cont)
  have hE_compl_open : IsOpen (U_dom \ E) := by
    have hcl : IsClosed {u : Euc 2 | f' u = f₀ u} := isClosed_eq hf'_cont hf₀_cont
    have hEq_sdiff : U_dom \ E = U_dom ∩ {u : Euc 2 | f' u = f₀ u}ᶜ := by
      ext u; constructor
      · rintro ⟨huU, huNotE⟩
        refine ⟨huU, fun hEq => huNotE ⟨huU, ?_⟩⟩
        change f' u ∈ T_int; rw [hEq]; exact hU_body ⟨u, huU, rfl⟩
      · rintro ⟨huU, hNe⟩
        exact ⟨huU, fun hE => hNe (hE_eq u hE)⟩
    rw [hEq_sdiff]
    exact hU_open.inter hcl.isOpen_compl
  have hU_sub_E : U_dom ⊆ E := by
    by_contra hnot
    obtain ⟨u_out, huU, huNotE⟩ := Set.not_subset.mp hnot
    have hcov : U_dom ⊆ E ∪ (U_dom \ E) := fun u hu => by
      by_cases h : u ∈ E; exact Or.inl h; exact Or.inr ⟨hu, h⟩
    have hne1 : (U_dom ∩ E).Nonempty := hE_ne.mono fun u hu => ⟨(by exact hu.1), hu⟩
    have hne2 : (U_dom ∩ (U_dom \ E)).Nonempty := ⟨u_out, huU, huU, huNotE⟩
    have hdisj : Disjoint E (U_dom \ E) := Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1
    obtain ⟨w, _, hwE, hwNotE⟩ := hU_conn.isPreconnected E (U_dom \ E) hE_open hE_compl_open hcov hne1 hne2
    exact hwNotE.2 hwE
  intro u hu
  exact hE_eq u (hU_sub_E hu)

/-- **Formal Seam Audit Obstruction on Literal `SwarmW13M2Hyp`**:
If `base.U`'s tubed meridian cap `(k, b)` meets `(W₀ l).core` NON-transversely at ANY point `x` in a
connected open neighborhood `U_dom ⊆ OpenD2` of `x_q l` mapped by `W₀ l` into `interior thickening_l`,
then `SwarmW13M2PushedWhitney base pre` is formally **`IsEmpty`**!
Together with `swarmV5M2_U_cap_foreign_avoid_body` (which rules out `k ≠ l`), this pinpoints the exact
missing 1-line seam: `SwarmV5M2OwnBodyClear base` (`k = l`), which `CapsAndClause64D.lean:1385-1389`
already proves during construction of `base.U`! -/
theorem swarmV5M2_own_body_transversality_obstruction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (k l : base.B.S3.S.κ) (b : Bool) (x_q x y : ClosedD2)
    (hx_q : (base.B.S3.S.whitney l).core x_q = base.B.S3.pkg.q l)
    {U_dom : Set (Euc 2)} (hU_open : IsOpen U_dom) (hU_conn : IsConnected U_dom)
    (hU_sub : U_dom ⊆ OpenD2) (hxq_in : x_q.1 ∈ U_dom) (hx_in : x.1 ∈ U_dom)
    (hU_body : discCoreMap4D (base.B.S3.S.whitney l) '' U_dom ⊆
      interior ((base.B.S3.pkg.lift l).model.toThickened.thickening))
    (hNotTr : ¬ IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (discCoreMap4D (base.B.S3.S.whitney l)) y.1 x.1) :
    IsEmpty (SwarmW13M2PushedWhitney base pre) := by
  refine ⟨fun m2 => hNotTr ?_⟩
  have hrig := swarmV5M2_own_body_rigidity m2 l hx_q hU_open hU_conn hU_sub hxq_in hU_body
  have hev : discCoreMap4D (m2.W' l) =ᶠ[𝓝 x.1] discCoreMap4D (base.B.S3.S.whitney l) := by
    filter_upwards [hU_open.mem_nhds hx_in] with u hu
    exact hrig u hu
  have htr' := m2.cap_whitney_transverse k l b y x
  intro hEq
  have hEq' : (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k)) y.1 =
      discCoreMap4D (m2.W' l) x.1 := by
    rw [hev.self_of_nhds]; exact hEq
  have htop := htr' hEq'
  dsimp only [IsManifoldTransverseAt] at htop ⊢
  have hfd : fderiv ℝ (chartAt Euc4 ((if b then discCoreMap4D (base.U.meridianB_tubed k)
      else discCoreMap4D (base.U.meridianA_tubed k)) y.1) ∘ discCoreMap4D (m2.W' l)) x.1 =
      fderiv ℝ (chartAt Euc4 ((if b then discCoreMap4D (base.U.meridianB_tubed k)
      else discCoreMap4D (base.U.meridianA_tubed k)) y.1) ∘ discCoreMap4D (base.B.S3.S.whitney l)) x.1 :=
    (hev.fun_comp _).fderiv_eq
  rw [hfd] at htop
  exact htop

/-- For all FOREIGN pairs `k ≠ l`, `base.U` ALREADY guarantees that `base.U.meridian{A,B}_tubed k`
is disjoint from `Set.range (W₀ l).core ∩ thickening_l`! -/
theorem swarmV5M2_U_cap_foreign_avoid_body
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (k l : base.B.S3.S.κ) (hkl : k ≠ l) (b : Bool) :
    Disjoint
      (Set.range (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core))
      (Set.range (base.B.S3.S.whitney l).core ∩
        (base.B.S3.pkg.lift l).model.toThickened.thickening) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨hW, hTh⟩
  let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  cases b
  · rcases base.U.cap_cases k false p0 with hraw | hadd
    · simp only [Bool.false_eq_true, ↓reduceIte] at hraw hW ⊢
      change (base.U.meridianA_tubed k).core y = _ at hraw
      rw [hraw] at hW
      exact Set.disjoint_left.mp (base.B.hmerA_raw_disj_whitney k l) ⟨p0, rfl⟩ hW
    · simp only [Bool.false_eq_true, ↓reduceIte] at hadd hTh ⊢
      exact Set.disjoint_left.mp (base.U.added_foreign_body k l hkl false) hadd hTh
  · rcases base.U.cap_cases k true p0 with hraw | hadd
    · simp only [↓reduceIte] at hraw hW ⊢
      change (base.U.meridianB_tubed k).core y = _ at hraw
      rw [hraw] at hW
      exact Set.disjoint_left.mp (base.B.hmerB_raw_disj_whitney k l) ⟨p0, rfl⟩ hW
    · simp only [↓reduceIte] at hadd hTh ⊢
      exact Set.disjoint_left.mp (base.U.added_foreign_body k l hkl true) hadd hTh

/-- **The Exact Missing 1-Line Seam on `SwarmV5PreparedBase_R2`**:
Diagonal (`k = l`) counterpart of `swarmV5M2_U_cap_foreign_avoid_body`. Already proved during
construction in `CapsAndClause64D.lean:1385-1389` (where `(A.G i).framing` on `‖w‖ ≤ ε_d` avoids
every `(pkg.CC.chart l).chart.scaledEmbed '' closedBall 0 4`), and sufficient to close literal
`Nonempty (SwarmW13M2PushedWhitney base pre)` unconditionally! -/
def SwarmV5M2OwnBodyClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) : Prop :=
  ∀ (k : base.B.S3.S.κ) (b : Bool),
    Disjoint
      (Set.range (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core))
      (Set.range (base.B.S3.S.whitney k).core ∩
        (base.B.S3.pkg.lift k).model.toThickened.thickening)

end OwnBodyObstruction

/-! ## Section 2: Own-Body Uniqueness & Stage 1 Ribbon Push-Off Helpers -/

section Stage1Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every point of `(W₀ l).core` inside `thickening_l ∪ punc_l` has a UNIQUE preimage in `ClosedD2`
(proved directly from `base.Q.hQNF_own_surj` + `close2CornerEmbedUnit_tubNhd_disjoint_thickening`)! -/
theorem swarmV5M2_W0_body_unique_preimage
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (l : base.B.S3.S.κ)
    {x y : ClosedD2}
    (hx_bp : (base.B.S3.S.whitney l).core x ∈
      (base.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (base.B.S3.pkg.lift l).punctureCap.disc.framing)
    (hEq : (base.B.S3.S.whitney l).core y = (base.B.S3.S.whitney l).core x) :
    y = x := by
  have hx_th : (base.B.S3.S.whitney l).core x ∈ (base.B.S3.pkg.lift l).model.toThickened.thickening :=
    hx_bp.resolve_right fun hP =>
      Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney l) hP
        (mem_iUnion.mpr ⟨l, x, rfl⟩)
  have hmem_Q := base.B.S3.pkg.body_own_whitney_model l ⟨⟨x, rfl⟩, Or.inl hx_th⟩
  obtain ⟨z, ⟨hzQ, hz4⟩, hzEq⟩ := hmem_Q
  have hmem_tub : (base.B.S3.S.whitney l).core x ∈
      (base.B.S3.pkg.CC.chart l).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
    (base.B.S3.pkg.lift l).body_in_tubNhd hx_th
  obtain ⟨z', hz'tub, hz'Eq⟩ := hmem_tub
  have hz'4 : z' ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz'tub)
  have hzz' : z = z' :=
    (base.B.S3.pkg.CC.chart l).chart.scaledEmbed_injOn (base.B.S3.pkg.CC.chart l).scale_four.le
      hz4 hz'4 (hzEq.trans hz'Eq.symm)
  have hztub : z ∈ DiffTop.cliffordTubularNhd 1 := hzz' ▸ hz'tub
  have hnot_th : close2CornerEmbedUnit true ((base.B.setup.itemC (base.B.eκ l)).ε_c • z) ∉
      Metric.thickening (base.B.setup.itemR (base.B.eκ l)).r_e parabLensBdry4D :=
    Set.disjoint_left.mp
      (close2CornerEmbedUnit_tubNhd_disjoint_thickening true
        (base.B.setup.itemC (base.B.eκ l)).hε_c_pos
        (by linarith [(base.B.setup.itemC (base.B.eκ l)).hε_c_le])
        (base.B.setup.hr_e_lt_corner (base.B.eκ l)))
      ⟨(base.B.setup.itemC (base.B.eκ l)).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
  obtain ⟨x₀, _, _, _, huniq⟩ := base.Q.hQNF_own_surj l z ⟨hzQ, hz4⟩ hnot_th
  exact (huniq y (hEq.trans hzEq.symm)).trans (huniq x hzEq.symm).symm

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmV5M2_locallyFinite_finite_inter_compact {α : Type*}
    {f : α → Set M} (hf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (C ∩ f i).Nonempty}.Finite := by
  classical
  have hcov : ∀ x ∈ C, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (U ∩ f i).Nonempty}.Finite := by
    intro x _
    obtain ⟨U, hU_nhds, hU_fin⟩ := hf x
    obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
    exact ⟨V, hVo, hxV, hU_fin.subset fun i hi =>
      Set.Nonempty.mono (s := V ∩ f i) (t := f i ∩ U) (fun z hz => ⟨hz.2, hVU hz.1⟩) hi⟩
  choose U hVo hxU hUfin using fun x : C => hcov x.1 x.2
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun x : C => U x) (fun x => hVo x)
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset ?_
  rintro i ⟨y, hyC, hyf⟩
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxs, y, hyU, hyf⟩

omit [SecondCountableTopology M] in
lemma swarmV5M2_finite_transverse_disc_hits (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htr : ∀ x y : ClosedD2, IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D E) x.1 y.1) :
    {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite := by
  let b₁e : FramedDiskBoundary M (∅ : Set M) := {
    map := b₁.map
    isEmbedding := b₁.isEmbedding
    disjoint_obstacle := disjoint_empty _ }
  let b₂e : FramedDiskBoundary M (∅ : Set M) := {
    map := b₂.map
    isEmbedding := b₂.isEmbedding
    disjoint_obstacle := disjoint_empty _ }
  let De : CInfFramedDisc b₁e := {
    framing := D.framing
    agrees_boundary := D.agrees_boundary
    disjoint_K := disjoint_empty _
    locally_injective := D.locally_injective
    extMap := D.extMap
    contMDiff_extMap := D.contMDiff_extMap
    extMap_eq := D.extMap_eq }
  let Ee : CInfFramedDisc b₂e := {
    framing := E.framing
    agrees_boundary := E.agrees_boundary
    disjoint_K := disjoint_empty _
    locally_injective := E.locally_injective
    extMap := E.extMap
    contMDiff_extMap := E.contMDiff_extMap
    extMap_eq := E.extMap_eq }
  exact (disc_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
    De hD_bij Ee hint (fun x y hEq =>
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (htr x y))).1

lemma swarmV5M2_symCore_mem_closedBall2 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (q : SphereS2) :
    symCore ε q.1 ∈ Metric.closedBall (0 : Euc4) 2 := by
  rw [mem_closedBall_zero_iff]
  have hsq := sphereS2_coord_sq_sum q
  have hq0 : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hq1 : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hq2 : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hb1z := symB1_bounds (q.1 2)
  have hb1y := symB1_bounds (q.1 1)
  have hb2z := symB2_bounds (q.1 2)
  have hb2y := symB2_bounds (q.1 1)
  have hc0 : |symCore ε q.1 0| ≤ 1 := by
    change |(1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 2)) * q.1 0| + |symB1 (q.1 2)| := abs_sub _ _
      _ = (1 - symB1 (q.1 2)) * |q.1 0| + symB1 (q.1 2) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1z.1]
      _ ≤ 1 := by nlinarith
  have hc1 : |symCore ε q.1 1| ≤ 1 := by
    change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 2)) * q.1 2| + |ε * (symB2 (q.1 2) * symSign (q.1 2))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 2)) * |q.1 2| + ε * symB2 (q.1 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0,
            abs_of_nonneg hb2z.1, abs_symSign, mul_one]
      _ ≤ 1 := by nlinarith
  have hc2 : |symCore ε q.1 2| ≤ 1 := by
    change |(1 - symB1 (q.1 1)) * q.1 0 - symB1 (q.1 1)| ≤ 1
    calc _ ≤ |(1 - symB1 (q.1 1)) * q.1 0| + |symB1 (q.1 1)| := abs_sub _ _
      _ = (1 - symB1 (q.1 1)) * |q.1 0| + symB1 (q.1 1) := by
          rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hb1y.1]
      _ ≤ 1 := by nlinarith
  have hc3 : |symCore ε q.1 3| ≤ 1 := by
    change |(1 - symB2 (q.1 1)) * q.1 1 + ε * (symB2 (q.1 1) * symSign (q.1 1))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 1)) * q.1 1| + |ε * (symB2 (q.1 1) * symSign (q.1 1))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 1)) * |q.1 1| + ε * symB2 (q.1 1) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε0,
            abs_of_nonneg hb2y.1, abs_symSign, mul_one]
      _ ≤ 1 := by nlinarith
  have hnsq : ‖symCore ε q.1‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_le_sq_of_abs_le hc0, sq_le_sq_of_abs_le hc1,
      sq_le_sq_of_abs_le hc2, sq_le_sq_of_abs_le hc3]
  nlinarith [norm_nonneg (symCore ε q.1)]

lemma swarmV5M2_symCore_eq_zero_of_abs_le (ε : ℝ) {q : Euc 3}
    (hq1 : |q 1| ≤ 3 / 4) (hq2 : |q 2| ≤ 3 / 4) :
    symCore ε q = symCore 0 q := by
  have h1 := symB2_eq_zero (show |q 1| ≤ 13 / 16 by linarith)
  have h2 := symB2_eq_zero (show |q 2| ≤ 13 / 16 by linarith)
  ext i; fin_cases i <;> simp [symCore, h1, h2]

/-- Open neighborhood of `symHitPole = (1, 0, 0)` on `SphereS2` where `symCore ε = symCore 0`
and `S.sphere.core q = C.scaledEmbed (symCore 0 q.1)` independently of `ε`. -/
def swarmV5M2SymPoleOpenNbhd : Set SphereS2 :=
  {q : SphereS2 | |q.1 1| < 3 / 4 ∧ |q.1 2| < 3 / 4 ∧ 1 / 128 < symRadSqB q.1 ∧ 1 / 128 < symRadSqA q.1}

lemma isOpen_swarmV5M2SymPoleOpenNbhd : IsOpen swarmV5M2SymPoleOpenNbhd := by
  unfold swarmV5M2SymPoleOpenNbhd
  exact (isOpen_lt ((contDiff_euc3_coord 1).continuous.comp continuous_subtype_val).abs continuous_const).inter
    ((isOpen_lt ((contDiff_euc3_coord 2).continuous.comp continuous_subtype_val).abs continuous_const).inter
      ((isOpen_lt continuous_const (contDiff_symRadSqB.continuous.comp continuous_subtype_val)).inter
        (isOpen_lt continuous_const (contDiff_symRadSqA.continuous.comp continuous_subtype_val))))

lemma symHitPole_mem_swarmV5M2SymPoleOpenNbhd : symHitPole ∈ swarmV5M2SymPoleOpenNbhd := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [symHitPole]
  · simp [symHitPole]
  · simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num
  · simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; norm_num

lemma cliffordParam_mem_symNeckSet0 : DiffTop.cliffordParam 1 (0, 0) ∈ symNeckSet 0 := by
  refine ⟨symHitPole, ⟨?_, ?_⟩, ?_⟩
  · have h := symHitPole_mem_swarmV5M2SymPoleOpenNbhd.2.2.1
    simp [symRadSqB, symHitPole, symAxisB, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)] at h ⊢
    norm_num
  · have h := symHitPole_mem_swarmV5M2SymPoleOpenNbhd.2.2.2
    simp [symRadSqA, symHitPole, symAxisA, symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)] at h ⊢
    norm_num
  · exact symCore_at_hitPole 0

omit [SecondCountableTopology M] in
lemma swarmV5M2_sphereCoreAt_symHitPole_evEq
    {K' : Set M} {C : SmoothChart4D M K'} {b_A b_B : FramedDiskBoundary M K'}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) :
    swarmV5SphereCoreAt S.sphere symHitPole =ᶠ[𝓝 (0 : Euc 2)]
      (fun v : Euc 2 => C.scaledEmbed (symCore 0 (sphereReflectTo symHitPole (sphereS2HemispherePlus v)))) := by
  let ψ : Euc 2 → SphereS2 := fun v =>
    ⟨sphereReflectTo symHitPole (sphereS2HemispherePlus v),
      sphereReflectTo_mem_sphere symHitPole (sphereS2HemispherePlus_mem_sphere v)⟩
  have hψ_cont : Continuous ψ :=
    ((continuous_sphereReflectTo symHitPole).comp contDiff_sphereS2HemispherePlus.continuous).subtype_mk _
  have hψ0 : ψ 0 = symHitPole := by
    apply Subtype.ext
    change sphereReflectTo symHitPole (sphereS2HemispherePlus 0) = symHitPole.1
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [h0, sphereReflectTo_northPole]
  have hnhds : ψ ⁻¹' swarmV5M2SymPoleOpenNbhd ∈ 𝓝 (0 : Euc 2) :=
    hψ_cont.continuousAt.preimage_mem_nhds
      (isOpen_swarmV5M2SymPoleOpenNbhd.mem_nhds (by rw [hψ0]; exact symHitPole_mem_swarmV5M2SymPoleOpenNbhd))
  filter_upwards [hnhds] with v hv
  change S.sphere.extMap ((ψ v).1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2).1) = _
  rw [S.sphere.extMap_eq (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩,
    S.model_agree (ψ v) ⟨0, mem_closedBall_self zero_le_one⟩ hv.2.2.1 hv.2.2.2,
    symModel_zero, swarmV5M2_symCore_eq_zero_of_abs_le ε hv.1.le hv.2.1.le]

omit [SecondCountableTopology M] in
lemma swarmV5M2_exists_eps_avoid_symCore_on_compact
    {K' : Set M} (C : SmoothChart4D M K') (hR : 4 * C.scale < C.radius)
    {Q : Set SphereS2} (hQ_cpt : IsCompact Q)
    {A : Set M} (hA_cl : IsClosed A)
    (hA_disj : Disjoint A (C.scaledEmbed '' ((fun q : SphereS2 => symCore 0 q.1) '' Q))) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        Disjoint A (C.scaledEmbed '' ((fun q : SphereS2 => symCore ε q.1) '' Q)) := by
  let U : Set Euc4 := Metric.ball (0 : Euc4) 4 ∩ C.scaledEmbed ⁻¹' Aᶜ
  have hC_cont : ContinuousOn C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.continuousOn
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro z ⟨hz4, hzA⟩
    have hcont : ContinuousAt C.scaledEmbed z := hC_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz4)
    exact Metric.mem_nhds_iff.mp (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz4)
      (hcont.preimage_mem_nhds (hA_cl.isOpen_compl.mem_nhds hzA)))
  let S0 : Set Euc4 := (fun q : SphereS2 => symCore 0 q.1) '' Q
  have hS0_cpt : IsCompact S0 :=
    hQ_cpt.image ((contDiff_symCore 0).continuous.comp continuous_subtype_val)
  have hS0_sub : S0 ⊆ U := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q), ?_⟩
    exact fun hA => Set.disjoint_left.mp hA_disj hA ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS0_cpt.exists_thickening_subset_open hU_open hS0_sub
  refine ⟨min (δ / 4) (1 / 4), lt_min (by positivity) (by norm_num), fun {ε} hε0 hεle => ?_⟩
  rw [Set.disjoint_right]
  rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ hA
  have hmem : symCore ε q.1 ∈ Metric.thickening δ S0 := by
    refine Metric.mem_thickening_iff.mpr ⟨symCore 0 q.1, ⟨q, hq, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have h1 := symCore_sub_zero_norm_le hε0.le q.1
    have h2 : ε ≤ δ / 4 := hεle.trans (min_le_left _ _)
    linarith
  exact (hδ_sub hmem).2 hA

lemma swarmV5M2_symFlat_core_mem_ball4 (η_M : ℝ) (u : ClosedD2) :
    symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.ball (0 : Euc4) 4 ∧
    symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Metric.ball (0 : Euc4) 4 := by
  have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
  have hu1 : |u.1 1| ≤ 1 := (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (norm_le_one_of_closedD2 u)
  have h0sq : u.1 0 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le hu0
  have h1sq : u.1 1 ^ 2 ≤ 1 := by simpa using sq_le_sq_of_abs_le hu1
  constructor <;> rw [mem_ball_zero_iff]
  · have hnsq : ‖symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ^ 2 < 16 := by
      simp only [symFlatMeridianB, norm_sq_toLp4, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩))]
  · have hnsq : ‖symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩)‖ ^ 2 < 16 := by
      simp only [symFlatMeridianA, norm_sq_toLp4, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, add_zero]
      nlinarith
    nlinarith [norm_nonneg (symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩))]

lemma swarmV5M2_symFlat_core_avoid_rib_pole (η_M : ℝ) (u : ClosedD2) :
    (symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ symRibBoxA ∧
      symFlatMeridianB η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ≠ DiffTop.cliffordParam 1 (0, 0)) ∧
    (symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ symRibBoxB ∧
      symFlatMeridianA η_M (u, ⟨0, mem_closedBall_self zero_le_one⟩) ≠ DiffTop.cliffordParam 1 (0, 0)) := by
  have hu0 : |u.1 0| ≤ 1 := (PiLp.norm_apply_le u.1 (0 : Fin 2)).trans (norm_le_one_of_closedD2 u)
  refine ⟨⟨fun hA => ?_, fun hEq => ?_⟩, ⟨fun hB => ?_, fun hEq => ?_⟩⟩
  · have h2 := hA.2.1; simp [symFlatMeridianB] at h2; linarith [(abs_le.mp hu0).1]
  · have h0 := congrArg (fun w : Euc4 => w 0) hEq; simp [symFlatMeridianB, DiffTop.cliffordParam] at h0; norm_num at h0
  · have h0 := hB.2.1; simp [symFlatMeridianA] at h0; linarith [(abs_le.mp hu0).1]
  · have h2 := congrArg (fun w : Euc4 => w 2) hEq; simp [symFlatMeridianA, DiffTop.cliffordParam] at h2; norm_num at h2

end Stage1Helpers

end Poincare4DModern.Core
