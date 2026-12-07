import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_01_SpecAndM44D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_03B_SegmentDodging2D

/-!
# AGY #70 — Final Spec Amendment **A1** M3 Bridge & 30-Field Floor (`SwarmV5FinalA1_02_M3BridgeA14D`)

Exact **Amendment A1** port of `#68`'s compiled M3 stack (`SwarmV5FinalM3_01_TopDownSkeleton4D`,
`02_SeamGapWitness4D`, `03_StabilityAndHitSetup4D`, `03B_SegmentDodging2D`) onto
`Poincare4DModern.Core.SwarmV5FinalM2_A1`, reusing all type-independent lemmas from `#68` verbatim:
- **Section 1 (`A1M3InterOpAndHitSetup`)**:
  - `SwarmV5FinalM2_A1.ofM2AndRepaired`: zero-cost conversion from `(m2, SwarmV5FinalM2SymFillRepaired)`.
  - Direct A1 clearances (`sym_avoid_obs`, `sym_avoid_orig_body_punc`, `sym_lf`,
    `sym_small_doubleFine`, `sym_small`, `cap_avoid_sym_W'_inter`, `isCompact_WEnv`,
    `locallyFinite_WEnv`).
  - Full A1 port of `#68`'s unconditional `M3_03` hit-setup & finiteness foundations
    (`sym_hit_pole_avoid_sym`, `sym_hit_U_avoid_pole_and_outer`, `W'_int_avoid_all_collars`,
    `W'_xsym_props`, `W'_dp_finite`, `cap_W'_pair_hits_finite`, `hits_on_W'_finite`,
    `hits_on_U_finite`, `hit_avoid_bodyObs`), plus `M3_03`/`M3_03B` type-independent stability and
    2D segment-dodging theorems (`swarmV5FinalM3_disc_sphere_constPushoff_stability`,
    `swarmV5FinalM3_exists_dodge_diffeo`).
- **Section 2 (`A1M3ThinnedAndExactSkeleton`)**:
  - `SwarmV5FinalM3Thinned28_A1` + `swarmV5FinalM3_A1_build_tubedCapsPackage_thinned` (discharging
    all 28/30 non-Clause-6 fields with inner `ball 0 (1/2)` reparameterization & fiber thinning).
  - `SwarmV5FinalM3Sublemmas_A1` + `swarmV5FinalM3_A1_build_tubedCapsPackage` (discharging all 30/30
    fields of `SwarmV5TubedCapsPackage m2.S3'`).
  - **`swarmV5FinalM3_A1_of_sublemmas`** : `SwarmV5FinalM3SublemmasHyp_A1 → SwarmV5FinalM3Hyp_A1`
  - **`swarmV5Final_m4_A1_of_M2_and_M3sublemmas`** :
    `SwarmV5FinalM2Hyp_A1 → SwarmV5FinalM3SublemmasHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`
  - **`swarmV5FinalM3_A1_of_thinned`** & **`swarmV5Final_m4_A1_of_M2_and_M3thinned`**.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: A1 ↔ `SwarmV5FinalM2SymFillRepaired` Interop & Unconditional Hit-Setup Foundations -/

section A1M3InterOpAndHitSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Zero-cost conversion from `(m2, rep : SwarmV5FinalM2SymFillRepaired fb pre m2)` to
`SwarmV5FinalM2_A1 fb pre`, confirming character-for-character equality of the two amended fields. -/
def SwarmV5FinalM2_A1.ofM2AndRepaired
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (rep : SwarmV5FinalM2SymFillRepaired fb pre m2) :
    SwarmV5FinalM2_A1 fb pre :=
  SwarmV5FinalM2_A1.ofCore m2.toM2Core rep.sym_pair_fill_U_repaired rep.sym_pair_fill_sym_repaired

lemma SwarmV5FinalM2_A1.ofM2AndRepaired_S3'
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (rep : SwarmV5FinalM2SymFillRepaired fb pre m2) :
    (SwarmV5FinalM2_A1.ofM2AndRepaired m2 rep).S3' = m2.S3' := rfl

lemma swarmV5FinalM3_A1_sym_avoid_obs
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing) (stage3WhitneyObstacle P fb.B.S3.S.F') :=
  (m2.sym_avoid_bodyObs k).mono_right (fun _ h => Or.inl (Or.inl h))

lemma swarmV5FinalM3_A1_sym_avoid_orig_body_punc
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k l : fb.B.S3.S.κ) :
    Disjoint (Set.range (m2.sym k).sphere.framing)
      ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :=
  (m2.sym_avoid_bodyObs k).mono_right (fun _ h => Or.inr (Set.mem_iUnion.mpr ⟨l, h⟩))

lemma swarmV5FinalM3_A1_sym_lf
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    LocallyFinite fun k => Set.range (m2.sym k).sphere.framing :=
  pre.env_lf.subset m2.sym_framing_sub_env

lemma swarmV5FinalM3_A1_sym_small_doubleFine
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r
      (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
      (Set.range (m2.sym k).sphere.framing) :=
  (pre.env_small_doubleFine k).mono (m2.sym_framing_sub_env k)

lemma swarmV5FinalM3_A1_sym_small
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) :
    HasControlDiameter r (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (m2.sym k).sphere.framing) :=
  (pre.env_small k).mono (m2.sym_framing_sub_env k)

/-- Zero triple points `U ∩ W' ∩ sym` on `SwarmV5FinalM2_A1`. -/
lemma swarmV5FinalM3_A1_cap_avoid_sym_W'_inter
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k l m : fb.B.S3.S.κ) (b : Bool)
    (x y : ClosedD2) (u : SphereS2)
    (hUW : swarmV5FinalUCore fb k b x = (m2.W' l).core y)
    (hUS : swarmV5FinalUCore fb k b x = (m2.sym m).sphere.core u) : False := by
  by_cases hml : m = l
  · subst hml
    obtain ⟨x₀, hx₀_eq, _, hx₀_uniq⟩ := m2.sym_hit_unique m
    obtain ⟨_, rfl⟩ := hx₀_uniq u y (hUS.symm.trans hUW)
    exact pre.U_cap_avoid_sym_q k m b x (hUW.trans hx₀_eq)
  · exact Set.disjoint_left.mp (m2.sym_off_diag m l hml)
      ((m2.sym m).sphere.range_core_subset ⟨u, rfl⟩)
      ⟨y, hUW.symm.trans hUS⟩

lemma swarmV5FinalM3_A1_isCompact_WEnv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    IsCompact (Set.range (m2.W' l).framing ∪ pre.closedEnvelope l) :=
  (isCompact_range (m2.W' l).framing.continuous).union (swarmV5FinalM3_isCompact_closedEnvelope pre l)

lemma swarmV5FinalM3_A1_locallyFinite_WEnv
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) :
    LocallyFinite (fun l => Set.range (m2.W' l).framing ∪ pre.closedEnvelope l) := fun z => by
  obtain ⟨V₁, hV₁, hF₁⟩ := m2.hW'_lf z
  obtain ⟨V₂, hV₂, hF₂⟩ := pre.env_lf z
  refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, (hF₁.union hF₂).subset ?_⟩
  rintro l ⟨y, hyW | hyE, hy1, hy2⟩
  · exact Or.inl ⟨y, hyW, hy1⟩
  · exact Or.inr ⟨y, hyE, hy2⟩

/-- No symmetric contraction sphere intersects any other (or itself at `v ≠ symHitPole`) at
`symHitPole`. -/
lemma swarmV5FinalM3_A1_sym_hit_pole_avoid_sym
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) {k l : fb.B.S3.S.κ} {v : SphereS2}
    (hne : (k, symHitPole) ≠ (l, v)) :
    (m2.sym k).sphere.core symHitPole ≠ (m2.sym l).sphere.core v := by
  intro hEq
  obtain ⟨x₀, hx₀_eq, _, hx₀_uniq⟩ := m2.sym_hit_unique k
  have hW : (m2.W' k).core x₀ = (m2.sym l).sphere.core v :=
    hx₀_eq.trans ((m2.sym k).hit_eq.symm.trans hEq)
  by_cases hkl : k = l
  · subst hkl
    obtain ⟨rfl, _⟩ := hx₀_uniq v x₀ hW.symm
    exact hne rfl
  · exact Set.disjoint_left.mp (m2.sym_off_diag l k (Ne.symm hkl))
      ((m2.sym l).sphere.range_core_subset ⟨v, rfl⟩) ⟨x₀, hW⟩

/-- Every `(m2.sym k).core ∩ U(l, b)` hit avoids `symHitPole` and lies strictly in `‖x‖ < 1 / 2`. -/
lemma swarmV5FinalM3_A1_sym_hit_U_avoid_pole_and_outer
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) {k l : fb.B.S3.S.κ} {b : Bool}
    {u : SphereS2} {x : ClosedD2}
    (hEq : (m2.sym k).sphere.core u = swarmV5FinalUCore fb l b x) :
    u ≠ symHitPole ∧ ‖(x : Euc 2)‖ < 1 / 2 := by
  constructor
  · rintro rfl
    exact pre.U_cap_avoid_sym_q l k b x (hEq.symm.trans (m2.sym k).hit_eq)
  · by_contra hge; push Not at hge
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hout : swarmV5FinalUCore fb l b x = fb.B.S3.pkg.rawMeridianFraming l b p0 := by
      cases b; exact fb.U.meridianA_tubed_outer_eq l p0 hge; exact fb.U.meridianB_tubed_outer_eq l p0 hge
    exact Set.disjoint_left.mp (m2.sym_avoid_outer_meridian k l b)
      ((m2.sym k).sphere.range_core_subset ⟨u, rfl⟩) ⟨p0, hge, (hEq.trans hout).symm⟩

/-- On `{‖x‖ < 7 / 16}`, `(m2.W' l).core x` avoids EVERY outer collar (`m = l` and `m ≠ l`). -/
lemma swarmV5FinalM3_A1_W'_int_avoid_all_collars
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l m : fb.B.S3.S.κ) (x : ClosedD2)
    (hx : ‖(x : Euc 2)‖ < 7 / 16) :
    (m2.W' l).core x ∉ Set.range (fb.B.S3.S.outerCollar m).collarMap := by
  by_cases hlm : l = m
  · subst hlm
    rintro ⟨p, hp⟩
    by_cases hp_half : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
    · exact m2.hW'_central_collar l x (by linarith) ⟨p, hp_half, hp⟩
    · push Not at hp_half
      have hin := fb.B.S3.inner_match l p hp_half.le
      rw [hin] at hp
      have hband : fb.B.S3.bandStart l ≤ ‖((preparedInnerHandle p hp_half.le).1 : Euc 2)‖ := by
        rw [fb.bandStart_eq l]
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hp4 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
        linarith
      exact m2.hW'_band_self_avoid l x (by rw [fb.bandStart_eq l]; exact hx)
        ⟨preparedInnerHandle p hp_half.le, hband, hp⟩
  · exact fun h => Set.disjoint_left.mp (m2.hW'_foreign_collar l m hlm) ⟨x, rfl⟩ h

/-- Complete interior, uniqueness, `sphereLocalCoreMap4D` transversality, and non-double-point
properties of the unique symmetric-sphere hit `x_sym' l` on `m2.W' l`. -/
lemma swarmV5FinalM3_A1_W'_xsym_props
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    ∃ x_sym' : ClosedD2,
      (m2.W' l).core x_sym' = pre.sym_q l ∧
      ‖(x_sym' : Euc 2)‖ < 7 / 16 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
        (sphereLocalCoreMap4D (m2.sym l).sphere symHitPole)
        x_sym'.1 (sphereLocalCoord4D symHitPole) ≠ 0 ∧
      (∀ (u : SphereS2) (y : ClosedD2),
        (m2.sym l).sphere.core u = (m2.W' l).core y → u = symHitPole ∧ y = x_sym') ∧
      (∀ (m : fb.B.S3.S.κ) (y : ClosedD2), (m, y) ≠ (l, x_sym') →
        (m2.W' m).core y ≠ (m2.W' l).core x_sym') := by
  obtain ⟨x₀, hx₀_eq, hx₀_tr, hx₀_uniq⟩ := m2.sym_hit_unique l
  have hx₀_lt : ‖(x₀ : Euc 2)‖ < 7 / 16 := by
    by_contra hge; push Not at hge
    have hband : fb.B.S3.bandStart l ≤ ‖(x₀ : Euc 2)‖ := by rw [fb.bandStart_eq l]; exact hge
    let p0 : StandardHandle := (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hW0 : (fb.B.S3.S.whitney l).core x₀ = (fb.B.S3.S.whitney l).core (pre.x_sym l) :=
      (m2.hW'_band_eq l p0 hband).symm.trans (hx₀_eq.trans (pre.x_sym_hit l).symm)
    have hxe : x₀ = pre.x_sym l := by
      by_contra hne
      exact pre.x_sym_not_dp l l x₀ (fun h => hne (Prod.mk.inj h).2) hW0
    have := pre.x_sym_lt_band l; rw [fb.bandStart_eq l, ← hxe] at this; linarith
  have hcore_eq : (m2.sym l).sphere.core symHitPole = discCoreMap4D (m2.W' l) x₀.1 :=
    (m2.sym l).hit_eq.trans (hx₀_eq.symm.trans (discCoreMap4D_eq_core (m2.W' l) x₀).symm)
  have htr_sw : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt (m2.sym l).sphere symHitPole)
      (discCoreMap4D (m2.W' l)) 0 x₀.1 := by
    have hloc_eq : swarmV5SphereCoreAt (m2.sym l).sphere symHitPole 0 = discCoreMap4D (m2.W' l) x₀.1 := by
      obtain ⟨h0, hh0, _, _, hev⟩ := swarmV5FinalM3_sphere_reflect_ev_local (m2.sym l).sphere symHitPole
      rw [hev.self_of_nhds, Function.comp_apply, hh0]
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D,
        (m2.sym l).sphere.extMap_eq symHitPole ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hcore_eq
    have hs1 : manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
        (swarmV5SphereCoreAt (m2.sym l).sphere symHitPole) x₀.1 0 ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hloc_eq.symm).mpr hx₀_tr
    rw [← manifoldTransverseSign4D_swap P.orient hloc_eq.symm] at hs1
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hloc_eq).mp hs1
  have hsgn_ne : manifoldTransverseSign4D P.orient (discCoreMap4D (m2.W' l))
      (sphereLocalCoreMap4D (m2.sym l).sphere symHitPole)
      x₀.1 (sphereLocalCoord4D symHitPole) ≠ 0 := by
    have h1 := swarmV5FinalM3_sphere_reflect_to_local_sign_ne P.orient (m2.sym l).sphere symHitPole
      (discCoreMap4D (m2.W' l)) x₀.1 hcore_eq htr_sw
    have hloc_p : sphereLocalCoreMap4D (m2.sym l).sphere symHitPole (sphereLocalCoord4D symHitPole) =
        discCoreMap4D (m2.W' l) x₀.1 := by
      unfold sphereLocalCoreMap4D
      rw [sphereLocalParam4D_sphereLocalCoord4D,
        (m2.sym l).sphere.extMap_eq symHitPole ⟨0, mem_closedBall_self zero_le_one⟩]
      exact hcore_eq
    rw [manifoldTransverseSign4D_swap P.orient hloc_p]
    exact h1
  refine ⟨x₀, hx₀_eq, hx₀_lt, hsgn_ne, hx₀_uniq, fun m y hne hEq => ?_⟩
  by_cases hml : m = l
  · subst hml
    have := (hx₀_uniq symHitPole y ((m2.sym m).hit_eq.trans (hx₀_eq.symm.trans hEq.symm))).2
    exact hne (Prod.ext rfl this)
  · exact Set.disjoint_left.mp (m2.sym_off_diag l m (Ne.symm hml))
      ((m2.sym l).sphere.range_core_subset ⟨symHitPole, rfl⟩)
      ⟨y, hEq.trans (hx₀_eq.trans (m2.sym l).hit_eq.symm)⟩

/-- Double-point set `Z l ⊆ Euc 2` of `m2.W' l` (all self- and cross-double points). -/
def swarmV5FinalM3W'DPSet_A1
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) : Set (Euc 2) :=
  {y : Euc 2 | ∃ (hy : y ∈ ClosedD2) (m : fb.B.S3.S.κ) (z : ClosedD2),
    (l, (⟨y, hy⟩ : ClosedD2)) ≠ (m, z) ∧ (m2.W' l).core ⟨y, hy⟩ = (m2.W' m).core z}

lemma swarmV5FinalM3_A1_W'_dp_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3W'DPSet_A1 m2 l).Finite := by
  classical
  have hJ : {m : fb.B.S3.S.κ |
      (Set.range (m2.W' l).framing ∩ Set.range (m2.W' m).framing).Nonempty}.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact m2.hW'_lf
      (isCompact_range (m2.W' l).framing.continuous)
  have hsm (i : fb.B.S3.S.κ) : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (m2.W' i)) :=
    (m2.W' i).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hpair_fin (m : fb.B.S3.S.κ) :
      {p : ClosedD2 × ClosedD2 | (l, p.1) ≠ (m, p.2) ∧ (m2.W' l).core p.1 = (m2.W' m).core p.2}.Finite := by
    by_cases h : l = m
    · subst h
      exact (m2.hW'_finite_dp l).subset fun p hp => ⟨fun h1 => hp.1 (congrArg (Prod.mk l) h1), hp.2⟩
    · have hf := finite_manifold_transverse_intersections (by norm_num)
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) (hsm l).contMDiffOn
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) (hsm m).contMDiffOn
        (fun x hx y hy => m2.hW'_transverse l m ⟨x, hx⟩ ⟨y, hy⟩ fun he => h (Prod.mk.inj he).1)
      let emb : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
      have hemb : Function.Injective emb := fun a b hab =>
        Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
      refine (hf.preimage hemb.injOn).subset fun p hp => ⟨p.1.2, p.2.2, ?_⟩
      exact (discCoreMap4D_eq_core (m2.W' l) p.1).trans
        (hp.2.trans (discCoreMap4D_eq_core (m2.W' m) p.2).symm)
  refine (hJ.biUnion fun m _ => (hpair_fin m).image (fun p => p.1.1)).subset ?_
  rintro y ⟨hy, m, z, hne, hEq⟩
  exact mem_iUnion₂.mpr ⟨m, ⟨(m2.W' l).core ⟨y, hy⟩, (m2.W' l).range_core_subset ⟨_, rfl⟩,
    (m2.W' m).range_core_subset ⟨z, hEq.symm⟩⟩, ⟨(⟨y, hy⟩, z), ⟨hne, hEq⟩, rfl⟩⟩

lemma swarmV5FinalM3_A1_cap_W'_pair_hits_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) :
    {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}.Finite := by
  have hsmU : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k)) := by
    cases b <;> exact (CInfFramedDisc.contMDiff_extMap _).comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hsmW : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (m2.W' l)) :=
    (m2.W' l).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hf := finite_manifold_transverse_intersections (by norm_num)
    (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) hsmU.contMDiffOn
    (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _) hsmW.contMDiffOn
    (fun x hx y hy => m2.cap_whitney_transverse k l b ⟨x, hx⟩ ⟨y, hy⟩)
  let emb : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
  have hemb : Function.Injective emb := fun a b hab =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hab)) (Subtype.ext (congrArg Prod.snd hab))
  refine (hf.preimage hemb.injOn).subset fun p hp => ⟨p.1.2, p.2.2, ?_⟩
  have hUeq : (if b then discCoreMap4D (fb.U.meridianB_tubed k)
      else discCoreMap4D (fb.U.meridianA_tubed k)) p.1.1 = swarmV5FinalUCore fb k b p.1 := by
    cases b <;> exact discCoreMap4D_eq_core _ p.1
  exact hUeq.trans (hp.trans (discCoreMap4D_eq_core (m2.W' l) p.2).symm)

lemma swarmV5FinalM3_A1_hits_on_W'_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (l : fb.B.S3.S.κ) :
    {h : (fb.B.S3.S.κ × Bool) × (ClosedD2 × ClosedD2) |
      swarmV5FinalUCore fb h.1.1 h.1.2 h.2.1 = (m2.W' l).core h.2.2}.Finite := by
  have hK : {k : fb.B.S3.S.κ |
      (Set.range (m2.W' l).core ∩
        ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (fb.U.meridianA_tubed k).framing ∪
          Set.range (fb.U.meridianB_tubed k).framing)).Nonempty}.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact fb.U.transverse_lf
      (isCompact_range (m2.W' l).core.continuous)
  refine (hK.biUnion fun k _ => Set.finite_univ.biUnion fun (b : Bool) _ =>
    (swarmV5FinalM3_A1_cap_W'_pair_hits_finite m2 k l b).image (fun p => ((k, b), p))).subset ?_
  rintro ⟨⟨k, b⟩, p⟩ hp
  refine mem_iUnion₂.mpr ⟨k, ⟨(m2.W' l).core p.2, ⟨p.2, rfl⟩, ?_⟩,
    mem_iUnion₂.mpr ⟨b, mem_univ b, p, hp, rfl⟩⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨p.1, hp⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨p.1, hp⟩)

lemma swarmV5FinalM3_A1_hits_on_U_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {h : fb.B.S3.S.κ × (ClosedD2 × ClosedD2) |
      swarmV5FinalUCore fb k b h.2.1 = (m2.W' h.1).core h.2.2}.Finite := by
  have hL : {l : fb.B.S3.S.κ |
      (Set.range (swarmV5FinalUCore fb k b) ∩ Set.range (m2.W' l).framing).Nonempty}.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact m2.hW'_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  refine (hL.biUnion fun l _ =>
    (swarmV5FinalM3_A1_cap_W'_pair_hits_finite m2 k l b).image (fun p => (l, p))).subset ?_
  rintro ⟨l, p⟩ hp
  exact mem_iUnion₂.mpr ⟨l, ⟨swarmV5FinalUCore fb k b p.1, ⟨p.1, rfl⟩,
    (m2.W' l).range_core_subset ⟨p.2, hp.symm⟩⟩, p, hp, rfl⟩

/-- Every `U ∩ W'` hit lies strictly outside `bodyObstacle_v4`. -/
lemma swarmV5FinalM3_A1_hit_avoid_bodyObs
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2_A1 fb pre) {k l : fb.B.S3.S.κ} {b : Bool} {x y : ClosedD2}
    (hHit : swarmV5FinalUCore fb k b x = (m2.W' l).core y) :
    swarmV5FinalUCore fb k b x ∉ fb.B.S3.pkg.bodyObstacle_v4 := by
  rintro ((hobs | hcol) | hbp)
  · cases b
    · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k)
        ((fb.U.meridianA_tubed k).range_core_subset ⟨x, rfl⟩) hobs
    · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k)
        ((fb.U.meridianB_tubed k).range_core_subset ⟨x, rfl⟩) hobs
  · obtain ⟨m, q, _, hq⟩ := mem_iUnion.mp hcol
    cases b
    · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k m)
        ((fb.U.meridianA_tubed k).range_core_subset ⟨x, rfl⟩) ⟨q, hq⟩
    · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k m)
        ((fb.U.meridianB_tubed k).range_core_subset ⟨x, rfl⟩) ⟨q, hq⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hbp
    rw [hHit] at hm
    by_cases hml : m = l
    · subst hml
      have hW0 : (m2.W' m).core y = (fb.B.S3.S.whitney m).core y := m2.hW'_own_bodyPunc m y hm
      have h4 : (fb.B.S3.S.whitney m).core y ∈
          (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hW0]
        have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
        exact hm.elim
          (fun h => Set.image_mono h24 ((fb.B.S3.pkg.lift m).body_in_ball2 h))
          (fun h => Set.image_mono h24 ((fb.B.S3.pkg.lift m).puncture_in_ball2 h))
      have hmemU : (fb.B.S3.S.whitney m).core y ∈
          Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) := by
        refine ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ?_⟩
        cases b <;> exact hHit.trans hW0
      exact Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart k m b) hmemU ⟨⟨y, rfl⟩, h4⟩
    · exact Set.disjoint_left.mp (m2.hW'_foreign_bodyPunc m l hml) ⟨y, rfl⟩ hm

end A1M3InterOpAndHitSetup

/-! ## Section 2: Amendment A1 Thinned 28+2 & Exact 30-Field M3 Skeleton -/

section A1M3ThinnedAndExactSkeleton

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **28-of-30 Thinned Core-and-Framing Package on Amendment A1 (`SwarmV5FinalM3Thinned28_A1`)**:
Accepts normal-fiber thinning and inner `ball 0 (1/2)` reparameterizations (including `#68`'s
2D segment-dodging diffeomorphism `swarmV5FinalM3_exists_dodge_diffeo`). -/
structure SwarmV5FinalM3Thinned28_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capA_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capA k).extMap (handleToEuc4 p)) ∘ (D_capA k).extMap) (handleToEuc4 p))
  D_capB_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capB k).extMap (handleToEuc4 p)) ∘ (D_capB k).extMap) (handleToEuc4 p))
  pipeSet : fb.B.S3.S.κ → Bool → Set M
  hitIdx : fb.B.S3.S.κ → Bool → Set fb.B.S3.S.κ
  hitIdx_meets : ∀ k b l, l ∈ hitIdx k b →
    (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
      Set.range (m2.W' l).framing).Nonempty
  D_cap_outer_eq : ∀ k (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p
  D_cap_inner_sub : ∀ k (b : Bool) (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 1 / 2 →
    (if b then (D_capB k).framing else (D_capA k).framing) p ∈
      ((if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
        {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}) ∪
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  D_cap_inner_core_sub : ∀ k (b : Bool) (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
    (if b then (D_capB k).core else (D_capA k).core) x ∈
      (swarmV5FinalUCore fb k b '' {y : ClosedD2 | ‖(y : Euc 2)‖ < 1 / 2}) ∪
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  pipeSet_sub_W' : ∀ k b, pipeSet k b ⊆ ⋃ l ∈ hitIdx k b, Set.range (m2.W' l).framing
  pipeSet_avoid_bodyPunc : ∀ k b l, Disjoint (pipeSet k b)
    ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  pipeSet_avoid_collar : ∀ k b l,
    Disjoint (pipeSet k b) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  pipeSet_avoid_outer_meridian : ∀ k b l b', Disjoint (pipeSet k b)
    (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_whitney_clear : ∀ k (b : Bool),
    Disjoint (Set.range (if b then (D_capB k).framing else (D_capA k).framing))
      (⋃ l, Set.range (m2.W' l).core)
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k))
      (if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)) x.1 y.1

/-- Clause-6 distinct-pair algebraic-triviality and `η_fill`-filling obligation (field #29). -/
abbrev SwarmV5FinalM3DistinctPairFill
    (fb : SwarmV5FinalBase η_fill P A)
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))) : Prop :=
  ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let g : C(ClosedD2, M) := if b' then (D_capB l).core else (D_capA l).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    let gMap : Euc 2 → M := if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- Clause-6 self-pair algebraic-triviality and `η_fill`-filling obligation (field #30). -/
abbrev SwarmV5FinalM3SelfPairFill
    (fb : SwarmV5FinalBase η_fill P A)
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB
        ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))) : Prop :=
  ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (D_capB k).core else (D_capA k).core
    let fMap : Euc 2 → M := if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k)
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p, decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧ HasControlDiameter r η_fill (Set.range D))

/-- **Complete 30-Field Assembly of `SwarmV5TubedCapsPackage m2.S3'`** on `SwarmV5FinalM2_A1`
from `SwarmV5FinalM3Thinned28_A1` plus Clause-6 filling fields #29–30. -/
def swarmV5FinalM3_A1_build_tubedCapsPackage_thinned
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (t28 : SwarmV5FinalM3Thinned28_A1 fb pre m2)
    (hDist : SwarmV5FinalM3DistinctPairFill fb t28.D_capA t28.D_capB)
    (hSelf : SwarmV5FinalM3SelfPairFill fb t28.D_capA t28.D_capB) :
    SwarmV5TubedCapsPackage m2.S3' := by
  let U_in (k : fb.B.S3.S.κ) (b : Bool) : Set M :=
    (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ''
      {q : StandardHandle | ‖(q.1 : Euc 2)‖ < 1 / 2}
  let addedF (k : fb.B.S3.S.κ) (b : Bool) : Set M :=
    U_in k b ∪ t28.pipeSet k b ∪ ⋃ l ∈ t28.hitIdx k b, Set.range (m2.sym l).sphere.framing
  let U_k (k : fb.B.S3.S.κ) : Set M :=
    (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.U.meridianA_tubed k).framing ∪ Set.range (fb.U.meridianB_tubed k).framing
  let WEnv (l : fb.B.S3.S.κ) : Set M := Set.range (m2.W' l).framing ∪ pre.closedEnvelope l
  have hCap_cases : ∀ k (b : Bool) (p : StandardHandle),
      (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        fb.B.S3.pkg.rawMeridianFraming k b p ∨
      (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p ∈ addedF k b := fun k b p => by
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · left; rw [t28.D_cap_outer_eq k b p hp]
      cases b; exact fb.U.meridianA_tubed_outer_eq k p hp; exact fb.U.meridianB_tubed_outer_eq k p hp
    · right; exact t28.D_cap_inner_sub k b p (not_le.mp hp)
  have hUin_outer : ∀ k l b b', Disjoint (U_in k b)
      (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    intro k l b b'; rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨p, hp, hEq⟩
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hEq
      by_cases hkl : k = l
      · subst hkl
        by_cases hbb : b = b'
        · subst hbb
          have hqp : p = q := by
            cases b; exact fb.B.S3.pkg.meridianA_framing_injective k hEq
            exact fb.B.S3.pkg.meridianB_framing_injective k hEq
          rw [hqp] at hp; exact not_lt_of_ge (Set.mem_ofPred.mp hp) (Set.mem_ofPred.mp hq)
        · cases b <;> cases b'
          · exact hbb rfl
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridians_disjoint ⟨q, rfl⟩ ⟨p, hEq⟩
          · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridians_disjoint ⟨p, hEq⟩ ⟨q, rfl⟩
          · exact hbb rfl
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
          (hEq ▸ fb.B.S3.pkg.rawMeridianFraming_subset_imgBall l b' ⟨p, rfl⟩)
    · exact Set.disjoint_left.mp (fb.U.added_outer_meridian k l b b') hadd ⟨p, hp, hEq.trans hcoe.symm⟩
  have hUin_forBody : ∀ k l, k ≠ l → ∀ b,
      Disjoint (U_in k b) (fb.B.S3.pkg.lift l).model.toThickened.thickening := by
    intro k l hkl b; rw [Set.disjoint_left]; rintro _ ⟨q, _, rfl⟩ hth
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hth
      exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
        (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
        (fb.B.S3.pkg.body_and_puncture_subset_imgBall l (Or.inl hth))
    · exact Set.disjoint_left.mp (fb.U.added_foreign_body k l hkl b) hadd (hcoe.symm ▸ hth)
  have hUin_punc : ∀ k l b,
      Disjoint (U_in k b) (Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) := by
    intro k l b; rw [Set.disjoint_left]; rintro _ ⟨q, _, rfl⟩ hpunc
    have hcoe : (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) q =
        (if b then ⇑(fb.U.meridianB_tubed k).framing else ⇑(fb.U.meridianA_tubed k).framing) q := by cases b <;> rfl
    rcases fb.U.cap_cases k b q with hraw | hadd
    · rw [← hcoe, hraw] at hpunc
      by_cases hkl : k = l
      · subst hkl; cases b
        · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridianA_disjoint_puncture ⟨q, rfl⟩ hpunc
        · exact Set.disjoint_left.mp (fb.B.S3.pkg.lift k).meridianB_disjoint_puncture ⟨q, rfl⟩ hpunc
      · exact Set.disjoint_left.mp (fb.B.S3.pkg.CC.pairwise_disjoint hkl)
          (fb.B.S3.pkg.rawMeridianFraming_subset_imgBall k b ⟨q, rfl⟩)
          (fb.B.S3.pkg.body_and_puncture_subset_imgBall l (Or.inr hpunc))
    · exact Set.disjoint_left.mp (fb.U.added_puncture k l b) hadd (hcoe.symm ▸ hpunc)
  have hAdd_outer : ∀ k l b b', Disjoint (addedF k b)
      (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    fun k l b b' => ((hUin_outer k l b b').union_left (t28.pipeSet_avoid_outer_meridian k b l b')).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ => m2.sym_avoid_outer_meridian m l b')
  have hAdd_forBody : ∀ k l, k ≠ l → ∀ b,
      Disjoint (addedF k b) (fb.B.S3.pkg.lift l).model.toThickened.thickening :=
    fun k l hkl b => ((hUin_forBody k l hkl b).union_left
      ((t28.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_left)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ =>
        (swarmV5FinalM3_A1_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_left)
  have hAdd_punc : ∀ k l b,
      Disjoint (addedF k b) (Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing) :=
    fun k l b => ((hUin_punc k l b).union_left
      ((t28.pipeSet_avoid_bodyPunc k b l).mono_right Set.subset_union_right)).union_left
      (Set.disjoint_iUnion₂_left.mpr fun m _ =>
        (swarmV5FinalM3_A1_sym_avoid_orig_body_punc m2 m l).mono_right Set.subset_union_right)
  have hCap_clear : ∀ k (b : Bool),
      Disjoint (Set.range (if b then (t28.D_capB k).framing else (t28.D_capA k).framing))
        (stage3WhitneyObstacle P fb.B.S3.S.F') := fun k b => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hobs
    have hcoe : (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        (if b then ⇑(t28.D_capB k).framing else ⇑(t28.D_capA k).framing) p := by cases b <;> rfl
    rw [← hcoe] at hobs
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [t28.D_cap_outer_eq k b p hp] at hobs; cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k) ⟨p, rfl⟩ hobs
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k) ⟨p, rfl⟩ hobs
    · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
      · rw [← hq] at hobs; cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_clear k) ⟨q, rfl⟩ hobs
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_clear k) ⟨q, rfl⟩ hobs
      · obtain ⟨l, _, hW⟩ := mem_iUnion₂.mp (t28.pipeSet_sub_W' k b hP)
        exact Set.disjoint_left.mp (m2.W' l).disjoint_K hW hobs
      · obtain ⟨l, _, hSl⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_A1_sym_avoid_obs m2 l) hSl hobs
  have hCap_collar : ∀ k l (b : Bool),
      Disjoint (Set.range (if b then (t28.D_capB k).framing else (t28.D_capA k).framing))
        (Set.range (fb.B.S3.S.outerCollar l).collarMap) := fun k l b => by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hcol
    have hcoe : (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p =
        (if b then ⇑(t28.D_capB k).framing else ⇑(t28.D_capA k).framing) p := by cases b <;> rfl
    rw [← hcoe] at hcol
    by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
    · rw [t28.D_cap_outer_eq k b p hp] at hcol; cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k l) ⟨p, rfl⟩ hcol
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k l) ⟨p, rfl⟩ hcol
    · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
      · rw [← hq] at hcol; cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_collar_clear k l) ⟨q, rfl⟩ hcol
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_collar_clear k l) ⟨q, rfl⟩ hcol
      · exact Set.disjoint_left.mp (t28.pipeSet_avoid_collar k b l) hP hcol
      · obtain ⟨m, _, hSm⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (m2.sym_avoid_collar m l) hSm hcol
  have hCap_int_core : ∀ k (b : Bool),
      Disjoint ((if b then (t28.D_capB k).core else (t28.D_capA k).core) ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (fb.B.S3.pkg.lift k).model.toThickened.coreSurface := fun k b => by
    rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hcore
    have hcoe : (if b then (t28.D_capB k).core else (t28.D_capA k).core) x =
        (if b then ⇑(t28.D_capB k).core else ⇑(t28.D_capA k).core) x := by cases b <;> rfl
    rw [← hcoe] at hcore
    have hthick := (fb.B.S3.pkg.lift k).model.toThickened.coreSurface_subset hcore
    by_cases hxh : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
    · have hout := t28.D_cap_outer_eq k b (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxh
      cases b
      · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_int_disj_core k) ⟨x, hx, hout.symm⟩ hcore
      · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_int_disj_core k) ⟨x, hx, hout.symm⟩ hcore
    · rcases t28.D_cap_inner_core_sub k b x (not_le.mp hxh) with (⟨y, hy, hyEq⟩ | hP) | hS
      · cases b
        · exact Set.disjoint_left.mp (fb.U.meridianA_tubed_int_disj_core k)
            ⟨y, by change ‖(y : Euc 2)‖ < 1; linarith [show ‖(y : Euc 2)‖ < 1 / 2 from hy], hyEq⟩ hcore
        · exact Set.disjoint_left.mp (fb.U.meridianB_tubed_int_disj_core k)
            ⟨y, by change ‖(y : Euc 2)‖ < 1; linarith [show ‖(y : Euc 2)‖ < 1 / 2 from hy], hyEq⟩ hcore
      · exact Set.disjoint_left.mp (t28.pipeSet_avoid_bodyPunc k b k) hP (Or.inl hthick)
      · obtain ⟨m, _, hSm⟩ := mem_iUnion₂.mp hS
        exact Set.disjoint_left.mp (swarmV5FinalM3_A1_sym_avoid_orig_body_punc m2 m k) hSm (Or.inl hthick)
  have hStar_sub : ∀ k, (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (t28.D_capA k).framing ∪ Set.range (t28.D_capB k).framing ⊆
      U_k k ∪ ⋃ l ∈ {l : fb.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun k y hy => by
    have hHit_mem : ∀ (b : Bool) (l : fb.B.S3.S.κ), l ∈ t28.hitIdx k b →
        (U_k k ∩ WEnv l).Nonempty := fun b l hl => by
      obtain ⟨z, hzU, hzW⟩ := t28.hitIdx_meets k b l hl
      refine ⟨z, ?_, Or.inl hzW⟩; cases b; exact Or.inl (Or.inr hzU); exact Or.inr hzU
    have hbranch : ∀ (b : Bool) (p : StandardHandle),
        (if b then (t28.D_capB k).framing else (t28.D_capA k).framing) p ∈
          U_k k ∪ ⋃ l ∈ {l : fb.B.S3.S.κ | (U_k k ∩ WEnv l).Nonempty}, WEnv l := fun b p => by
      by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · rw [t28.D_cap_outer_eq k b p hp]; left; cases b
        · exact Or.inl (Or.inr ⟨p, rfl⟩)
        · exact Or.inr ⟨p, rfl⟩
      · rcases t28.D_cap_inner_sub k b p (not_le.mp hp) with (⟨q, _, hq⟩ | hP) | hS
        · left; rw [← hq]; cases b; exact Or.inl (Or.inr ⟨q, rfl⟩); exact Or.inr ⟨q, rfl⟩
        · obtain ⟨l, hl, hWl⟩ := mem_iUnion₂.mp (t28.pipeSet_sub_W' k b hP)
          exact Or.inr (mem_iUnion₂.mpr ⟨l, hHit_mem b l hl, Or.inl hWl⟩)
        · obtain ⟨l, hl, hSl⟩ := mem_iUnion₂.mp hS
          exact Or.inr (mem_iUnion₂.mpr ⟨l, hHit_mem b l hl, Or.inr (m2.sym_framing_sub_env l hSl)⟩)
    rcases hy with (hB | ⟨p, rfl⟩) | ⟨p, rfl⟩
    · exact Or.inl (Or.inl (Or.inl hB))
    · exact hbranch false p
    · exact hbranch true p
  exact {
    capA := fun k => swarmV5FinalM3LiftCap (t28.D_capA k) (hCap_clear k false) (t28.D_capA_bij k)
      (swarmV5FinalM3_open_disj_bdy k false (t28.D_capA k) (addedF k false)
        (hCap_cases k false) (hAdd_outer k k false false))
    capB := fun k => swarmV5FinalM3LiftCap (t28.D_capB k) (hCap_clear k true) (t28.D_capB_bij k)
      (swarmV5FinalM3_open_disj_bdy k true (t28.D_capB k) (addedF k true)
        (hCap_cases k true) (hAdd_outer k k true true))
    capA_int_disj_core := fun k => hCap_int_core k false
    capB_int_disj_core := fun k => hCap_int_core k true
    transverse_small := fun k =>
      (swarmW13_hasControlDiameter_starUnion3 (fb.U_small_fine k)
        (fun l _ => m2.hW'_env_small_fine l)).mono (hStar_sub k)
    transverse_lf :=
      (swarmW13_locallyFinite_starUnion fb.U.transverse_lf
        (swarmV5FinalM3_A1_locallyFinite_WEnv m2) (swarmV5FinalM3_A1_isCompact_WEnv m2)).subset hStar_sub
    meridianA_raw := fb.U.meridianA_raw
    meridianB_raw := fb.U.meridianB_raw
    meridianA_raw_core_eq := fb.U.meridianA_raw_core_eq
    meridianB_raw_core_eq := fb.U.meridianB_raw_core_eq
    meridianA_tubed := fb.U.meridianA_tubed
    meridianB_tubed := fb.U.meridianB_tubed
    meridianA_dual_tube := fun k =>
      ⟨fb.U.offA k, fb.U.gA k, fb.U.offA_ne k, fb.U.gA_core_rng k, fb.U.meridianA_dual_prep k⟩
    meridianB_dual_tube := fun k =>
      ⟨fb.U.offB k, fb.U.gB k, fb.U.offB_ne k, fb.U.gB_core_rng k, fb.U.meridianB_dual_prep k⟩
    meridianA_tubed_clear := fb.U.meridianA_tubed_clear
    meridianB_tubed_clear := fb.U.meridianB_tubed_clear
    capA_outer_eq := fun k p hp =>
      (t28.D_cap_outer_eq k false p hp).trans (fb.U.meridianA_tubed_outer_eq k p hp)
    capB_outer_eq := fun k p hp =>
      (t28.D_cap_outer_eq k true p hp).trans (fb.U.meridianB_tubed_outer_eq k p hp)
    added := addedF
    cap_cases := hCap_cases
    added_foreign_body := hAdd_forBody
    added_puncture := hAdd_punc
    added_outer_meridian := hAdd_outer
    capA_whitney_clear := fun k => t28.cap_whitney_clear k false
    capB_whitney_clear := fun k => t28.cap_whitney_clear k true
    capA_collar_clear := fun k l => hCap_collar k l false
    capB_collar_clear := fun k l => hCap_collar k l true
    cap_transverse := t28.cap_transverse
    distinct_pair_fill := hDist
    self_pair_fill := hSelf
  }

/-- **Exact Minimal Named Geometric Sub-Lemmas for Final M3 on Amendment A1
(`SwarmV5FinalM3Sublemmas_A1 fb pre m2`)** — 1-to-1 port of `#68`'s `SwarmV5FinalM3Sublemmas`:
- **M3.1 (Ambient framed piping data & clearances)**: `D_capA`, `D_capB`, `D_capA_bij`, `D_capB_bij`,
  `pipeSet`, `hitIdx`, `hitIdx_meets`, `D_cap_outer_eq`, `D_cap_cases`, `pipeSet_sub_W'`,
  `pipeSet_avoid_bodyPunc`, `pipeSet_avoid_collar`, `pipeSet_avoid_outer_meridian`.
- **M3.2 (Whitney-core clearance of piped caps)**: `cap_whitney_clear`.
- **M3.3 (Mutual & self transversality of piped caps)**: `cap_transverse`.
- **M3.4 (Signed algebraic triviality & `η_fill`-controlled Clause-6 fillings avoiding
  `bodyObstacle_v4`)**: `distinct_pair_fill`, `self_pair_fill`. -/
structure SwarmV5FinalM3Sublemmas_A1
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre) where
  D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisA
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
    ((fb.B.S3.pkg.lift k).model.toThickened.basisB
      ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle fb.B.S3.S))
  D_capA_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capA k).extMap (handleToEuc4 p)) ∘ (D_capA k).extMap) (handleToEuc4 p))
  D_capB_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D_capB k).extMap (handleToEuc4 p)) ∘ (D_capB k).extMap) (handleToEuc4 p))
  pipeSet : fb.B.S3.S.κ → Bool → Set M
  hitIdx : fb.B.S3.S.κ → Bool → Set fb.B.S3.S.κ
  hitIdx_meets : ∀ k b l, l ∈ hitIdx k b →
    (Set.range (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) ∩
      Set.range (m2.W' l).framing).Nonempty
  D_cap_outer_eq : ∀ k (b : Bool) (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p
  D_cap_cases : ∀ k (b : Bool) (p : StandardHandle),
    (if b then (D_capB k).framing else (D_capA k).framing) p =
      (if b then (fb.U.meridianB_tubed k).framing else (fb.U.meridianA_tubed k).framing) p ∨
    (if b then (D_capB k).framing else (D_capA k).framing) p ∈
      pipeSet k b ∪ ⋃ l ∈ hitIdx k b, Set.range (m2.sym l).sphere.framing
  pipeSet_sub_W' : ∀ k b, pipeSet k b ⊆ ⋃ l ∈ hitIdx k b, Set.range (m2.W' l).framing
  pipeSet_avoid_bodyPunc : ∀ k b l, Disjoint (pipeSet k b)
    ((fb.B.S3.pkg.lift l).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift l).punctureCap.disc.framing)
  pipeSet_avoid_collar : ∀ k b l,
    Disjoint (pipeSet k b) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  pipeSet_avoid_outer_meridian : ∀ k b l b', Disjoint (pipeSet k b)
    (fb.B.S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  cap_whitney_clear : ∀ k (b : Bool),
    Disjoint (Set.range (if b then (D_capB k).framing else (D_capA k).framing))
      (⋃ l, Set.range (m2.W' l).core)
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2), (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (D_capB k) else discCoreMap4D (D_capA k))
      (if b' then discCoreMap4D (D_capB l) else discCoreMap4D (D_capA l)) x.1 y.1
  distinct_pair_fill : SwarmV5FinalM3DistinctPairFill fb D_capA D_capB
  self_pair_fill : SwarmV5FinalM3SelfPairFill fb D_capA D_capB

/-- Embed exact `SwarmV5FinalM3Sublemmas_A1` into `SwarmV5FinalM3Thinned28_A1`. -/
def SwarmV5FinalM3Sublemmas_A1.toThinned28
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2) :
    SwarmV5FinalM3Thinned28_A1 fb pre m2 where
  D_capA := sub.D_capA
  D_capB := sub.D_capB
  D_capA_bij := sub.D_capA_bij
  D_capB_bij := sub.D_capB_bij
  pipeSet := sub.pipeSet
  hitIdx := sub.hitIdx
  hitIdx_meets := sub.hitIdx_meets
  D_cap_outer_eq := sub.D_cap_outer_eq
  D_cap_inner_sub := fun k b p hp => by
    rcases sub.D_cap_cases k b p with hU | (hP | hS)
    · exact Or.inl (Or.inl ⟨p, hp, by cases b <;> exact hU.symm⟩)
    · exact Or.inl (Or.inr hP)
    · exact Or.inr hS
  D_cap_inner_core_sub := fun k b x hx => by
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    rcases sub.D_cap_cases k b p0 with hU | (hP | hS)
    · left; left; refine ⟨x, hx, ?_⟩; cases b <;> exact hU.symm
    · exact Or.inl (Or.inr (by cases b <;> exact hP))
    · exact Or.inr (by cases b <;> exact hS)
  pipeSet_sub_W' := sub.pipeSet_sub_W'
  pipeSet_avoid_bodyPunc := sub.pipeSet_avoid_bodyPunc
  pipeSet_avoid_collar := sub.pipeSet_avoid_collar
  pipeSet_avoid_outer_meridian := sub.pipeSet_avoid_outer_meridian
  cap_whitney_clear := sub.cap_whitney_clear
  cap_transverse := sub.cap_transverse

/-- Complete 30-field assembly of `SwarmV5TubedCapsPackage m2.S3'` from `SwarmV5FinalM3Sublemmas_A1`. -/
def swarmV5FinalM3_A1_build_tubedCapsPackage
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} (sub : SwarmV5FinalM3Sublemmas_A1 fb pre m2) :
    SwarmV5TubedCapsPackage m2.S3' :=
  swarmV5FinalM3_A1_build_tubedCapsPackage_thinned sub.toThinned28
    sub.distinct_pair_fill sub.self_pair_fill

/-- Gateable Prop-level bundle of the exact minimal named geometric sublemmas for Final M3 on **A1**. -/
def SwarmV5FinalM3SublemmasHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre),
    Nonempty (SwarmV5FinalM3Sublemmas_A1 fb pre m2)

/-- Gateable Prop-level bundle for thinned 28+2 M3 assembly on **A1** (accepts inner `ball 0 (1/2)`
2D segment-dodging reparameterization and normal-fiber thinning). -/
def SwarmV5FinalM3ThinnedHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (m2 : SwarmV5FinalM2_A1 fb pre),
    ∃ t28 : SwarmV5FinalM3Thinned28_A1 fb pre m2,
      SwarmV5FinalM3DistinctPairFill fb t28.D_capA t28.D_capB ∧
      SwarmV5FinalM3SelfPairFill fb t28.D_capA t28.D_capB

/-- **Flagship A1-M3 Floor Theorem #1 (`swarmV5FinalM3_A1_of_sublemmas`)**:
Reduces literal `SwarmV5FinalM3Hyp_A1` to the named geometric piping/cancellation sublemmas
`SwarmV5FinalM3Sublemmas_A1`, discharging all 30 fields of `SwarmV5TubedCapsPackage m2.S3'`. -/
theorem swarmV5FinalM3_A1_of_sublemmas
    (hSub : SwarmV5FinalM3SublemmasHyp_A1) :
    SwarmV5FinalM3Hyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre m2
  obtain ⟨sub⟩ := hSub η_fill P A fb pre m2
  exact ⟨swarmV5FinalM3_A1_build_tubedCapsPackage sub⟩

/-- **Flagship A1-M3 Floor Theorem #2 (`swarmV5Final_m4_A1_of_M2_and_M3sublemmas`)**:
Direct M4 composition into literal `P1AWhitneyCompletionHyp_v5_canon` under Amendment **A1**
(BASE & M1 discharged unconditionally via `swarmV5Final_exists_base_and_m1`). -/
theorem swarmV5Final_m4_A1_of_M2_and_M3sublemmas
    (hM2 : SwarmV5FinalM2Hyp_A1)
    (hSub : SwarmV5FinalM3SublemmasHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3 hM2
    (swarmV5FinalM3_A1_of_sublemmas hSub)

/-- **Thinned A1-M3 Floor Theorem (`swarmV5FinalM3_A1_of_thinned`)**:
Reduces literal `SwarmV5FinalM3Hyp_A1` to `SwarmV5FinalM3ThinnedHyp_A1` (28-field inner-thinned
piping package + 2 Clause-6 filling fields). -/
theorem swarmV5FinalM3_A1_of_thinned
    (hTh : SwarmV5FinalM3ThinnedHyp_A1) :
    SwarmV5FinalM3Hyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A fb pre m2
  obtain ⟨t28, hDist, hSelf⟩ := hTh η_fill P A fb pre m2
  exact ⟨swarmV5FinalM3_A1_build_tubedCapsPackage_thinned t28 hDist hSelf⟩

/-- Direct thinned M4 composition into literal `P1AWhitneyCompletionHyp_v5_canon` under **A1**. -/
theorem swarmV5Final_m4_A1_of_M2_and_M3thinned
    (hM2 : SwarmV5FinalM2Hyp_A1)
    (hTh : SwarmV5FinalM3ThinnedHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon :=
  swarmV5Final_m4_A1_p1aWhitneyCompletionHyp_v5_canon_of_M2_M3 hM2
    (swarmV5FinalM3_A1_of_thinned hTh)

end A1M3ThinnedAndExactSkeleton

#print axioms swarmV5FinalM3_A1_of_sublemmas
#print axioms swarmV5Final_m4_A1_of_M2_and_M3sublemmas
#print axioms swarmV5FinalM3_A1_of_thinned
#print axioms swarmV5Final_m4_A1_of_M2_and_M3thinned

end Poincare4DModern.Core
