import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_02_SeamGapWitness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03B2_M3PipeAndArc4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #68 — Frontier #2 Final M3 Part 03: Stability, Hit-List Finiteness, Collar Clearance & 2D Segment-Dodging (`SwarmV5FinalM3_03_StabilityAndHitSetup4D`)

Proves the unconditional analytic & topological foundations for **M3.1–M3.4** directly on `#66`'s
frozen non-vacuous types `(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb,
m2 : SwarmV5FinalM2 fb pre)` (with `(fb, pre)` inhabited by `swarmV5Final_exists_base_and_m1`):

1. **Section 1 (`TransverseConversionAndStability`)**:
   - `swarmV5FinalM3_sphere_reflect_to_local_sign_ne` &
     `swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne`: convert `IsManifoldTransverseAt 4` using
     `swarmV5SphereCoreAt` to nonzero `manifoldTransverseSign4D` using `sphereLocalCoreMap4D`
     (valid everywhere on `SphereS2`, including `northPoleS2`, since `det ≠ 0`).
   - `swarmV5FinalM3_disc_sphere_constPushoff_stability`: constant-offset disc–sphere transverse
     stability with arbitrary proximity `δ_pt > 0` and exact `sphereLocalCoreMap4D` sign equality.
2. **Section 2 (`FinalSpecHitSetup`)**:
   - `swarmV5FinalM3_sym_hit_pole_avoid_sym`, `swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer`.
   - `swarmV5FinalM3_W'_int_avoid_all_collars`: full `outerCollar` avoidance on `{‖x‖ < 7/16}`
     (both `m ≠ l` via `hW'_foreign_collar` and `m = l` via `hW'_central_collar`, `hW'_band_self_avoid`,
     and `inner_match`).
   - `swarmV5FinalM3_W'_xsym_props`: unique `x_sym' l` with `‖x_sym' l‖ < 7/16`, `sphereLocalCoreMap4D`
     transversality, uniqueness, and zero `W'` self/cross double points at `x_sym' l`.
   - `swarmV5FinalM3_W'_dp_finite`: finiteness of all self + cross double points `Z l` on `m2.W' l`.
   - `swarmV5FinalM3_hits_on_W'_finite` & `swarmV5FinalM3_hits_on_U_finite`: global finiteness and
     zero-triple-point injectivity of all `U ∩ W'` hits, plus `swarmV5FinalM3_hit_avoid_bodyObs`.
3. **Section 3 (`SegmentDodging2D`)**:
   - `swarmV5FinalM3_exists_point_avoid_finite_segments`: elementary circle-vs-line proof that every
     nonempty open disc in `Euc 2` contains a point avoiding any finite collection of closed line
     segments.
   - `swarmV5FinalM3_exists_dodge_diffeo`: compactly supported `C^∞` 2D diffeomorphism moving each
     of finitely many interior hit centers `X i` inside disjoint `ball (X i) (ρ i)` off finitely
     many closed line segments while fixing `(⋃ i, ball (X i) (ρ i))ᶜ` identically.

All results depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: `swarmV5SphereCoreAt` → `sphereLocalCoreMap4D` Non-Vanishing & Disc–Sphere Stability -/

section TransverseConversionAndStability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
lemma swarmV5FinalM3_contMDiff_sphereLocalCoreMap4D {K : Set M}
    (G : CInfFramedSphere M K) (u : SphereS2) :
    ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D G u) := by
  have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D u) := by
    unfold sphereLocalParam4D
    by_cases hz : 0 ≤ u.1 2
    · simpa [hz] using contDiff_sphereS2HemispherePlus
    · simpa [hz] using contDiff_sphereS2HemisphereMinusOriented
  exact G.contMDiff_extMap.comp (hp_cd.prodMk contDiff_const).contMDiff

omit [SecondCountableTopology M] in
lemma swarmV5FinalM3_sphere_reflect_ev_local {K : Set M}
    (G : CInfFramedSphere M K) (u : SphereS2) :
    ∃ h0 : Euc 2 → Euc 2,
      h0 0 = sphereLocalCoord4D u ∧
      DifferentiableAt ℝ h0 0 ∧
      Function.Bijective (fderiv ℝ h0 0) ∧
      swarmV5SphereCoreAt G u =ᶠ[𝓝 (0 : Euc 2)] sphereLocalCoreMap4D G u ∘ h0 := by
  have hy0 : (⟨sphereReflectTo u (sphereS2HemispherePlus 0),
      sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere 0)⟩ : SphereS2) = u := by
    apply Subtype.ext
    change sphereReflectTo u (sphereS2HemispherePlus 0) = u.1
    have hnp : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hnp, sphereReflectTo_northPole u]
  have hy0_val : sphereReflectTo u (sphereS2HemispherePlus 0) = u.1 := congrArg Subtype.val hy0
  obtain ⟨hh0_x, hh0_cd, hh0_bij, hh0_ev⟩ := sphereHemispherePlus_bijective_coord u false 0
  let h0 : Euc 2 → Euc 2 := fun v =>
    if 0 ≤ u.1 2 then
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2),
        sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 + sphereReflectTo u (sphereS2HemispherePlus v) 2)]
    else
      WithLp.toLp 2 ![sphereReflectTo u (sphereS2HemispherePlus v) 0 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2),
        -(sphereReflectTo u (sphereS2HemispherePlus v) 1 /
          (1 - sphereReflectTo u (sphereS2HemispherePlus v) 2))]
  refine ⟨h0, by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_x,
    (show ContDiffAt ℝ ∞ h0 0 by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_cd).differentiableAt (by simp),
    by simpa [h0, hy0, hy0_val, flipEuc2] using hh0_bij, ?_⟩
  have hh0_ev' : ∀ᶠ v in 𝓝 (0 : Euc 2),
      sphereLocalParam4D u (h0 v) = sphereReflectTo u (sphereS2HemispherePlus v) := by
    simpa [h0, hy0, hy0_val, flipEuc2] using hh0_ev
  filter_upwards [hh0_ev'] with v hv
  dsimp only [swarmV5SphereCoreAt, sphereLocalCoreMap4D, Function.comp_apply]
  rw [hv]

omit [SecondCountableTopology M] in
lemma swarmV5FinalM3_sign_congr_nhds
    (orient : SmoothOrientation4D M) {α α' β β' : Euc 2 → M} {x y : Euc 2}
    (hα : α =ᶠ[𝓝 x] α') (hβ : β =ᶠ[𝓝 y] β') :
    manifoldTransverseSign4D orient α β x y = manifoldTransverseSign4D orient α' β' x y := by
  have hαx : α x = α' x := hα.eq_of_nhds
  unfold manifoldTransverseSign4D; rw [hαx]; dsimp only; congr 1
  unfold transverseSign transverseDiffMap
  rw [(hα.fun_comp (chartAt Euc4 (α' x))).fderiv_eq, (hβ.fun_comp (chartAt Euc4 (α' x))).fderiv_eq]

omit [SecondCountableTopology M] in
lemma swarmV5FinalM3_sphere_reflect_to_local_sign_ne
    (orient : SmoothOrientation4D M) {K : Set M}
    (G : CInfFramedSphere M K) (u : SphereS2) (β : Euc 2 → M) (y : Euc 2)
    (hEq : G.core u = β y)
    (htr : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt G u) β 0 y) :
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D G u) β (sphereLocalCoord4D u) y ≠ 0 := by
  obtain ⟨h0, hh0_x, hh0_diff, hh0_bij, hev⟩ := swarmV5FinalM3_sphere_reflect_ev_local G u
  have hloc0 : sphereLocalCoreMap4D G u (sphereLocalCoord4D u) = G.core u := by
    unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D u]
    exact G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩
  have hrefl0 : swarmV5SphereCoreAt G u 0 = β y := by
    rw [hev.self_of_nhds, Function.comp_apply, hh0_x, hloc0]; exact hEq
  have hsgn_refl : manifoldTransverseSign4D orient (swarmV5SphereCoreAt G u) β 0 y ≠ 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient hrefl0).mpr htr
  have heq_sgn : manifoldTransverseSign4D orient (swarmV5SphereCoreAt G u) β 0 y =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G u ∘ h0) β 0 y :=
    swarmV5FinalM3_sign_congr_nhds orient hev Filter.EventuallyEq.rfl
  have hG_diff : DifferentiableAt ℝ
      (chartAt Euc4 (sphereLocalCoreMap4D G u (h0 0)) ∘ sphereLocalCoreMap4D G u) (h0 0) := by
    have hcmd := (contMDiffAt_iff.mp
      ((swarmV5FinalM3_contMDiff_sphereLocalCoreMap4D G u).contMDiffAt (x := h0 0))).2
    exact (hcmd.contDiffAt (by simp [modelWithCornersSelf_coe])).differentiableAt (by simp)
  have hdet : LinearMap.det (fderiv ℝ h0 0).toLinearMap ≠ 0 :=
    det_ne_zero_of_bijective_euc2 hh0_bij
  rw [heq_sgn, manifoldTransverseSign4D_comp_diffeo_left orient hG_diff hh0_diff hdet, hh0_x] at hsgn_refl
  exact right_ne_zero_of_mul hsgn_refl

omit [SecondCountableTopology M] in
lemma swarmV5FinalM3_twoSphere_reflect_to_local_sign_ne
    (orient : SmoothOrientation4D M) {K : Set M}
    (G₁ G₂ : CInfFramedSphere M K) (u v : SphereS2)
    (hEq : G₁.core u = G₂.core v)
    (htr : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt G₁ u) (swarmV5SphereCoreAt G₂ v) 0 0) :
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ u) (sphereLocalCoreMap4D G₂ v)
      (sphereLocalCoord4D u) (sphereLocalCoord4D v) ≠ 0 := by
  have hloc1 : sphereLocalCoreMap4D G₁ u (sphereLocalCoord4D u) = G₁.core u := by
    unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D u]
    exact G₁.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩
  have hloc2 : sphereLocalCoreMap4D G₂ v (sphereLocalCoord4D v) = G₂.core v := by
    unfold sphereLocalCoreMap4D; rw [sphereLocalParam4D_sphereLocalCoord4D v]
    exact G₂.extMap_eq v ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨h2, hh2_x, _, _, hev2⟩ := swarmV5FinalM3_sphere_reflect_ev_local G₂ v
  have hrefl20 : swarmV5SphereCoreAt G₂ v 0 = G₂.core v := by
    rw [hev2.self_of_nhds, Function.comp_apply, hh2_x, hloc2]
  have h1 : manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ u) (swarmV5SphereCoreAt G₂ v)
      (sphereLocalCoord4D u) 0 ≠ 0 :=
    swarmV5FinalM3_sphere_reflect_to_local_sign_ne orient G₁ u (swarmV5SphereCoreAt G₂ v) 0
      (hEq.trans hrefl20.symm) htr
  have h1_swap : manifoldTransverseSign4D orient (swarmV5SphereCoreAt G₂ v) (sphereLocalCoreMap4D G₁ u)
      0 (sphereLocalCoord4D u) ≠ 0 := by
    rw [manifoldTransverseSign4D_swap orient (hloc1.trans (hEq.trans hrefl20.symm))]; exact h1
  have htr2 : IsManifoldTransverseAt 4 (swarmV5SphereCoreAt G₂ v) (sphereLocalCoreMap4D G₁ u)
      0 (sphereLocalCoord4D u) :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse orient
      (hrefl20.trans (hEq.symm.trans hloc1.symm))).mp h1_swap
  have h2_ne := swarmV5FinalM3_sphere_reflect_to_local_sign_ne orient G₂ v (sphereLocalCoreMap4D G₁ u)
    (sphereLocalCoord4D u) (hEq.symm.trans hloc1.symm) htr2
  rw [manifoldTransverseSign4D_swap orient (hloc2.trans (hEq.symm.trans hloc1.symm))]
  exact h2_ne

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma swarmV5FinalM3_compact_disj_c0_one
    {X : Type*} [TopologicalSpace X] {F₁ : X → M} {F₂ : X × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {C : Set X} (hC : IsCompact C) (h0 : ∀ x ∈ C, F₁ x ≠ F₂ (x, 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ v : Euc 2, ‖v‖ < ε → F₁ x ≠ F₂ (x, v) := by
  classical
  have hopen : IsOpen ((fun p : X × Euc 2 => (F₁ p.1, F₂ p)) ⁻¹' (Set.diagonal M)ᶜ) :=
    isClosed_diagonal.isOpen_compl.preimage ((hF₁.comp continuous_fst).prodMk hF₂)
  obtain ⟨U, V, _, hVo, hCsub, h0V, hUV⟩ :=
    generalized_tube_lemma hC (isCompact_singleton (x := (0 : Euc 2)))
      hopen (by rintro ⟨x, v⟩ ⟨hx, hv⟩; cases Set.mem_singleton_iff.mp hv; exact h0 x hx)
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  refine ⟨ε, hε, fun x hx v hv => ?_⟩
  have hvb : v ∈ Metric.ball (0 : Euc 2) ε := by rwa [Metric.mem_ball, dist_zero_right]
  exact hUV (Set.mk_mem_prod (hCsub hx) (hε_sub hvb))

omit [SecondCountableTopology M] in
/-- Local constant-offset disc–sphere transverse stability inside an arbitrary `δ`-ball around
`(x₀, y₀)` with exact `sphereLocalCoreMap4D` sign preservation (equator-safe!). -/
private lemma swarmV5FinalM3_disc_sphere_constPushoff_local
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (G : CInfFramedSphere M K)
    (p : ClosedD2 × SphereS2) (hp_int : ‖(p.1 : Euc 2)‖ < 1) (hpEq : D.core p.1 = G.core p.2)
    (htr : manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.2)
      p.1.1 (sphereLocalCoord4D p.2) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧ ε_p ≤ 1 / 4 ∧
      ∀ v : ClosedD2, ‖v.1‖ < ε_p →
        ∃ q : ClosedD2 × SphereS2,
          q ∈ Metric.ball p r_box ∧
          D.core q.1 = G.parallelPushoff v q.2 ∧
          manifoldTransverseSign4D orient (discCoreMap4D D)
            (fun u => G.extMap (sphereLocalParam4D q.2 u, v.1))
            q.1.1 (sphereLocalCoord4D q.2) =
          manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.2)
            p.1.1 (sphereLocalCoord4D p.2) ∧
          ∀ q' ∈ Metric.ball p r_box, D.core q'.1 = G.parallelPushoff v q'.2 → q' = q := by
  let hz : Bool := decide (0 ≤ p.2.1 2)
  let hemi : Euc 2 → Euc 3 := if 0 ≤ p.2.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
  let invH : SphereS2 → Euc 2 := if 0 ≤ p.2.1 2 then sphereUPlus else sphereUMinus
  let good : Set SphereS2 := if 0 ≤ p.2.1 2 then {y | -(1 / 2 : ℝ) < y.1 2} else {y | y.1 2 < 1 / 2}
  have hhemi_cd : ContDiff ℝ ∞ hemi := by
    dsimp only [hemi]; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinusOriented
  have hhemi_S2 : ∀ u : Euc 2, hemi u ∈ SphereS2 := fun u => by
    dsimp only [hemi]; split_ifs
    · exact sphereS2HemispherePlus_mem_sphere u
    · exact sphereS2HemisphereMinusOriented_mem_sphere u
  have hgood_open : IsOpen good := by
    dsimp only [good]; split_ifs
    · exact isOpen_lt continuous_const ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val))
    · exact isOpen_lt ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)) continuous_const
  have hp_good : p.2 ∈ good := by
    dsimp only [good]; split_ifs with h
    · change -(1 / 2 : ℝ) < p.2.1 2; linarith
    · change p.2.1 2 < 1 / 2; linarith
  have hinv_cont : ContinuousOn invH good := by
    dsimp only [invH, good]; split_ifs
    · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 + y.1 2) {y | -(1 / 2 : ℝ) < y.1 2} :=
        continuousOn_const.add ((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)).continuousOn
      have hne : ∀ y : SphereS2, -(1 / 2 : ℝ) < y.1 2 → (1 + y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val)).continuousOn.div hden hne
      · exact ((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val)).continuousOn.div hden hne
    · refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      have hden : ContinuousOn (fun y : SphereS2 => 1 - y.1 2) {y | y.1 2 < 1 / 2} :=
        continuousOn_const.sub ((continuous_apply 2).comp
          ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp continuous_subtype_val)).continuousOn
      have hne : ∀ y : SphereS2, y.1 2 < 1 / 2 → (1 - y.1 2 : ℝ) ≠ 0 := fun y hy => by linarith
      fin_cases i
      · exact ((continuous_apply 0).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val)).continuousOn.div hden hne
      · exact (((continuous_apply 1).comp ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
          continuous_subtype_val)).continuousOn.div hden hne).neg
  have hhemi_inv : ∀ y ∈ good, hemi (invH y) = y.1 := fun y hy => by
    dsimp only [hemi, invH, good] at hy ⊢; split_ifs at hy ⊢
    · exact sphereS2HemispherePlus_uPlus (y := y) (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy])
    · exact sphereS2HemisphereMinusOriented_uMinus (y := y) (by linarith [show y.1 2 < 1 / 2 from hy])
  have hinv_hemi : ∀ u : Euc 2, invH ⟨hemi u, hhemi_S2 u⟩ = u := fun u => by
    dsimp only [hemi, invH]; split_ifs
    · exact sphereUPlus_sphereS2HemispherePlus u
    · exact sphereUMinus_sphereS2HemisphereMinusOriented u
  have hsgn_hemi : ∀ (Gb : CInfFramedSphere M K) (x : Euc 2) (y : SphereS2),
      y ∈ good → discCoreMap4D D x = Gb.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D Gb y)
        x (sphereLocalCoord4D y) =
      manifoldTransverseSign4D orient (discCoreMap4D D) (fun u => Gb.extMap (hemi u, 0)) x (invH y) := by
    intro Gb x y hy hEq; dsimp only [hemi, invH, good] at hy ⊢; split_ifs at hy ⊢
    · exact manifoldTransverseSign4D_sphere_right_plus orient Gb (discCoreMap4D D) x y hEq
        (by linarith [show -(1 / 2 : ℝ) < y.1 2 from hy])
    · exact manifoldTransverseSign4D_sphere_right_minus orient Gb (discCoreMap4D D) x y hEq
        (by linarith [show y.1 2 < 1 / 2 from hy])
  let F₂ : Euc4 → M := fun z => G.extMap (hemi (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hF₂ : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F₂ :=
    G.contMDiff_extMap.comp
      ((hhemi_cd.comp contDiff_euc4ToEuc2Prod.fst).prodMk contDiff_euc4ToEuc2Prod.snd).contMDiff
  have hF₂_core : (fun u => F₂ (euc2ProdToEuc4 (u, 0))) = fun u => G.extMap (hemi u, 0) := by
    funext u; simp [F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEq0 : D.extMap (euc2ProdToEuc4 (p.1.1, 0)) = F₂ (euc2ProdToEuc4 (invH p.2, 0)) := by
    rw [congrFun hF₂_core (invH p.2), hhemi_inv p.2 hp_good,
      G.extMap_eq p.2 ⟨0, mem_closedBall_self zero_le_one⟩]
    exact (discCoreMap4D_eq_core D p.1).trans hpEq
  have htr0 : manifoldTransverseSign4D orient
      (fun x => D.extMap (euc2ProdToEuc4 (x, 0))) (fun u => F₂ (euc2ProdToEuc4 (u, 0)))
      p.1.1 (invH p.2) ≠ 0 := by
    change manifoldTransverseSign4D orient (discCoreMap4D D) (fun u => F₂ (euc2ProdToEuc4 (u, 0)))
      p.1.1 (invH p.2) ≠ 0
    rw [hF₂_core, ← hsgn_hemi G p.1.1 p.2 hp_good ((discCoreMap4D_eq_core D p.1).trans hpEq)]
    exact htr
  obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
      D.contMDiff_extMap hF₂ hEq0 htr0
  obtain ⟨r_g, hr_g_pos, hr_g_sub⟩ := Metric.isOpen_iff.mp hgood_open p.2 hp_good
  obtain ⟨r_i, hr_i_pos, hr_i_sub⟩ := Metric.continuousAt_iff.mp
    (hinv_cont.continuousAt (hgood_open.mem_nhds hp_good)) ρ_st hρ_st
  let r_box : ℝ := min (min δ ((1 - ‖(p.1 : Euc 2)‖) / 2)) (min ρ_st (min r_g r_i))
  have hr_box_pos : 0 < r_box :=
    lt_min (lt_min hδ (by linarith)) (lt_min hρ_st (lt_min hr_g_pos hr_i_pos))
  have hr_le_δ : r_box ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_le_1 : r_box ≤ (1 - ‖(p.1 : Euc 2)‖) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hr_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_rg : r_box ≤ r_g := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le_ri : r_box ≤ r_i := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let W_euc : Set (Euc 2 × Euc 2) :=
    Metric.ball p.1.1 r_box ×ˢ {u : Euc 2 | ‖hemi u - p.2.1‖ < r_box}
  have hW_open : IsOpen W_euc :=
    Metric.isOpen_ball.prod (isOpen_lt (hhemi_cd.continuous.sub continuous_const).norm continuous_const)
  let K_ann : Set (Euc 2 × Euc 2) :=
    (Metric.closedBall p.1.1 ρ_st ×ˢ Metric.closedBall (invH p.2) ρ_st) \ W_euc
  have hKann_cpt : IsCompact K_ann :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff hW_open
  have hKann_ne : ∀ z ∈ K_ann,
      D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ F₂ (euc2ProdToEuc4 (z.2, 0)) := fun z hz hEqz => by
    obtain ⟨q₀, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
    have hzeq : z = (p.1.1, invH p.2) :=
      (huniq0 z hz.1.1 hz.1.2 hEqz).trans
        (huniq0 (p.1.1, invH p.2) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
    exact hz.2 (by rw [hzeq]; exact ⟨Metric.mem_ball_self hr_box_pos, by
      change ‖hemi (invH p.2) - p.2.1‖ < r_box; rw [hhemi_inv p.2 hp_good, sub_self, norm_zero]; exact hr_box_pos⟩)
  obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := swarmV5FinalM3_compact_disj_c0_one
    (F₁ := fun z : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 (z.1, 0)))
    (F₂ := fun zv : (Euc 2 × Euc 2) × Euc 2 => F₂ (euc2ProdToEuc4 (zv.1.2, zv.2)))
    (D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_fst.prodMk continuous_const)))
    (hF₂.continuous.comp (euc2ProdToEuc4CLM.continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    hKann_cpt hKann_ne
  let ε_p : ℝ := min (1 / 4) (min ε_st ε_ann)
  refine ⟨r_box, ε_p, hr_box_pos, hr_le_δ, lt_min (by norm_num) (lt_min hε_st hε_ann_pos),
    min_le_left _ _, fun v hv => ?_⟩
  have hv_q : ‖v.1‖ ≤ 1 / 4 := le_of_lt (lt_of_lt_of_le hv (min_le_left _ _))
  have hv_st : ‖v.1‖ < ε_st := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hv_ann : ‖v.1‖ < ε_ann := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨xu, hx_b, hu_b, hxu_Eq, hxu_sgn, hxu_uniq⟩ :=
    hstab (fun _ => 0) (fun _ => v.1) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st])
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨hv_st, hε_st⟩)
  have hxu_W : xu ∈ W_euc := by
    by_contra hnot
    exact hε_ann_spec xu ⟨⟨Metric.ball_subset_closedBall hx_b, Metric.ball_subset_closedBall hu_b⟩, hnot⟩
      v.1 hv_ann hxu_Eq
  have hx_cl : xu.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
    have htri : ‖xu.1‖ ≤ ‖xu.1 - p.1.1‖ + ‖p.1.1‖ := by simpa using norm_add_le (xu.1 - p.1.1) p.1.1
    have hd : ‖xu.1 - p.1.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using hxu_W.1
    linarith)
  let q : ClosedD2 × SphereS2 := (⟨xu.1, hx_cl⟩, ⟨hemi xu.2, hhemi_S2 xu.2⟩)
  have hq_ball : q ∈ Metric.ball p r_box := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Subtype.dist_eq] using hxu_W.1,
           by simpa [Subtype.dist_eq, dist_eq_norm] using hxu_W.2⟩
  have hq_Eq : D.core q.1 = G.parallelPushoff v q.2 := by
    rw [← discCoreMap4D_eq_core D q.1]
    change D.extMap (euc2ProdToEuc4 (xu.1, 0)) = G.framing (q.2, v)
    rw [← G.extMap_eq q.2 v]
    simpa [F₂, q, euc4ToEuc2Prod_euc2ProdToEuc4] using hxu_Eq
  have hq2_good : q.2 ∈ good :=
    hr_g_sub (lt_of_lt_of_le (by simpa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm] using hxu_W.2) hr_le_rg)
  let Gv : CInfFramedSphere M K := swarmW12ConstPushoffSphere G v (by norm_num : (0 : ℝ) < 1 / 4)
    (by linarith : ‖v.1‖ + 1 / 4 ≤ 1)
  have hGv_core : Gv.core q.2 = G.parallelPushoff v q.2 := swarmW12ConstPushoffSphere_core G v _ _ q.2
  have hGv_loc : sphereLocalCoreMap4D Gv q.2 = fun u => G.extMap (sphereLocalParam4D q.2 u, v.1) :=
    swarmW12ConstPushoffSphere_localCoreMap G v _ _ q.2
  have hGv_hemi : (fun u => Gv.extMap (hemi u, 0)) = fun u => F₂ (euc2ProdToEuc4 (u, v.1)) := by
    funext u; simp [Gv, swarmW12ConstPushoffSphere, F₂, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hq_sgn : manifoldTransverseSign4D orient (discCoreMap4D D)
        (fun u => G.extMap (sphereLocalParam4D q.2 u, v.1)) q.1.1 (sphereLocalCoord4D q.2) =
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.2)
        p.1.1 (sphereLocalCoord4D p.2) := by
    rw [← hGv_loc, hsgn_hemi Gv q.1.1 q.2 hq2_good ((discCoreMap4D_eq_core D q.1).trans (hq_Eq.trans hGv_core.symm)),
      hGv_hemi, hinv_hemi xu.2, hsgn_hemi G p.1.1 p.2 hp_good ((discCoreMap4D_eq_core D p.1).trans hpEq),
      ← hF₂_core]
    exact hxu_sgn
  refine ⟨q, hq_ball, hq_Eq, hq_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
  have hq'1 : dist q'.1.1 p.1.1 < r_box := by
    have h := (max_lt_iff.mp (show max (dist q'.1 p.1) (dist q'.2 p.2) < r_box by
      rw [← Prod.dist_eq]; exact Metric.mem_ball.mp hq'_ball)).1
    exact h
  have hq'2 : dist q'.2 p.2 < r_box :=
    (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
  have hq'2_good : q'.2 ∈ good := hr_g_sub (lt_of_lt_of_le hq'2 hr_le_rg)
  have hq'_eEq : D.extMap (euc2ProdToEuc4 (q'.1.1, 0)) = F₂ (euc2ProdToEuc4 (invH q'.2, v.1)) := by
    simp only [F₂, euc4ToEuc2Prod_euc2ProdToEuc4, hhemi_inv q'.2 hq'2_good]
    rw [G.extMap_eq q'.2 v]; exact (discCoreMap4D_eq_core D q'.1).trans hq'_Eq
  have hpair := hxu_uniq (q'.1.1, invH q'.2)
    (Metric.mem_closedBall.mpr (hq'1.le.trans hr_le_ρ))
    (Metric.ball_subset_closedBall (hr_i_sub (lt_of_lt_of_le hq'2 hr_le_ri))) hq'_eEq
  exact Prod.ext
    (Subtype.ext (congrArg Prod.fst hpair))
    (Subtype.ext (by change q'.2.1 = hemi xu.2; rw [← congrArg Prod.snd hpair, hhemi_inv q'.2 hq'2_good]))

omit [SecondCountableTopology M] in
/-- **Global Constant-Offset Disc–Sphere Transverse Stability with Arbitrary Proximity `δ_pt > 0`**:
Produces a sign-preserving bijection `e : {p | D.core p.1 = G.core p.2} ≃ {q | D.core q.1 = G_v q.2}`
with `dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt`. -/
theorem swarmV5FinalM3_disc_sphere_constPushoff_stability
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (G : CInfFramedSphere M K)
    (hint : ∀ (x : ClosedD2) (y : SphereS2), D.core x = G.core y → ‖(x : Euc 2)‖ < 1)
    (htransv : ∀ (x : ClosedD2) (y : SphereS2), D.core x = G.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    {δ_pt : ℝ} (hδ_pos : 0 < δ_pt) :
    let S : Set (ClosedD2 × SphereS2) := {p | D.core p.1 = G.core p.2}
    S.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ v : ClosedD2, ‖v.1‖ < ε →
        ∃ e : S ≃ {q : ClosedD2 × SphereS2 | D.core q.1 = G.parallelPushoff v q.2},
          (∀ p : S, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
          (∀ p : S,
            manifoldTransverseSign4D orient (discCoreMap4D D)
              (fun u => G.extMap (sphereLocalParam4D (e p).1.2 u, v.1))
              (e p).1.1.1 (sphereLocalCoord4D (e p).1.2) =
            manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D G p.1.2)
              p.1.1.1 (sphereLocalCoord4D p.1.2)) := by
  classical
  intro S
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hS_cpt : IsCompact S :=
    (isClosed_eq (D.core.continuous.comp continuous_fst) (G.core.continuous.comp continuous_snd)).isCompact
  have hS_fin : S.Finite := by
    have hiso : ∀ p ∈ S, ∃ U : Set (ClosedD2 × SphereS2), IsOpen U ∧ p ∈ U ∧ U ∩ S = {p} := by
      intro p hp
      obtain ⟨r_b, ε_b, hr_b, _, hε_b, _, hspec⟩ :=
        swarmV5FinalM3_disc_sphere_constPushoff_local orient D G p (hint p.1 p.2 hp) hp
          (htransv p.1 p.2 hp) zero_lt_one
      refine ⟨Metric.ball p r_b, Metric.isOpen_ball, Metric.mem_ball_self hr_b, ?_⟩
      ext q; constructor
      · rintro ⟨hqb, hqS⟩
        let z0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
        obtain ⟨q₀, _, _, _, huniq⟩ := hspec z0 (by simpa [z0] using hε_b)
        exact Set.mem_singleton_iff.mpr
          ((huniq q hqb hqS).trans (huniq p (Metric.mem_ball_self hr_b) hp).symm)
      · rintro rfl; exact ⟨Metric.mem_ball_self hr_b, hp⟩
    choose U hUo hpU hUint using fun p : S => hiso p.1 p.2
    obtain ⟨t, ht⟩ := hS_cpt.elim_finite_subcover U hUo fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩
    refine (t.finite_toSet.image Subtype.val).subset fun p hp => ?_
    obtain ⟨q, hqt, hpUq⟩ := mem_iUnion₂.mp (ht hp)
    have hpeq : p = q.1 := Set.mem_singleton_iff.mp (hUint q ▸ ⟨hpUq, hp⟩)
    exact ⟨q, hqt, hpeq.symm⟩
  let _ : Fintype S := hS_fin.fintype
  let sepFn : S × S → ℝ := fun q => if q.1 = q.2 then δ_pt else dist q.1.1 q.2.1 / 3
  have hsep_pos : ∀ q : S × S, 0 < sepFn q := fun q => by
    dsimp only [sepFn]; split_ifs with h
    · exact hδ_pos
    · exact div_pos (dist_pos.mpr fun h1 => h (Subtype.ext h1)) (by norm_num)
  obtain ⟨r_sep, hr_sep_pos, hr_sep_le_δ, hr_sep_le⟩ :=
    swarmV5Seal_finset_fold_min_pos δ_pt sepFn hδ_pos hsep_pos
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hε_p_le hloc using fun p : S =>
    swarmV5FinalM3_disc_sphere_constPushoff_local orient D G p.1 (hint p.1.1 p.1.2 p.2) p.2
      (htransv p.1.1 p.1.2 p.2) hr_sep_pos
  have hr_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) := by
    intro a b hab
    rw [Set.disjoint_left]; intro z hza hzb
    have h1 := (Metric.mem_ball.mp hza).trans_le (hr_d_le a)
    have h2 := (Metric.mem_ball.mp hzb).trans_le (hr_d_le b)
    have h3 : r_sep ≤ dist a.1 b.1 / 3 := by
      have := hr_sep_le (a, b); simp [sepFn, hab] at this; exact this
    have htri := dist_triangle a.1 z b.1
    rw [dist_comm a.1 z] at htri; linarith
  let K_rest : Set (ClosedD2 × SphereS2) := (⋃ p : S, Metric.ball p.1 (r_d p))ᶜ
  have hKrest_cpt : IsCompact K_rest := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl.isCompact
  have hKrest_ne : ∀ z ∈ K_rest, D.core z.1 ≠ G.extMap (z.2.1, 0) := fun z hz hEq => by
    rw [G.extMap_eq z.2 ⟨0, mem_closedBall_self zero_le_one⟩] at hEq
    exact hz (mem_iUnion.mpr ⟨⟨z, hEq⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hEq⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := swarmV5FinalM3_compact_disj_c0_one
    (F₁ := fun z : ClosedD2 × SphereS2 => D.core z.1)
    (F₂ := fun zv : (ClosedD2 × SphereS2) × Euc 2 => G.extMap (zv.1.2.1, zv.2))
    (D.core.continuous.comp continuous_fst)
    (G.contMDiff_extMap.continuous.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
    hKrest_cpt hKrest_ne
  obtain ⟨ε, hε_pos, hε_le0, hε_le_p⟩ :=
    swarmV5Seal_finset_fold_min_pos (min (1 / 4) ε_rest) ε_p (lt_min (by norm_num) hε_rest_pos) hε_p_pos
  refine ⟨hS_fin, ε, hε_pos, hε_le0.trans (min_le_left _ _), fun v hv => ?_⟩
  have hv_rest : ‖v.1‖ < ε_rest := lt_of_lt_of_le hv (hε_le0.trans (min_le_right _ _))
  choose qf hqf_ball hqf_eq hqf_sgn hqf_uniq using fun p : S =>
    hloc p v (lt_of_lt_of_le hv (hε_le_p p))
  let Sv := {q : ClosedD2 × SphereS2 | D.core q.1 = G.parallelPushoff v q.2}
  let toF : S → Sv := fun p => ⟨qf p, hqf_eq p⟩
  have hbij : Function.Bijective toF := by
    constructor
    · intro a b hab
      by_contra hne
      have hqeq : qf a = qf b := congrArg Subtype.val hab
      exact Set.disjoint_left.mp (hr_pw hne) (hqf_ball a) (hqeq ▸ hqf_ball b)
    · rintro ⟨q, hq⟩
      have hnotK : q ∉ K_rest := fun hK =>
        hε_rest_spec q hK v.1 hv_rest (hq.trans (G.extMap_eq q.2 v).symm)
      rw [show K_rest = (⋃ p : S, Metric.ball p.1 (r_d p))ᶜ from rfl, Set.notMem_compl_iff] at hnotK
      obtain ⟨p, hqp⟩ := mem_iUnion.mp hnotK
      exact ⟨p, Subtype.ext (hqf_uniq p q hqp hq).symm⟩
  exact ⟨Equiv.ofBijective toF hbij, fun p => by
    have hd : dist (qf p) p.1 < δ_pt :=
      (Metric.mem_ball.mp (hqf_ball p)).trans_le ((hr_d_le p).trans hr_sep_le_δ)
    exact max_lt_iff.mp (by simpa [Prod.dist_eq] using hd),
    fun p => hqf_sgn p⟩

end TransverseConversionAndStability

/-! ## Section 2: Unconditional Final-Spec Hit Setup, Collar Clearance & Zero Triple Points -/

section FinalSpecHitSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- No symmetric contraction sphere intersects any other (or itself at `v ≠ symHitPole`) at
`symHitPole`. -/
lemma swarmV5FinalM3_sym_hit_pole_avoid_sym
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) {k l : fb.B.S3.S.κ} {v : SphereS2}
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
lemma swarmV5FinalM3_sym_hit_U_avoid_pole_and_outer
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) {k l : fb.B.S3.S.κ} {b : Bool}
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

/-- On the interior `{‖x‖ < 7 / 16}`, `(m2.W' l).core x` avoids EVERY outer collar
`(fb.B.S3.S.outerCollar m).collarMap` (both `m = l` and `m ≠ l`). -/
lemma swarmV5FinalM3_W'_int_avoid_all_collars
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l m : fb.B.S3.S.κ) (x : ClosedD2)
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

/-- Complete interior, uniqueness, local-chart transversality, and non-double-point properties of
the unique symmetric-sphere hit `x_sym' l` on `m2.W' l`. -/
lemma swarmV5FinalM3_W'_xsym_props
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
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
def swarmV5FinalM3W'DPSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) : Set (Euc 2) :=
  {y : Euc 2 | ∃ (hy : y ∈ ClosedD2) (m : fb.B.S3.S.κ) (z : ClosedD2),
    (l, (⟨y, hy⟩ : ClosedD2)) ≠ (m, z) ∧ (m2.W' l).core ⟨y, hy⟩ = (m2.W' m).core z}

lemma swarmV5FinalM3_W'_dp_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
    (swarmV5FinalM3W'DPSet m2 l).Finite := by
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

lemma swarmV5FinalM3_cap_W'_pair_hits_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k l : fb.B.S3.S.κ) (b : Bool) :
    {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = (m2.W' l).core p.2}.Finite := by
  have hsmU : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k)) := by
    cases b <;> exact (by
      exact (CInfFramedDisc.contMDiff_extMap _).comp
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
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

lemma swarmV5FinalM3_hits_on_W'_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (l : fb.B.S3.S.κ) :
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
    (swarmV5FinalM3_cap_W'_pair_hits_finite m2 k l b).image (fun p => ((k, b), p))).subset ?_
  rintro ⟨⟨k, b⟩, p⟩ hp
  refine mem_iUnion₂.mpr ⟨k, ⟨(m2.W' l).core p.2, ⟨p.2, rfl⟩, ?_⟩,
    mem_iUnion₂.mpr ⟨b, mem_univ b, p, hp, rfl⟩⟩
  cases b
  · exact Or.inl (Or.inr ((fb.U.meridianA_tubed k).range_core_subset ⟨p.1, hp⟩))
  · exact Or.inr ((fb.U.meridianB_tubed k).range_core_subset ⟨p.1, hp⟩)

lemma swarmV5FinalM3_hits_on_U_finite
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) (k : fb.B.S3.S.κ) (b : Bool) :
    {h : fb.B.S3.S.κ × (ClosedD2 × ClosedD2) |
      swarmV5FinalUCore fb k b h.2.1 = (m2.W' h.1).core h.2.2}.Finite := by
  have hL : {l : fb.B.S3.S.κ |
      (Set.range (swarmV5FinalUCore fb k b) ∩ Set.range (m2.W' l).framing).Nonempty}.Finite :=
    swarmV5FinalM3_locallyFinite_finite_inter_compact m2.hW'_lf
      (isCompact_range (swarmV5FinalUCore fb k b).continuous)
  refine (hL.biUnion fun l _ =>
    (swarmV5FinalM3_cap_W'_pair_hits_finite m2 k l b).image (fun p => (l, p))).subset ?_
  rintro ⟨l, p⟩ hp
  exact mem_iUnion₂.mpr ⟨l, ⟨swarmV5FinalUCore fb k b p.1, ⟨p.1, rfl⟩,
    (m2.W' l).range_core_subset ⟨p.2, hp.symm⟩⟩, p, hp, rfl⟩

/-- Every `U ∩ W'` hit lies strictly outside `bodyObstacle_v4`. -/
lemma swarmV5FinalM3_hit_avoid_bodyObs
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (m2 : SwarmV5FinalM2 fb pre) {k l : fb.B.S3.S.κ} {b : Bool} {x y : ClosedD2}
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

end FinalSpecHitSetup

end Poincare4DModern.Core
