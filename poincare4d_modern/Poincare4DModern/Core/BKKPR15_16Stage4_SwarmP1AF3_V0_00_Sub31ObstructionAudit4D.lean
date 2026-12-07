import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D

/-!
# Frontier #3 Stage-4 `Sub3.1` Obstruction Audit
(`BKKPR15_16Stage4_SwarmP1AF3_V0_00_Sub31ObstructionAudit4D`)

Proves an unconditional empty-type obstruction in `05C_Sub3Reduction4D.lean`'s
`Extra05SecondSphereFamilyGen.hHit_unique`:

```lean
hHit_unique : ∀ m (y : SphereS2),
  (sphere m).core y ∈ S1.B.swarmRetainedBase S1.ρ m → y = u_hit m
```

Because `S1.B.swarmRetainedBase S1.ρ m` is a **4-dimensional tubular neighborhood**
`(S1.B.base m).F (S1.ρ m) '' (handleToEuc4 '' {p : StandardHandle | ∀ j, (S1.δ m).1 j ≤ ‖p.1 - (S1.C m).u j‖})`
(not its 2D core), any `Extra05SecondSphereFamilyGen` whose `x_hit m ∈ OpenD2` lies in the
punctured retained core (`∀ j, (S1.δ m).1 j ≤ ‖x_hit m - (S1.C m).u j‖`) forces
`(sphere m).core (u_hit m)` to lie in the **4D open interior** of `S1.B.swarmRetainedBase S1.ρ m`
(using `hDisj_tor`, `(S1.t m).hbase_inter_torus`, and `(S1.B.base m).chartOK (S1.ρ m)`'s bijective
`fderiv`). By continuity of `(sphere m).core` and the fact that `SphereS2` has no isolated points,
infinitely many `y ≠ u_hit m` map into `S1.B.swarmRetainedBase S1.ρ m`, contradicting `hHit_unique`.

Consequently:
- `swarmP1AF3_V0_extra05SecondSphere_hit_not_retained`: for EVERY `S' : Extra05SecondSphereFamilyGen`
  and EVERY `m : Qv.Q.S.κ`, `∃ j : Fin (S1.C m).g, ‖S'.x_hit m - (S1.C m).u j‖ < (S1.δ m).1 j`.
- `swarmP1AF3_V0_extra05SecondSphere_isEmpty_of_zero_genus`: whenever any Whitney disc has
  `(S1.C m).g = 0` (e.g. any embedded Whitney disc), `IsEmpty (Extra05SecondSphereFamilyGen ...)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub31ObstructionAudit

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every point on `SphereS2` is non-isolated: any neighborhood of `u : SphereS2` contains a
distinct point `y ≠ u`. -/
private lemma sphereS2_exists_ne_in_nhds (u : SphereS2) {U : Set SphereS2} (hU : U ∈ 𝓝 u) :
    ∃ y ∈ U, y ≠ u := by
  let γ : ℝ → SphereS2 := fun t =>
    ⟨sphereReflectTo u (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0])),
      sphereReflectTo_mem_sphere u (sphereS2HemispherePlus_mem_sphere _)⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine (contDiff_sphereReflectTo u).continuous.comp
      (contDiff_sphereS2HemispherePlus.continuous.comp ?_)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_id; exact continuous_const)
  have hγ0 : γ 0 = u := by
    apply Subtype.ext
    change sphereReflectTo u (sphereS2HemispherePlus (WithLp.toLp 2 ![0, 0])) = u.1
    have h0 : (WithLp.toLp 2 ![0, 0] : Euc 2) = 0 := by
      ext i; fin_cases i <;> simp
    rw [h0]
    have hhp : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    rw [hhp]
    exact sphereReflectTo_northPole u
  have hpre : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
  let t : ℝ := ε / 2
  have ht_pos : 0 < t := half_pos hε
  have ht_mem : t ∈ γ ⁻¹' U := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    dsimp only [t]; linarith)
  refine ⟨γ t, ht_mem, fun hEq => ?_⟩
  have hval : sphereReflectTo u (sphereS2HemispherePlus (WithLp.toLp 2 ![t, 0])) =
      sphereReflectTo u (sphereS2HemispherePlus (WithLp.toLp 2 ![0, 0])) := by
    have h1 := congrArg Subtype.val hEq
    have h2 := congrArg Subtype.val hγ0
    exact h1.trans h2.symm
  have hinv := congrArg (sphereReflectTo u) hval
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at hinv
  have h0_coord := congrArg (fun v : Euc 3 => v 0) hinv
  have hden : 0 < 1 + t ^ 2 := by positivity
  simp only [sphereS2HemispherePlus, stereoDenom, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, zero_div] at h0_coord
  have hnum : 2 * t = 0 := by
    have := (div_eq_zero_iff.mp h0_coord).resolve_right (by positivity : 1 + t ^ 2 ≠ 0)
    exact this
  linarith

/-- **Formal Obstruction Theorem 1 (`swarmP1AF3_V0_extra05SecondSphere_hit_not_retained`)**:
For EVERY `S' : Extra05SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1` and EVERY label `m : Qv.Q.S.κ`,
the hit point `S'.x_hit m` CANNOT lie in the punctured retained core
`{x | ∀ j, (S1.δ m).1 j ≤ ‖x - (S1.C m).u j‖}` — because otherwise `(S'.sphere m).core (S'.u_hit m)`
lies in the 4D open interior of `S1.B.swarmRetainedBase S1.ρ m`, contradicting `S'.hHit_unique m`! -/
theorem swarmP1AF3_V0_extra05SecondSphere_hit_not_retained
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (S' : Extra05SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (m : Qv.Q.S.κ) :
    ∃ j : Fin (S1.C m).g, ‖S'.x_hit m - (S1.C m).u j‖ < (S1.δ m).1 j := by
  by_contra hnot
  push Not at hnot
  let x_d2 : ClosedD2 := ⟨S'.x_hit m, Metric.ball_subset_closedBall (S'.hx_open m)⟩
  let p0 : StandardHandle := (x_d2, ⟨0, mem_closedBall_self zero_le_one⟩)
  let F : Euc4 → M := (S1.B.base m).F (S1.ρ m)
  let UF : Set Euc4 := (S1.B.base m).UF (S1.ρ m)
  obtain ⟨hUF_open, hF_cd, hF_bij, hF_dom, -, -, -, -⟩ := (S1.B.base m).chartOK (S1.ρ m)
  have hFp0_eq : F (handleToEuc4 p0) = (S'.sphere m).core (S'.u_hit m) := by
    rw [S'.hHit_eq m]
    change (Qv.Q.S.whitney m).extMap (preparedThinMap (S1.ρ m).1 (S1.B.a m)
      (euc2ProdToEuc4 (S'.x_hit m, (0 : Euc 2)))) =
      (Qv.Q.S.whitney m).extMap (euc2ProdToEuc4 (S'.x_hit m, (0 : Euc 2)))
    rw [preparedThinMap_product_eq_v3, smul_zero]
  have hstrict : ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖S'.x_hit m - (S1.C m).u j‖ := by
    intro j
    refine lt_of_le_of_ne (hnot j) fun hEq => ?_
    have hmem : F (handleToEuc4 p0) ∈
        F '' (handleToEuc4 '' {q : StandardHandle | ‖(q.1 : Euc 2) - (S1.C m).u j‖ = (S1.δ m).1 j}) :=
      ⟨handleToEuc4 p0, ⟨p0, hEq.symm, rfl⟩, rfl⟩
    rw [← (S1.t m).hbase_inter_torus j] at hmem
    have htor : (S'.sphere m).core (S'.u_hit m) ∈ (S1.t m).torusMap j '' modelPuncturedTorus4D := by
      rw [← hFp0_eq]; exact hmem.2
    exact Set.disjoint_left.mp (S'.hDisj_tor m m j) ⟨S'.u_hit m, rfl⟩ htor
  let z0 : Euc4 := handleToEuc4 p0
  have hz0_UF : z0 ∈ UF := hF_dom ⟨p0, hnot, rfl⟩
  let e := chartAt Euc4 (F z0)
  have hFz0_src : F z0 ∈ e.source := mem_chart_source Euc4 (F z0)
  let g : Euc4 → Euc4 := e ∘ F
  have hg_cd : ContDiffAt ℝ ∞ g z0 :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hFz0_src)).comp z0 (hF_cd.contMDiffAt (hUF_open.mem_nhds hz0_UF)))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ g z0).toLinearMap (hF_bij z0 hz0_UF)).toContinuousLinearEquiv
  have hg_strict : HasStrictFDerivAt g (L : Euc4 →L[ℝ] Euc4) z0 := by
    have hL_coe : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ g z0 := by ext v; rfl
    rw [hL_coe]; exact hg_cd.hasStrictFDerivAt (by simp)
  let ph := hg_strict.toOpenPartialHomeomorph g
  have hz0_ph : z0 ∈ ph.source := hg_strict.mem_toOpenPartialHomeomorph_source
  let W : Set Euc4 :=
    {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧
      ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} ∩
    ph.source ∩ UF ∩ (F ⁻¹' e.source)
  have hW_sub_ret : W ⊆ handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖(p.1 : Euc 2) - (S1.C m).u j‖} := by
    rintro z ⟨⟨⟨⟨h1, h2, h3⟩, -⟩, -⟩, -⟩
    let p : StandardHandle :=
      (⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr h1.le⟩,
       ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr h2.le⟩)
    refine ⟨p, fun j => (h3 j).le, ?_⟩
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hW_open : IsOpen W := by
    have hA : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧
        ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} := by
      have h1 : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < 1} :=
        isOpen_lt euc4FstCLM.continuous.norm continuous_const
      have h2 : IsOpen {z : Euc4 | ‖euc4SndCLM z‖ < 1} :=
        isOpen_lt euc4SndCLM.continuous.norm continuous_const
      have h3 : IsOpen {z : Euc4 | ∀ j : Fin (S1.C m).g,
          (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} := by
        rw [show {z : Euc4 | ∀ j : Fin (S1.C m).g,
              (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} =
            ⋂ j : Fin (S1.C m).g, {z : Euc4 | (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} by
          ext z; simp]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      exact h1.inter (h2.inter h3)
    have hF_pre : IsOpen (UF ∩ F ⁻¹' e.source) :=
      hF_cd.continuousOn.isOpen_inter_preimage hUF_open e.open_source
    have hEq : W = ({z : Euc4 | ‖euc4FstCLM z‖ < 1 ∧ ‖euc4SndCLM z‖ < 1 ∧
        ∀ j : Fin (S1.C m).g, (S1.δ m).1 j < ‖euc4FstCLM z - (S1.C m).u j‖} ∩ ph.source) ∩
        (UF ∩ F ⁻¹' e.source) := by
      ext z; dsimp only [W]; simp only [Set.mem_inter_iff]; tauto
    rw [hEq]
    exact (hA.inter ph.open_source).inter hF_pre
  have hz0_W : z0 ∈ W := by
    have hf1 : euc4FstCLM z0 = S'.x_hit m := by
      change (euc4ToEuc2Prod (handleToEuc4 p0)).1 = S'.x_hit m
      rw [euc4ToEuc2Prod_handleToEuc4]
    have hf2 : euc4SndCLM z0 = 0 := by
      change (euc4ToEuc2Prod (handleToEuc4 p0)).2 = 0
      rw [euc4ToEuc2Prod_handleToEuc4]
    refine ⟨⟨⟨⟨by rw [hf1]; exact mem_ball_zero_iff.mp (S'.hx_open m),
      by rw [hf2, norm_zero]; norm_num,
      fun j => by rw [hf1]; exact hstrict j⟩, hz0_ph⟩, hz0_UF⟩, hFz0_src⟩
  let V : Set M := e.source ∩ e ⁻¹' (ph.target ∩ (ph.symm ⁻¹' W) ∩ e.target)
  have hV_open : IsOpen V := by
    have h1 : IsOpen (ph.target ∩ ph.symm ⁻¹' W) :=
      ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hW_open
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source (h1.inter e.open_target)
  have hFz0_V : F z0 ∈ V := by
    have hph_z0 : ph z0 = e (F z0) := rfl
    refine ⟨hFz0_src, ⟨⟨?_, ?_⟩, e.map_source hFz0_src⟩⟩
    · rw [← hph_z0]; exact ph.map_source hz0_ph
    · change ph.symm (e (F z0)) ∈ W
      rw [← hph_z0, ph.left_inv hz0_ph]; exact hz0_W
  have hV_sub_base : V ⊆ S1.B.swarmRetainedBase S1.ρ m := by
    rintro y ⟨hys, ⟨⟨hyt, hyW⟩, -⟩⟩
    refine ⟨ph.symm (e y), hW_sub_ret hyW, ?_⟩
    have hge : e (F (ph.symm (e y))) = e y := by
      change ph (ph.symm (e y)) = e y
      exact ph.right_inv hyt
    have hF_src : F (ph.symm (e y)) ∈ e.source := hyW.2
    exact e.injOn hF_src hys hge
  have hU_nhds : (S'.sphere m).core ⁻¹' V ∈ 𝓝 (S'.u_hit m) :=
    (S'.sphere m).core.continuous.continuousAt.preimage_mem_nhds
      (hV_open.mem_nhds (hFp0_eq ▸ hFz0_V))
  obtain ⟨y, hyV, hy_ne⟩ := sphereS2_exists_ne_in_nhds (S'.u_hit m) hU_nhds
  exact hy_ne (S'.hHit_unique m y (hV_sub_base hyV))

/-- **Formal Obstruction Theorem 2 (`swarmP1AF3_V0_extra05SecondSphere_isEmpty_of_zero_genus`)**:
Whenever ANY label `m : Qv.Q.S.κ` has `(S1.C m).g = 0` (e.g. any embedded Whitney disc),
`05C_Sub3Reduction4D.lean`'s `Extra05SecondSphereFamilyGen` is **PROVABLY EMPTY** (`IsEmpty`). -/
theorem swarmP1AF3_V0_extra05SecondSphere_isEmpty_of_zero_genus
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (m : Qv.Q.S.κ) (hg : (S1.C m).g = 0) :
    IsEmpty (Extra05SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1) := by
  refine ⟨fun S' => ?_⟩
  obtain ⟨j, -⟩ := swarmP1AF3_V0_extra05SecondSphere_hit_not_retained S' m
  exact Fin.elim0 (hg ▸ j)

end Sub31ObstructionAudit

#print axioms swarmP1AF3_V0_extra05SecondSphere_hit_not_retained
#print axioms swarmP1AF3_V0_extra05SecondSphere_isEmpty_of_zero_genus

end Poincare4DModern.Core
