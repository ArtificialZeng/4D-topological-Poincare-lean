import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_61_StageAwareCleanSurgery4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_62_SelectedTaperSphereChain4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalInitialBoundaryLinkingAudit4D

/-!
# Sub25BInj Module 04A: Smooth-Slice Obstruction to `CdxUltra25BSelectedCaseA` & All 9 Active Case-A Targets

Closes the `π₁ = 1`, `μ = 0`, topologically-slice gap where neither `Sub25BInjGlobalWallCrossingCert`
nor `Sub25BInjGlobalSelfPlumbingCert` applies (e.g. `W = B⁴ ∪_{Wh^+(T_{2,3}), 0} h²` with one finger
move on the co-core `F`, giving `W \ ν(F') = B⁴ \ ν(α) ⊂ B⁴` where `basisB j` maps to the
non-smoothly-slice knot `Wh^+(T_{2,3}) ⊂ S³ = ∂B⁴`):
1. `sub25BInj_embedded_cap_yields_smoothSliceDisc`: any smoothly core-injective `C : SmoothCap4D b`
   avoiding `Z_obs` on `OpenD2` pushes forward under any smooth embedding `ι` of an open
   neighborhood `U_M ⊇ (Z_obs \ Set.range b.map)ᶜ` into a smooth 4-manifold `X` to a literal
   smoothly embedded slice disc `Sub25BInjIsSmoothSliceDisc4D (ι ∘ cdxUltra25_attachCore b)` in `X`.
2. `sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc`: `CdxUltra25BSelectedCaseA sep`
   forces every Stage-1 `.parallelTorus` B-boundary `basisB j` to bound a globally smoothly embedded
   framed disc `C` in `M \ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ...)`.
3. `sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction`,
   `sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice`, and
   `sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction`: a single
   `Sub25BInjSmoothSliceObstructionCert` on `(S1.T k).stage.toThickened.basisB j` inside
   `M \ stage3WhitneyObstacle P Qv.Q.S.F'` (or `M \ s2bZopen Qv S1`) simultaneously refutes ALL 9
   active V15 Slot 2 / Case-A / B-separation targets!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SmoothSliceObstruction

/-- A smoothly embedded 2-disc in a smooth 4-manifold `X` bounding a circle `γ : BoundaryS1 → X`:
a `C^∞` map `g : Euc 2 → X` on an open neighborhood `U` of `ClosedD2` that is globally injective
on `ClosedD2`, is an immersion (`Injective (fderiv (chartAt ∘ g))`) at every point of `ClosedD2`,
and agrees with `γ` on `BoundaryS1`. -/
def Sub25BInjIsSmoothSliceDisc4D
    {X : Type} [TopologicalSpace X] [ChartedSpace Euc4 X]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ X] (γ : BoundaryS1 → X) : Prop :=
  ∃ (U : Set (Euc 2)) (g : Euc 2 → X),
    IsOpen U ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ U ∧
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U ∧
    Set.InjOn g (Metric.closedBall (0 : Euc 2) 1) ∧
    (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      Function.Injective (fderiv ℝ (chartAt Euc4 (g u) ∘ g) u)) ∧
    (∀ u : BoundaryS1, g u.1 = γ u)

/-- Smooth-slice obstruction certificate for a framed disk boundary `b` relative to an obstacle
`Z_obs`: a smooth embedding `ι` of an open neighborhood `U_M ⊇ (Z_obs \ Set.range b.map)ᶜ` into a
smooth 4-manifold `X` (e.g. `W \ ν(F') = B⁴ \ ν(α) ↪ ℝ⁴` for `W = B⁴ ∪_{Wh^+(T_{2,3}), 0} h²`)
carrying `cdxUltra25_attachCore b` to a knot that bounds no smoothly embedded disc in `X`. -/
structure Sub25BInjSmoothSliceObstructionCert
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (Z_obs : Set M) where
  X : Type
  [topX : TopologicalSpace X]
  [chartX : ChartedSpace Euc4 X]
  [manX : IsManifold (𝓘(ℝ, Euc4)) ∞ X]
  U_M : Set M
  hU_open : IsOpen U_M
  hU_sub : (Z_obs \ Set.range b.map)ᶜ ⊆ U_M
  ι : M → X
  hι_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ι U_M
  hι_inj : Set.InjOn ι U_M
  hι_reg : ∀ m ∈ U_M, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (ι m) ∘ ι ∘ (chartAt Euc4 m).symm) (chartAt Euc4 m m))
  noSmoothSlice : ¬ Sub25BInjIsSmoothSliceDisc4D (ι ∘ cdxUltra25_attachCore b)

attribute [instance] Sub25BInjSmoothSliceObstructionCert.topX
attribute [instance] Sub25BInjSmoothSliceObstructionCert.chartX
attribute [instance] Sub25BInjSmoothSliceObstructionCert.manX

private def sub25BInjZeroSliceCLM : Euc 2 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))

private lemma sub25BInjZeroSliceCLM_injective : Function.Injective sub25BInjZeroSliceCLM := by
  intro u v h
  have h1 : euc4FstCLM (euc2ProdToEuc4 (u, (0 : Euc 2))) = euc4FstCLM (euc2ProdToEuc4 (v, (0 : Euc 2))) :=
    congrArg euc4FstCLM h
  simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using h1

/-- **Core-Injective Cap Yields a Smooth Slice Disc**:
Any core-injective `C : SmoothCap4D b` whose open core avoids `Z_obs` pushes forward under any
smooth embedding `ι` of `U_M ⊇ (Z_obs \ Set.range b.map)ᶜ` into `X` to a literal smoothly embedded
slice disc `Sub25BInjIsSmoothSliceDisc4D (ι ∘ cdxUltra25_attachCore b)` in `X`. -/
theorem sub25BInj_embedded_cap_yields_smoothSliceDisc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {X : Type} [TopologicalSpace X] [ChartedSpace Euc4 X] [IsManifold (𝓘(ℝ, Euc4)) ∞ X]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hInj : Function.Injective C.disc.core)
    {Z_obs U_M : Set M}
    (hClear : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z_obs)
    (hU_open : IsOpen U_M) (hU_sub : (Z_obs \ Set.range b.map)ᶜ ⊆ U_M)
    {ι : M → X}
    (hι_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ι U_M)
    (hι_inj : Set.InjOn ι U_M)
    (hι_reg : ∀ m ∈ U_M, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ι m) ∘ ι ∘ (chartAt Euc4 m).symm) (chartAt Euc4 m m))) :
    Sub25BInjIsSmoothSliceDisc4D (ι ∘ cdxUltra25_attachCore b) := by
  let g₀ : Euc 2 → M := discCoreMap4D C.disc
  have hg₀_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₀ :=
    C.disc.contMDiff_extMap.comp sub25BInjZeroSliceCLM.contDiff.contMDiff
  have hg₀_mem : ∀ u ∈ Metric.closedBall (0 : Euc 2) 1, g₀ u ∈ U_M := by
    intro u hu
    apply hU_sub
    intro hmem
    have hcore : g₀ u = C.disc.core ⟨u, hu⟩ := discCoreMap4D_eq_core C.disc ⟨u, hu⟩
    rw [hcore] at hmem
    by_cases hopen : u ∈ OpenD2
    · exact hClear ⟨u, hu⟩ hopen hmem.1
    · have hn : ‖u‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp hu)
          (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
      let w : BoundaryS1 := ⟨u, mem_sphere_zero_iff_norm.mpr hn⟩
      have hw : boundaryS1ToD2 w = ⟨u, hu⟩ := Subtype.ext rfl
      exact hmem.2 ⟨⟨(boundaryS1ToD2 w, ⟨0, mem_closedBall_self zero_le_one⟩), w.2⟩,
        by rw [← hw, C.disc.core_agrees_boundary]⟩
  let U : Set (Euc 2) := g₀ ⁻¹' U_M
  have hU_o : IsOpen U := hU_open.preimage hg₀_cd.continuous
  refine ⟨U, ι ∘ g₀, hU_o, hg₀_mem, hι_cd.comp hg₀_cd.contMDiffOn (Set.mapsTo_preimage _ _),
    ?_, ?_, ?_⟩
  · intro u hu v hv hEq
    have h0 : discCoreMap4D C.disc u = discCoreMap4D C.disc v :=
      hι_inj (hg₀_mem u hu) (hg₀_mem v hv) hEq
    rw [discCoreMap4D_eq_core C.disc ⟨u, hu⟩, discCoreMap4D_eq_core C.disc ⟨v, hv⟩] at h0
    exact congrArg Subtype.val (hInj h0)
  · intro u hu
    let m : M := g₀ u
    have hm_U : m ∈ U_M := hg₀_mem u hu
    let e_m := chartAt Euc4 m
    let e_x := chartAt Euc4 (ι m)
    let p_u : StandardHandle := (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpu_eq : handleToEuc4 p_u = sub25BInjZeroSliceCLM u := rfl
    have hExt_diff : DifferentiableAt ℝ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u) := by
      have hmd := contMDiffAt_iff.mp (C.disc.contMDiff_extMap (sub25BInjZeroSliceCLM u))
      have hcd : ContDiffAt ℝ ∞ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u) := by
        have h1 : ContDiffAt ℝ ∞
            (chartAt Euc4 (C.disc.extMap (sub25BInjZeroSliceCLM u)) ∘ C.disc.extMap)
            (sub25BInjZeroSliceCLM u) := by
          simpa [Function.comp_def, extChartAt, OpenPartialHomeomorph.extend_coe,
            OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm] using
            hmd.2.contDiffAt (by simp [modelWithCornersSelf_coe])
        exact h1
      exact hcd.differentiableAt (by simp)
    have hg₀_chart_fderiv :
        HasFDerivAt (e_m ∘ g₀)
          ((fderiv ℝ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u)).comp sub25BInjZeroSliceCLM) u :=
      hExt_diff.hasFDerivAt.comp u sub25BInjZeroSliceCLM.hasFDerivAt
    have hι_diff : DifferentiableAt ℝ (e_x ∘ ι ∘ e_m.symm) (e_m m) := by
      have hmd := contMDiffAt_iff.mp ((hι_cd m hm_U).contMDiffAt (hU_open.mem_nhds hm_U))
      have hcd : ContDiffAt ℝ ∞ (e_x ∘ ι ∘ e_m.symm) (e_m m) := by
        simpa [e_m, e_x, Function.comp_def, extChartAt, OpenPartialHomeomorph.extend_coe,
          OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm] using
          hmd.2.contDiffAt (by simp [modelWithCornersSelf_coe])
      exact hcd.differentiableAt (by simp)
    have hcomp_fderiv :
        HasFDerivAt ((e_x ∘ ι ∘ e_m.symm) ∘ (e_m ∘ g₀))
          ((fderiv ℝ (e_x ∘ ι ∘ e_m.symm) (e_m m)).comp
            ((fderiv ℝ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u)).comp
              sub25BInjZeroSliceCLM)) u :=
      hι_diff.hasFDerivAt.comp u hg₀_chart_fderiv
    have hEv : (e_x ∘ (ι ∘ g₀)) =ᶠ[nhds u] ((e_x ∘ ι ∘ e_m.symm) ∘ (e_m ∘ g₀)) := by
      filter_upwards [hg₀_cd.continuous.continuousAt.preimage_mem_nhds
        (e_m.open_source.mem_nhds (mem_chart_source Euc4 m))] with v hv
      simp only [Function.comp_apply]
      rw [e_m.left_inv hv]
    have hEq_fd : fderiv ℝ (e_x ∘ (ι ∘ g₀)) u =
        (fderiv ℝ (e_x ∘ ι ∘ e_m.symm) (e_m m)).comp
          ((fderiv ℝ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u)).comp
            sub25BInjZeroSliceCLM) :=
      (hcomp_fderiv.congr_of_eventuallyEq hEv).fderiv
    change Function.Injective (fderiv ℝ (e_x ∘ (ι ∘ g₀)) u)
    rw [hEq_fd]
    have h1 : Function.Injective (fderiv ℝ (e_x ∘ ι ∘ e_m.symm) (e_m m)) := (hι_reg m hm_U).1
    have h2 : Function.Injective (fderiv ℝ (e_m ∘ C.disc.extMap) (sub25BInjZeroSliceCLM u)) := by
      have hb := C.bij_fderiv p_u
      rw [hpu_eq] at hb
      exact hb.1
    exact h1.comp (h2.comp sub25BInjZeroSliceCLM_injective)
  · intro u
    change ι (discCoreMap4D C.disc u.1) = ι (cdxUltra25_attachCore b u)
    have h1 : discCoreMap4D C.disc u.1 = C.disc.core (boundaryS1ToD2 u) :=
      discCoreMap4D_eq_core C.disc (boundaryS1ToD2 u)
    rw [h1, C.disc.core_agrees_boundary u]
    rfl

/-- Contradiction form of `sub25BInj_embedded_cap_yields_smoothSliceDisc`. -/
theorem sub25BInj_no_embedded_cap_of_smoothSliceCert
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {Z_obs : Set M}
    (H : Sub25BInjSmoothSliceObstructionCert b Z_obs)
    (C : SmoothCap4D b)
    (hClear : ∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ Z_obs) :
    ¬ Function.Injective C.disc.core := fun hInj =>
  H.noSmoothSlice (sub25BInj_embedded_cap_yields_smoothSliceDisc C hInj hClear
    H.hU_open H.hU_sub H.hι_cd H.hι_inj H.hι_reg)

/-- **Selected Case-A Forces Smoothly Embedded Meridian Discs**:
From `CdxUltra25BSelectedCaseA sep` and ANY Stage-1 `.parallelTorus` puncture `(k, j)`, extracts a
smoothly core-injective framed disc `C : SmoothCap4D (basisB j)` in `M \ stage3WhitneyObstacle`
(open core off `s2bZopen Qv S1`, closed core off `s2bZcore sep x`), yielding a literal
`Sub25BInjIsSmoothSliceDisc4D (cdxUltra25_attachCore (basisB j))` in `M`. -/
theorem sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (hCaseA : CdxUltra25BSelectedCaseA sep)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (hpar : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    let x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨k, ⟨Sum.inr j, hpar⟩⟩
    ∃ C : SmoothCap4D ((S1.T k).stage.toThickened.basisB j),
      Function.Injective C.disc.core ∧
      (∀ u : ClosedD2, (u : Euc 2) ∈ OpenD2 → C.disc.core u ∉ s2bZopen Qv S1) ∧
      Disjoint (Set.range C.disc.core) (s2bZcore sep x) ∧
      Disjoint (Set.range C.disc.framing) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Sub25BInjIsSmoothSliceDisc4D (cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j)) := by
  intro x
  rcases hCaseA with ⟨G, Sel, hSel⟩
  have hB := (cdxUltra25_preferred_puncture_selection_iff G
    (fun z => z.2.1.isRight)).mp ⟨Sel, fun z u => hSel ⟨z, u⟩⟩
  have hInj : Function.Injective (G.C x).disc.core := fun u v hEq =>
    congrArg Prod.snd (hB x x u v rfl rfl hEq)
  have hSlice : Sub25BInjIsSmoothSliceDisc4D
      (cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j)) :=
    sub25BInj_embedded_cap_yields_smoothSliceDisc (G.C x) hInj
      (Z_obs := ∅) (U_M := Set.univ) (fun _ _ h => h) isOpen_univ (subset_univ _)
      (ι := id) contMDiffOn_id (Set.injOn_id _)
      (fun m _ => by
        have hEq : (chartAt Euc4 m ∘ id ∘ (chartAt Euc4 m).symm) =ᶠ[nhds (chartAt Euc4 m m)] id := by
          filter_upwards [(chartAt Euc4 m).open_target.mem_nhds
            ((chartAt Euc4 m).map_source (mem_chart_source Euc4 m))] with v hv
          exact (chartAt Euc4 m).right_inv hv
        change Function.Bijective
          (fderiv ℝ (chartAt Euc4 m ∘ id ∘ (chartAt Euc4 m).symm) (chartAt Euc4 m m))
        rw [hEq.fderiv_eq, fderiv_id]
        exact Function.bijective_id)
  exact ⟨G.C x, hInj, G.open_disj x, G.core_disj x, (G.C x).disc.disjoint_K, hSlice⟩

/-- **Smooth-Slice Refutation of `∃ sep, CdxUltra25BSelectedCaseA sep`**:
Requires ONLY a `Sub25BInjSmoothSliceObstructionCert` relative to ANY `Z_obs ⊆ s2bZopen Qv S1`
(in particular `Z_obs = stage3WhitneyObstacle P Qv.Q.S.F'`!) — independent of `sep`, valid even
when `π₁(M \ F') = 1`, `μ = 0`, and topological slice discs exist. -/
theorem sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    {Z_obs : Set M} (hZ_sub : Z_obs ⊆ s2bZopen Qv S1)
    (H : Sub25BInjSmoothSliceObstructionCert ((S1.T kx).stage.toThickened.basisB jx) Z_obs)
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ (∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep) := by
  rintro ⟨sep, hCaseA⟩
  obtain ⟨C, hInj, hOpen, _, _, _⟩ :=
    sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc sep hCaseA kx jx (hpar sep.hG_eq)
  exact sub25BInj_no_embedded_cap_of_smoothSliceCert H C
    (fun u hu hz => hOpen u hu (hZ_sub hz)) hInj

/-- Pure `M \ stage3WhitneyObstacle P Qv.Q.S.F'` specialization of
`sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction` (exact formal match for
`W = B⁴ ∪_{Wh^+(T_{2,3}), 0} h²` with `W \ ν(F') = B⁴ \ ν(α) ↪ ℝ⁴`). -/
theorem sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    (H : Sub25BInjSmoothSliceObstructionCert ((S1.T kx).stage.toThickened.basisB jx)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ (∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1,
      CdxUltra25BSelectedCaseA sep) := by
  have hSub : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ s2bZopen Qv S1 :=
    (subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
      (subset_union_right.trans subset_union_left)
  exact sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction hSub H hpar

/-- **Simultaneous 9-Target Smooth-Slice Refutation**:
Refutes ALL 9 active V15 Slot 2 / Case-A / B-separation targets simultaneously from a SINGLE
`Sub25BInjSmoothSliceObstructionCert` on `(S1.T kx).stage.toThickened.basisB jx` inside
`M \ stage3WhitneyObstacle P Qv.Q.S.F'` (or any `Z_obs ⊆ s2bZopen Qv S1`). -/
theorem sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hNoPar : Nonempty (Extra05Round1SeparatedCapsV2_NoPar η_fill Qv hLift oc S1))
    (hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1))
    {kx : Qv.Q.S.κ} {jx : Fin (S1.T kx).stage.toThickened.genus}
    {Z_obs : Set M} (hZ_sub : Z_obs ⊆ s2bZopen Qv S1)
    (H : Sub25BInjSmoothSliceObstructionCert ((S1.T kx).stage.toThickened.basisB jx) Z_obs)
    (hpar : ∀ hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g,
      S1.isParTorus kx (jx.cast (hG_eq kx))) :
    ¬ V0D03StageAwareCaseAChoice_ClosedLoc ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred ∧
    ¬ CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred ∧
    ¬ CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred ∧
    ¬ CdxUltra25BSelectedCleanWhitneyChoice ∧
    ¬ CdxUltra25BInnerCandidateFactory ∧
    ¬ CdxUltra25BPostSeparationChoice
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep => Nonempty (CdxAstra25RelativeWhitneyData sep)) := by
  have hNo := sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction
    (oc := oc) (η_fill := η_fill) hZ_sub H hpar
  have hNoPuncOrCaseA : CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCaseAPred → False := by
    intro h
    obtain ⟨sep, hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
    rcases hReady with ⟨G, Sel, hEmpty⟩ | hCaseA
    · exact hNo ⟨sep, G, Sel, fun p =>
        False.elim ((Finset.eq_empty_iff_forall_notMem.mp (hEmpty p.1)) p.2.1 p.2.2)⟩
    · exact hNo ⟨sep, hCaseA⟩
  have hSeam : CdxUltra25BClosedLocRestoreChoice CdxUltra25BSeamComponentPred → False :=
    fun h => hNoPuncOrCaseA (cdxUltra25B_joint_restore_caseA_of_seamComponents h)
  have hVis : CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred → False := by
    intro h
    apply hSeam
    intro η' M' _ _ _ _ r' K' ι' P' Qv' hLift' hFull' oc' probe' ε' hε' hεA' S1' hClear' hNoPar'
    obtain ⟨sep, hReady⟩ := h η' Qv' hLift' hFull' oc' probe' hε' hεA' S1' hClear' hNoPar'
    exact ⟨sep, (cdxUltra25B_seamOverlap_components_iff sep).mp
      ((cdxUltra25B_visibleOverlap_components_iff sep).mpr hReady)⟩
  have hInner : CdxUltra25BInnerCandidateFactory → False :=
    fun h => hNo (cdxUltra25B_postSeparation_caseA_of_inner_candidate h η_fill Qv hLift hFull oc S1 hSep)
  refine ⟨fun h => hNo (h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep),
    hNoPuncOrCaseA, hSeam, hVis,
    fun h => hNo (cdxUltra25B_stageAwareCaseA_of_joint_taperMeridians h
      η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep),
    fun h => by
      obtain ⟨sep, hReady⟩ := h η_fill Qv hLift hFull oc probe hε hεA S1 hClear hNoPar
      exact hNo ⟨sep, cdxUltra25B_selectedCaseA_of_taperMeridians
        (cdxUltra25B_selected_taperMeridians_of_sphereAnnuli hReady)⟩,
    fun h => hNo (cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney h
      η_fill Qv hLift hFull oc probe hε hεA S1 hClear hSep),
    hInner,
    fun h => hInner (cdxAstra25_factory_iff_relative_whitney_choice.mpr h)⟩

end SmoothSliceObstruction

#print axioms sub25BInj_embedded_cap_yields_smoothSliceDisc
#print axioms sub25BInj_no_embedded_cap_of_smoothSliceCert
#print axioms sub25BInj_selectedCaseA_yields_smoothEmbedded_meridian_disc
#print axioms sub25BInj_no_reselectedCaseA_of_smoothSliceObstruction
#print axioms sub25BInj_no_reselectedCaseA_of_whitneyCompl_smoothSlice
#print axioms sub25BInj_refute_active_caseA_targets_of_smoothSliceObstruction

end Poincare4DModern.Core
