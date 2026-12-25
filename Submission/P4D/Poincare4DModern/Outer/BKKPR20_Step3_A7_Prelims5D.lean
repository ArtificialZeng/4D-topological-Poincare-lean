import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A7_Interface5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_IsotopySlabControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_HalfComplementLoopFilling5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_AnnularTubingAndNullhomotopy5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Preliminaries: Tube Rescaling, Upper-Collar Thinning, Controlled Diffeotopy Transport,
and Locally Finite Annular Parallel-Pushoff Persistence

This module provides the foundational Step 3 N4 utilities:
1. `BKKPR20Step2Data5D.midBase_A7` and properness + uniform slab bounds on radius-1 belt/attaching tubes.
2. `BKKPR20Step2Data5D.rescaleToTubes_A7`: rescales every `belt` and `att` framing into
   `R.loTube` / `R.hiTube` (`cS' = cT' = 1/2`), making all belt and attaching framings
   injective, pairwise disjoint, compact, and locally finite without changing any core or
   intersection data.
3. `UpperBottomCollar.thin_A7`, `exists_thinning_radius_A7`, and
   `BKKPR20Step2Data5D.applyControlledSmoothDiffeotopy_A7`: thins `R.U_bot` so `Wctrl.r` varies
   by `≤ 1` along collar fibers, converting ANY uniform `midBase`-displacement bound on a smooth
   ambient diffeotopy `F : GlobalIsotopy M_mid` directly into a `Regular23SlabControl5D` and
   updated `BKKPR20Step2Data5D`.
4. `exists_annular_pushoff_persistence_lf_A7`: for an embedded `AnnularCInfFramedSphere` meeting a
   locally finite family of annular spheres transversely, produces a tiny parallel pushoff
   `G.shiftFrame v₀ r₀` inside the half-radius tube (`‖v₀‖ + r₀ ≤ 1/2`), disjoint from `G.core`,
   avoiding all spheres disjoint from `G.core`, and preserving finite transverse intersections and
   exact `annularAlgInter` against every sphere in the family.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContinuousMap ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Proper Middle-Level Base & Radius-1 Tube Slab Bounds -/

section MidBase

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}

/-- Middle-level base radius `Wctrl.r (A.R.hi.botEmb x).1`. -/
def BKKPR20Step2Data5D.midBase_A7 (A : BKKPR20Step2Data5D hU Wctrl orient) (x : M_mid) : HalfLine :=
  Wctrl.r (A.R.hi.botEmb x).1

private lemma proper_zero_slice_A7 (X : Type*) [TopologicalSpace X] :
    IsProperMap (fun x : X => (x, (0 : unitInterval))) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have h : Set.range (fun x : X => (x, (0 : unitInterval))) = Prod.snd ⁻¹' {0} := by
    ext ⟨x, t⟩; simp [eq_comm]
  rw [h]; exact isClosed_singleton.preimage continuous_snd

lemma BKKPR20Step2Data5D.proper_midBase_A7 (A : BKKPR20Step2Data5D hU Wctrl orient) :
    IsProperMap A.midBase_A7 := by
  have hbot : IsProperMap (fun x : M_mid => (A.R.hi.botEmb x).1) := by
    have heq : (fun x : M_mid => (A.R.hi.botEmb x).1) =
        Subtype.val ∘ Subtype.val ∘ A.R.U_bot.uColHomeo.symm ∘ fun x : M_mid => (x, (0 : unitInterval)) := by
      funext x; exact congrArg Subtype.val (A.R.hi_bot_eq x)
    rw [heq]
    exact A.R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
      (A.R.U_bot.isClosed_uCol.isClosedEmbedding_subtypeVal.isProperMap.comp
        (A.R.U_bot.uColHomeo.symm.isProperMap.comp (proper_zero_slice_A7 M_mid)))
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩).comp hbot

lemma BKKPR20Step2Data5D.continuous_midBase_A7 (A : BKKPR20Step2Data5D hU Wctrl orient) :
    Continuous A.midBase_A7 :=
  A.proper_midBase_A7.continuous

lemma BKKPR20Step2Data5D.midBase_loTube_unit_le_A7 (A : BKKPR20Step2Data5D hU Wctrl orient)
    (i : A.ι) {u : Metric.closedBall (0 : Euc 2) 2} (hu : ‖u.1‖ ≤ 1) (θ : SphereS2) :
    |(A.midBase_A7 (A.R.loTube i (u, θ))).1 - ((A.eι.symm i).1 : ℝ)| ≤ 2 * (A.ctrl.K : ℝ) := by
  let R' := reindexRegular23Cobordism5D A.R A.eι A.eκ
  let i' := A.eι.symm i
  have hi : A.eι i' = i := A.eι.apply_symm_apply i
  let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr hu⟩
  let d3 : unitDisk 3 := ⟨θ.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩
  let qH : ModelH2 := (modelH2ToDiskCap (A.R.lo_r₀_pos i)).symm (d2, d3)
  have hB : qH.1 ∈ ModelBelt2 := by
    rw [← modelH2ToDiskCap_mem_ModelBelt2 (A.R.lo_r₀_pos i),
      (modelH2ToDiskCap (A.R.lo_r₀_pos i)).apply_symm_apply]
    exact θ.2
  have hbelt_eq : A.R.lo.belt2 i ⟨qH.1, hB⟩ = A.R.loTube i (u, θ) := by
    rw [A.R.loBelt_eq_loTube i ⟨qH.1, hB⟩]
    have hsub : (⟨qH.1, hB.1⟩ : ModelH2) = qH := Subtype.ext rfl
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      simp only [hsub, qH, Homeomorph.apply_symm_apply, d2, d3]
  have h1 : |(A.midBase_A7 (A.R.lo.belt2 i ⟨qH.1, hB⟩)).1 -
      (Wctrl.r (A.R.lo.topEmb (A.R.lo.belt2 i ⟨qH.1, hB⟩)).1).1| ≤ (A.ctrl.K : ℝ) := by
    have hhi_eq : (A.R.hi.botEmb (A.R.lo.belt2 i ⟨qH.1, hB⟩)).1 =
        (A.R.C.collarHomeo.symm (A.R.lo.belt2 i ⟨qH.1, hB⟩, 1)).1 := by
      rw [A.R.hi_bot_eq]; exact A.R.U_bot.uCol_zero_mem_collar _
    have hc := A.ctrl.collarMid_ctrl (A.R.lo.belt2 i ⟨qH.1, hB⟩) 1
    change |(Wctrl.r (A.R.C.collarHomeo.symm (A.R.lo.belt2 i ⟨qH.1, hB⟩, 1)).1).1 -
        (Wctrl.r (A.R.lo.topEmb (A.R.lo.belt2 i ⟨qH.1, hB⟩)).1).1| ≤ (A.ctrl.K : ℝ) at hc
    simpa only [BKKPR20Step2Data5D.midBase_A7, hhi_eq] using hc
  have h2 : |(Wctrl.r (A.R.lo.topEmb (A.R.lo.belt2 i ⟨qH.1, hB⟩)).1).1 - (i'.1 : ℝ)| ≤ (A.ctrl.K : ℝ) := by
    rw [A.R.lo.topEmb_belt2 i ⟨qH.1, hB⟩]
    have hc := A.ctrl.h2_ctrl i' ⟨qH.1, hB.1⟩
    change |(Wctrl.r ((A.R.lo.h2Chart (A.eι i')).symm ⟨qH.1, hB.1⟩).1.1).1 - (i'.1 : ℝ)| ≤ (A.ctrl.K : ℝ) at hc
    rwa [hi] at hc
  rw [← hbelt_eq]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma BKKPR20Step2Data5D.midBase_hiTube_unit_le_A7 (A : BKKPR20Step2Data5D hU Wctrl orient)
    (j : A.κ) (θ : SphereS2) {v : Metric.closedBall (0 : Euc 2) 2} (hv : ‖v.1‖ ≤ 1) :
    |(A.midBase_A7 (A.R.hiTube j (θ, v))).1 - ((A.eκ.symm j).1 : ℝ)| ≤ (A.ctrl.K : ℝ) := by
  let j' := A.eκ.symm j
  have hj : A.eκ j' = j := A.eκ.apply_symm_apply j
  let d3 : unitDisk 3 := ⟨θ.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩
  let d2 : unitDisk 2 := ⟨v.1, mem_closedBall_zero_iff.mpr hv⟩
  let qH : ModelH3 := (modelH3ToDiskCap (A.R.hi_r₀_pos j)).symm (d3, d2)
  have hA : qH.1 ∈ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (A.R.hi_r₀_pos j),
      (modelH3ToDiskCap (A.R.hi_r₀_pos j)).apply_symm_apply]
    exact θ.2
  have hatt_eq : (A.R.hi.attach3 j ⟨qH.1, hA⟩).1 = A.R.hiTube j (θ, v) := by
    rw [A.R.hiAtt_eq_hiTube j ⟨qH.1, hA⟩]
    have hsub : (⟨qH.1, hA.1⟩ : ModelH3) = qH := Subtype.ext rfl
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      simp only [hsub, qH, Homeomorph.apply_symm_apply, d3, d2]
  rw [← hatt_eq]
  change |(Wctrl.r (A.R.hi.botEmb (A.R.hi.attach3 j ⟨qH.1, hA⟩).1).1).1 - (j'.1 : ℝ)| ≤ (A.ctrl.K : ℝ)
  rw [A.R.hi.botEmb_attach3]
  have hc := A.ctrl.h3_ctrl j' ⟨qH.1, hA.1⟩
  change |(Wctrl.r ((A.R.hi.h3Chart (A.eκ j')).symm ⟨qH.1, hA.1⟩).1.1).1 - (j'.1 : ℝ)| ≤ (A.ctrl.K : ℝ) at hc
  rwa [hj] at hc

end MidBase

/-! ## Part 2 — Rescaling Step 2 Sphere Framings into `R.loTube` / `R.hiTube` -/

section RescaleToTubes

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}

lemma AnnularCInfFramedSphere.shiftFrame_zero_core_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) :
    (g.shiftFrame 0 r₀ hr₀ hball).core = g.core := by
  ext θ
  change g.framing (θ, ⟨0 + r₀ • 0, _⟩) = g.framing (θ, ⟨0, _⟩)
  congr 1; exact Prod.ext rfl (Subtype.ext (by simp))

lemma AnnularCInfFramedSphere.shiftFrame_zero_localCoreMap_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) (θ : SphereS2) :
    annularLocalCoreMap4D (g.shiftFrame 0 r₀ hr₀ hball) θ = annularLocalCoreMap4D g θ := by
  funext u
  change g.extMap (sphereLocalParam4D θ u, 0 + r₀ • 0) = g.extMap (sphereLocalParam4D θ u, 0)
  simp

lemma AnnularCInfFramedSphere.shiftFrame_zero_sphereLocalCoreMap_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (g : AnnularCInfFramedSphere M K)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : ‖(0 : Euc 2)‖ + r₀ ≤ 1) (θ : SphereS2) :
    annularSphereLocalCoreMap4D (g.shiftFrame 0 r₀ hr₀ hball) θ = annularSphereLocalCoreMap4D g θ :=
  g.shiftFrame_zero_localCoreMap_A7 hr₀ hball θ

/-- Rescale `A.belt i` by `2 * A.cS i` and `A.att j` by `2 * A.cT j`, setting `cS' = cT' = 1 / 2`.
Every core, local core map, intersection, and cobordism field stays identically unchanged, while
`Set.range (belt' i).framing = Set.range (A.R.loTube i)` and
`Set.range (att' j).framing = Set.range (A.R.hiTube j)`! -/
def BKKPR20Step2Data5D.rescaleToTubes_A7
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    BKKPR20Step2Data5D hU Wctrl orient where
  ι := A.ι
  κ := A.κ
  R := A.R
  c₂ := A.c₂
  c₃ := A.c₃
  eι := A.eι
  eκ := A.eκ
  ctrl := A.ctrl
  bot_eq := A.bot_eq
  belt := fun i => (A.belt i).shiftFrame 0 (2 * A.cS i) (by linarith [A.hcS_pos i])
    (by rw [norm_zero, zero_add]; linarith [A.hcS_le i])
  att := fun j => (A.att j).shiftFrame 0 (2 * A.cT j) (by linarith [A.hcT_pos j])
    (by rw [norm_zero, zero_add]; linarith [A.hcT_le j])
  hbelt_inj := fun i => by
    rw [AnnularCInfFramedSphere.shiftFrame_zero_core_A7]
    exact A.hbelt_inj i
  hatt_inj := fun j => by
    rw [AnnularCInfFramedSphere.shiftFrame_zero_core_A7]
    exact A.hatt_inj j
  hbelt_bij := fun i θ v =>
    (A.belt i).shiftFrame_bijective_fderiv (A.hbelt_bij i) 0 (2 * A.cS i)
      (by linarith [A.hcS_pos i]) (by rw [norm_zero, zero_add]; linarith [A.hcS_le i]) θ v
  hatt_bij := fun j θ v =>
    (A.att j).shiftFrame_bijective_fderiv (A.hatt_bij j) 0 (2 * A.cT j)
      (by linarith [A.hcT_pos j]) (by rw [norm_zero, zero_add]; linarith [A.hcT_le j]) θ v
  cS := fun _ => 1 / 2
  hcS_pos := fun _ => by norm_num
  hcS_le := fun _ => le_rfl
  cT := fun _ => 1 / 2
  hcT_pos := fun _ => by norm_num
  hcT_le := fun _ => le_rfl
  hloTube_eq := fun i u θ => by
    rw [A.hloTube_eq i u θ]
    change (A.belt i).framing (θ, ⟨A.cS i • u.1, _⟩) =
      (A.belt i).framing (θ, ⟨0 + (2 * A.cS i) • ((1 / 2 : ℝ) • u.1), _⟩)
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    change A.cS i • u.1 = 0 + (2 * A.cS i) • ((1 / 2 : ℝ) • u.1)
    rw [zero_add, smul_smul]; congr 1; ring
  hhiTube_eq := fun j θ v => by
    rw [A.hhiTube_eq j θ v]
    change (A.att j).framing (θ, ⟨A.cT j • v.1, _⟩) =
      (A.att j).framing (θ, ⟨0 + (2 * A.cT j) • ((1 / 2 : ℝ) • v.1), _⟩)
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    change A.cT j • v.1 = 0 + (2 * A.cT j) • ((1 / 2 : ℝ) • v.1)
    rw [zero_add, smul_smul]; congr 1; ring
  perm := A.perm
  hfin := fun i j => by
    simpa only [AnnularCInfFramedSphere.shiftFrame_zero_core_A7] using A.hfin i j
  htrans := fun i j q hq => by
    simp only [AnnularCInfFramedSphere.shiftFrame_zero_core_A7,
      AnnularCInfFramedSphere.shiftFrame_zero_sphereLocalCoreMap_A7] at hq ⊢
    exact A.htrans i j q hq
  hkronecker := fun i j => by
    have h := A.hkronecker i j
    rw [← h]
    have hfin' : {p : SphereS2 × SphereS2 |
        ((A.belt i).shiftFrame 0 (2 * A.cS i) (by linarith [A.hcS_pos i])
          (by rw [norm_zero, zero_add]; linarith [A.hcS_le i])).core p.1 =
        ((A.att j).shiftFrame 0 (2 * A.cT j) (by linarith [A.hcT_pos j])
          (by rw [norm_zero, zero_add]; linarith [A.hcT_le j])).core p.2}.Finite := by
      simpa only [AnnularCInfFramedSphere.shiftFrame_zero_core_A7] using A.hfin i j
    unfold annularAlgInter
    exact Finset.sum_bij
      (fun p _ => ⟨p.1, by simpa only [AnnularCInfFramedSphere.shiftFrame_zero_core_A7] using p.2⟩)
      (fun _ _ => @Finset.mem_univ _ (A.hfin i j).fintype _)
      (fun a _ b _ hab => Subtype.ext (Subtype.mk.inj hab))
      (fun b _ => ⟨⟨b.1, by simpa only [AnnularCInfFramedSphere.shiftFrame_zero_core_A7] using b.2⟩,
        @Finset.mem_univ _ hfin'.fintype _, Subtype.ext rfl⟩)
      (fun p _ => by simp only [AnnularCInfFramedSphere.shiftFrame_zero_localCoreMap_A7])

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_belt_framing_eq_loTube
    (A : BKKPR20Step2Data5D hU Wctrl orient) (i : A.ι) (θ : SphereS2) (v : ClosedD2) :
    (A.rescaleToTubes_A7.belt i).framing (θ, v) =
      A.R.loTube i (⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        linarith⟩, θ) := by
  have h := A.rescaleToTubes_A7.hloTube_eq i ⟨(2 : ℝ) • v.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    linarith⟩ θ
  change A.R.loTube i _ = (A.rescaleToTubes_A7.belt i).framing _ at h
  rw [h]; congr 1; refine Prod.ext rfl (Subtype.ext ?_)
  change v.1 = (1 / 2 : ℝ) • ((2 : ℝ) • v.1)
  rw [smul_smul]; norm_num

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_att_framing_eq_hiTube
    (A : BKKPR20Step2Data5D hU Wctrl orient) (j : A.κ) (θ : SphereS2) (v : ClosedD2) :
    (A.rescaleToTubes_A7.att j).framing (θ, v) =
      A.R.hiTube j (θ, ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        linarith⟩) := by
  have h := A.rescaleToTubes_A7.hhiTube_eq j θ ⟨(2 : ℝ) • v.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    linarith⟩
  change A.R.hiTube j _ = (A.rescaleToTubes_A7.att j).framing _ at h
  rw [h]; congr 1; refine Prod.ext rfl (Subtype.ext ?_)
  change v.1 = (1 / 2 : ℝ) • ((2 : ℝ) • v.1)
  rw [smul_smul]; norm_num

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_belt_framing_range
    (A : BKKPR20Step2Data5D hU Wctrl orient) (i : A.ι) :
    Set.range (A.rescaleToTubes_A7.belt i).framing = Set.range (A.R.loTube i) := by
  ext m; constructor
  · rintro ⟨⟨θ, v⟩, rfl⟩
    rw [A.rescaleToTubes_A7_belt_framing_eq_loTube]
    exact ⟨_, rfl⟩
  · rintro ⟨⟨u, θ⟩, rfl⟩
    have h := A.rescaleToTubes_A7.hloTube_eq i u θ
    change A.R.loTube i (u, θ) = (A.rescaleToTubes_A7.belt i).framing _ at h
    exact ⟨_, h.symm⟩

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_att_framing_range
    (A : BKKPR20Step2Data5D hU Wctrl orient) (j : A.κ) :
    Set.range (A.rescaleToTubes_A7.att j).framing = Set.range (A.R.hiTube j) := by
  ext m; constructor
  · rintro ⟨⟨θ, v⟩, rfl⟩
    rw [A.rescaleToTubes_A7_att_framing_eq_hiTube]
    exact ⟨_, rfl⟩
  · rintro ⟨⟨θ, v⟩, rfl⟩
    have h := A.rescaleToTubes_A7.hhiTube_eq j θ v
    change A.R.hiTube j (θ, v) = (A.rescaleToTubes_A7.att j).framing _ at h
    exact ⟨_, h.symm⟩

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_belt_framing_inj
    (A : BKKPR20Step2Data5D hU Wctrl orient) (i : A.ι) :
    Function.Injective (A.rescaleToTubes_A7.belt i).framing := by
  rintro ⟨θ₁, v₁⟩ ⟨θ₂, v₂⟩ hEq
  rw [A.rescaleToTubes_A7_belt_framing_eq_loTube, A.rescaleToTubes_A7_belt_framing_eq_loTube] at hEq
  have h1 := A.R.injective_loTube i hEq
  have hθ : θ₁ = θ₂ := congrArg Prod.snd h1
  have hv : (2 : ℝ) • v₁.1 = (2 : ℝ) • v₂.1 := congrArg (fun p => p.1.1) h1
  exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_att_framing_inj
    (A : BKKPR20Step2Data5D hU Wctrl orient) (j : A.κ) :
    Function.Injective (A.rescaleToTubes_A7.att j).framing := by
  rintro ⟨θ₁, v₁⟩ ⟨θ₂, v₂⟩ hEq
  rw [A.rescaleToTubes_A7_att_framing_eq_hiTube, A.rescaleToTubes_A7_att_framing_eq_hiTube] at hEq
  have h1 := A.R.injective_hiTube j hEq
  have hθ : θ₁ = θ₂ := congrArg Prod.fst h1
  have hv : (2 : ℝ) • v₁.1 = (2 : ℝ) • v₂.1 := congrArg (fun p => p.2.1) h1
  exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_belt_framing_disj
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    Pairwise (Disjoint on fun i => Set.range (A.rescaleToTubes_A7.belt i).framing) := by
  intro i₁ i₂ hne
  change Disjoint (Set.range (A.rescaleToTubes_A7.belt i₁).framing)
    (Set.range (A.rescaleToTubes_A7.belt i₂).framing)
  rw [A.rescaleToTubes_A7_belt_framing_range i₁, A.rescaleToTubes_A7_belt_framing_range i₂]
  exact A.R.disjoint_loTube hne

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_att_framing_disj
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    Pairwise (Disjoint on fun j => Set.range (A.rescaleToTubes_A7.att j).framing) := by
  intro j₁ j₂ hne
  change Disjoint (Set.range (A.rescaleToTubes_A7.att j₁).framing)
    (Set.range (A.rescaleToTubes_A7.att j₂).framing)
  rw [A.rescaleToTubes_A7_att_framing_range j₁, A.rescaleToTubes_A7_att_framing_range j₂]
  exact A.R.disjoint_hiTube hne

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_sph_framing_lf
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    LocallyFinite (fun i =>
      Set.range (SmoothOuterCollarSystem.sph A.rescaleToTubes_A7.belt A.rescaleToTubes_A7.att i).framing) := by
  apply locallyFinite_sum.mpr
  refine ⟨?_, ?_⟩
  · change LocallyFinite (fun i : A.ι => Set.range (A.rescaleToTubes_A7.belt i).framing)
    simpa only [A.rescaleToTubes_A7_belt_framing_range] using A.R.locallyFinite_loTube
  · change LocallyFinite (fun j : A.κ => Set.range (A.rescaleToTubes_A7.att j).framing)
    simpa only [A.rescaleToTubes_A7_att_framing_range] using A.R.locallyFinite_hiTube

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_belt_half_midBase
    (A : BKKPR20Step2Data5D hU Wctrl orient) (i : A.ι) (θ : SphereS2) (v : ClosedD2)
    (hv : ‖v.1‖ ≤ 1 / 2) :
    |(A.midBase_A7 ((A.rescaleToTubes_A7.belt i).framing (θ, v))).1 - ((A.eι.symm i).1 : ℝ)| ≤
      2 * (A.ctrl.K : ℝ) := by
  rw [A.rescaleToTubes_A7_belt_framing_eq_loTube]
  apply A.midBase_loTube_unit_le_A7 i
  change ‖(2 : ℝ) • v.1‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

lemma BKKPR20Step2Data5D.rescaleToTubes_A7_att_half_midBase
    (A : BKKPR20Step2Data5D hU Wctrl orient) (j : A.κ) (θ : SphereS2) (v : ClosedD2)
    (hv : ‖v.1‖ ≤ 1 / 2) :
    |(A.midBase_A7 ((A.rescaleToTubes_A7.att j).framing (θ, v))).1 - ((A.eκ.symm j).1 : ℝ)| ≤
      (A.ctrl.K : ℝ) := by
  rw [A.rescaleToTubes_A7_att_framing_eq_hiTube]
  apply A.midBase_hiTube_unit_le_A7 j θ
  change ‖(2 : ℝ) • v.1‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith

end RescaleToTubes

/-! ## Part 3 — Upper Bottom-Collar Thinning & Controlled Diffeotopy Transport -/

section ThinCollarAndTransport

/-- Reparametrize an `UpperBottomCollar` to fiber thickness `ρ m ∈ (0, 1)` without modifying
`C` or the bottom seam `uColHomeo.symm (m, 0)`. -/
def UpperBottomCollar.thin_A7
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    {C : CobordismMiddleCollar W M_mid} (U : UpperBottomCollar C)
    (ρ : M_mid → ℝ) (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ m, 0 < ρ m) (hρ_lt : ∀ m, ρ m < 1) :
    UpperBottomCollar C := by
  let subCol : Set (M_mid × unitInterval) := {p | p.2.1 ≤ ρ p.1}
  let subCore : Set (M_mid × unitInterval) := {p | ρ p.1 ≤ p.2.1}
  have hsubCol_cl : IsClosed subCol :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) (hρ_cont.comp continuous_fst)
  have hsubCore_cl : IsClosed subCore :=
    isClosed_le (hρ_cont.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  let eInc : U.uCol → C.upper := Subtype.val
  have heInc_ce : Topology.IsClosedEmbedding eInc := U.isClosed_uCol.isClosedEmbedding_subtypeVal
  let uCol' : Set C.upper := eInc '' (U.uColHomeo.symm '' subCol)
  let uCore' : Set C.upper := U.uCore ∪ eInc '' (U.uColHomeo.symm '' subCore)
  have huCol'_cl : IsClosed uCol' :=
    heInc_ce.isClosedMap _ (U.uColHomeo.symm.isClosedMap _ hsubCol_cl)
  have huCore'_cl : IsClosed uCore' :=
    U.isClosed_uCore.union (heInc_ce.isClosedMap _ (U.uColHomeo.symm.isClosedMap _ hsubCore_cl))
  have hcov : uCol' ∪ uCore' = Set.univ := by
    ext y; simp only [mem_union, mem_univ, iff_true]
    by_cases hy : y ∈ U.uCol
    · let q := U.uColHomeo ⟨y, hy⟩
      rcases le_total q.2.1 (ρ q.1) with hle | hge
      · left; exact ⟨⟨y, hy⟩, ⟨q, hle, U.uColHomeo.symm_apply_apply ⟨y, hy⟩⟩, rfl⟩
      · right; right; exact ⟨⟨y, hy⟩, ⟨q, hge, U.uColHomeo.symm_apply_apply ⟨y, hy⟩⟩, rfl⟩
    · right; left
      have h := Set.eq_univ_iff_forall.mp U.cover_upper y
      exact h.resolve_left hy
  let toPair : M_mid × unitInterval → M_mid × unitInterval := fun p =>
    (p.1, ⟨p.2.1 * ρ p.1, mul_nonneg p.2.2.1 (hρ_pos p.1).le,
      by nlinarith [p.2.2.2, hρ_pos p.1, hρ_lt p.1]⟩)
  have htoPair_cont : Continuous toPair :=
    continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_snd).mul (hρ_cont.comp continuous_fst)) _)
  have htoPair_mem : ∀ p, toPair p ∈ subCol := fun p => by
    change p.2.1 * ρ p.1 ≤ ρ p.1
    nlinarith [p.2.2.2, hρ_pos p.1]
  have huCol'_sub : uCol' ⊆ U.uCol := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have huCol'_le : ∀ y : uCol', (U.uColHomeo ⟨y.1, huCol'_sub y.2⟩).2.1 ≤
      ρ (U.uColHomeo ⟨y.1, huCol'_sub y.2⟩).1 := fun y => by
    rcases y.2 with ⟨x, ⟨q, hq, hqx⟩, hxy⟩
    have hx : x = ⟨y.1, huCol'_sub y.2⟩ := Subtype.ext hxy
    have hq_eq : U.uColHomeo ⟨y.1, huCol'_sub y.2⟩ = q := by
      rw [← hx, ← hqx, U.uColHomeo.apply_symm_apply]
    rwa [hq_eq]
  let fwd : uCol' → M_mid × unitInterval := fun y =>
    let q := U.uColHomeo ⟨y.1, huCol'_sub y.2⟩
    (q.1, ⟨q.2.1 / ρ q.1, div_nonneg q.2.2.1 (hρ_pos q.1).le,
      (div_le_one (hρ_pos q.1)).2 (huCol'_le y)⟩)
  let bwd : M_mid × unitInterval → uCol' := fun p =>
    ⟨(U.uColHomeo.symm (toPair p)).1, ⟨U.uColHomeo.symm (toPair p), ⟨toPair p, htoPair_mem p, rfl⟩, rfl⟩⟩
  have hfwd_cont : Continuous fwd := by
    have hq_cont : Continuous (fun y : uCol' => U.uColHomeo ⟨y.1, huCol'_sub y.2⟩) :=
      U.uColHomeo.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact (continuous_fst.comp hq_cont).prodMk (Continuous.subtype_mk
      ((continuous_subtype_val.comp (continuous_snd.comp hq_cont)).div
        (hρ_cont.comp (continuous_fst.comp hq_cont)) (fun y => (hρ_pos _).ne')) _)
  have hbwd_cont : Continuous bwd :=
    (continuous_subtype_val.comp (U.uColHomeo.symm.continuous.comp htoPair_cont)).subtype_mk _
  have hleft : ∀ y : uCol', bwd (fwd y) = y := fun y => by
    apply Subtype.ext
    set q := U.uColHomeo ⟨y.1, huCol'_sub y.2⟩
    have htp : toPair (fwd y) = q := by
      refine Prod.ext rfl (Subtype.ext ?_)
      change (q.2.1 / ρ q.1) * ρ q.1 = q.2.1
      exact div_mul_cancel₀ _ (hρ_pos q.1).ne'
    change (U.uColHomeo.symm (toPair (fwd y))).1 = y.1
    rw [htp]
    exact congrArg Subtype.val (U.uColHomeo.symm_apply_apply ⟨y.1, huCol'_sub y.2⟩)
  have hright : ∀ p : M_mid × unitInterval, fwd (bwd p) = p := fun p => by
    have hq_eq : U.uColHomeo ⟨(bwd p).1, huCol'_sub (bwd p).2⟩ = toPair p := by
      have hsub : (⟨(bwd p).1, huCol'_sub (bwd p).2⟩ : U.uCol) = U.uColHomeo.symm (toPair p) :=
        Subtype.ext rfl
      rw [hsub, U.uColHomeo.apply_symm_apply]
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change (U.uColHomeo ⟨(bwd p).1, huCol'_sub (bwd p).2⟩).1 = p.1
      rw [hq_eq]
    · change (U.uColHomeo ⟨(bwd p).1, huCol'_sub (bwd p).2⟩).2.1 /
        ρ (U.uColHomeo ⟨(bwd p).1, huCol'_sub (bwd p).2⟩).1 = p.2.1
      rw [hq_eq]
      exact mul_div_cancel_right₀ _ (hρ_pos p.1).ne'
  let eHomeo : uCol' ≃ₜ M_mid × unitInterval :=
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }
  refine
    { uCol := uCol'
      uCore := uCore'
      isClosed_uCol := huCol'_cl
      isClosed_uCore := huCore'_cl
      cover_upper := hcov
      uColHomeo := eHomeo
      inter_collar_uCol := fun x hx => by
        obtain ⟨hu, hq⟩ := U.inter_collar_uCol x hx
        have hmem : (⟨x.1, hx⟩ : C.upper) ∈ uCol' := by
          refine ⟨⟨⟨x.1, hx⟩, hu⟩, ⟨((C.collarHomeo x).1, 0), ?_, ?_⟩, rfl⟩
          · change (0 : ℝ) ≤ ρ (C.collarHomeo x).1; exact (hρ_pos _).le
          · rw [← hq, U.uColHomeo.symm_apply_apply]
        refine ⟨hmem, ?_⟩
        have heq : U.uColHomeo ⟨⟨x.1, hx⟩, hu⟩ = ((C.collarHomeo x).1, 0) := hq
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change (U.uColHomeo ⟨⟨x.1, hx⟩, hu⟩).1 = (C.collarHomeo x).1
          rw [heq]
        · change (U.uColHomeo ⟨⟨x.1, hx⟩, hu⟩).2.1 / ρ (U.uColHomeo ⟨⟨x.1, hx⟩, hu⟩).1 = (0 : ℝ)
          rw [heq]; exact zero_div _
      uCol_zero_mem_collar := fun m => by
        change ((U.uColHomeo.symm (toPair (m, 0))).1 : C.upper).1 = (C.collarHomeo.symm (m, 1)).1
        have h0 : toPair (m, 0) = (m, 0) := by
          refine Prod.ext rfl (Subtype.ext ?_); change 0 * ρ m = 0; ring
        rw [h0]; exact U.uCol_zero_mem_collar m
      inter_uCol_uCore := fun y => by
        set q := U.uColHomeo ⟨y.1, huCol'_sub y.2⟩
        constructor
        · intro hyCore
          rcases hyCore with hUcore | ⟨x, ⟨q', hq'ge, hq'x⟩, hxy⟩
          · have h1 : q.2 = 1 := (U.inter_uCol_uCore ⟨y.1, huCol'_sub y.2⟩).mp hUcore
            have hle : q.2.1 ≤ ρ q.1 := huCol'_le y
            rw [h1] at hle; exact False.elim ((hρ_lt q.1).not_ge hle)
          · have hx : x = ⟨y.1, huCol'_sub y.2⟩ := Subtype.ext hxy
            have hqq' : q = q' := by dsimp only [q]; rw [← hx, ← hq'x, U.uColHomeo.apply_symm_apply]
            have heq : q.2.1 = ρ q.1 := le_antisymm (huCol'_le y) (hqq' ▸ hq'ge)
            apply Subtype.ext; change q.2.1 / ρ q.1 = 1
            rw [heq, div_self (hρ_pos q.1).ne']
        · intro h1
          have hdiv : q.2.1 / ρ q.1 = 1 := congrArg Subtype.val h1
          have heq : q.2.1 = ρ q.1 := by
            have := congrArg (· * ρ q.1) hdiv
            rwa [div_mul_cancel₀ _ (hρ_pos q.1).ne', one_mul] at this
          right
          exact ⟨⟨y.1, huCol'_sub y.2⟩, ⟨q, heq.ge, U.uColHomeo.symm_apply_apply _⟩, rfl⟩
      collar_disjoint_uCore := fun x hx hmem => by
        obtain ⟨hu, hq⟩ := U.inter_collar_uCol x hx
        rcases hmem with hUcore | ⟨y, ⟨q', hq'ge, hq'y⟩, hyx⟩
        · exact U.collar_disjoint_uCore x hx hUcore
        · have hy : y = ⟨⟨x.1, hx⟩, hu⟩ := Subtype.ext hyx
          have hqq' : q' = ((C.collarHomeo x).1, 0) := by
            rw [← hq, ← hy, ← hq'y, U.uColHomeo.apply_symm_apply]
          rw [hqq'] at hq'ge
          exact (hρ_pos (C.collarHomeo x).1).not_ge hq'ge }

lemma UpperBottomCollar.thin_A7_uColHomeo_symm
    {W M_mid : Type*} [TopologicalSpace W] [TopologicalSpace M_mid]
    {C : CobordismMiddleCollar W M_mid} (U : UpperBottomCollar C)
    (ρ : M_mid → ℝ) (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ m, 0 < ρ m) (hρ_lt : ∀ m, ρ m < 1)
    (m : M_mid) (t : unitInterval) :
    ((U.thin_A7 ρ hρ_cont hρ_pos hρ_lt).uColHomeo.symm (m, t)).1 =
      (U.uColHomeo.symm (m, ⟨t.1 * ρ m, mul_nonneg t.2.1 (hρ_pos m).le,
        by nlinarith [t.2.2, hρ_pos m, hρ_lt m]⟩)).1 := rfl

/-- Replace `R.U_bot` by any thinned collar with the same bottom seam (`t = 0`), leaving every
other field of `Regular23HandleCobordism5D` identically unchanged. -/
def Regular23HandleCobordism5D.withThinnedUpperCollar_A7
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (ρ : M_mid → ℝ) (hρ_cont : Continuous ρ)
    (hρ_pos : ∀ m, 0 < ρ m) (hρ_lt : ∀ m, ρ m < 1) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ where
  C := R.C
  U_bot := R.U_bot.thin_A7 ρ hρ_cont hρ_pos hρ_lt
  lo := R.lo
  hi := R.hi
  lo_top_eq := R.lo_top_eq
  hi_bot_eq := fun m => by
    rw [R.hi_bot_eq m, UpperBottomCollar.thin_A7_uColHomeo_symm]
    congr 2; refine Prod.ext rfl (Subtype.ext ?_); change (0 : ℝ) = 0 * ρ m; ring
  loFlow := R.loFlow
  loFlow_collar := R.loFlow_collar
  loFlow_corner := R.loFlow_corner
  lo_inter_collar_H2 := R.lo_inter_collar_H2
  lo_inter_top_collar := R.lo_inter_top_collar
  lo_inter_top_H2 := R.lo_inter_top_H2
  hiBelt3 := R.hiBelt3
  continuous_hiBelt3 := R.continuous_hiBelt3
  injective_hiBelt3 := R.injective_hiBelt3
  disjoint_hiBelt3 := R.disjoint_hiBelt3
  locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3
  hiBelt3_collar := R.hiBelt3_collar
  hiFlow := R.hiFlow
  hiFlow_collar := R.hiFlow_collar
  hiFlow_corner := R.hiFlow_corner
  hi_inter_collar_H3 := R.hi_inter_collar_H3
  hi_inter_bot_collar := R.hi_inter_bot_collar
  hi_inter_bot_H3 := R.hi_inter_bot_H3
  loTube := R.loTube
  continuous_loTube := R.continuous_loTube
  injective_loTube := R.injective_loTube
  disjoint_loTube := R.disjoint_loTube
  locallyFinite_loTube := R.locallyFinite_loTube
  lo_r₀ := R.lo_r₀
  lo_r₀_pos := R.lo_r₀_pos
  loBelt_eq_loTube := R.loBelt_eq_loTube
  hiTube := R.hiTube
  continuous_hiTube := R.continuous_hiTube
  injective_hiTube := R.injective_hiTube
  disjoint_hiTube := R.disjoint_hiTube
  locallyFinite_hiTube := R.locallyFinite_hiTube
  hi_r₀ := R.hi_r₀
  hi_r₀_pos := R.hi_r₀_pos
  hiAtt_eq_hiTube := R.hiAtt_eq_hiTube

private def piecewiseLin_A7 (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  let n := ⌊x⌋₊
  (1 - (x - n)) * a n + (x - n) * a (n + 1)

private lemma continuous_piecewiseLin_A7 (a : ℕ → ℝ) :
    ContinuousOn (piecewiseLin_A7 a) (Ici (0 : ℝ)) := by
  have hge (x : ℝ) (n : ℕ) (h₁ : (n : ℝ) ≤ x) (h₂ : x ≤ n + 1) :
      piecewiseLin_A7 a x = (1 - (x - n)) * a n + (x - n) * a (n + 1) := by
    rcases lt_or_eq_of_le h₂ with hlt | rfl
    · have hfl : ⌊x⌋₊ = n := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) n]) |>.2 ⟨h₁, hlt⟩
      simp [piecewiseLin_A7, hfl]
    · have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
      simp [piecewiseLin_A7, hfl]
  have hIcc (n : ℕ) : ContinuousOn (piecewiseLin_A7 a) (Icc (n : ℝ) (n + 1)) := by
    have hlin : Continuous (fun x : ℝ => (1 - (x - (n : ℝ))) * a n + (x - (n : ℝ)) * a (n + 1)) := by fun_prop
    exact hlin.continuousOn.congr fun x hx => hge x n hx.1 hx.2
  intro x hx
  have hx0 : 0 ≤ x := hx
  rcases lt_or_eq_of_le (Nat.floor_le hx0) with hlt | heq
  · exact ((hIcc ⌊x⌋₊).continuousAt (Icc_mem_nhds hlt (Nat.lt_floor_add_one x))).continuousWithinAt
  · cases hfl : ⌊x⌋₊ with
    | zero =>
      have hx_eq : x = 0 := by rw [hfl] at heq; simpa using heq.symm
      subst hx_eq
      refine (hIcc 0).continuousWithinAt (by simp) |>.mono_of_mem_nhdsWithin ?_
      exact mem_nhdsWithin.mpr ⟨Iio 1, isOpen_Iio, by norm_num, fun y ⟨hy1, hy0⟩ => by
        have h0' : (0 : ℝ) ≤ y := hy0
        have h1' : y < 1 := hy1
        simp only [Nat.cast_zero, zero_add, mem_Icc]
        exact ⟨h0', h1'.le⟩⟩
    | succ m =>
      have hcov : Icc (m : ℝ) (m + 1) ∪ Icc ((m + 1 : ℕ) : ℝ) ((m + 1 : ℕ) + 1) =
          Icc (m : ℝ) ((m + 1 : ℕ) + 1) := by
        ext y; simp only [mem_union, mem_Icc, Nat.cast_add, Nat.cast_one]; constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        · rintro ⟨h1, h2⟩; rcases le_total y (m + 1) with hy | hy; exact Or.inl ⟨h1, hy⟩; exact Or.inr ⟨hy, h2⟩
      have hx_mem : x ∈ Ioo (m : ℝ) ((m + 1 : ℕ) + 1) := by
        rw [hfl] at heq; push_cast at heq ⊢; constructor <;> linarith
      exact ((hcov ▸ (hIcc m).union_of_isClosed (hIcc (m + 1)) isClosed_Icc isClosed_Icc).continuousAt
        (Icc_mem_nhds hx_mem.1 hx_mem.2)).continuousWithinAt

/-- Existence of a continuous thinning function `ρ : M_mid → (0, 1/2]` keeping `Wctrl.r` variation
along every fiber `{m} × [0, ρ m]` of `A.R.U_bot` strictly `< 1`. -/
theorem exists_thinning_radius_A7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient) :
    ∃ ρ : M_mid → ℝ, Continuous ρ ∧ (∀ m, 0 < ρ m) ∧ (∀ m, ρ m < 1) ∧
      ∀ (m : M_mid) (s : unitInterval), s.1 ≤ ρ m →
        |(Wctrl.r (A.R.U_bot.uColHomeo.symm (m, s)).1.1).1 - (A.midBase_A7 m).1| < 1 := by
  classical
  let f : M_mid × unitInterval → ℝ := fun p =>
    |(Wctrl.r (A.R.U_bot.uColHomeo.symm p).1.1).1 - (A.midBase_A7 p.1).1|
  have hf_cont : Continuous f :=
    ((continuous_subtype_val.comp (Wctrl.continuous_r.comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp A.R.U_bot.uColHomeo.symm.continuous)))).sub
      (continuous_subtype_val.comp (A.continuous_midBase_A7.comp continuous_fst))).abs
  have hf_zero : ∀ m : M_mid, f (m, 0) = 0 := fun m => by
    dsimp only [f, BKKPR20Step2Data5D.midBase_A7]
    rw [A.R.hi_bot_eq m, sub_self, abs_zero]
  have hCompact : ∀ n : ℕ, IsCompact {m : M_mid | (A.midBase_A7 m).1 ≤ (n : ℝ) + 1} := fun n => by
    let I : Set HalfLine := {x | x.1 ≤ (n : ℝ) + 1}
    have hI : IsCompact I := by
      have he : (Subtype.val : HalfLine → ℝ) '' I = Icc 0 ((n : ℝ) + 1) := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
        · intro hx; exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
      exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (he.symm ▸ isCompact_Icc)
    exact A.proper_midBase_A7.isCompact_preimage hI
  have hSlab : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ (m : M_mid), (A.midBase_A7 m).1 ≤ (n : ℝ) + 1 →
        ∀ (s : unitInterval), s.1 ≤ ε → f (m, s) < 1 := fun n => by
    have hpt : ∀ m : M_mid, ∃ (V : Set M_mid) (ε : ℝ), IsOpen V ∧ m ∈ V ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
        ∀ m' ∈ V, ∀ s : unitInterval, s.1 ≤ ε → f (m', s) < 1 := fun m => by
      have hopen : IsOpen (f ⁻¹' Iio 1) := isOpen_Iio.preimage hf_cont
      have h0 : (m, (0 : unitInterval)) ∈ f ⁻¹' Iio 1 := by change f (m, 0) < 1; rw [hf_zero]; norm_num
      rcases isOpen_prod_iff.mp hopen m 0 h0 with ⟨V, W, hV, hW, hmV, h0W, hVW⟩
      rcases Metric.isOpen_iff.mp hW 0 h0W with ⟨δw, hδw, hδw_sub⟩
      refine ⟨V, min (δw / 2) (1 / 2), hV, hmV, lt_min (half_pos hδw) (by norm_num), min_le_right _ _,
        fun m' hm' s hs => ?_⟩
      apply hVW (show (m', s) ∈ V ×ˢ W from ⟨hm', hδw_sub ?_⟩)
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show (0 : unitInterval).1 = 0 from rfl,
        sub_zero, abs_of_nonneg s.2.1]
      exact lt_of_le_of_lt (hs.trans (min_le_left _ _)) (by linarith)
    choose V ε hV hmV hε_pos hε_le hspec using hpt
    obtain ⟨S_fin, hS_cov⟩ := (hCompact n).elim_finite_subcover V hV fun m _ => mem_iUnion.mpr ⟨m, hmV m⟩
    by_cases hne : S_fin.Nonempty
    · refine ⟨S_fin.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun m _ => hε_pos m, ?_,
        fun m hm s hs => ?_⟩
      · obtain ⟨m₀, hm₀⟩ := hne
        exact (Finset.inf'_le ε hm₀).trans (hε_le m₀)
      · rcases mem_iUnion₂.mp (hS_cov hm) with ⟨c, hcS, hmc⟩
        exact hspec c m hmc s (hs.trans (Finset.inf'_le ε hcS))
    · refine ⟨1 / 2, by norm_num, le_rfl, fun m hm _ _ => ?_⟩
      rcases mem_iUnion₂.mp (hS_cov hm) with ⟨c, hcS, _⟩
      exact False.elim (hne ⟨c, hcS⟩)
  choose ε₀ hε₀_pos hε₀_le hε₀_spec using hSlab
  let a : ℕ → ℝ := Nat.rec (ε₀ 0) (fun n u => min u (ε₀ (n + 1)))
  have ha_pos : ∀ n, 0 < a n := fun n => by
    induction n with
    | zero => exact hε₀_pos 0
    | succ k ih => exact lt_min ih (hε₀_pos (k + 1))
  have ha_le : ∀ n, a n ≤ ε₀ n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have ha_anti : ∀ n, a (n + 1) ≤ a n := fun _ => min_le_left _ _
  have ha_half : ∀ n, a n ≤ 1 / 2 := fun n => (ha_le n).trans (hε₀_le n)
  let ρ : M_mid → ℝ := fun m => piecewiseLin_A7 a (A.midBase_A7 m).1
  have hρ_cont : Continuous ρ :=
    (continuous_piecewiseLin_A7 a).comp_continuous (continuous_subtype_val.comp A.continuous_midBase_A7)
      (fun m => (A.midBase_A7 m).2)
  refine ⟨ρ, hρ_cont, fun m => ?_, fun m => ?_, fun m s hs => ?_⟩
  · let n := ⌊(A.midBase_A7 m).1⌋₊
    have h1 : (n : ℝ) ≤ (A.midBase_A7 m).1 := Nat.floor_le (A.midBase_A7 m).2
    have h2 : (A.midBase_A7 m).1 < n + 1 := Nat.lt_floor_add_one _
    have hpos : 0 < a (n + 1) := ha_pos (n + 1)
    have hle : a (n + 1) ≤ a n := ha_anti n
    change (1 - ((A.midBase_A7 m).1 - n)) * a n + ((A.midBase_A7 m).1 - n) * a (n + 1) > 0
    nlinarith
  · let n := ⌊(A.midBase_A7 m).1⌋₊
    have h1 : (n : ℝ) ≤ (A.midBase_A7 m).1 := Nat.floor_le (A.midBase_A7 m).2
    have h2 : (A.midBase_A7 m).1 < n + 1 := Nat.lt_floor_add_one _
    have h12 : a n ≤ 1 / 2 := ha_half n
    have h22 : a (n + 1) ≤ 1 / 2 := ha_half (n + 1)
    change (1 - ((A.midBase_A7 m).1 - n)) * a n + ((A.midBase_A7 m).1 - n) * a (n + 1) < 1
    nlinarith
  · let n := ⌊(A.midBase_A7 m).1⌋₊
    have h1 : (n : ℝ) ≤ (A.midBase_A7 m).1 := Nat.floor_le (A.midBase_A7 m).2
    have h2 : (A.midBase_A7 m).1 ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hρ_le : ρ m ≤ a n := by
      change (1 - ((A.midBase_A7 m).1 - n)) * a n + ((A.midBase_A7 m).1 - n) * a (n + 1) ≤ a n
      nlinarith [ha_anti n]
    exact hε₀_spec n m h2 s (hs.trans (hρ_le.trans (ha_le n)))

/-- **Controlled Smooth Diffeotopy Transport on `BKKPR20Step2Data5D` (`applyControlledSmoothDiffeotopy_A7`)**:
Given ANY smooth ambient diffeotopy `F : GlobalIsotopy M_mid` with uniform `midBase`-displacement
`≤ L`, automatically thins `A.R.U_bot` and builds the updated `A' : BKKPR20Step2Data5D hU Wctrl orient`
(with `A'.belt = A.belt`, `A'.att j = (A.att j).compDiffeo (F.homeo 1) hF_sm`, `A'.R.lo = A.R.lo`,
and a genuine `Regular23SlabControl5D Wctrl`!). -/
def BKKPR20Step2Data5D.applyControlledSmoothDiffeotopy_A7
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient)
    (F : GlobalIsotopy M_mid)
    (hF_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1))
    (hF_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm)
    (L : ℕ)
    (hF_disp : ∀ (t : unitInterval) (m : M_mid),
      |(A.midBase_A7 (F.symm.homeo t m)).1 - (A.midBase_A7 m).1| ≤ (L : ℝ))
    (hfin' : ∀ i j, {q : SphereS2 × SphereS2 |
      (A.belt i).core q.1 = ((A.att j).compDiffeo (F.homeo 1) hF_sm).core q.2}.Finite)
    (htrans' : ∀ i j (q : SphereS2 × SphereS2),
      (A.belt i).core q.1 = ((A.att j).compDiffeo (F.homeo 1) hF_sm).core q.2 →
      manifoldTransverseSign4D orient
        (annularSphereLocalCoreMap4D (A.belt i) q.1)
        (annularSphereLocalCoreMap4D ((A.att j).compDiffeo (F.homeo 1) hF_sm) q.2)
        (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0)
    (hkronecker' : ∀ i j,
      letI : DecidableEq A.κ := Classical.decEq A.κ
      annularAlgInter orient (A.belt i) ((A.att j).compDiffeo (F.homeo 1) hF_sm) (hfin' i j) =
        if A.perm i = j then 1 else 0) :
    BKKPR20Step2Data5D hU Wctrl orient := by
  let ρ := Classical.choose (exists_thinning_radius_A7 A)
  have hρ := Classical.choose_spec (exists_thinning_radius_A7 A)
  have hρ_cont : Continuous ρ := hρ.1
  have hρ_pos : ∀ m, 0 < ρ m := hρ.2.1
  have hρ_lt : ∀ m, ρ m < 1 := hρ.2.2.1
  have hρ_bound : ∀ (m : M_mid) (s : unitInterval), s.1 ≤ ρ m →
      |(Wctrl.r (A.R.U_bot.uColHomeo.symm (m, s)).1.1).1 - (A.midBase_A7 m).1| < 1 := hρ.2.2.2
  let A_thin : BKKPR20Step2Data5D hU Wctrl orient :=
    { ι := A.ι
      κ := A.κ
      R := A.R.withThinnedUpperCollar_A7 ρ hρ_cont hρ_pos hρ_lt
      c₂ := A.c₂
      c₃ := A.c₃
      eι := A.eι
      eκ := A.eκ
      ctrl :=
        { K := A.ctrl.K
          bot_eq := A.ctrl.bot_eq
          collarLo_ctrl := A.ctrl.collarLo_ctrl
          h2_ctrl := A.ctrl.h2_ctrl
          collarMid_ctrl := A.ctrl.collarMid_ctrl
          h3_ctrl := A.ctrl.h3_ctrl
          collarHi_ctrl := A.ctrl.collarHi_ctrl }
      bot_eq := A.bot_eq
      belt := A.belt
      att := A.att
      hbelt_inj := A.hbelt_inj
      hatt_inj := A.hatt_inj
      hbelt_bij := A.hbelt_bij
      hatt_bij := A.hatt_bij
      cS := A.cS
      hcS_pos := A.hcS_pos
      hcS_le := A.hcS_le
      cT := A.cT
      hcT_pos := A.hcT_pos
      hcT_le := A.hcT_le
      hloTube_eq := A.hloTube_eq
      hhiTube_eq := A.hhiTube_eq
      perm := A.perm
      hfin := A.hfin
      htrans := A.htrans
      hkronecker := A.hkronecker }
  have hΨ : ∀ y : A_thin.R.C.upper,
      |(Wctrl.r (upperCollarTwistHomeo A_thin.R.U_bot F.symm y).1).1 - (Wctrl.r y.1).1| ≤
        ((L + 2 : ℕ) : ℝ) := by
    intro y
    by_cases hy : y ∈ A_thin.R.U_bot.uCol
    · let q := A_thin.R.U_bot.uColHomeo ⟨y, hy⟩
      let m := q.1
      let s := q.2
      let m' := F.symm.homeo (unitInterval.symm s) m
      have hy_eq : y = (A_thin.R.U_bot.uColHomeo.symm (m, s)).1 :=
        (congrArg Subtype.val (A_thin.R.U_bot.uColHomeo.symm_apply_apply ⟨y, hy⟩)).symm
      have htw_eq : upperCollarTwistHomeo A_thin.R.U_bot F.symm y =
          (A_thin.R.U_bot.uColHomeo.symm (m', s)).1 := by
        classical
        change (if hy' : y ∈ A_thin.R.U_bot.uCol then _ else _) = _
        rw [dite_eq_left hy]
      have hsm_le : s.1 * ρ m ≤ ρ m := by nlinarith [s.2.2, hρ_pos m]
      have hsm'_le : s.1 * ρ m' ≤ ρ m' := by nlinarith [s.2.2, hρ_pos m']
      have h1 : |(Wctrl.r (upperCollarTwistHomeo A_thin.R.U_bot F.symm y).1).1 - (A.midBase_A7 m').1| < 1 := by
        rw [htw_eq]
        exact hρ_bound m' ⟨s.1 * ρ m', mul_nonneg s.2.1 (hρ_pos m').le,
          by nlinarith [s.2.2, hρ_pos m', hρ_lt m']⟩ hsm'_le
      have h2 : |(A.midBase_A7 m').1 - (A.midBase_A7 m).1| ≤ (L : ℝ) :=
        hF_disp (unitInterval.symm s) m
      have h3 : |(Wctrl.r y.1).1 - (A.midBase_A7 m).1| < 1 := by
        rw [hy_eq]
        exact hρ_bound m ⟨s.1 * ρ m, mul_nonneg s.2.1 (hρ_pos m).le,
          by nlinarith [s.2.2, hρ_pos m, hρ_lt m]⟩ hsm_le
      rw [abs_lt] at h1 h3; rw [abs_le] at h2 ⊢
      push_cast; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · have hfix : upperCollarTwistHomeo A_thin.R.U_bot F.symm y = y := by
        classical
        change (if hy' : y ∈ A_thin.R.U_bot.uCol then _ else _) = y
        rw [dite_eq_right hy]
      rw [hfix, sub_self, abs_zero]
      exact Nat.cast_nonneg _
  exact A_thin.applySmoothDiffeotopy F hF_sm hF_symm_sm
    (A_thin.isotopyUpperHalfSlabControl F (L + 2) hΨ) hfin' htrans' hkronecker'

lemma BKKPR20Step2Data5D.applyControlledSmoothDiffeotopy_A7_belt
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient) (F : GlobalIsotopy M_mid)
    (hF_sm hF_symm_sm) (L : ℕ) (hF_disp) (hfin' htrans' hkronecker') :
    (A.applyControlledSmoothDiffeotopy_A7 F hF_sm hF_symm_sm L hF_disp hfin' htrans' hkronecker').belt = A.belt :=
  rfl

lemma BKKPR20Step2Data5D.applyControlledSmoothDiffeotopy_A7_att
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] {orient : SmoothOrientation4D M_mid}
    (A : BKKPR20Step2Data5D hU Wctrl orient) (F : GlobalIsotopy M_mid)
    (hF_sm hF_symm_sm) (L : ℕ) (hF_disp) (hfin' htrans' hkronecker') (j : A.κ) :
    (A.applyControlledSmoothDiffeotopy_A7 F hF_sm hF_symm_sm L hF_disp hfin' htrans' hkronecker').att j =
      (A.att j).compDiffeo (F.homeo 1) hF_sm :=
  rfl

end ThinCollarAndTransport

/-! ## Part 4 — Locally Finite Annular Parallel-Pushoff Persistence -/

section PushoffPersistence

lemma annularAlgInter_comm_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (S T : AnnularCInfFramedSphere M ∅)
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite)
    (hfin' : {p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2}.Finite) :
    annularAlgInter orient T S hfin' = annularAlgInter orient S T hfin := by
  let e : ↥{p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2} ≃
      ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), q.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let : Fintype ↥{p : SphereS2 × SphereS2 | T.core p.1 = S.core p.2} := hfin'.fintype
  let : Fintype ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} := hfin.fintype
  unfold annularAlgInter
  refine Fintype.sum_equiv e _ _ fun p => ?_
  exact manifoldTransverseSign4D_swap_s3b orient (by
    rw [annularLocalCoreMap4D_apply_coord, annularLocalCoreMap4D_apply_coord]; exact p.2.symm)

private def hemisphereOpen_A7 (x₀ : SphereS2) : Set SphereS2 :=
  if 0 ≤ x₀.1 2 then {x : SphereS2 | -1 < x.1 2} else {x : SphereS2 | x.1 2 < 1}

private def hemisphereInv_A7 (x₀ x : SphereS2) : Euc 2 :=
  if 0 ≤ x₀.1 2 then
    WithLp.toLp 2 ![x.1 0 / (1 + x.1 2), x.1 1 / (1 + x.1 2)]
  else
    WithLp.toLp 2 ![x.1 0 / (1 - x.1 2), -(x.1 1 / (1 - x.1 2))]

private lemma contDiff_sphereLocalParam4D_A7 (x₀ : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D x₀) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · unfold sphereS2HemisphereMinusOriented
    refine contDiff_sphereS2HemisphereMinus.comp ?_
    have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma hemisphereOpen_A7_props (x₀ : SphereS2) :
    IsOpen (hemisphereOpen_A7 x₀) ∧ x₀ ∈ hemisphereOpen_A7 x₀ ∧
    ContinuousOn (hemisphereInv_A7 x₀) (hemisphereOpen_A7 x₀) ∧
    hemisphereInv_A7 x₀ x₀ = sphereLocalCoord4D x₀ ∧
    (∀ x ∈ hemisphereOpen_A7 x₀, sphereLocalParam4D x₀ (hemisphereInv_A7 x₀ x) = x.1) ∧
    (∀ u : Euc 2,
      (⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ : SphereS2) ∈ hemisphereOpen_A7 x₀ ∧
      hemisphereInv_A7 x₀ ⟨sphereLocalParam4D x₀ u, sphereLocalParam4D_mem_sphere x₀ u⟩ = u) := by
  have hsq : ∀ x : SphereS2, x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := fun x => by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  by_cases h0 : 0 ≤ x₀.1 2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_A7, h0, ↓reduceIte]
      exact isOpen_Ioi.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    · simp only [hemisphereOpen_A7, h0, ↓reduceIte, mem_ofPred_eq]; linarith
    · show ContinuousOn (fun x : SphereS2 => hemisphereInv_A7 x₀ x) (hemisphereOpen_A7 x₀)
      simp only [hemisphereOpen_A7, hemisphereInv_A7, h0, ↓reduceIte]
      have hden : ∀ x : SphereS2, -1 < x.1 2 → 1 + x.1 2 ≠ 0 := fun x hx => by linarith
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn.div
          (continuous_const.add ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).continuousOn
          (fun x hx => hden x hx)
      · exact ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousOn.div
          (continuous_const.add ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).continuousOn
          (fun x hx => hden x hx)
    · simp [hemisphereInv_A7, sphereLocalCoord4D, h0]
    · intro x hx
      simp only [hemisphereOpen_A7, h0, ↓reduceIte, mem_ofPred_eq] at hx
      have hden : 1 + x.1 2 ≠ 0 := by linarith
      have hden2 : 1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2 = 2 / (1 + x.1 2) := by
        field_simp [hden]; nlinarith [hsq x]
      simp only [sphereLocalParam4D, hemisphereInv_A7, h0, ↓reduceIte]
      ext i; fin_cases i
      · change 2 * (x.1 0 / (1 + x.1 2)) / (1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2) = x.1 0
        rw [hden2]; field_simp [hden]
      · change 2 * (x.1 1 / (1 + x.1 2)) / (1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2) = x.1 1
        rw [hden2]; field_simp [hden]
      · change (1 - (x.1 0 / (1 + x.1 2)) ^ 2 - (x.1 1 / (1 + x.1 2)) ^ 2) /
            (1 + (x.1 0 / (1 + x.1 2)) ^ 2 + (x.1 1 / (1 + x.1 2)) ^ 2) = x.1 2
        rw [hden2]; field_simp [hden]; nlinarith [hsq x]
    · intro u
      have hst : 0 < stereoDenom u := by unfold stereoDenom; positivity
      have h1z : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
        change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / (1 + u 0 ^ 2 + u 1 ^ 2) = 2 / (1 + u 0 ^ 2 + u 1 ^ 2)
        have hst' : 1 + u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by positivity
        field_simp [hst']; ring
      constructor
      · simp only [hemisphereOpen_A7, sphereLocalParam4D, h0, ↓reduceIte, mem_ofPred_eq]
        have : 0 < 2 / stereoDenom u := div_pos two_pos hst
        linarith
      · simp only [hemisphereInv_A7, sphereLocalParam4D, h0, ↓reduceIte]
        ext i; fin_cases i
        · change sphereS2HemispherePlus u 0 / (1 + sphereS2HemispherePlus u 2) = u 0
          rw [h1z]; change (2 * u 0 / stereoDenom u) / (2 / stereoDenom u) = u 0
          field_simp [hst.ne']
        · change sphereS2HemispherePlus u 1 / (1 + sphereS2HemispherePlus u 2) = u 1
          rw [h1z]; change (2 * u 1 / stereoDenom u) / (2 / stereoDenom u) = u 1
          field_simp [hst.ne']
  · push Not at h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hemisphereOpen_A7, h0.not_ge, ↓reduceIte]
      exact isOpen_Iio.preimage ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)
    · simp only [hemisphereOpen_A7, h0.not_ge, ↓reduceIte, mem_ofPred_eq]; linarith
    · show ContinuousOn (fun x : SphereS2 => hemisphereInv_A7 x₀ x) (hemisphereOpen_A7 x₀)
      simp only [hemisphereOpen_A7, hemisphereInv_A7, h0.not_ge, ↓reduceIte]
      have hden : ∀ x : SphereS2, x.1 2 < 1 → 1 - x.1 2 ≠ 0 := fun x hx => by linarith
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn (continuousOn_pi.mpr fun i => ?_)
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).continuousOn.div
          (continuous_const.sub ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).continuousOn
          (fun x hx => hden x hx)
      · exact (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).continuousOn.div
          (continuous_const.sub ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)).continuousOn
          (fun x hx => hden x hx)).neg
    · simp [hemisphereInv_A7, sphereLocalCoord4D, h0.not_ge]
    · intro x hx
      simp only [hemisphereOpen_A7, h0.not_ge, ↓reduceIte, mem_ofPred_eq] at hx
      have hden : 1 - x.1 2 ≠ 0 := by linarith
      have hden2 : 1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (x.1 1 / (1 - x.1 2)) ^ 2 = 2 / (1 - x.1 2) := by
        field_simp [hden]; nlinarith [hsq x]
      simp only [sphereLocalParam4D, hemisphereInv_A7, h0.not_ge, ↓reduceIte, sphereS2HemisphereMinusOriented]
      ext i; fin_cases i
      · change 2 * (x.1 0 / (1 - x.1 2)) /
            (1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (-( -(x.1 1 / (1 - x.1 2)))) ^ 2) = x.1 0
        rw [neg_neg, hden2]; field_simp [hden]
      · change 2 * (-( -(x.1 1 / (1 - x.1 2)))) /
            (1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (-( -(x.1 1 / (1 - x.1 2)))) ^ 2) = x.1 1
        rw [neg_neg, hden2]; field_simp [hden]
      · change ((x.1 0 / (1 - x.1 2)) ^ 2 + (-( -(x.1 1 / (1 - x.1 2)))) ^ 2 - 1) /
            (1 + (x.1 0 / (1 - x.1 2)) ^ 2 + (-( -(x.1 1 / (1 - x.1 2)))) ^ 2) = x.1 2
        rw [neg_neg, hden2]; field_simp [hden]; nlinarith [hsq x]
    · intro u
      have hst : 0 < stereoDenom (WithLp.toLp 2 ![u 0, -u 1] : Euc 2) := by unfold stereoDenom; positivity
      have h1z : 1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2 =
          2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := by
        change 1 - (u 0 ^ 2 + (-u 1) ^ 2 - 1) / (1 + u 0 ^ 2 + (-u 1) ^ 2) =
          2 / (1 + u 0 ^ 2 + (-u 1) ^ 2)
        have hst' : 1 + u 0 ^ 2 + (-u 1) ^ 2 ≠ 0 := by positivity
        field_simp [hst']; ring
      constructor
      · simp only [hemisphereOpen_A7, sphereLocalParam4D, h0.not_ge, ↓reduceIte,
          sphereS2HemisphereMinusOriented, mem_ofPred_eq]
        have : 0 < 2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]) := div_pos two_pos hst
        linarith
      · simp only [hemisphereInv_A7, sphereLocalParam4D, h0.not_ge, ↓reduceIte,
          sphereS2HemisphereMinusOriented]
        ext i; fin_cases i
        · change sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 0 /
              (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2) = u 0
          rw [h1z]
          change (2 * u 0 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
              (2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) = u 0
          field_simp [hst.ne']
        · change -(sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 1 /
              (1 - sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) 2)) = u 1
          rw [h1z]
          change -((2 * (-u 1) / stereoDenom (WithLp.toLp 2 ![u 0, -u 1])) /
              (2 / stereoDenom (WithLp.toLp 2 ![u 0, -u 1]))) = u 1
          field_simp [hst.ne']

set_option maxHeartbeats 800000 in
/-- **Locally Finite Annular Parallel-Pushoff Persistence (`exists_annular_pushoff_persistence_lf_A7`)**:
Given an embedded `G : AnnularCInfFramedSphere M ∅` (`Function.Injective G.framing`, `hG_bij`)
and ANY locally finite family `T : ι → AnnularCInfFramedSphere M ∅` meeting `G.core` transversely
in finitely many points per index, constructs a tiny parallel pushoff `G' = G.shiftFrame v₀ r₀`
inside the half-radius tube (`‖v₀‖ + r₀ ≤ 1 / 2`, `0 < r₀ < ‖v₀‖`), completely disjoint from
`G.core` and from every `T b` that `G.core` avoided, and preserving finite transverse intersections
and exact `annularAlgInter` against EVERY `T b`! -/
theorem exists_annular_pushoff_persistence_lf_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (G : AnnularCInfFramedSphere M ∅)
    (hG_inj : Function.Injective G.framing)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ annularSphereLocalFramedMap4D G x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {ι : Type*} (T : ι → AnnularCInfFramedSphere M ∅)
    (hT_lf : LocallyFinite (fun b => Set.range (T b).core))
    (hfin : ∀ b : ι, {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2}.Finite)
    (htr : ∀ (b : ι) (x y : SphereS2), (T b).core x = G.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x)
        (annularLocalCoreMap4D G y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) :
    ∃ (v₀ : Euc 2) (r₀ : ℝ) (hr₀ : 0 < r₀) (hb_half : ‖v₀‖ + r₀ ≤ 1 / 2),
      let hb : ‖v₀‖ + r₀ ≤ 1 := hb_half.trans (by norm_num)
      let G' := G.shiftFrame v₀ r₀ hr₀ hb
      r₀ < ‖v₀‖ ∧
      Function.Injective G'.framing ∧
      (∀ (x : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (G'.framing (x, v)) ∘ annularSphereLocalFramedMap4D G' x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      Disjoint (Set.range G'.framing) (Set.range G.core) ∧
      (∀ b : ι, Disjoint (Set.range G.core) (Set.range (T b).core) →
        Disjoint (Set.range G'.framing) (Set.range (T b).core)) ∧
      (∀ b : ι, ∃ hfin' : {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite,
        (∀ x y : SphereS2, (T b).core x = G'.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x)
            (annularLocalCoreMap4D G' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        annularAlgInter orient (T b) G' hfin' = annularAlgInter orient (T b) G (hfin b)) := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Step 1: Only finitely many `b : ι` hit `Set.range G.core`; the rest form a closed set `K_far`.
  let I_hit : Set ι := {b : ι | (Set.range G.core ∩ Set.range (T b).core).Nonempty}
  have hI_fin : I_hit.Finite := by
    have hK_cpt : IsCompact (Set.range G.core) := isCompact_range G.core.continuous
    choose U hU_nhd hU_fin using hT_lf
    obtain ⟨s, hs_cov⟩ := hK_cpt.elim_nhds_subcover U (fun m _ => hU_nhd m)
    refine (s.finite_toSet.biUnion fun m _ => hU_fin m).subset ?_
    intro b ⟨m, hmG, hmT⟩
    rcases mem_iUnion₂.mp (hs_cov.2 hmG) with ⟨c, hc, hmc⟩
    exact mem_biUnion hc ⟨m, hmT, hmc⟩
  let K_far : Set M := ⋃ b : {b : ι // b ∉ I_hit}, Set.range (T b.1).core
  have hKfar_cl : IsClosed K_far :=
    (hT_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun b =>
      (isCompact_range (T b.1).core.continuous).isClosed
  have hKfar_disj : Disjoint (Set.range G.core) K_far := by
    rw [Set.disjoint_left]; rintro m hmG hmFar
    rcases mem_iUnion.mp hmFar with ⟨⟨b, hb⟩, hmT⟩
    exact hb ⟨m, hmG, hmT⟩
  have hρ_far_ex : ∃ ρ_far > 0, ∀ (x : SphereS2) (v : ClosedD2), ‖v.1‖ < ρ_far → G.framing (x, v) ∉ K_far := by
    have hO : IsOpen (G.framing ⁻¹' K_farᶜ) := hKfar_cl.isOpen_compl.preimage G.framing.continuous
    have hpt : ∀ x : SphereS2, ∃ ε > 0, Metric.ball x ε ×ˢ {v : ClosedD2 | ‖v.1‖ < ε} ⊆ G.framing ⁻¹' K_farᶜ := fun x => by
      have hx0 : (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ G.framing ⁻¹' K_farᶜ :=
        Set.disjoint_left.mp hKfar_disj ⟨x, rfl⟩
      rcases Metric.isOpen_iff.mp hO _ hx0 with ⟨ε, hε, hsub⟩
      refine ⟨ε, hε, fun q ⟨hq1, hq2⟩ => hsub ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨Metric.mem_ball.mp hq1, by simpa [Subtype.dist_eq, dist_eq_norm] using hq2⟩
    choose rad hrad_pos hrad_sub using hpt
    obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (rad x))
      (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hrad_pos x)⟩)
    by_cases hs : s.Nonempty
    · refine ⟨s.inf' hs rad, (Finset.lt_inf'_iff hs).mpr fun c _ => hrad_pos c, fun x v hv => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, hxc⟩
      exact hrad_sub c ⟨hxc, lt_of_lt_of_le hv (Finset.inf'_le rad hcs)⟩
    · exact ⟨1, one_pos, fun x _ _ => by
        rcases mem_iUnion₂.mp (hs_cov (mem_univ x)) with ⟨c, hcs, _⟩
        exact False.elim (hs ⟨c, hcs⟩)⟩
  obtain ⟨ρ_far, hρfar_pos, hρfar_spec⟩ := hρ_far_ex
  -- Step 2: Per-target persistence radius `ρ_T b > 0` for each `b ∈ I_hit`!
  have hρT_ex : ∀ b : ι, ∃ ρ > 0,
      ∀ (v : Euc 2) (_hv : ‖v‖ < ρ) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
        let G' := G.shiftFrame v r hr hb
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite,
          (∀ x y : SphereS2, (T b).core x = G'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) x)
              (annularLocalCoreMap4D G' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularAlgInter orient (T b) G' hfin' = annularAlgInter orient (T b) G (hfin b) := fun b => by
    let S_pts : Finset (SphereS2 × SphereS2) := (hfin b).toFinset
    let pairs_ne : Finset ((SphereS2 × SphereS2) × (SphereS2 × SphereS2)) :=
      (S_pts ×ˢ S_pts).filter fun p => p.1 ≠ p.2
    let d_sep : ℝ := if h : pairs_ne.Nonempty then pairs_ne.inf' h (fun p => dist p.1 p.2) else 1
    have hd_sep_pos : 0 < d_sep := by
      dsimp only [d_sep]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun p hp => dist_pos.mpr (Finset.mem_filter.mp hp).2
      · exact one_pos
    have hd_sep_le : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ → d_sep ≤ dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne => by
      have hmem : (q₁, q₂) ∈ pairs_ne := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, hne⟩
      dsimp only [d_sep]; rw [dite_eq_left ⟨(q₁, q₂), hmem⟩]
      exact Finset.inf'_le (fun p : (SphereS2 × SphereS2) × (SphereS2 × SphereS2) => dist p.1 p.2) hmem
    have hloc : ∀ q : SphereS2 × SphereS2, ∃ (W_x W_y : Set SphereS2) (r_q : ℝ),
        IsOpen W_x ∧ q.1 ∈ W_x ∧ W_x ⊆ Metric.ball q.1 (d_sep / 2) ∧
        IsOpen W_y ∧ q.2 ∈ W_y ∧ W_y ⊆ Metric.ball q.2 (d_sep / 2) ∧ 0 < r_q ∧
        (q ∈ S_pts →
          ∀ (v : Euc 2) (_hv : ‖v‖ < r_q) (r : ℝ) (hr : 0 < r) (hb : ‖v‖ + r ≤ 1),
            (∃! p : SphereS2 × SphereS2, p.1 ∈ W_x ∧ p.2 ∈ W_y ∧
              (T b).core p.1 = (G.shiftFrame v r hr hb).core p.2) ∧
            (∀ p : SphereS2 × SphereS2, p.1 ∈ W_x → p.2 ∈ W_y →
              (T b).core p.1 = (G.shiftFrame v r hr hb).core p.2 →
              manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) p.1)
                  (annularLocalCoreMap4D (G.shiftFrame v r hr hb) p.2)
                  (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2) =
                manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1)
                  (annularLocalCoreMap4D G q.2)
                  (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2))) := fun q => by
      by_cases hq : q ∈ S_pts
      · have hq_eq : (T b).core q.1 = G.core q.2 := (hfin b).mem_toFinset.mp hq
        have hq_tr := htr b q.1 q.2 hq_eq
        obtain ⟨hHo, hq1_Ho, hHinv_c, hHinv_q1, hHinv_l, hHinv_r⟩ := hemisphereOpen_A7_props q.1
        let pS2 : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D q.1 u, sphereLocalParam4D_mem_sphere q.1 u⟩
        have hpS2_cont : Continuous pS2 :=
          Continuous.subtype_mk (contDiff_sphereLocalParam4D_A7 q.1).continuous _
        let U_loc : Set (Euc 2) := pS2 ⁻¹' (hemisphereOpen_A7 q.1 ∩ Metric.ball q.1 (d_sep / 2))
        have hUloc_o : IsOpen U_loc := (hHo.inter Metric.isOpen_ball).preimage hpS2_cont
        have ha₀_Uloc : sphereLocalCoord4D q.1 ∈ U_loc := by
          have hEq : pS2 (sphereLocalCoord4D q.1) = q.1 := Subtype.ext (sphereLocalParam4D_apply_coord q.1)
          change pS2 (sphereLocalCoord4D q.1) ∈ hemisphereOpen_A7 q.1 ∩ Metric.ball q.1 (d_sep / 2)
          rw [hEq]; exact ⟨hq1_Ho, Metric.mem_ball_self (half_pos hd_sep_pos)⟩
        obtain ⟨W_a, W_y, r_q, hWa_o, _, hWa_sub, hWy_o, hy_m, hWy_sub, hr_q_pos, _, hspec⟩ :=
          exists_local_transverse_persistence_6d orient G hUloc_o
            (contMDiff_annularSphereLocalCoreMap4D (T b) q.1).contMDiffOn ha₀_Uloc
            Metric.isOpen_ball q.2 (Metric.mem_ball_self (half_pos hd_sep_pos))
            (by rw [annularSphereLocalCoreMap4D_apply_coord]; exact hq_eq) hq_tr
        let W_x : Set SphereS2 := hemisphereOpen_A7 q.1 ∩ hemisphereInv_A7 q.1 ⁻¹' W_a
        have hWx_o : IsOpen W_x := hHinv_c.isOpen_inter_preimage hHo hWa_o
        have hq1_Wx : q.1 ∈ W_x := ⟨hq1_Ho, by show hemisphereInv_A7 q.1 q.1 ∈ W_a; rwa [hHinv_q1]⟩
        have hWx_sub : W_x ⊆ Metric.ball q.1 (d_sep / 2) := fun x hx => by
          have hmem := (hWa_sub hx.2).2
          have hEq : pS2 (hemisphereInv_A7 q.1 x) = x := Subtype.ext (hHinv_l x hx.1)
          rwa [hEq] at hmem
        refine ⟨W_x, W_y, r_q, hWx_o, hq1_Wx, hWx_sub, hWy_o, hy_m, hWy_sub, hr_q_pos, fun _ v hv r hr hb => ?_⟩
        obtain ⟨⟨⟨a_s, y_s⟩, ⟨ha_s, hy_s, hhit_s⟩, huniq_s⟩, hsgn_s⟩ := hspec v hv r hr hb
        have hcore_T : ∀ x ∈ W_x, annularSphereLocalCoreMap4D (T b) q.1 (hemisphereInv_A7 q.1 x) = (T b).core x := fun x hx => by
          change (T b).extMap (sphereLocalParam4D q.1 (hemisphereInv_A7 q.1 x), 0) = (T b).core x
          rw [hHinv_l x hx.1]; exact (T b).extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩
        constructor
        · let x_s : SphereS2 := pS2 a_s
          have hx_s_Wx : x_s ∈ W_x := ⟨(hWa_sub ha_s).1, by
            show hemisphereInv_A7 q.1 x_s ∈ W_a; rwa [(hHinv_r a_s).2]⟩
          have hxs_hit : (T b).core x_s = (G.shiftFrame v r hr hb).core y_s := by
            rw [← hcore_T x_s hx_s_Wx, (hHinv_r a_s).2]; exact hhit_s
          refine ⟨(x_s, y_s), ⟨hx_s_Wx, hy_s, hxs_hit⟩, ?_⟩
          rintro ⟨x, y⟩ ⟨hx_W, hy_W, hxy⟩
          have heq_ay := huniq_s (hemisphereInv_A7 q.1 x, y) ⟨hx_W.2, hy_W, (hcore_T x hx_W).trans hxy⟩
          have ha_eq : hemisphereInv_A7 q.1 x = a_s := congrArg Prod.fst heq_ay
          have hy_eq : y = y_s := congrArg Prod.snd heq_ay
          exact Prod.ext (Subtype.ext (by rw [← hHinv_l x hx_W.1, ha_eq])) hy_eq
        · rintro ⟨x, y⟩ hx_W hy_W hxy
          have h1 := hsgn_s (hemisphereInv_A7 q.1 x, y) hx_W.2 hy_W ((hcore_T x hx_W).trans hxy)
          have hswap1 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) q.1)
              (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y) (hemisphereInv_A7 q.1 x) (sphereLocalCoord4D y) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y)
                (annularSphereLocalCoreMap4D (T b) q.1) (sphereLocalCoord4D y) (hemisphereInv_A7 q.1 x) :=
            manifoldTransverseSign4D_swap_s3b orient (by
              rw [hcore_T x hx_W, annularSphereLocalCoreMap4D_apply_coord]; exact hxy.symm)
          have hswap2 : manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y)
              (annularSphereLocalCoreMap4D (T b) x) (sphereLocalCoord4D y) (sphereLocalCoord4D x) =
              manifoldTransverseSign4D orient (annularSphereLocalCoreMap4D (T b) x)
                (annularSphereLocalCoreMap4D (G.shiftFrame v r hr hb) y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) :=
            manifoldTransverseSign4D_swap_s3b orient (by
              rw [annularSphereLocalCoreMap4D_apply_coord, annularSphereLocalCoreMap4D_apply_coord]; exact hxy)
          rw [hswap1, manifoldTransverseSign4D_annular_invariant_right orient (T b) (hHinv_l x hx_W.1), hswap2] at h1
          exact h1
      · exact ⟨Metric.ball q.1 (d_sep / 2), Metric.ball q.2 (d_sep / 2), 1,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl,
          Metric.isOpen_ball, Metric.mem_ball_self (half_pos hd_sep_pos), Subset.rfl, one_pos,
          fun h => False.elim (hq h)⟩
    choose Wx Wy rq hWx_o hWx_m hWx_sub hWy_o hWy_m hWy_sub hrq_pos hrq_spec using hloc
    let C_out : Set (SphereS2 × SphereS2) := (⋃ q ∈ S_pts, Wx q ×ˢ Wy q)ᶜ
    have hCout_cl : IsClosed C_out := (isOpen_biUnion fun q _ => (hWx_o q).prod (hWy_o q)).isClosed_compl
    have hCout_cpt : IsCompact C_out := hCout_cl.isCompact
    have hρ_out_ex : ∃ ρ_out > 0, ∀ (v : Euc 2), ‖v‖ < ρ_out → ∀ p ∈ C_out,
        ∀ (hv1 : ‖v‖ ≤ 1), (T b).core p.1 ≠ G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩) := by
      by_cases hne : C_out.Nonempty
      · have hdist_cont : Continuous (fun p : SphereS2 × SphereS2 => dist ((T b).core p.1) (G.core p.2)) :=
          ((T b).core.continuous.comp continuous_fst).dist (G.core.continuous.comp continuous_snd)
        obtain ⟨p_min, hp_min, hp_le⟩ := hCout_cpt.exists_isMinOn hne hdist_cont.continuousOn
        have hη_pos : 0 < dist ((T b).core p_min.1) (G.core p_min.2) := by
          refine dist_pos.mpr fun hEq => ?_
          exact hp_min (mem_iUnion₂.mpr ⟨p_min, (hfin b).mem_toFinset.mpr hEq, hWx_m p_min, hWy_m p_min⟩)
        set η := dist ((T b).core p_min.1) (G.core p_min.2)
        rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous G.framing.continuous)
          η hη_pos with ⟨δu, hδu_pos, hδu_spec⟩
        refine ⟨min δu 1, lt_min hδu_pos one_pos, fun v hv p hp hv1 hEq => ?_⟩
        have hclose : dist (G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) (G.core p.2) < η := by
          apply hδu_spec; rw [Prod.dist_eq, dist_self, max_lt_iff]
          exact ⟨hδu_pos, by simpa [Subtype.dist_eq, dist_eq_norm] using lt_of_lt_of_le hv (min_le_left _ _)⟩
        rw [← hEq] at hclose
        have hmin_le : η ≤ dist ((T b).core p.1) (G.core p.2) := hp_le hp
        linarith
      · exact ⟨1, one_pos, fun _ _ p hp _ => False.elim (hne ⟨p, hp⟩)⟩
    obtain ⟨ρ_out, hρout_pos, hρout_spec⟩ := hρ_out_ex
    let ρ_loc : ℝ := if h : S_pts.Nonempty then S_pts.inf' h rq else 1
    have hρloc_pos : 0 < ρ_loc := by
      dsimp only [ρ_loc]; split_ifs with h
      · exact (Finset.lt_inf'_iff h).mpr fun q _ => hrq_pos q
      · exact one_pos
    refine ⟨min ρ_out (min ρ_loc 1), lt_min hρout_pos (lt_min hρloc_pos one_pos), fun v hv r hr hb => ?_⟩
    let G' := G.shiftFrame v r hr hb
    have hv_out : ‖v‖ < ρ_out := lt_of_lt_of_le hv (min_le_left _ _)
    have hv_loc : ‖v‖ < ρ_loc := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
    have hv_le1 : ‖v‖ ≤ 1 := by linarith
    have hdisj_boxes : ∀ q₁ ∈ S_pts, ∀ q₂ ∈ S_pts, q₁ ≠ q₂ →
        Disjoint (Wx q₁ ×ˢ Wy q₁) (Wx q₂ ×ˢ Wy q₂) := fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]; rintro p ⟨hp1x, hp1y⟩ ⟨hp2x, hp2y⟩
      have h1 : dist p q₁ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₁ hp1x), Metric.mem_ball.mp (hWy_sub q₁ hp1y)⟩
      have h2 : dist p q₂ < d_sep / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨Metric.mem_ball.mp (hWx_sub q₂ hp2x), Metric.mem_ball.mp (hWy_sub q₂ hp2y)⟩
      have htr' := dist_triangle q₁ p q₂; rw [dist_comm q₁ p] at htr'
      linarith [hd_sep_le q₁ hq₁ q₂ hq₂ hne]
    have hcover_hit : ∀ p : SphereS2 × SphereS2, (T b).core p.1 = G'.core p.2 →
        ∃ q ∈ S_pts, p ∈ Wx q ×ˢ Wy q := fun p hp => by
      by_contra hnot
      have hpC : p ∈ C_out := fun hm => by rcases mem_iUnion₂.mp hm with ⟨q, hq, hpq⟩; exact hnot ⟨q, hq, hpq⟩
      have hcore_eq : G'.core p.2 = G.framing (p.2, ⟨v, mem_closedBall_zero_iff.mpr hv_le1⟩) := by
        change G.framing (p.2, ⟨v + r • 0, _⟩) = _; congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      exact hρout_spec v hv_out p hpC hv_le1 (hp.trans hcore_eq)
    have hq_ex : ∀ q : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        ∃! p : SphereS2 × SphereS2, p.1 ∈ Wx q.1 ∧ p.2 ∈ Wy q.1 ∧ (T b).core p.1 = G'.core p.2 := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact (hrq_spec q.1 hqS v hvq r hr hb).1
    choose toP htoP_mem htoP_uniq using hq_ex
    let eBij : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} ≃
        ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2} :=
      { toFun := fun q => ⟨toP q, (htoP_mem q).2.2⟩
        invFun := fun p =>
          let q := Classical.choose (hcover_hit p.1 p.2)
          ⟨q, (hfin b).mem_toFinset.mp (Classical.choose_spec (hcover_hit p.1 p.2)).1⟩
        left_inv := fun q => by
          set q' := Classical.choose (hcover_hit (toP q) (htoP_mem q).2.2)
          have hq'S := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).1
          have hq'mem := (Classical.choose_spec (hcover_hit (toP q) (htoP_mem q).2.2)).2
          apply Subtype.ext; by_contra hne
          exact Set.disjoint_left.mp (hdisj_boxes q' hq'S q.1 ((hfin b).mem_toFinset.mpr q.2) hne)
            hq'mem ⟨(htoP_mem q).1, (htoP_mem q).2.1⟩
        right_inv := fun p => by
          set q := Classical.choose (hcover_hit p.1 p.2)
          have hqS := (Classical.choose_spec (hcover_hit p.1 p.2)).1
          have hqmem := (Classical.choose_spec (hcover_hit p.1 p.2)).2
          apply Subtype.ext
          exact (htoP_uniq ⟨q, (hfin b).mem_toFinset.mp hqS⟩ p.1 ⟨hqmem.1, hqmem.2, p.2⟩).symm }
    have : Finite ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).to_subtype
    have hfin' : {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite :=
      Set.finite_coe_iff.mp (Finite.of_equiv _ eBij)
    have hsgn_eq : ∀ q : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2},
        manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) (eBij q).1.1)
            (annularLocalCoreMap4D G' (eBij q).1.2)
            (sphereLocalCoord4D (eBij q).1.1) (sphereLocalCoord4D (eBij q).1.2) =
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) q.1.1)
            (annularLocalCoreMap4D G q.1.2)
            (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun q => by
      have hqS : q.1 ∈ S_pts := (hfin b).mem_toFinset.mpr q.2
      have hvq : ‖v‖ < rq q.1 := by
        have hle : ρ_loc ≤ rq q.1 := by dsimp only [ρ_loc]; rw [dite_eq_left ⟨q.1, hqS⟩]; exact Finset.inf'_le rq hqS
        linarith
      exact (hrq_spec q.1 hqS v hvq r hr hb).2 (toP q) (htoP_mem q).1 (htoP_mem q).2.1 (htoP_mem q).2.2
    refine ⟨hfin', fun x y hxy => ?_, ?_⟩
    · let p : ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2} := ⟨(x, y), hxy⟩
      have heq := hsgn_eq (eBij.symm p)
      rw [eBij.apply_symm_apply] at heq
      rw [heq]; exact htr b _ _ (eBij.symm p).2
    · let : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2} := hfin'.fintype
      let : Fintype ↥{p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} := (hfin b).fintype
      unfold annularAlgInter
      exact (Fintype.sum_equiv eBij _ _ fun q => (hsgn_eq q).symm).symm
  choose ρT hρT_pos hρT_spec using hρT_ex
  -- Step 3: Combine `ρ_far`, `ρT b` over the finite set `I_hit`, and `1 / 2`!
  let I_fin : Finset ι := hI_fin.toFinset
  let ρ_hit : ℝ := if h : I_fin.Nonempty then I_fin.inf' h ρT else 1
  have hρhit_pos : 0 < ρ_hit := by
    dsimp only [ρ_hit]; split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun b _ => hρT_pos b
    · exact one_pos
  let ρ : ℝ := min (min ρ_far ρ_hit) (1 / 2)
  have hρ_pos : 0 < ρ := lt_min (lt_min hρfar_pos hρhit_pos) (by norm_num)
  let v₀ : Euc 2 := WithLp.toLp 2 ![ρ / 2, 0]
  let r₀ : ℝ := ρ / 4
  have hv₀_norm : ‖v₀‖ = ρ / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
      zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    exact abs_of_pos (half_pos hρ_pos)
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hb_half : ‖v₀‖ + r₀ ≤ 1 / 2 := by
    rw [hv₀_norm]; dsimp [r₀]
    have : ρ ≤ 1 / 2 := min_le_right _ _
    linarith
  have hb : ‖v₀‖ + r₀ ≤ 1 := hb_half.trans (by norm_num)
  let G' := G.shiftFrame v₀ r₀ hr₀_pos hb
  have hG'_far : ∀ (x : SphereS2) (u : ClosedD2), G'.framing (x, u) ∉ K_far := fun x u => by
    apply hρfar_spec x ⟨v₀ + r₀ • u.1, _⟩
    have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    have hnorm : ‖v₀ + r₀ • u.1‖ ≤ ‖v₀‖ + r₀ := by
      calc ‖v₀ + r₀ • u.1‖ ≤ ‖v₀‖ + ‖r₀ • u.1‖ := norm_add_le _ _
        _ = ‖v₀‖ + r₀ * ‖u.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos]
        _ ≤ ‖v₀‖ + r₀ := by nlinarith
    have hρ_le_far : ρ ≤ ρ_far := (min_le_left _ _).trans (min_le_left _ _)
    rw [hv₀_norm] at hnorm; dsimp [r₀] at hnorm; linarith
  refine ⟨v₀, r₀, hr₀_pos, hb_half, ?_, G.shiftFrame_framing_inj hG_inj v₀ r₀ hr₀_pos hb,
    G.shiftFrame_bijective_fderiv hG_bij v₀ r₀ hr₀_pos hb, ?_, ?_, ?_⟩
  · rw [hv₀_norm]; dsimp [r₀]; linarith
  · rw [Set.disjoint_left]; rintro _ ⟨⟨x, u⟩, rfl⟩ ⟨y, hy⟩
    have h1 := hG_inj hy.symm
    have h2 : v₀ + r₀ • u.1 = 0 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) h1
    have h3 : ‖v₀‖ = ‖r₀ • u.1‖ := by
      have : v₀ = -(r₀ • u.1) := eq_neg_of_add_eq_zero_left h2
      rw [this, norm_neg]
    rw [hv₀_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀_pos] at h3
    have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    dsimp [r₀] at h3; nlinarith
  · intro b hdisj
    have hb_not : b ∉ I_hit := fun ⟨m, hmG, hmT⟩ => Set.disjoint_left.mp hdisj hmG hmT
    rw [Set.disjoint_left]; rintro _ ⟨⟨x, u⟩, rfl⟩ hmT
    exact hG'_far x u (mem_iUnion.mpr ⟨⟨b, hb_not⟩, hmT⟩)
  · intro b
    by_cases hb_hit : b ∈ I_hit
    · have hbI : b ∈ I_fin := hI_fin.mem_toFinset.mpr hb_hit
      have hv_lt : ‖v₀‖ < ρT b := by
        have h1 : ρ_hit ≤ ρT b := by dsimp only [ρ_hit]; rw [dite_eq_left ⟨b, hbI⟩]; exact Finset.inf'_le ρT hbI
        have h2 : ρ ≤ ρ_hit := (min_le_left _ _).trans (min_le_right _ _)
        rw [hv₀_norm]; linarith
      exact hρT_spec b v₀ hv_lt r₀ hr₀_pos hb
    · have hEmptyG : {p : SphereS2 × SphereS2 | (T b).core p.1 = G.core p.2} = ∅ := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hEq; exact hb_hit ⟨G.core y, ⟨y, rfl⟩, ⟨x, hEq⟩⟩
      have hEmptyG' : {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2} = ∅ := by
        ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hEq
        exact hG'_far y ⟨0, mem_closedBall_self zero_le_one⟩ (mem_iUnion.mpr ⟨⟨b, hb_hit⟩, ⟨x, hEq⟩⟩)
      refine ⟨by rw [hEmptyG']; exact Set.finite_empty,
        fun x y hxy => False.elim (by
          have : (x, y) ∈ ({p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2} : Set _) := hxy
          rw [hEmptyG'] at this; exact this), ?_⟩
      unfold annularAlgInter
      have hsum1 : ∀ (h1 : {p : SphereS2 × SphereS2 | (T b).core p.1 = G'.core p.2}.Finite),
          @Finset.sum _ _ _ (@Finset.univ _ h1.fintype)
            (fun p => manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) p.1.1)
              (annularLocalCoreMap4D G' p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) = 0 := by
        intro h1
        exact Finset.sum_eq_zero fun p _ => False.elim
          (hG'_far p.1.2 ⟨0, mem_closedBall_self zero_le_one⟩ (mem_iUnion.mpr ⟨⟨b, hb_hit⟩, ⟨p.1.1, p.2⟩⟩))
      have hsum2 : @Finset.sum _ _ _ (@Finset.univ _ (hfin b).fintype)
          (fun p => manifoldTransverseSign4D orient (annularLocalCoreMap4D (T b) p.1.1)
            (annularLocalCoreMap4D G p.1.2) (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) = 0 := by
        exact Finset.sum_eq_zero fun p _ => False.elim
          (hb_hit ⟨G.core p.1.2, ⟨p.1.2, rfl⟩, ⟨p.1.1, p.2⟩⟩)
      rw [hsum1, hsum2]

end PushoffPersistence

#print axioms BKKPR20Step2Data5D.rescaleToTubes_A7
#print axioms BKKPR20Step2Data5D.applyControlledSmoothDiffeotopy_A7
#print axioms exists_annular_pushoff_persistence_lf_A7

end Poincare4DModern.Outer
