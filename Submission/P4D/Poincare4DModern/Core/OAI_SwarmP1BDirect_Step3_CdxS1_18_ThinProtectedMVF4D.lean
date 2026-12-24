import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_08_RichThinRawFamily4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Core-level clearance of the protected Stage-2 chart data

Normal thinning of both caps uses the SAME normal scaling on their common
framed boundary. The seam is then replaced by a relatively compact
subroom. Thus clearance of the internal meridian and planar patch cores
suffices for clearance of the entire protected MVF compactum.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section NormalCap
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

private def cdxS1_normalH (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg hρ0.le]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)

private theorem cdxS1_normalH_inj (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Injective (cdxS1_normalH ρ hρ0 hρ1) := by
  intro p q h
  have h1 := congrArg (fun a : StandardHandle => a.1) h
  have h2 := congrArg (fun a : StandardHandle => a.2.1) h
  change p.1 = q.1 at h1
  change ρ • p.2.1 = ρ • q.2.1 at h2
  exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρ0.ne' h2))

private theorem cdxS1_shrunk_framing
    {b b' : FramedDiskBoundary M K} (C : SmoothCap4D b) (C' : SmoothCap4D b')
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hext : ∀ z : Euc4, C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)))
    (p : StandardHandle) :
    C'.disc.framing p = C.disc.framing (cdxS1_normalH ρ hρ0 hρ1 p) := by
  rw [← C'.disc.extMap_eq, hext, ← C.disc.extMap_eq]
  unfold handleToEuc4 cdxS1_normalH
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private theorem cdxS1_shrunk_coreMap
    {b b' : FramedDiskBoundary M K} (C : SmoothCap4D b) (C' : SmoothCap4D b')
    {ρ : ℝ}
    (hext : ∀ z : Euc4, C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) :
    discCoreMap4D C'.disc = discCoreMap4D C.disc := by
  funext u
  unfold discCoreMap4D
  rw [hext, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]

private theorem cdxS1_common_shrunk_boundary
    {b b₁ b₂ : FramedDiskBoundary M K} (C D : SmoothCap4D b)
    (C' : SmoothCap4D b₁) (D' : SmoothCap4D b₂)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hC : ∀ z : Euc4, C'.disc.extMap z =
      C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2)))
    (hD : ∀ z : Euc4, D'.disc.extMap z =
      D.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) :
    b₁ = b₂ := by
  have hm : b₁.map = b₂.map := by
    funext p
    let q : attachingRegion := ⟨cdxS1_normalH ρ hρ0 hρ1 p.1, p.2⟩
    rw [← C'.disc.agrees_boundary p, ← D'.disc.agrees_boundary p,
      cdxS1_shrunk_framing C C' hρ0 hρ1 hC,
      cdxS1_shrunk_framing D D' hρ0 hρ1 hD,
      C.disc.agrees_boundary q, D.disc.agrees_boundary q]
  cases b₁; cases b₂; congr

end NormalCap

section Thin
variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Keep the core maps and the balance of the original sphere, while
thinning its two caps and shrinking its seam to miss a closed obstacle.
The external cap need not miss that obstacle. -/
theorem cdxS1_thin_meridian_and_seam
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i)
    {Z : Set M} (hZ : IsClosed Z)
    (hM : Disjoint (range S.M0.disc.core) Z) :
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i,
      S'.closedCarrier ⊆ S.closedCarrier ∧
      S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      discCoreMap4D S'.M0.disc = discCoreMap4D S.M0.disc ∧
      discCoreMap4D S'.Δ0.disc = discCoreMap4D S.Δ0.disc ∧
      S'.z_patch = S.z_patch ∧
      discCoreMap4D S'.F_patch = discCoreMap4D S.F_patch ∧
      Disjoint (range S'.M0.disc.framing ∪ closure S'.V_seam) Z := by
  classical
  let U := S.V_seam \ Z
  have hCU : S.M0.disc.core '' {u : ClosedD2 | ‖u.1‖ = 1} ⊆ U := by
    rintro _ ⟨u, hu, rfl⟩
    let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr hu⟩
    refine ⟨S.V_seam_bdy ⟨p, ?_⟩, hM.subset_compl_right (mem_range_self _)⟩
    exact (S.M0.disc.agrees_boundary p).symm
  obtain ⟨ρ, bM, C, hρ0, hρ1, hCe, hCc, hCs, hCZ, hbU⟩ :=
    cdxS2P2_shrink_cap_full_and_boundary S.M0 hZ.isOpen_compl
      (S.V_seam_open.sdiff hZ) hM.subset_compl_right hCU
  obtain ⟨bD, E, hEe, _, hEc, hEs⟩ :=
    sub1BC05A_shrink_normal_smoothCap S.Δ0 hρ0 hρ1
  have hb := cdxS1_common_shrunk_boundary S.Δ0 S.M0 E C hρ0 hρ1 hEe hCe
  subst bD
  have hCfr := cdxS1_shrunk_framing S.M0 C hρ0 hρ1 hCe
  have hEfr := cdxS1_shrunk_framing S.Δ0 E hρ0 hρ1 hEe
  have hCmap := cdxS1_shrunk_coreMap S.M0 C hCe
  have hEmap := cdxS1_shrunk_coreMap S.Δ0 E hEe
  have hCinj : Injective C.disc.framing := by
    intro p q hpq
    rw [hCfr p, hCfr q] at hpq
    exact cdxS1_normalH_inj ρ hρ0 hρ1 (S.M0_inj hpq)
  have hbCpt : IsCompact (range bM.map) := by
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
    exact isCompact_range bM.isEmbedding.continuous
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨V, hVo, hbV, hVcl, hVcpt⟩ :=
    exists_open_between_and_isCompact_closure hbCpt (S.V_seam_open.sdiff hZ) hbU
  have hVsub : closure V ⊆ closure S.V_seam :=
    (hVcl.trans sdiff_subset).trans subset_closure
  have hEopen : E.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      S.Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨cdxS1_normalH ρ hρ0 hρ1 p,hp,(hEfr p).symm⟩
  have hCopen : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      S.M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨cdxS1_normalH ρ hρ0 hρ1 p,hp,(hCfr p).symm⟩
  have hCcol : C.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
      S.M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨cdxS1_normalH ρ hρ0 hρ1 p,hp,(hCfr p).symm⟩
  have hBal : discSelfInterSignSum P.orient E.disc = 0 := by
    have hh : discSelfInterSignSum P.orient E.disc = discSelfInterSignSum P.orient S.Δ0.disc := by
      unfold discSelfInterSignSum selfInterSignSum4D
      change (let core := discCoreMap4D E.disc; if h : (orderedDPSet4D core).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D P.orient core core p.1 p.2) / 2 else 0) =
        (let core := discCoreMap4D S.Δ0.disc; if h : (orderedDPSet4D core).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D P.orient core core p.1 p.2) / 2 else 0)
      rw [hEmap]
    exact hh.trans S.Δ_bal
  let S' : P1BStep3Stage2DualSphere T6 dec i := {
    S with
    b_m := bM
    Δ0 := E
    M0 := C
    V_seam := V
    M_clV_sub_W := (union_subset_union hCs hVsub).trans S.M_clV_sub_W
    V_seam_open := hVo
    V_seam_bdy := hbV
    V_seam_cpt_cl := hVcpt
    V_seam_cl_obs := S.V_seam_cl_obs.mono_left hVsub
    M0_inj := hCinj
    Δ_open_disj_M := S.Δ_open_disj_M.mono hEopen hCopen
    Δ_sign := fun x y hne hxy => by
      rw [hEmap]; exact S.Δ_sign x y hne (by simpa only [hEc] using hxy)
    Δ_fin := by simpa only [hEc] using S.Δ_fin
    Δ_nt := fun x y z hxy hxz hyz heq => by
      rw [hEc, hEc]; exact S.Δ_nt x y z hxy hxz hyz (by simpa only [hEc] using heq)
    Δ_bal := hBal
    Δ_obs := S.Δ_obs.mono_left hEs
    Δ_clV_disj_base := S.Δ_clV_disj_base.mono_left (union_subset_union hEs hVsub)
    M_col_disj_base := S.M_col_disj_base.mono_left hCcol
    M_hit_eq := by rw [hCmap]; exact S.M_hit_eq
    M_hit_transv := by rw [hCmap]; exact S.M_hit_transv
    M_hit_uniq := fun w u h => S.M_hit_uniq w u (by simpa only [hCc] using h)
    M_base_loc := fun p hp => by
      rw [hCfr] at hp ⊢
      exact S.M_base_loc _ hp }
  refine ⟨S',?_,?_,hCmap,hEmap,rfl,rfl,?_⟩
  · exact union_subset_union_left _ (union_subset_union (union_subset_union hEs hCs) hVsub)
  · exact union_subset_union_left _ (union_subset_union hCs hVsub)
  · exact (disjoint_left.mpr fun _ hx => hCZ hx).union_left
      (disjoint_left.mpr fun _ hx => (hVcl hx).2)

/-- Thin the entire MVF packet off an arbitrary closed set, provided its
two internal core disks miss that set. The output has the same carrier
monotonicity and internal core maps as the original packet. -/
theorem cdxS1_thin_MVF_of_core_clear
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i)
    {Z : Set M} (hZ : IsClosed Z)
    (hM : Disjoint (range S.M0.disc.core) Z)
    (hF : Disjoint (range S.F_patch.core) Z) :
    ∃ S' : P1BStep3Stage2DualSphere T6 dec i,
      S'.closedCarrier ⊆ S.closedCarrier ∧ S'.mvfClosedCarrier ⊆ S.mvfClosedCarrier ∧
      Disjoint S'.mvfClosedCarrier Z := by
  obtain ⟨Q,hCar,hMvf,hMC,_,_,hFC,hQ⟩ := cdxS1_thin_meridian_and_seam S hZ hM
  have hFcore : ∀ u : ClosedD2, Q.F_patch.core u = S.F_patch.core u := fun u => by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hFC]
  have hFQ : Disjoint (range Q.F_patch.core) Z := by
    simpa only [show Q.F_patch.core = S.F_patch.core from DFunLike.ext _ _ hFcore] using hF
  obtain ⟨R,hb,hΔ,hMc,hV,_,_,_,hRC,hRM,hRF⟩ :=
    p1bStep3_uniEng_stage2DualSphere_thinFpatch Q hZ hFQ
  have hm : range R.M0.disc.framing = range Q.M0.disc.framing := by
    have aux {b c : FramedDiskBoundary M OG.obstacleWExt} (x : SmoothCap4D b) (y : SmoothCap4D c)
        (hbc : b = c) (hxy : HEq x y) : range x.disc.framing = range y.disc.framing := by
      subst c
      exact congrArg (fun d : SmoothCap4D b => range d.disc.framing) (eq_of_heq hxy)
    exact aux R.M0 Q.M0 hb hMc
  refine ⟨R,hRC.trans hCar,hRM.trans hMvf,?_⟩
  unfold P1BStep3Stage2DualSphere.mvfClosedCarrier
  rw [hm,hV]
  exact hQ.union_left hRF

end Thin
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_thin_meridian_and_seam
#print axioms Poincare4DModern.Core.cdxS1_thin_MVF_of_core_clear
