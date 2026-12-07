import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_42_RichCutProtection4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_30_PristineRoomGlobalization4D
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real Classical

open private fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
open private fplus06c1_subCap_zero_framing from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

section Fit

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- A further positive normal thinning enforces the pointwise room-fitting
condition of the localized embedded-cap push-down engine. The core is
unchanged; the exact collar is scaled in its normal variable. -/
theorem cdxUltra3A_local_fit_thin {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hC : Injective C.disc.framing)
    {U_in U_h : Set M} (hUh : IsOpen U_h) (hU : closure U_in ⊆ U_h) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32),
      let C' := C.subCap (α := 0) (by norm_num) hρ0 hρ32
      Injective C'.disc.framing ∧ range C'.disc.framing ⊆ range C.disc.framing ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ U_in → ∀ v : ClosedD2, C'.disc.framing (u,v) ∈ U_h) := by
  let K₀ := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) ''
    {u : ClosedD2 | C.disc.core u ∈ closure U_in}
  have hKc : IsCompact K₀ :=
    (isClosed_closure.preimage C.disc.core.continuous).isCompact.image
      (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMk continuous_const))
  have hKs : K₀ ⊆ C.disc.extMap ⁻¹' U_h := by
    rintro _ ⟨u,hu,rfl⟩
    change discCoreMap4D C.disc u.1 ∈ U_h
    rw [discCoreMap4D_eq_core]
    exact hU hu
  obtain ⟨δ,hδ,hδs⟩ := hKc.exists_thickening_subset_open
    (hUh.preimage C.disc.contMDiff_extMap.continuous) hKs
  let ρ := min (1 / 32 : ℝ) (δ / 2)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (half_pos hδ)
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  let C' := C.subCap (α := 0) (by norm_num) hρ0 hρ32
  let sh (p : StandardHandle) : StandardHandle := (p.1,⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hρ0.le]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2,norm_nonneg (p.2 : Euc2),hρ32])⟩)
  have hFr (p : StandardHandle) : C'.disc.framing p = C.disc.framing (sh p) := by
    dsimp only [C']
    rw [fplus06c1_subCap_zero_framing C hρ0 hρ32,← C.disc.extMap_eq]; rfl
  have hCore (u : ClosedD2) : C'.disc.core u = C.disc.core u := by
    change C'.disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hFr]
    simp only [sh,smul_zero]
    rfl
  refine ⟨ρ,hρ0,hρ32,?_,?_,hCore,?_⟩
  · intro p q he
    rw [hFr,hFr] at he
    have hs := hC he
    have hfst : (sh p).1 = (sh q).1 := congrArg (fun z : StandardHandle => z.1) hs
    exact Prod.ext hfst (Subtype.ext
      (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) hs)))
  · rintro _ ⟨p,rfl⟩; exact ⟨sh p,(hFr p).symm⟩
  · intro u hu v
    have hu' : C.disc.core u ∈ closure U_in := subset_closure (hCore u ▸ hu)
    change C'.disc.framing (u,v) ∈ U_h
    dsimp only [C']
    rw [fplus06c1_subCap_zero_framing C hρ0 hρ32]
    apply hδs
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1,0),⟨u,hu',rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hh := norm_euc2ProdToEuc4_sub_le u.1 (ρ • v.1) u.1 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg hρ0.le] at hh
    have hρδ := min_le_right (1 / 32 : ℝ) (δ / 2)
    nlinarith [mem_closedBall_zero_iff.mp v.2,norm_nonneg v.1]

end Fit

section Local

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
variable (h : CdxUltra3ARichHdl P1)

private def ultra51_planeMap (z : ℂ) : M :=
  (P1.T6₁ h.1).Φ (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization
    (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion z))

private theorem ultra51_plane_regular (z : ℂ)
    (hz : z ∈ ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk (3/4))) :
    ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion z ∈
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior :=
  (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_regularInterior
    (fplus06c2_rem34_sub_chart _ hz.2)).mpr (mem_ball_zero_iff.mp hz.1)

private theorem ultra51_plane_inj :
    InjOn (ultra51_planeMap P1 h)
      (ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk (3/4))) := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  let T6 := P1.T6₁ h.1
  intro z hz w hw he
  have hzS : S.sites.planeInclusion z ∈ S.sites.surface := (ultra51_plane_regular P1 h z hz).1.1
  have hwS : S.sites.planeInclusion w ∈ S.sites.surface := (ultra51_plane_regular P1 h w hw).1.1
  exact S.sites.diffeoOn_planeInclusion.injOn (fplus06c2_rem34_sub_chart _ hz.2) (fplus06c2_rem34_sub_chart _ hw.2)
    (S.embeddingOn_parametrization.injOn hzS hwS
      (T6.injective ((P1.env_r3 h).hr₃_W ⟨_,hzS,rfl⟩) ((P1.env_r3 h).hr₃_W ⟨_,hwS,rfl⟩) he))

set_option maxHeartbeats 900000 in
/-- A finite cap family avoiding the reserved exterior core admits a
positive-radius guard disk in the actual rich planar patch, with an
interior safe point outside the guard. -/
theorem cdxUltra3A_local_guard
    {n : ℕ} {b : Fin n → FramedDiskBoundary M OG.obstacleWExt}
    (C : ∀ i, SmoothCap4D (b i))
    (hD : ∀ i, Disjoint (range (C i).disc.framing) (range (P1.D_pos3 h).disc.core)) :
    ∃ (ρ : ℝ) (x : Euc2) (hx : x ∈ OpenD2),
      0 < ρ ∧
      closedBall (cdxUltra3A_richDpos3Center P1 h) ρ ⊆
        ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2) ∧
      P1.z_patch h ⟨x,ball_subset_closedBall hx⟩ ∉ closedBall (cdxUltra3A_richDpos3Center P1 h) ρ ∧
      IsCompact (ultra51_planeMap P1 h '' closedBall (cdxUltra3A_richDpos3Center P1 h) ρ) ∧
      (∀ i, Disjoint (range (C i).disc.framing)
        (ultra51_planeMap P1 h '' closedBall (cdxUltra3A_richDpos3Center P1 h) ρ)) := by
  let S := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  let T6 := P1.T6₁ h.1
  let z₀ := cdxUltra3A_richDpos3Center P1 h
  let f := ultra51_planeMap P1 h
  let V := P1.z_patch h '' {u : ClosedD2 | u.1 ∈ OpenD2}
  let Z := ⋃ i, range (C i).disc.framing
  have hV : IsOpen V := cdxS2P2_patch_coord_open (P1.z_patch h) (P1.hz_cont h) (P1.hz_inj h)
  have hzV : z₀ ∈ V := ⟨⟨P1.u₀ h,ball_subset_closedBall (P1.hu₀_open h)⟩,P1.hu₀_open h,rfl⟩
  have hVr2 : V ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) := by
    rintro _ ⟨u,_,rfl⟩; exact (P1.hz_props h u).1
  have hSrc : V ⊆ S.sites.planeChartSource := fun z hz =>
    fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hVr2 hz).2)
  have hSurf : MapsTo S.sites.planeInclusion V S.sites.surface := fun _ hz =>
    (S.sites.planeInclusion_mem_surface_iff (hSrc hz)).mpr
      (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hVr2 hz).1).le)
  have hcont : ContinuousOn f V :=
    T6.smooth.continuousOn.comp (S.continuousOn_parametrization.comp
      (S.sites.diffeoOn_planeInclusion.cont.mono hSrc) hSurf)
      (fun z hz => (P1.env_r3 h).hr₃_W ⟨_,hSurf hz,rfl⟩)
  have hZcl : IsClosed Z := (isCompact_iUnion fun i => isCompact_range (C i).disc.framing.continuous).isClosed
  let Q := V ∩ f ⁻¹' Zᶜ
  have hQ : IsOpen Q := hcont.isOpen_inter_preimage hV hZcl.isOpen_compl
  have hzQ : z₀ ∈ Q := ⟨hzV, by
    rintro hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (hD i) hi
      ⟨⟨0,mem_closedBall_self zero_le_one⟩,(cdxUltra3A_richDpos3_center_props P1 h).2⟩⟩
  obtain ⟨δ,hδ,hδQ⟩ := Metric.isOpen_iff.mp hQ _ hzQ
  let y : ℂ := z₀ + (δ/2 : ℝ)
  have hyDist : dist y z₀ = δ/2 := by
    rw [dist_eq_norm]; dsimp [y]; rw [add_sub_cancel_left,Complex.norm_real,Real.norm_of_nonneg (half_pos hδ).le]
  have hyV : y ∈ V := (hδQ (show y ∈ ball z₀ δ from mem_ball.mpr (by rw [hyDist]; linarith))).1
  obtain ⟨u,hu,huy⟩ := hyV
  have hB : closedBall z₀ (δ/4) ⊆ Q := (closedBall_subset_ball (by linarith)).trans hδQ
  refine ⟨δ/4,u.1,hu,by positivity,hB.trans inter_subset_left |>.trans hVr2,?_,
    (isCompact_closedBall _ _).image_of_continuousOn (hcont.mono (hB.trans inter_subset_left)),?_⟩
  · change P1.z_patch h u ∉ closedBall z₀ (δ/4)
    rw [huy]; intro hbad
    have hh := mem_closedBall.mp hbad
    rw [hyDist] at hh; linarith
  · intro i
    rw [disjoint_left]
    rintro _ hi ⟨z,hz,rfl⟩
    exact (hB hz).2 (mem_iUnion.mpr ⟨i,hi⟩)

set_option maxHeartbeats 2000000 in
/-- Invoke the five-stage finite handle push/slide engine on a prepared
rich cut family. The static obstacle assumptions are exactly the two
clearance conclusions of the compiled cut protection theorem. The room
fit is the pointwise condition transported by the pristine-room driver.
The guard is chosen for the actual finite input, not assumed. -/
theorem cdxUltra3A_singleHandle_localPushSlide
    {n : ℕ} {b : Fin n → FramedDiskBoundary M OG.obstacleWExt}
    (C : ∀ i, SmoothCap4D (b i))
    (hInj : ∀ i, Injective (C i).disc.framing)
    (hPw : Pairwise fun i j => Disjoint (range (C i).disc.framing) (range (C j).disc.framing))
    (hD : ∀ i, Disjoint (range (C i).disc.framing) (range (P1.D_pos3 h).disc.core))
    {U_in U_h Z O_bdy : Set M}
    (hUin : IsOpen U_in) (hUh : IsOpen U_h) (hUsub : U_in ⊆ U_h)
    (hT : (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U_in)
    (hFit : ∀ i u, (C i).disc.core u ∈ U_in → ∀ v : ClosedD2, (C i).disc.framing (u,v) ∈ U_h)
    (hOb : IsOpen O_bdy) (hBO : ∀ i, range (b i).map ⊆ O_bdy)
    (hOZ : O_bdy ⊆ Z) (hKZ : OG.obstacleWExt ⊆ Z)
    (hObase : Disjoint O_bdy (⋃ k, (P1.T6₁ k).baseCarrier))
    (hZcl : IsClosed Z)
    (hZact : Disjoint Z (cdxUltra3A_richActive P1 h))
    (hZreg : Z ∩ cdxUltra3A_richRootReg P1 h ⊆
      {(P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩}) :
    ∃ G : ∀ i, SmoothCap4D (b i),
      (∀ i, Injective (G i).disc.framing) ∧
      Pairwise (fun i j => Disjoint (range (G i).disc.framing) (range (G j).disc.framing)) ∧
      (∀ i (p : StandardHandle), (C i).disc.framing p ∉ U_h → (G i).disc.framing p = (C i).disc.framing p) ∧
      (∀ i (p : StandardHandle), (C i).disc.framing p ∈ U_h → (G i).disc.framing p ∈ U_h) ∧
      (∀ i x, x ∈ Z → x ∈ range (G i).disc.framing → x ∈ range (C i).disc.framing) ∧
      (∀ i, Disjoint (range (G i).disc.core)
        ((P1.T6₁ h.1).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1))) ∧
      (∀ i, P1BStep2GoodSurfaceHits P.orient (G i) ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface (P1.T6₁ h.1).Φ) ∧
      (∀ i (x : ClosedD2), (G i).disc.core x ∈ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image →
        ∃ u ∈ OpenD2, (P1.F_patch h).extMap (euc2ProdToEuc4 (u,0)) = (G i).disc.core x) ∧
      (∀ i (x : ClosedD2) (u : Euc2), u ∈ OpenD2 → IsManifoldTransverseAt 4 (discCoreMap4D (G i).disc)
        (fun w => (P1.F_patch h).extMap (euc2ProdToEuc4 (w,0))) x.1 u) := by
  classical
  let d := P1.dec₁ h.1
  let T6 := P1.T6₁ h.1
  let T := d.h₂ h.2.1 h.2.2.1
  let r₃ := d.r₃ h.2.1 h.2.2.1
  let S := r₃.surface
  let z₀ := cdxUltra3A_richDpos3Center P1 h
  let f := ultra51_planeMap P1 h
  obtain ⟨ρ,x_safe,hxs,hρ,hB,hSafe,hGcpt,hCG⟩ := cdxUltra3A_local_guard P1 h C hD
  let Bg : Set ℂ := closedBall z₀ ρ
  let G : Set M := f '' Bg
  let Z' := Z ∪ G
  have hGform : G = T6.Φ '' (S.parametrization '' (S.sites.planeInclusion '' Bg)) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    · rintro ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
      exact ⟨z,hz,rfl⟩
  have hB34 : Bg ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3/4)) :=
    hB.trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 S.sites))
  have hz034 : z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3/4)) :=
    hB34 (mem_closedBall_self hρ.le)
  have hGReg : G ⊆ cdxUltra3A_richRootReg P1 h := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨_,ultra51_plane_regular P1 h z (hB34 hz),rfl⟩,rfl⟩
  have hZ'cl : IsClosed Z' := hZcl.union hGcpt.isClosed
  have hZ'act : Disjoint (closure Z') (cdxUltra3A_richActive P1 h) := by
    rw [hZ'cl.closure_eq]
    refine hZact.union_left ?_
    exact disjoint_left.mpr fun x hx hxA =>
      (cdxUltra3A_richActive_sub_nonReg P1 h hxA).2 (hGReg hx)
  have hcenter : (P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩ = f z₀ :=
    (cdxUltra3A_richDpos3_center_props P1 h).2
  have hZ'pl : Disjoint (closure Z')
      (T6.Φ '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3/4))) \ Bg)))) := by
    rw [hZ'cl.closure_eq,disjoint_left]
    rintro _ hy ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
    change f z ∈ Z ∪ G at hy
    rcases hy with hyZ | hyG
    · have hreg := ultra51_plane_regular P1 h z hz.1
      have he : f z = (P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩ :=
        hZreg ⟨hyZ,⟨_,⟨_,hreg,rfl⟩,rfl⟩⟩
      exact hz.2 ((ultra51_plane_inj P1 h hz.1 hz034 (he.trans hcenter)) ▸ mem_closedBall_self hρ.le)
    · obtain ⟨w,hw,he⟩ := hyG
      exact hz.2 ((ultra51_plane_inj P1 h (hB34 hw) hz.1 he) ▸ hw)
  have hZ'tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z')
      (T6.Φ '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1/2)))))) := by
    intro p hp
    rw [hZ'cl.closure_eq,disjoint_left]
    rintro _ hy ⟨_,⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩,rfl⟩
    have htsrc : torusParam w ∈ torusChartSource := fun ⟨a,ha,he⟩ =>
      hw.2 ⟨a,ha,torusParam_eq_of_interior
        (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 he⟩
    have htReg : S.sites.torusInclusion p (torusParam w) ∈ S.sites.regularInterior :=
      (S.sites.torusInclusion_regularInterior hp htsrc).mpr (not_or.mpr (torusParam_avoids_axes hw.1))
    let y := T6.Φ (S.parametrization (S.sites.torusInclusion p (torusParam w)))
    have hYReg : y ∈ cdxUltra3A_richRootReg P1 h := ⟨_,⟨_,htReg,rfl⟩,rfl⟩
    have hBad (z : ℂ) (hz : z ∈ Bg) (he : f z = y) : False := by
      have hzs := ultra51_plane_regular P1 h z (hB34 hz)
      have hEq := S.embeddingOn_parametrization.injOn hzs.1.1 htReg.1.1
        (T6.injective ((P1.env_r3 h).hr₃_W ⟨_,hzs.1.1,rfl⟩)
          ((P1.env_r3 h).hr₃_W ⟨_,htReg.1.1,rfl⟩) he)
      obtain ⟨a,ha,haPl,_⟩ := S.sites.exists_seam_coordinates hp
        (fplus06c2_rem34_sub_chart _ (hB34 hz).2) htsrc hEq
      exact S.sites.remainingPlane_iff.mp (hB hz).2 p hp (by
        rw [haPl,ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (openSeamAnnulus_closedSeamAnnulus ha).2)
    rcases hy with hyZ | hyG
    · exact hBad z₀ (mem_closedBall_self hρ.le) (hcenter.symm.trans (hZreg ⟨hyZ,hYReg⟩).symm)
    · obtain ⟨z,hz,he⟩ := hyG
      exact hBad z hz he
  have hT_W : T.support ⊆ T6.W :=
    (cdxUltra3A_rich_h2_sub_tower P1 h).trans (subset_union_left.trans T6.base_sub)
  have hBdyT (i : Fin n) : Disjoint (range (b i).map) (T6.Φ '' T.support) :=
    hObase.mono (hBO i) ((cdxUltra3A_rich_h2_img_sub_base P1 h).trans (subset_iUnion (fun k => (P1.T6₁ k).baseCarrier) h.1))
  obtain ⟨G',hGI,hGP,hOut,hIn,hZret,hAbove,hGood,hHits,hTr⟩ :=
    m2_04d1a_singleHandle_pushDown_and_slide P.orient OG.isClosed_obstacleWExt
      T6.openW T6.smooth T6.injective T6.regular
      T r₃ (d.h₃ h.2.1 h.2.2.1) (d.eq₃ _ _) (cdxUltra3A_rich_h2_adm P1 h) hT_W
      (P1.F_patch h) (P1.z_patch h) (P1.hF_inj h) (P1.hz_cont h) (P1.hz_inj h)
      (P1.hz_props h) (P1.hF_transv_of_plane h)
      z₀ hρ hB x_safe hxs hSafe C hInj hPw
      (fun i => by rw [← hGform]; exact hCG i)
      hUin hUh hUsub hT hFit hOb hBO (hOZ.trans subset_union_left) (hKZ.trans subset_union_left)
      (hGform ▸ (subset_union_right : G ⊆ Z')) hZ'act hZ'pl hZ'tor hBdyT
  exact ⟨G',hGI,hGP,hOut,hIn,fun i x hx => hZret i x (Or.inl hx),hAbove,hGood,hHits,hTr⟩

end Local
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_local_fit_thin
#print axioms Poincare4DModern.Core.cdxUltra3A_local_guard
#print axioms Poincare4DModern.Core.cdxUltra3A_singleHandle_localPushSlide
