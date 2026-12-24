import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_27_RichCoreToFrameClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

set_option maxHeartbeats 1200000 in
/-- Normal shrink for the actual prepared M2 patches, with pointwise
normal-coordinate rescaling and unchanged entire core map. -/
theorem cdxS2P2_HP_inner_frame_clear
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (HP : M2RichHandlePrep P1 S_clean)
    {A : Type} (b : A → FramedDiskBoundary M OG.obstacleWExt)
    (I : ∀ a, SmoothCap4D (b a)) (hIinj : ∀ a, Injective (I a).disc.framing)
    (hCore : ∀ a, range (I a).disc.core ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
      ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) :
    ∃ (ρ : A → ℝ) (b' : A → FramedDiskBoundary M OG.obstacleWExt)
      (I' : ∀ a, SmoothCap4D (b' a)),
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a z, (I' a).disc.extMap z = (I a).disc.extMap
        (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,ρ a • (euc4ToEuc2Prod z).2))) ∧
      (∀ a p, (I' a).disc.framing p = (I a).disc.extMap (euc2ProdToEuc4 (p.1.1,ρ a • p.2.1))) ∧
      (∀ a u, (I' a).disc.core u = (I a).disc.core u) ∧
      (∀ a, discCoreMap4D (I' a).disc = discCoreMap4D (I a).disc) ∧
      (∀ a, range (I' a).disc.framing ⊆ range (I a).disc.framing) ∧
      (∀ a, Injective (I' a).disc.framing) ∧
      (∀ a, range (I' a).disc.framing ∩ (⋃ k, (P1.T6₁ k).baseCarrier) ⊆
        ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁, range (HP.F_patch' h).core) := by
  classical
  let H := P181S3PlusHdl P1.T6₁ P1.dec₁
  let B := ⋃ k, (P1.T6₁ k).baseCarrier
  let U (h : H) := HP.z_patch' h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  let R (h : H) := (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
    (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U h))
  have hR (h : H) : R h = (HP.F_patch' h).core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
    ext x
    constructor
    · rintro ⟨_,⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩,rfl⟩
      exact ⟨u,hu,(HP.hz'_props h u).2⟩
    · rintro ⟨u,hu,rfl⟩
      rw [(HP.hz'_props h u).2]
      exact ⟨_,⟨_,⟨_,⟨u,hu,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  let Z := B \ ⋃ h, R h
  have hZcl : IsClosed Z :=
    m2_04d1a_baseCarrier_diff_openPlane_isClosed hCol P1 U HP.hz'_open
      (fun h => by rintro _ ⟨u,_,rfl⟩; exact (HP.hz'_props h u).1)
  have hIclear (a : A) : range (I a).disc.core ⊆ Zᶜ := by
    intro x hx hZ
    obtain ⟨h,hh⟩ := mem_iUnion.mp (hCore a ⟨hx,hZ.1⟩)
    exact hZ.2 (mem_iUnion.mpr ⟨h,(hR h).symm ▸ hh⟩)
  have hThin (a : A) := cdxS2P2_shrink_cap_full_and_boundary (I a) hZcl.isOpen_compl isOpen_univ
    (hIclear a) (subset_univ _)
  choose ρ b' I' hρ0 hρ1 hExt hCore' hSub hClear hBdy using hThin
  have hFr (a : A) (p : StandardHandle) : (I' a).disc.framing p = (I a).disc.extMap (euc2ProdToEuc4 (p.1.1,ρ a • p.2.1)) := by
    rw [← (I' a).disc.extMap_eq,hExt]; simp [handleToEuc4]
  refine ⟨ρ,b',I',fun a => ⟨hρ0 a,hρ1 a⟩,hExt,hFr,hCore',?_,hSub,?_,?_⟩
  · intro a; funext u; unfold discCoreMap4D; rw [hExt]; simp
  · intro a p q he
    let sc (p : StandardHandle) : StandardHandle := (p.1,⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (hρ0 a).le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hρ0 a).le).trans (by rw [mul_one]; exact hρ1 a))⟩)
    have hf (p : StandardHandle) : (I' a).disc.framing p = (I a).disc.framing (sc p) := by rw [hFr,← (I a).disc.extMap_eq]; rfl
    rw [hf,hf] at he
    have hs := hIinj a he
    have hp : (sc p).1 = (sc q).1 := congrArg Prod.fst hs
    exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 (hρ0 a).ne' (congrArg (fun z : StandardHandle => z.2.1) hs)))
  · intro a x ⟨hx,hB⟩
    have hRmem : x ∈ ⋃ h, R h := by
      by_contra hn
      exact hClear a hx ⟨hB,hn⟩
    obtain ⟨h,hh⟩ := mem_iUnion.mp hRmem
    rw [hR] at hh
    exact mem_iUnion.mpr ⟨h,image_subset_range _ _ hh⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_HP_inner_frame_clear
