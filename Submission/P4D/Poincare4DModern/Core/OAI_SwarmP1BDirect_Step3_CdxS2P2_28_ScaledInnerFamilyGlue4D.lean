import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_25_GlueProtectedCapFamily4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_27_RichCoreToFrameClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_24_RichPushSlideReduction4D
import Batteries.Tactic.OpenPrivate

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

open private fplus06c1_subCap_zero_framing from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 1000000 in
/-- The inner cap can already have a reduced normal radius (for example
from the seam-room construction and later full-frame clearance).
Absorb that reduction into the original cap and glue with the exact
product normal scale. -/
theorem cdxS2P2_glue_scaled_inner_family
    {K : Set M} {A : Type}
    (b bᵢ : A → FramedDiskBoundary M K)
    (C : ∀ a, SmoothCap4D (b a)) (I : ∀ a, SmoothCap4D (bᵢ a))
    (hCinj : ∀ a, Injective (C a).disc.framing)
    (hCpw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing))
    (hIinj : ∀ a, Injective (I a).disc.framing)
    (hIpw : Pairwise fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing))
    (hIlf : LocallyFinite fun a => range (I a).disc.framing)
    (r₀ s κ : A → ℝ) (hr0 : ∀ a, 0 < r₀ a) (hr1 : ∀ a, r₀ a < 1)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a < 1)
    (hk0 : ∀ a, 0 < κ a) (hk1 : ∀ a, κ a ≤ 1)
    (hAnn : ∀ a p, s a ≤ ‖(p.1 : Euc2)‖ → (I a).disc.framing p =
      (C a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1,κ a • p.2.1)))
    (hOwn : ∀ a, Disjoint ((I a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s a})
      ((C a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖}))
    (hOther : ∀ a c, a ≠ c → Disjoint (range (I a).disc.framing)
      ((C c).disc.core '' {u : ClosedD2 | r₀ c ≤ ‖u.1‖})) :
    ∃ (b' : A → FramedDiskBoundary M K) (G : ∀ a, SmoothCap4D (b' a)) (η : A → ℝ),
      (∀ a, 0 < η a ∧ η a ≤ 1 / 32) ∧
      (∀ a, Injective (G a).disc.framing) ∧
      Pairwise (fun a c => Disjoint (range (G a).disc.framing) (range (G c).disc.framing)) ∧
      (∀ a, range (G a).disc.framing ⊆ range (I a).disc.framing ∪
        (C a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ a p, r₀ a ≤ ‖(p.1 : Euc2)‖ → (G a).disc.framing p =
        (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,(κ a * η a) • p.2.1))) ∧
      (∀ a p, ‖(p.1 : Euc2)‖ ≤ r₀ a → (G a).disc.framing p =
        (I a).disc.extMap (euc2ProdToEuc4 ((r₀ a)⁻¹ • p.1.1,η a • p.2.1))) ∧
      (∀ a (h0 : 0 < κ a * η a) (h32 : κ a * η a ≤ 1 / 32),
        b' a = (b a).subDisc (α := 0) (by norm_num) h0 h32) := by
  classical
  choose bt Ct hExt hFr hCore hSub using
    (fun a => sub1BC05A_shrink_normal_smoothCap (C a) (hk0 a) (hk1 a))
  let sc (a : A) (p : StandardHandle) : StandardHandle := (p.1,⟨κ a • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (hk0 a).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (hk0 a).le).trans
      (by rw [mul_one]; exact hk1 a))⟩)
  have hSc (a : A) (p : StandardHandle) : (Ct a).disc.framing p = (C a).disc.framing (sc a p) := by
    rw [hFr,← (C a).disc.extMap_eq]; rfl
  have hCtinj (a : A) : Injective (Ct a).disc.framing := by
    intro p q he
    rw [hSc,hSc] at he
    have hh := hCinj a he
    have hp : (sc a p).1 = (sc a q).1 := congrArg Prod.fst hh
    exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 (hk0 a).ne'
      (congrArg (fun z : StandardHandle => z.2.1) hh)))
  have hCtpw : Pairwise fun a c => Disjoint (range (Ct a).disc.framing) (range (Ct c).disc.framing) :=
    fun a c hn => (hCpw hn).mono (hSub a) (hSub c)
  have hCoreAnn (a : A) : (Ct a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖} =
      (C a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖} := by
    ext x; simp only [mem_image]
    constructor
    · rintro ⟨u,hu,he⟩; exact ⟨u,hu,(hCore a u).symm.trans he⟩
    · rintro ⟨u,hu,he⟩; exact ⟨u,hu,(hCore a u).trans he⟩
  have hAnn' (a : A) (p : StandardHandle) (hp : s a ≤ ‖(p.1 : Euc2)‖) :
      (I a).disc.framing p = (Ct a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1)) := by
    rw [hAnn a p hp,hExt,euc4ToEuc2Prod_euc2ProdToEuc4]
  obtain ⟨b',G,η,hη,hGinj,hGpw,hGsub,hGout,hGin,hB⟩ :=
    cdxS2P2_glue_protected_inner_family bt bᵢ Ct I hCtinj hCtpw hIinj hIpw hIlf
      r₀ s hr0 hr1 hs0 hs1 hAnn'
      (fun a => by rw [hCoreAnn]; exact hOwn a)
      (fun a c hn => by rw [hCoreAnn]; exact hOther a c hn)
  have hAnnSub (a : A) : (Ct a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖} ⊆
      (C a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨sc a p,hp,(hSc a p).symm⟩
  have hOut (a : A) (p : StandardHandle) (hp : r₀ a ≤ ‖(p.1 : Euc2)‖) :
      (G a).disc.framing p = (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,(κ a * η a) • p.2.1)) := by
    rw [hGout a p hp,hExt,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul]
  refine ⟨b',G,η,hη,hGinj,hGpw,fun a => (hGsub a).trans (union_subset_union subset_rfl (hAnnSub a)),
    hOut,hGin,?_⟩
  intro a hη0 hη32
  have hm : ∀ p : attachingRegion, (b' a).map p =
      ((b a).subDisc (α := 0) (by norm_num) hη0 hη32).map p := by
    intro p
    rw [← (G a).disc.agrees_boundary p,hOut a p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hr1 a).le)]
    rw [← ((C a).subCap (α := 0) (by norm_num) hη0 hη32).disc.agrees_boundary p,
      fplus06c1_subCap_zero_framing (C a) hη0 hη32]
  have hEq : ∀ B B' : FramedDiskBoundary M K, B.map = B'.map → B = B' := by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
  exact hEq _ _ (funext hm)

/-- The latest non-vacuous rich Step 1 endpoint, using the separately
compiled graft/environment reduction for Piece 1 and the closed Piece 3. -/
theorem cdxS2P2_hP1B_v3_of_graftEnvs_pushSlide
    (hEnv : P1BStep3P181S3_S1_PreparedGraftEnvs)
    (hPush : P1BStep3CdxS2P2_RichPushSlide) : hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_piece1_pushSlide
    (p1bStep3_p181s3_s1_03_piece1Rich_of_preparedGraftEnvs hEnv) hPush

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_glue_scaled_inner_family
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_graftEnvs_pushSlide
