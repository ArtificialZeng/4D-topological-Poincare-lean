import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_19_ExactInnerCapGlue4D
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

private theorem cdxS2P2_subCap0_inj {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hI : Injective C.disc.framing)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32) :
    Injective (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing := by
  let s (p : StandardHandle) : StandardHandle := (p.1,⟨ρ • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hρ0.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρ0.le).trans (by rw [mul_one]; exact hρ32.trans (by norm_num)))⟩)
  have hfr (p : StandardHandle) :
      (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing p = C.disc.framing (s p) := by
    rw [fplus06c1_subCap_zero_framing C hρ0 hρ32,← C.disc.extMap_eq]; rfl
  intro p q he
  rw [hfr,hfr] at he
  have hh := hI he
  have hp : (s p).1 = (s q).1 := congrArg (fun w : StandardHandle => w.1) hh
  exact Prod.ext hp (Subtype.ext (smul_right_injective Euc2 hρ0.ne' (congrArg (fun w : StandardHandle => w.2.1) hh)))

set_option maxHeartbeats 1400000 in
/-- Globally glue disjoint modified inner caps into their original
outer collars. Only outer **core** annuli need be protected during the
push-down pass. Full outer-annulus disjointness is recovered by a uniform
normal shrink per cap, while preserving the exact pointwise collar scaling. -/
theorem cdxS2P2_glue_protected_inner_family
    {K : Set M} {A : Type}
    (b bᵢ : A → FramedDiskBoundary M K)
    (C : ∀ a, SmoothCap4D (b a)) (I : ∀ a, SmoothCap4D (bᵢ a))
    (hCinj : ∀ a, Injective (C a).disc.framing)
    (hCpw : Pairwise fun a c => Disjoint (range (C a).disc.framing) (range (C c).disc.framing))
    (hIinj : ∀ a, Injective (I a).disc.framing)
    (hIpw : Pairwise fun a c => Disjoint (range (I a).disc.framing) (range (I c).disc.framing))
    (hIlf : LocallyFinite fun a => range (I a).disc.framing)
    (r₀ s : A → ℝ) (hr0 : ∀ a, 0 < r₀ a) (hr1 : ∀ a, r₀ a < 1)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a < 1)
    (hAnn : ∀ a p, s a ≤ ‖(p.1 : Euc2)‖ → (I a).disc.framing p =
      (C a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1)))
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
        (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1))) ∧
      (∀ a p, ‖(p.1 : Euc2)‖ ≤ r₀ a → (G a).disc.framing p =
        (I a).disc.extMap (euc2ProdToEuc4 ((r₀ a)⁻¹ • p.1.1,η a • p.2.1))) ∧
      (∀ a (h0 : 0 < η a) (h32 : η a ≤ 1 / 32), b' a = (b a).subDisc (α := 0) (by norm_num) h0 h32) := by
  classical
  let Z (a : A) := (I a).disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ s a} ∪
    ⋃ c : {c : A // c ≠ a}, range (I c.1).disc.framing
  have hZcl (a : A) : IsClosed (Z a) := by
    have hl : LocallyFinite (fun c : {c : A // c ≠ a} => range (I c.1).disc.framing) := by
      intro x; obtain ⟨V,hV,hfin⟩ := hIlf x
      exact ⟨V,hV,(hfin.preimage Subtype.val_injective.injOn).subset fun c hc => hc⟩
    exact (((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact).image
      (I a).disc.framing.continuous).isClosed.union
      (hl.isClosed_iUnion fun c => (isCompact_range (I c.1).disc.framing.continuous).isClosed)
  have hZdisj (a : A) : Disjoint (Z a) ((C a).disc.core '' {u : ClosedD2 | r₀ a ≤ ‖u.1‖}) :=
    (hOwn a).union_left (by
      exact disjoint_iUnion_left.mpr fun c => hOther c.1 a c.2)
  have hScaleEx (a : A) : ∃ (ρ : ℝ) (h0 : 0 < ρ) (h32 : ρ ≤ 1 / 32),
      Disjoint (((C a).subCap (α := 0) (by norm_num) h0 h32).disc.framing ''
        {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖}) (Z a) := by
    -- The framed annulus notation is made explicit below.
    let D : Set Euc2 := {u | u ∈ ClosedD2 ∧ r₀ a ≤ ‖u‖}
    let K₀ : Set Euc4 := euc2ProdToEuc4 '' (D ×ˢ {(0 : Euc2)})
    have hDcpt : IsCompact D := (isCompact_closedBall (0 : Euc2) 1).inter_right (isClosed_le continuous_const continuous_norm)
    have hKcpt : IsCompact K₀ := (hDcpt.prod isCompact_singleton).image continuous_euc2ProdToEuc4
    have hpre : K₀ ⊆ (C a).disc.extMap ⁻¹' (Z a)ᶜ := by
      rintro _ ⟨⟨u,v⟩,⟨⟨hu,hun⟩,hv⟩,rfl⟩ hZ
      have hv0 : v = 0 := hv; subst v
      exact disjoint_left.mp (hZdisj a) hZ ⟨⟨u,hu⟩,hun,(discCoreMap4D_eq_core (C a).disc ⟨u,hu⟩).symm⟩
    obtain ⟨δ,hδ0,hδ⟩ := hKcpt.exists_thickening_subset_open
      ((hZcl a).isOpen_compl.preimage (C a).disc.contMDiff_extMap.continuous) hpre
    let ρ := min (1 / 32 : ℝ) (δ / 2)
    have h0 : 0 < ρ := lt_min (by norm_num) (half_pos hδ0)
    have h32 : ρ ≤ 1 / 32 := min_le_left _ _
    refine ⟨ρ,h0,h32,?_⟩
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ hZ
    rw [fplus06c1_subCap_zero_framing (C a) h0 h32] at hZ
    apply hδ _ hZ
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),⟨(p.1.1,0),⟨⟨p.1.2,hp⟩,rfl⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg h0.le] at hn
    exact lt_of_le_of_lt (hn.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) h0.le))
      ((min_le_right _ _).trans_lt (half_lt_self hδ0))
  choose ρ h0 h32 hρ using hScaleEx
  let Ct (a : A) := (C a).subCap (α := 0) (by norm_num) (h0 a) (h32 a)
  let It (a : A) := (I a).subCap (α := 0) (by norm_num) (h0 a) (h32 a)
  let shr (a : A) (p : StandardHandle) : StandardHandle := (p.1,⟨ρ a • p.2.1,mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg (h0 a).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (h0 a).le).trans (by rw [mul_one]; exact (h32 a).trans (by norm_num)))⟩)
  have hCt (a : A) (p : StandardHandle) : (Ct a).disc.framing p = (C a).disc.framing (shr a p) := by
    rw [fplus06c1_subCap_zero_framing (C a) (h0 a) (h32 a),← (C a).disc.extMap_eq]; rfl
  have hIt (a : A) (p : StandardHandle) : (It a).disc.framing p = (I a).disc.framing (shr a p) := by
    rw [fplus06c1_subCap_zero_framing (I a) (h0 a) (h32 a),← (I a).disc.extMap_eq]; rfl
  have hAnn' (a : A) (p : StandardHandle) (hp : s a ≤ ‖(p.1 : Euc2)‖) :
      (It a).disc.framing p = (Ct a).disc.extMap (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1)) := by
    rw [hIt,hAnn a (shr a p) hp]
    change _ = (C a).disc.extMap (euc2ProdToEuc4
      ((euc4ToEuc2Prod (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1))).1,
      WithLp.toLp 2 ![ρ a * (euc4ToEuc2Prod (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1))).2 0,
        Real.sin 0 + ρ a * (euc4ToEuc2Prod (euc2ProdToEuc4 (r₀ a • p.1.1,p.2.1))).2 1]))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,Real.sin_zero,zero_add]
    congr 1
  have hSep (a : A) : Disjoint ((It a).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      ((Ct a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖}) := by
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    by_cases hr : ‖(p.1 : Euc2)‖ ≤ s a
    · exact disjoint_left.mp (hρ a) ⟨q,hq,he⟩ (Or.inl ⟨shr a p,hr,(hIt a p).symm⟩)
    · have hfr := hAnn' a p (le_of_lt (not_le.mp hr))
      let w : StandardHandle := (⟨r₀ a • p.1.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (hr0 a).le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2) (hr0 a).le).trans (by rw [mul_one]; exact (hr1 a).le))⟩,p.2)
      have hw : (It a).disc.framing p = (Ct a).disc.framing w := hfr.trans ((Ct a).disc.extMap_eq w)
      have hqw := cdxS2P2_subCap0_inj (C a) (hCinj a) (h0 a) (h32 a) (he.trans hw)
      have hneq : ‖w.1.1‖ < r₀ a := by
        change ‖r₀ a • p.1.1‖ < r₀ a
        rw [norm_smul,Real.norm_of_nonneg (hr0 a).le]
        exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hp) (hr0 a)).trans_le (by simp)
      exact (not_le_of_gt hneq) (hqw ▸ hq)
  have hGlue (a : A) := cdxS2P2_glue_inner_embedded_exact (Ct a) (It a)
    (cdxS2P2_subCap0_inj (C a) (hCinj a) (h0 a) (h32 a))
    (cdxS2P2_subCap0_inj (I a) (hIinj a) (h0 a) (h32 a))
    (hr0 a) (hr1 a) (hs0 a) (hs1 a) (hAnn' a) (hSep a)
  choose G hGinj hGout hGin hGsub using hGlue
  -- The exact scale of the final collar is the product of the two shrink factors.
  let η (a : A) := ρ a * (1 / 32)
  have hη (a : A) : 0 < η a ∧ η a ≤ 1 / 32 :=
    ⟨mul_pos (h0 a) (by norm_num),by dsimp [η]; exact (mul_le_mul_of_nonneg_right ((h32 a).trans (by norm_num)) (by norm_num : (0 : ℝ) ≤ 1 / 32)).trans_eq (one_mul _)⟩
  have hCsub (a : A) : (Ct a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖} ⊆
      (C a).disc.framing '' {p : StandardHandle | r₀ a ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p,hp,rfl⟩; exact ⟨shr a p,hp,(hCt a p).symm⟩
  have hIsub (a : A) : range (It a).disc.framing ⊆ range (I a).disc.framing := by
    rintro _ ⟨p,rfl⟩; exact ⟨shr a p,(hIt a p).symm⟩
  have hOuter (a : A) (p : StandardHandle) (hp : r₀ a ≤ ‖(p.1 : Euc2)‖) :
      (G a).disc.framing p = (C a).disc.extMap (euc2ProdToEuc4 (p.1.1,η a • p.2.1)) := by
    rw [hGout a p hp]
    -- Both normal scalings are linear on the handle.
    let q : StandardHandle := (p.1,⟨(1 / 32 : ℝ) • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) (by norm_num : (0 : ℝ) ≤ 1 / 32)).trans (by norm_num))⟩)
    change (Ct a).disc.extMap (handleToEuc4 q) = _
    rw [(Ct a).disc.extMap_eq,fplus06c1_subCap_zero_framing (C a) (h0 a) (h32 a)]
    congr 1; simp [q,η,smul_smul]
  refine ⟨_,G,η,hη,hGinj,?_,fun a => (hGsub a).trans (union_subset_union (hIsub a) (hCsub a)),hOuter,?_,?_⟩
  · intro a c hn
    apply Disjoint.mono (hGsub a) (hGsub c)
    refine Disjoint.union_left (Disjoint.union_right ((hIpw hn).mono (hIsub a) (hIsub c)) ?_)
      (Disjoint.union_right ?_ ((hCpw hn).mono ((hCsub a).trans (image_subset_range _ _)) ((hCsub c).trans (image_subset_range _ _))))
    · exact ((hρ c).mono_right ((hIsub a).trans
        ((subset_iUnion (fun b : {b : A // b ≠ c} => range (I b.1).disc.framing) ⟨a,hn⟩).trans subset_union_right))).symm
    · exact (hρ a).mono_right ((hIsub c).trans ((subset_iUnion (fun b : {b : A // b ≠ a} => range (I b.1).disc.framing) ⟨c,Ne.symm hn⟩).trans subset_union_right))
  · intro a p hp
    rw [hGin a p hp]
    change (I a).disc.extMap _ = _
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4,Real.sin_zero,zero_add]
    congr 1
    apply congrArg euc2ProdToEuc4
    refine Prod.ext rfl ?_; ext j; fin_cases j <;> simp [η,mul_assoc]
  · intro a hη0 hη32
    have hm : ∀ p : attachingRegion, ((b a).subDisc (α := 0) (by norm_num) (h0 a) (h32 a) |>.subDisc (α := 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl).map p = ((b a).subDisc (α := 0) (by norm_num) hη0 hη32).map p := by
      intro p
      rw [← (G a).disc.agrees_boundary p,hOuter a p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hr1 a).le)]
      rw [← ((C a).subCap (α := 0) (by norm_num) hη0 hη32).disc.agrees_boundary p,
        fplus06c1_subCap_zero_framing (C a) hη0 hη32]
    have hExt : ∀ B B' : FramedDiskBoundary M K, B.map = B'.map → B = B' := by
      rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl
    exact hExt _ _ (funext hm)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_glue_protected_inner_family
