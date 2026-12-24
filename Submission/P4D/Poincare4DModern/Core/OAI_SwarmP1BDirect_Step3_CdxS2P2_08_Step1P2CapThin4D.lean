import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A1_P2CapHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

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

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- A normal shrink simultaneously controls the full framing and the
attaching-region image, with exact rescaled germ and unchanged core. -/
theorem cdxS2P2_shrink_cap_full_and_boundary
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V U : Set M} (hVo : IsOpen V) (hUo : IsOpen U)
    (hCV : range C.disc.core ⊆ V)
    (hCU : C.disc.core '' {u : ClosedD2 | ‖u.1‖ = 1} ⊆ U) :
    ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      (∀ z : Euc4, C'.disc.extMap z =
        C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range C'.disc.framing ⊆ V ∧ range b'.map ⊆ U := by
  let A : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  let B : Set Euc4 := euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hA : IsCompact A :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hB : IsCompact B :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hAV : A ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv
    subst v
    exact hCV ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu⟩).symm⟩
  have hBU : B ⊆ C.disc.extMap ⁻¹' U := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv
    subst v
    let uD : ClosedD2 := ⟨u, sphere_subset_closedBall hu⟩
    exact hCU ⟨uD, mem_sphere_zero_iff_norm.mp hu, (discCoreMap4D_eq_core C.disc uD).symm⟩
  obtain ⟨η, hη0, hη⟩ := hA.exists_thickening_subset_open
    (hVo.preimage C.disc.contMDiff_extMap.continuous) hAV
  obtain ⟨δ, hδ0, hδ⟩ := hB.exists_thickening_subset_open
    (hUo.preimage C.disc.contMDiff_extMap.continuous) hBU
  let ρ := min 1 (min (η / 2) (δ / 2))
  have hρ0 : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos hη0) (half_pos hδ0))
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρη : ρ < η := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη0)
  have hρδ : ρ < δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ0)
  obtain ⟨b', C', hext, hfr, hcore, hsub⟩ := sub1BC05A_shrink_normal_smoothCap C hρ0 hρ1
  have hdist (p : StandardHandle) :
      dist (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) (euc2ProdToEuc4 (p.1.1, 0)) ≤ ρ := by
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  refine ⟨ρ, b', C', hρ0, hρ1, hext, hcore, hsub, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [hfr]
    exact hη (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
      ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, (hdist p).trans_lt hρη⟩)
  · rintro _ ⟨p, rfl⟩
    rw [← C'.disc.agrees_boundary p, hfr]
    exact hδ (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
      ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩, (hdist p.1).trans_lt hρδ⟩)

/-- Two normal-shrinking passes separate every cap framing from the
boundary of every other cap. The first pass excludes foreign boundary
cores and the second excludes the resulting foreign framings. -/
theorem cdxS2P2_shrink_family_boundary_clear
    {K : Set M} {A : Type}
    (b : A → FramedDiskBoundary M K) (C : ∀ a, SmoothCap4D (b a))
    (V : A → Set M) (hVo : ∀ a, IsOpen (V a)) (hVlf : LocallyFinite V)
    (hCV : ∀ a, range (C a).disc.core ⊆ V a)
    (hDisj : ∀ a c, a ≠ c → Disjoint (range (C a).disc.core)
      ((C c).disc.core '' {u : ClosedD2 | ‖u.1‖ = 1})) :
    ∃ (ρ : A → ℝ) (b' : A → FramedDiskBoundary M K) (C' : ∀ a, SmoothCap4D (b' a)),
      (∀ a, 0 < ρ a ∧ ρ a ≤ 1) ∧
      (∀ a z, (C' a).disc.extMap z =
        (C a).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ a • (euc4ToEuc2Prod z).2))) ∧
      (∀ a u, (C' a).disc.core u = (C a).disc.core u) ∧
      (∀ a, range (C' a).disc.framing ⊆ range (C a).disc.framing) ∧
      (∀ a, range (C' a).disc.framing ⊆ V a) ∧
      (∀ a c, a ≠ c → Disjoint (range (C' a).disc.framing) (range (b' c).map)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let Bdy (a : A) : Set M := (C a).disc.core '' {u : ClosedD2 | ‖u.1‖ = 1}
  have hBdyCpt (a : A) : IsCompact (Bdy a) :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image (C a).disc.core.continuous
  let Zb (a : A) := ⋃ c : {c : A // c ≠ a}, Bdy c.1
  have hZb_cl (a : A) : IsClosed (Zb a) :=
    ((hVlf.subset fun c => (image_subset_range _ _).trans (hCV c)).comp_injective Subtype.val_injective).isClosed_iUnion
      fun c => (hBdyCpt c.1).isClosed
  have hV1 (a : A) : range (C a).disc.core ⊆ V a \ Zb a := by
    intro x hx
    refine ⟨hCV a hx, ?_⟩
    rintro h
    obtain ⟨c, hc⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hDisj a c.1 (Ne.symm c.2)) hx hc
  have h1 : ∀ a : A, ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      (∀ z : Euc4, C'.disc.extMap z =
        (C a).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ u : ClosedD2, C'.disc.core u = (C a).disc.core u) ∧
      range C'.disc.framing ⊆ range (C a).disc.framing ∧
      range C'.disc.framing ⊆ V a \ Zb a := by
    intro a
    obtain ⟨ρ, b', C', hρ0, hρ1, hext, hc, hsub, hV, _⟩ :=
      cdxS2P2_shrink_cap_full_and_boundary (C a) ((hVo a).sdiff (hZb_cl a))
        isOpen_univ (hV1 a) (subset_univ _)
    exact ⟨ρ,b',C',hρ0,hρ1,hext,hc,hsub,hV⟩
  choose ρ₁ b₁ C₁ hρ₁0 hρ₁1 hExt₁ hCore₁ hSub₁ hV₁ using h1
  let Zf (a : A) := ⋃ c : {c : A // c ≠ a}, range (C₁ c.1).disc.framing
  have hZf_cl (a : A) : IsClosed (Zf a) :=
    ((hVlf.subset fun c => (hV₁ c).trans sdiff_subset).comp_injective Subtype.val_injective).isClosed_iUnion
      fun c => (isCompact_range (C₁ c.1).disc.framing.continuous).isClosed
  have h2 (a : A) : (C₁ a).disc.core '' {u : ClosedD2 | ‖u.1‖ = 1} ⊆ (Zf a)ᶜ := by
    rintro x ⟨u, hu, rfl⟩ hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    have hxB : (C₁ a).disc.core u ∈ Zb c.1 :=
      mem_iUnion.mpr ⟨⟨a, Ne.symm c.2⟩, u, hu, (hCore₁ a u).symm⟩
    exact (hV₁ c.1 hc).2 hxB
  have h3 : ∀ a : A, ∃ (ρ : ℝ) (b' : FramedDiskBoundary M K) (C' : SmoothCap4D b'),
      0 < ρ ∧ ρ ≤ 1 ∧
      (∀ z : Euc4, C'.disc.extMap z =
        (C₁ a).disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) ∧
      (∀ u : ClosedD2, C'.disc.core u = (C₁ a).disc.core u) ∧
      range C'.disc.framing ⊆ range (C₁ a).disc.framing ∧ range b'.map ⊆ (Zf a)ᶜ := by
    intro a
    obtain ⟨ρ,b',C',hρ0,hρ1,hext,hc,hsub,_,hbdy⟩ :=
      cdxS2P2_shrink_cap_full_and_boundary (C₁ a) isOpen_univ (hZf_cl a).isOpen_compl
        (subset_univ _) (h2 a)
    exact ⟨ρ,b',C',hρ0,hρ1,hext,hc,hsub,hbdy⟩
  choose ρ₂ b₂ C₂ hρ₂0 hρ₂1 hExt₂ hCore₂ hSub₂ hBdy₂ using h3
  refine ⟨fun a => ρ₁ a * ρ₂ a, b₂, C₂,
    fun a => ⟨mul_pos (hρ₁0 a) (hρ₂0 a), (mul_le_mul_of_nonneg_right (hρ₁1 a) (hρ₂0 a).le).trans (by simpa using hρ₂1 a)⟩,
    fun a z => ?_, fun a u => (hCore₂ a u).trans (hCore₁ a u),
    fun a => (hSub₂ a).trans (hSub₁ a),
    fun a => (hSub₂ a).trans ((hV₁ a).trans sdiff_subset), ?_⟩
  · rw [hExt₂, hExt₁, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  · intro a c hne
    rw [disjoint_left]
    intro x hx ha
    exact hBdy₂ c ha (mem_iUnion.mpr ⟨⟨a,hne⟩, hSub₂ a hx⟩)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_shrink_cap_full_and_boundary
#print axioms Poincare4DModern.Core.cdxS2P2_shrink_family_boundary_clear
