import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_13_RichProtectedCaps4D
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

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 800000 in
/-- Simultaneous normal shrinking of a linked grope and its exterior meridian
disc, preserving the exact attachment, core map and all carrier inclusions. -/
theorem cdxS2P2_thin_linked_dual
    {K : Set M} {b : FramedDiskBoundary M K} {n : ℕ}
    (G : SmoothModelGrope4D b n) (C : SmoothCap4D b)
    (hInj : Injective C.disc.framing)
    (hInter : G.bodyCarrier ∩ range C.disc.framing = range b.map)
    (hDisj : Disjoint G.openCapsCarrier (range C.disc.framing))
    {V : Set M} (hVo : IsOpen V) (hCV : range C.disc.core ⊆ V) :
    ∃ (b' : FramedDiskBoundary M K) (G' : SmoothModelGrope4D b' n) (C' : SmoothCap4D b'),
      Injective C'.disc.framing ∧
      G'.bodyCarrier ∩ range C'.disc.framing = range b'.map ∧
      Disjoint G'.openCapsCarrier (range C'.disc.framing) ∧
      G'.carrier ⊆ G.carrier ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      range C'.disc.framing ⊆ V ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ x, C'.disc.core x = C.disc.core x) := by
  let A : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hA : IsCompact A :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hAV : A ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hv0 : v = 0 := hv
    subst v
    exact hCV ⟨⟨u,hu⟩,(discCoreMap4D_eq_core C.disc ⟨u,hu⟩).symm⟩
  obtain ⟨δ,hδ0,hδ⟩ := hA.exists_thickening_subset_open
    (hVo.preimage C.disc.contMDiff_extMap.continuous) hAV
  let η := min (1 / 32 : ℝ) (δ / 2)
  have hη0 : 0 < η := lt_min (by norm_num) (half_pos hδ0)
  have hη32 : η ≤ 1 / 32 := min_le_left _ _
  have hη1 : η ≤ 1 := hη32.trans (by norm_num)
  have hηδ : η < δ := (min_le_right _ _).trans_lt (half_lt_self hδ0)
  have ha : |(0 : ℝ)| ≤ gropeShiftBound n := by
    rw [abs_zero]; unfold gropeShiftBound; positivity
  let G' := (G.subGrope ha hη0 hη32).1
  let C' := C.subCap (α := 0) (by norm_num) hη0 hη32
  let shrink (p : StandardHandle) : StandardHandle :=
    (p.1,⟨η • p.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hη0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hfr (p : StandardHandle) : C'.disc.framing p = C.disc.framing (shrink p) := by
    rw [fplus06c1_subCap_zero_framing C hη0 hη32, ← C.disc.extMap_eq]
    rfl
  have hsub : range C'.disc.framing ⊆ range C.disc.framing := C.subCap_range_subset _ hη0 hη32
  refine ⟨_,G',C',?_,?_,?_,union_subset_union (G.subGrope ha hη0 hη32).2.1
    (G.subGrope ha hη0 hη32).2.2.1,hsub,?_,?_,step1_subCap_zero_core C hη0 hη32⟩
  · intro p q hpq
    rw [hfr,hfr] at hpq
    have h := hInj hpq
    have hp : (shrink p).1 = (shrink q).1 := congrArg (fun z : StandardHandle => z.1) h
    change p.1 = q.1 at hp
    exact Prod.ext hp
      (Subtype.ext (smul_right_injective Euc2 hη0.ne' (congrArg (fun z : StandardHandle => z.2.1) h)))
  · apply Subset.antisymm
    · rintro x ⟨hxG,hxC⟩
      have hx : x ∈ G.bodyCarrier ∩ range C.disc.framing :=
        ⟨(G.subGrope ha hη0 hη32).2.1 hxG,hsub hxC⟩
      rw [hInter] at hx
      exact (G.subGrope ha hη0 hη32).2.2.2.2 ▸ ⟨hxG,hx⟩
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G') (by
        rintro x ⟨p,rfl⟩
        exact ⟨p.1,C'.disc.agrees_boundary p⟩)
  · exact hDisj.mono (G.subGrope ha hη0 hη32).2.2.2.1 hsub
  · rintro x ⟨p,rfl⟩
    rw [fplus06c1_subCap_zero_framing C hη0 hη32]
    apply hδ
    refine mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1,0),⟨(p.1.1,0),⟨p.1.2,rfl⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (η • p.2.1) p.1.1 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_of_nonneg hη0.le] at hn
    exact lt_of_le_of_lt (hn.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2])) hηδ
  · funext u
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
      WithLp.toLp 2 ![η * (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2 0,
        Real.sin 0 + η * (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2 1])) =
      C.disc.extMap (euc2ProdToEuc4 (u,0))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    congr 1
    apply congrArg euc2ProdToEuc4
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_thin_linked_dual
