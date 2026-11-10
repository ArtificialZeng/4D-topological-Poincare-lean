import HoleCompactFactor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking

variable {Z0 Z : Type} [MetricSpace Z0] [MetricSpace Z]

abbrev StarResolution (g : Z0 → Z) (r : Z → ℝ) := {a : Z0 × ℝ // 0 ≤ a.2 ∧ a.2 ≤ r (g a.1)}

theorem compact_starResolution [CompactSpace Z0] {g : Z0 → Z} (hg : Continuous g)
    {r : Z → ℝ} (hr : Continuous r) :
    IsCompact {a : Z0 × ℝ | 0 ≤ a.2 ∧ a.2 ≤ r (g a.1)} := by
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (hr.comp hg).continuousOn
  refine (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := M))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd (hr.comp (hg.comp continuous_fst)))
  · intro a ha
    exact ⟨mem_univ _,ha.1,ha.2.trans (hM ⟨a.1,mem_univ _,rfl⟩)⟩

def resolutionMap (g : Z0 → Z) (r : Z → ℝ) (a : StarResolution g r) : ↥(closedStar r) :=
  ⟨Cone.mk (g a.val.1,a.val.2),mk_mem_closedStar a.property.2⟩

theorem continuous_resolutionMap {g : Z0 → Z} (hg : Continuous g) (r : Z → ℝ) :
    Continuous (resolutionMap g r) := by
  apply Continuous.subtype_mk
  exact Cone.continuous_mk.comp ((hg.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val))

theorem surjective_resolutionMap {g : Z0 → Z} (hg : Function.Surjective g)
    {r : Z → ℝ} (hr : ∀ z, 0 ≤ r z) : Function.Surjective (resolutionMap g r) := by
  intro w
  obtain ⟨z,he,hle⟩ := exists_rep_of_mem_closedStar hr w.property
  obtain ⟨a,ha⟩ := hg z
  refine ⟨⟨(a,Cone.radius w.val),Cone.radius_nonneg _,?_⟩,?_⟩
  · rw [ha]
    exact hle
  · apply Subtype.ext
    change Cone.mk (g a,Cone.radius w.val) = w.val
    rw [ha]
    exact he.symm

theorem resolutionMap_kernel (g : Z0 → Z) (r : Z → ℝ) (a b : StarResolution g r) :
    resolutionMap g r a = resolutionMap g r b ↔
      (a.val.2 = b.val.2 ∧ g a.val.1 = g b.val.1) ∨ (a.val.2 = 0 ∧ b.val.2 = 0) := by
  rw [Subtype.ext_iff]
  change Cone.mk (g a.val.1,a.val.2) = Cone.mk (g b.val.1,b.val.2) ↔ _
  rw [Cone.mk_eq_mk,Prod.mk.injEq]
  constructor
  · rintro (⟨hg,ht⟩ | ⟨ha,hb⟩)
    · exact Or.inl ⟨ht,hg⟩
    · exact Or.inr ⟨le_antisymm ha a.property.1,le_antisymm hb b.property.1⟩
  · rintro (⟨ht,hg⟩ | ⟨ha,hb⟩)
    · exact Or.inl ⟨hg,ht⟩
    · exact Or.inr ⟨ha.le,hb.le⟩

end Poincare4D.IdealDesign.HoleParam
