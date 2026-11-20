import I5XActualAdjunction
import I5XPairedCocore

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace Metric
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z]

theorem actualAdjunction_pi1Surj [PathConnectedSpace (sphere (0 : E) 1)]
    (A : Set Z) (hA : IsClosed A) (f : E → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ) :
    pi1Surj A (diskUnion A f) subset_union_left := by
  let S := actualDiskAttachment A hA f hf hi hb hd
  let e := diskOldHomeo A f
  let v : C(A, diskOld A f) := ⟨e, e.continuous⟩
  let j : C(diskOld A f, diskUnion A f) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h₁, h₂⟩ := actualAdjunction_components A hA f hf hi hb hd
  refine ⟨h₁, h₂, fun x => ?_⟩
  have hmap (g : FundamentalGroup A x) :
      FundamentalGroup.map (inc A (diskUnion A f) subset_union_left) x g =
        FundamentalGroup.map j (v x) (FundamentalGroup.map v x g) :=
    group_map_comp_apply v j x g
  intro p
  obtain ⟨q, hq⟩ := ((S.pi1_surjective (v x)).comp (group_map_homeo_bijective e x).2) p
  exact ⟨q, (hmap q).trans hq⟩

theorem actualAdjunction_pi1Iso [SimplyConnectedSpace (sphere (0 : E) 1)]
    (A : Set Z) (hA : IsClosed A) (f : E → Z) (hf : Continuous f)
    (hi : InjOn f (closedBall 0 1)) (hb : f '' sphere 0 1 ⊆ A) (hd : f '' ball 0 1 ⊆ Aᶜ) :
    Pi1Iso A (diskUnion A f) subset_union_left := by
  let S := actualDiskAttachment A hA f hf hi hb hd
  let e := diskOldHomeo A f
  let v : C(A, diskOld A f) := ⟨e, e.continuous⟩
  let j : C(diskOld A f, diskUnion A f) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨h₁, h₂⟩ := actualAdjunction_components A hA f hf hi hb hd
  refine ⟨h₁, h₂, fun x => ?_⟩
  have hmap : (FundamentalGroup.map (inc A (diskUnion A f) subset_union_left) x :
      FundamentalGroup A x → FundamentalGroup (diskUnion A f) (j (v x))) =
        FundamentalGroup.map j (v x) ∘ FundamentalGroup.map v x := by
    funext g
    exact group_map_comp_apply v j x g
  rw [hmap]
  exact (S.pi1_bijective (v x)).comp (group_map_homeo_bijective e x)

theorem threeDiskAdjunctionTarget_holds : threeDiskAdjunctionTarget := by
  intro Z _ _ A hA f hf hi hb hd
  letI : SimplyConnectedSpace (sphere (0 : CD 2) 1) := I5C.simplyConnectedSpace_cd2Sphere
  exact actualAdjunction_pi1Iso A hA f hf hi hb hd

end Poincare4D.H1.Handle.I5X
