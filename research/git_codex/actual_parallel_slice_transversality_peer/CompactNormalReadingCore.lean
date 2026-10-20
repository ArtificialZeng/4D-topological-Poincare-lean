import TubeNormalReading

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

/-- The full original S2 and an actual closed normal ball inside the old tube. -/
def normalClosedProduct (δ : ℝ) : Set (NormalSphereProduct r) := {w | ‖w.1.val‖≤δ}

theorem normalClosedProduct_compact {δ : ℝ} (hδ : δ<r) :
    IsCompact (normalClosedProduct (r:=r) δ) := by
  let C := closedBall (0:E2) δ
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E2) δ)
  let m : C→NormalBall r := fun x=>⟨x.val,by
    have hx : ‖x.val‖≤δ := by simpa only [C,mem_closedBall,dist_zero_right] using x.property
    exact hx.trans_lt hδ⟩
  have hm : Continuous m := continuous_subtype_val.subtype_mk _
  have hrange : range m={z : NormalBall r | ‖z.val‖≤δ} := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      change ‖x.val‖≤δ
      simpa only [C,mem_closedBall,dist_zero_right] using x.property
    · intro hz
      change ‖z.val‖≤δ at hz
      exact ⟨⟨z.val,by simpa only [C,mem_closedBall,dist_zero_right] using hz⟩,Subtype.ext rfl⟩
  have hn : IsCompact {z : NormalBall r | ‖z.val‖≤δ} := by
    rw [←hrange]
    exact isCompact_range hm
  have heq : normalClosedProduct (r:=r) δ=
      {z : NormalBall r | ‖z.val‖≤δ}×ˢ(univ : Set (CellBoundary 3)) := by
    ext w
    simp only [normalClosedProduct,mem_ofPred_eq,mem_prod,mem_univ,and_true]
  rw [heq]
  exact hn.prod isCompact_univ

/-- This is the literal normal sublevel set in the ORIGINAL preimage domain. -/
def normalReadingCore (δ : ℝ) : Set (normalDomain O f hf) :=
  {v | ‖normalReading O T f hf v‖≤δ}

theorem normalReadingCore_image (δ : ℝ) :
    (Subtype.val : normalDomain O f hf→CellBoundary 3) '' normalReadingCore O T f hf δ=
      f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ) := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨T.symm (normalLift O f hf w),hw,?_⟩
    exact congrArg Subtype.val (T.apply_symm_apply (normalLift O f hf w))
  · rintro ⟨w,hw,heq⟩
    have hv : f v∈O := heq ▸ (T w).property
    let v' : normalDomain O f hf := ⟨v,hv⟩
    have hl : normalLift O f hf v'=T w := Subtype.ext heq.symm
    refine ⟨v',?_,rfl⟩
    change ‖(T.symm (normalLift O f hf v')).1.val‖≤δ
    rw [hl,T.symm_apply_apply]
    exact hw

variable [T2Space X]

/-- Genuine compactness on the OPEN S2 preimage domain. It follows from
compact tube product geometry, not a compactness assumption on that domain. -/
theorem normalReadingCore_compact {δ : ℝ} (hδ : δ<r) :
    IsCompact (normalReadingCore O T f hf δ) := by
  have hi : IsCompact (wholeTube O T '' normalClosedProduct (r:=r) δ) :=
    (normalClosedProduct_compact hδ).image (wholeTube_continuous O T)
  have hk : IsCompact (f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ)) :=
    (hi.isClosed.preimage hf.continuous).isCompact
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [normalReadingCore_image]
  exact hk

theorem normalSlice_closedEmbedding (a : NormalBall r) : IsClosedEmbedding (normalSlice O T a) := by
  apply (normalSlice_smooth O T a).continuous.isClosedEmbedding
  intro u v h
  have hh : T (a,u)=T (a,v) := Subtype.ext h
  exact congrArg Prod.snd (T.injective hh)

end Poincare4D.NormalTubeParallelTransversality
