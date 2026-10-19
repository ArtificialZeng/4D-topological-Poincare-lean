import NativeEndPairTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualBoundedEndPair
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperMorseSlabCrossing ProperJointHandles ProperCobordism
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract
open ActualJointRoundingContract EndRoundingSameCut EndLocalRounding CappedEndRounding
open ActualEndRoundingPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable {F : JointFamily U g f₀ f₁ u v N} {c η : ℝ} (A : JointRoundings F c η)

theorem bottom_native_model_value (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (s : ℝ) (z : endRegion 4 (A.qB p).R₂) :
    bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ s
      (nativeBottomPoint A p z) =
    endFamily (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ s z.1 := by
  change endFamily _ _ _ _ _ _ _ _ ((F.bottom.D p.val).χ.symm ((F.bottom.D p.val).χ z.1.1),z.1.2)=_
  rw [(F.bottom.D p.val).χ.left_inv (bottomRegion_source A p z)]
  exact congrArg (fun a : ℝ => endFamily (F.bottom.hk p.val) a (A.qB p).ε (A.qB p).r
    (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ s z.1) p.property

theorem top_native_model_value (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (s : ℝ) (z : endRegion 4 (A.qT p).R₂) :
    topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ s
      (nativeTopPoint A p z) =
    endFamily (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ s z.1 := by
  unfold topEndFamily
  rw [dite_eq_left (show (nativeTopPoint A p z).val.1∈U from ((F.top.D p.val).χ z.1.1).property)]
  change endFamily _ _ _ _ _ _ _ _ ((F.top.D p.val).χ.symm ((F.top.D p.val).χ z.1.1),1-(1-z.1.2))=_
  rw [(F.top.D p.val).χ.left_inv (topRegion_source A p z),show 1-(1-z.1.2)=z.1.2 by ring]
  exact congrArg (fun a : ℝ => endFamily (F.top.hk p.val) a (A.qT p).ε (A.qT p).r
    (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ s z.1) p.property

theorem bottom_native_original_value (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂) :
    g (nativeBottomPoint A p z)=morseNormalForm (F.bottom.hk p.val) c z.1.1+z.1.2 := by
  have hc : nativeBottomPoint A p z∈bottomBoxCore U (F.bottom.D p.val) (F.bottom.e p.val) :=
    ⟨⟨z.1.1,(bottomRegion_bounds A p z).1,rfl⟩,(bottomRegion_bounds A p z).2⟩
  obtain ⟨x,hx⟩ := bottomBoxCore_subset_original_box U (F.bottom.D p.val) (F.bottom.e p.val)
    (F.bottom.positive p.val) hc
  have hv := bottom_native_box_one U F.bottom p.val (A.qB p).ε (A.qB p).r (A.qB p).δ
    (A.qB p).R₀ (A.qB p).R₁ x
  rw [hx] at hv
  have hm := (bottom_native_model_value A p 1 z).symm.trans hv
  rw [endFamily_one] at hm
  have hp := p.property
  linarith

theorem top_native_original_value (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂) :
    g (nativeTopPoint A p z)=morseNormalForm (F.top.hk p.val) c z.1.1+z.1.2 := by
  have hc : nativeTopPoint A p z∈topBoxCore U (F.top.D p.val) (F.top.e p.val) := by
    refine ⟨⟨(F.top.D p.val).χ z.1.1,⟨z.1.1,(topRegion_bounds A p z).1,rfl⟩,rfl⟩,?_⟩
    change 1-(1-z.1.2)<_
    linarith [(topRegion_bounds A p z).2]
  obtain ⟨x,hx⟩ := topBoxCore_subset_original_box U (F.top.D p.val) (F.top.e p.val)
    (F.top.positive p.val) hc
  have hv := top_native_box_one U F.top p.val (A.qT p).ε (A.qT p).r (A.qT p).δ
    (A.qT p).R₀ (A.qT p).R₁ x
  rw [hx] at hv
  have hm := (top_native_model_value A p 1 z).symm.trans hv
  rw [endFamily_one] at hm
  have hp := p.property
  linarith

theorem bottom_native_lower_iff (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qB p).R₂) :
    z.1∈lowerCone (F.bottom.hk p.val) c (bottomCut A p).δ ↔
      g (nativeBottomPoint A p z)≤c-(bottomCut A p).δ := by
  rw [bottom_native_original_value A p z]
  exact and_iff_right z.2.1

theorem top_native_lower_iff (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : endRegion 4 (A.qT p).R₂) :
    z.1∈lowerCone (F.top.hk p.val) c (topCut A p).δ ↔
      g (nativeTopPoint A p z)≤c-(topCut A p).δ := by
  rw [top_native_original_value A p z]
  exact and_iff_right z.2.1

/-- The native target image really lies in the original smooth s=0 sublevel;
it is not only an unlabelled image of a homeomorphic replacement set. -/
theorem nativeBottomTarget_sublevel (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c)
    (z : range (nativeBottomTargetMap A p)) :
    bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ (A.qB p).R₀ (A.qB p).R₁ 0 z.1≤0 := by
  rcases z with ⟨_,⟨x,rfl⟩⟩
  change bottomEndFamily _ _ _ _ _ _ _ _ (nativeBottomPoint A p ⟨x.1.1,x.2⟩)≤0
  rw [bottom_native_model_value]
  exact x.1.2.2

theorem nativeTopTarget_sublevel (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c)
    (z : range (nativeTopTargetMap A p)) :
    topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ (A.qT p).R₀ (A.qT p).R₁ 0 z.1≤0 := by
  rcases z with ⟨_,⟨x,rfl⟩⟩
  change topEndFamily _ _ _ _ _ _ _ _ (nativeTopPoint A p ⟨x.1.1,x.2⟩)≤0
  rw [top_native_model_value]
  exact x.1.2.2

theorem nativeBottomTarget_range_eq (p : BottomAt (f₀:=f₀) (u:=u) (v:=v) c) :
    range (nativeBottomTargetMap A p)=
      range (nativeBottomPoint A p) ∩ {z |
        bottomEndFamily U (F.bottom.D p.val) (A.qB p).ε (A.qB p).r (A.qB p).δ
          (A.qB p).R₀ (A.qB p).R₁ 0 z≤0} := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨⟨x.1.1,x.2⟩,rfl⟩,nativeBottomTarget_sublevel A p ⟨_,⟨x,rfl⟩⟩⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    simp only [mem_ofPred_eq] at hz
    rw [bottom_native_model_value] at hz
    let x : initialCone (F.bottom.hk p.val) c (A.qB p).ε (A.qB p).r (A.qB p).δ
        (A.qB p).R₀ (A.qB p).R₁ := ⟨z.1,z.2.1,hz⟩
    exact ⟨⟨x,z.2⟩,rfl⟩

theorem nativeTopTarget_range_eq (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) :
    range (nativeTopTargetMap A p)=
      range (nativeTopPoint A p) ∩ {z |
        topEndFamily U (F.top.D p.val) (A.qT p).ε (A.qT p).r (A.qT p).δ
          (A.qT p).R₀ (A.qT p).R₁ 0 z≤0} := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨⟨⟨x.1.1,x.2⟩,rfl⟩,nativeTopTarget_sublevel A p ⟨_,⟨x,rfl⟩⟩⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    simp only [mem_ofPred_eq] at hz
    rw [top_native_model_value] at hz
    let x : initialCone (F.top.hk p.val) c (A.qT p).ε (A.qT p).r (A.qT p).δ
        (A.qT p).R₀ (A.qT p).R₁ := ⟨z.1,z.2.1,hz⟩
    exact ⟨⟨x,z.2⟩,rfl⟩

end Poincare4D.ActualBoundedEndPair
