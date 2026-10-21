import ActualInteriorSlabUpperCorner

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The lower endpoint at an actual native interior point supplies a true
C∞ marked chart on the original closed slab, with inactive physical normal
strictly positive. Only original endpoint regularity is consumed. -/
theorem exists_actual_interior_upper_smooth_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (x₀ : Slab R n m) (hx₀ : R.function x₀.val=R.inputs.level m)
    (hphys : (x₀.val.val.2:ℝ)∈Ioo (0:ℝ) 1) :
    Nonempty (MarkedSlabCornerChart R n m x₀) := by
  obtain ⟨θ,C,hheight,hphysθ,hC,hsrc,hread,hinv⟩ :=
    exists_actual_interior_upper_slab_corner R n m hab x₀ hx₀ hphys
  let a := R.inputs.level n
  let b := R.inputs.level m
  let O : Set (CappedCylinder (U:Set P)) :=
    {w | w∈θ.source ∧ 0<(splitFour (θ w).2).1+1 ∧ w∈slabSet R n m}
  let F : CappedCylinder (U:Set P)→Corner5 := fun w =>
    cornerOfCoordinates (b-R.function w) (splitFour (θ w).2).2 ((splitFour (θ w).2).1+1)
  have hθO := θ.contMDiffOn.mono (show O⊆θ.source from fun _ hw => hw.1)
  have hfree : ContMDiffOn nativeModel 𝓘(ℝ,ℝ×EuclideanSpace ℝ (Fin 3)) ∞
      (fun w => splitFour (θ w).2) O :=
    splitFour.contDiff.contMDiff.comp_contMDiffOn
      ((ContinuousLinearMap.snd ℝ ℝ Euclidean4).contMDiff.comp_contMDiffOn hθO)
  have hf : ContMDiffOn nativeModel 𝓘(ℝ,ℝ) ∞
      (fun w => (splitFour (θ w).2).1+1) O :=
    ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).contMDiff.comp_contMDiffOn hfree).add contMDiffOn_const
  have hz : ContMDiffOn nativeModel (𝓡 3) ∞
      (fun w => (splitFour (θ w).2).2) O :=
    (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))).contMDiff.comp_contMDiffOn hfree
  have hF : ContMDiffOn nativeModel cornerModel5 ∞ F O :=
    contMDiffOn_cornerOfCoordinates
      (contMDiff_const.sub R.data.smooth).contMDiffOn hz hf
      (fun _ hw => sub_nonneg.mpr hw.2.2.2) (fun _ hw => hw.2.1.le)
  have htarget (u : Corner5) (hu : u∈C.target) :
      (b-u.1.val 0,splitFour.symm (u.2.2.val 0-1,u.2.1))∈θ.target := by
    let w := C.symm u
    have hw := C.map_target hu
    have hs := (hsrc w).mp hw
    have hr := hread w hw
    rw [C.right_inv hu] at hr
    have hpair : (b-u.1.val 0,splitFour.symm (u.2.2.val 0-1,u.2.1))=θ w.val := by
      apply Prod.ext
      · rw [hheight w.val hs.1]
        linarith [hr.1]
      · apply splitFour.injective
        rw [splitFour.apply_symm_apply]
        apply Prod.ext
        · linarith [hr.2.2]
        · exact hr.2.1
    exact hpair.symm ▸ θ.map_source hs.1
  have hInv : ContMDiffOn cornerModel5 nativeModel ∞ (fun u => (C.symm u).val) C.target := by
    have harg : ContMDiff cornerModel5 𝓘(ℝ,ℝ×Euclidean4) ∞
        (fun u : Corner5 => (b-u.1.val 0,splitFour.symm (u.2.2.val 0-1,u.2.1))) :=
      (contMDiff_const.sub corner_first_normal_smooth).prodMk_space
        (splitFour.symm.contDiff.contMDiff.comp
          ((corner_last_normal_smooth.sub contMDiff_const).prodMk_space corner_foot_smooth))
    exact (θ.symm.contMDiffOn.comp harg.contMDiffOn htarget).congr (fun u hu => hinv u hu)
  refine ⟨{
    chart := C
    center_mem := hC
    cutSide := CutSide.upper
    physicalSide := PhysicalSide.interior
    domain := O
    forward := F
    forward_smooth := hF
    source_domain := ?_
    forward_eq := ?_
    inverse_smooth := hInv
    lower_iff := ?_
    upper_iff := ?_
    bottom_iff := ?_
    top_iff := ?_
    inactive_cut_pos := ?_
    inactive_physical_pos := ?_ }⟩
  · intro w hw
    have hs := (hsrc w).mp hw
    exact ⟨hs.1,hs.2.1,w.property⟩
  · intro w hw
    have hr := hread w hw
    have hn : 0≤b-R.function w.val := sub_nonneg.mpr w.property.2
    have hd := ((hsrc w).mp hw).2.1.le
    apply Prod.ext
    · apply Subtype.ext
      ext i
      rw [Subsingleton.elim i 0]
      exact (halfLineOfReal_readout hn).trans hr.1.symm
    · apply Prod.ext
      · exact hr.2.1.symm
      · apply Subtype.ext
        ext i
        rw [Subsingleton.elim i 0]
        exact (halfLineOfReal_readout hd).trans hr.2.2.symm
  · intro w hw
    constructor
    · intro h; exact False.elim (((hsrc w).mp hw).2.2.ne' h)
    · rintro ⟨h,_⟩; cases h
  · intro w hw
    have hr := (hread w hw).1
    change R.function w.val=b ↔ CutSide.upper=CutSide.upper ∧ (C w).1.val 0=0
    constructor
    · intro h; exact ⟨rfl,by linarith⟩
    · rintro ⟨_,h⟩; linarith
  · intro w hw
    rw [show w∈bottomFace R n m ↔ (w.val.val.2:ℝ)=0 from native_mem_bottom_iff U w.val]
    constructor
    · intro h; exact False.elim ((hphysθ w.val ((hsrc w).mp hw).1).1.ne' h)
    · rintro ⟨h,_⟩; cases h
  · intro w hw
    rw [show w∈topFace R n m ↔ (w.val.val.2:ℝ)=1 from actual_mem_top_iff w.val]
    constructor
    · intro h; exact False.elim ((hphysθ w.val ((hsrc w).mp hw).1).2.ne h)
    · rintro ⟨h,_⟩; cases h
  · intro h; cases h
  · intro _ w hw
    rw [(hread w hw).2.2]
    exact ((hsrc w).mp hw).2.1

end Poincare4D.ActualCompactSlabCorners
