import ActualSlabBottomUpperCorner
import CornerSmoothPrimitives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart ActualRegularFootHalfcorner DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A genuine smooth double-boundary corner chart on the original CLOSED
slab. Only the already supplied endpoint restriction regularity is used;
there is no regularity assumption in the open height window. -/
theorem exists_actual_bottom_upper_smooth_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (p : P) (hp : R.bottom_function p=R.inputs.level m) :
    ∃ C : MarkedSlabCornerChart R n m
      (⟨bottom (U:Set P) p,by
        change R.function (bottom (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
        rw [R.bottom_baseline,hp]; exact ⟨hab.le,le_rfl⟩⟩ : Slab R n m),
      C.cutSide=CutSide.upper ∧ C.physicalSide=PhysicalSide.bottom := by
  obtain ⟨χ,C,hχp,hχ,hC,hsrc,hread,hinv⟩ :=
    exists_actual_bottom_upper_slab_corner R n m hab p hp
  let a := R.inputs.level n
  let b := R.inputs.level m
  let O : Set (CappedCylinder (U:Set P)) :=
    (regularFootOpenChart R m χ).source ∩ slabSet R n m
  let F : CappedCylinder (U:Set P)→Corner5 := fun w =>
    cornerOfCoordinates (b-R.function w) (χ w.val.1).2 (w.val.2:ℝ)
  have hval : ContMDiff nativeModel nativeModel ∞
      (fun w : CappedCylinder (U:Set P) => w.val) := by
    change ContMDiff nativeModel nativeModel ∞
      (Subtype.val : CappedBoundary.cappedOpen U→P×unitInterval)
    exact contMDiff_subtype_val
  have hbase : ContMDiff nativeModel 𝓘(ℝ,Euclidean4) ∞
      (fun w : CappedCylinder (U:Set P) => w.val.1) :=
    contMDiff_fst.comp hval
  have htime : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞
      (fun w : CappedCylinder (U:Set P) => (w.val.2:ℝ)) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp hval)
  have hχsrc : ∀w∈O,w.val.1∈χ.source := fun w hw =>
    ((regularFootOpenChart_source R m χ w).mp hw.1).2.1
  have hF : ContMDiffOn nativeModel cornerModel5 ∞ F O := by
    apply contMDiffOn_cornerOfCoordinates
      ((contMDiff_const.sub R.data.smooth).contMDiffOn)
      (contMDiff_snd.comp_contMDiffOn (χ.contMDiffOn.comp hbase.contMDiffOn hχsrc))
      htime.contMDiffOn
    · intro w hw; exact sub_nonneg.mpr hw.2.2
    · intro w hw; exact w.val.2.property.1
  have htarget (u : Corner5) (hu : u∈C.target) :
      (b-u.1.val 0-u.2.2.val 0,u.2.1)∈χ.target ∧ u.2.2.val 0<1/2 := by
    let w := C.symm u
    have hw := C.map_target hu
    have hs := (hsrc w).mp hw
    have hs' := (regularFootOpenChart_source R m χ w.val).mp hs.1
    have hr := hread w hw
    rw [C.right_inv hu] at hr
    have hform := R.data.bottom_form hs'.1
    change R.function w.val=R.bottom_function w.val.val.1+(w.val.val.2:ℝ) at hform
    have hpair : (b-u.1.val 0-u.2.2.val 0,u.2.1)=χ w.val.val.1 := by
      apply Prod.ext
      · rw [hχ _ hs'.2.1]
        linarith [hr.1,hr.2.2]
      · exact hr.2.1
    exact ⟨hpair.symm ▸ χ.map_source hs'.2.1,by linarith [hs'.2.2,hr.2.2]⟩
  have hInv : ContMDiffOn cornerModel5 nativeModel ∞
      (fun u => (C.symm u).val) C.target := by
    let G : Corner5→P×unitInterval := fun u =>
      (χ.symm (b-u.1.val 0-u.2.2.val 0,u.2.1),projIcc (0:ℝ) 1 zero_le_one (u.2.2.val 0))
    have ht (u : Corner5) (hu : u∈C.target) : u.2.2.val 0∈Icc (0:ℝ) 1 :=
      ⟨u.2.2.property,(htarget u hu).2.le.trans (by norm_num)⟩
    have harg : ContMDiff cornerModel5 ((𝓘(ℝ,ℝ)).prod (𝓡 3)) ∞
        (fun u : Corner5 => (b-u.1.val 0-u.2.2.val 0,u.2.1)) :=
      ((contMDiff_const.sub corner_first_normal_smooth).sub corner_last_normal_smooth).prodMk corner_foot_smooth
    have hG : ContMDiffOn cornerModel5 nativeModel ∞ G C.target :=
      (χ.symm.contMDiffOn.comp harg.contMDiffOn (fun u hu => (htarget u hu).1)).prodMk
        ((contMDiffOn_projIcc (x:=(0:ℝ)) (y:=1) (n:=∞)).comp
          corner_last_normal_smooth.contMDiffOn ht)
    let eD := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
      ⟨bottom (U:Set P) p⟩).symm
    have he (u : Corner5) (hu : u∈C.target) : G u∈eD.source := by
      change G u∈(openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
        ⟨bottom (U:Set P) p⟩).target
      rw [openSubtypePartialDiffeomorph_target]
      left
      change (projIcc (0:ℝ) 1 zero_le_one (u.2.2.val 0):ℝ)<1
      rw [projIcc_of_mem zero_le_one (ht u hu)]
      exact (htarget u hu).2.trans (by norm_num)
    apply (eD.contMDiffOn.comp hG he).congr
    intro u hu
    have hev : (eD (G u)).val=G u := eD.left_inv (he u hu)
    change (C.symm u).val=eD (G u)
    have hb : (bottomHalfspaceInverse U
        (χ.symm (b-u.1.val 0-u.2.2.val 0,u.2.1),
          ⟨u.2.2.val 0,show u.2.2.val 0∈Ici (0:ℝ) from u.2.2.property⟩)).val=G u := by
      dsimp only [bottomHalfspaceInverse,G]
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change min (u.2.2.val 0) (1/2)=(projIcc (0:ℝ) 1 zero_le_one (u.2.2.val 0):ℝ)
        rw [min_eq_left (htarget u hu).2.le,projIcc_of_mem zero_le_one (ht u hu)]
    exact (hinv u hu).trans (Subtype.ext (hb.trans hev.symm))
  refine ⟨{
    chart := C
    center_mem := hC
    cutSide := CutSide.upper
    physicalSide := PhysicalSide.bottom
    domain := O
    forward := F
    forward_smooth := hF
    source_domain := ?_
    forward_eq := ?_
    inverse_smooth := hInv
    upper_iff := ?_
    lower_iff := ?_
    bottom_iff := ?_
    top_iff := ?_
    inactive_cut_pos := ?_
    inactive_physical_pos := ?_ },rfl,rfl⟩
  · intro w hw
    exact ⟨((hsrc w).mp hw).1,w.property⟩
  · intro w hw
    have hr := hread w hw
    have hn : 0≤b-R.function w.val := sub_nonneg.mpr w.property.2
    have hd : 0≤(w.val.val.2:ℝ) := w.val.val.2.property.1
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
    · intro h
      exact False.elim (((hsrc w).mp hw).2.ne' h)
    · rintro ⟨h,_⟩; cases h
  · intro w hw
    have hr := (hread w hw).1
    change R.function w.val=b ↔ CutSide.upper=CutSide.upper ∧ (C w).1.val 0=0
    constructor
    · intro h; exact ⟨rfl,by linarith⟩
    · rintro ⟨_,h⟩; linarith
  · intro w hw
    have hr := (hread w hw).2.2
    rw [show w∈bottomFace R n m ↔ (w.val.val.2:ℝ)=0 from native_mem_bottom_iff U w.val]
    constructor
    · intro h; exact ⟨rfl,hr.trans h⟩
    · rintro ⟨_,h⟩; exact hr.symm.trans h
  · intro w hw
    constructor
    · rintro ⟨q,hq⟩
      have hs := (regularFootOpenChart_source R m χ w.val).mp ((hsrc w).mp hw).1
      have htime' := congrArg (fun x : CappedCylinder (U:Set P) => (x.val.2:ℝ)) hq
      change (1:ℝ)=(w.val.val.2:ℝ) at htime'
      linarith [hs.2.2]
    · rintro ⟨h,_⟩; cases h
  · intro h; cases h
  · intro h; cases h

end Poincare4D.ActualCompactSlabCorners
