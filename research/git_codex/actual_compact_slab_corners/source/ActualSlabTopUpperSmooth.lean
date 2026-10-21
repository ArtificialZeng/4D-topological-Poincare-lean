import ActualSlabTopUpperCorner
import CornerSmoothPrimitives

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart ActualRegularFootHalfcorner DifferentialGeometry.Manifold
open OriginalTopRegularFootOpenCorner ActualTopOpenCorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A genuine smooth double-boundary corner chart on the original CLOSED
slab. Only the already supplied endpoint restriction regularity is used;
there is no regularity assumption in the open height window. -/
theorem exists_actual_top_upper_smooth_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (p : U) (hp : R.top_function p=R.inputs.level m) :
    ∃ C : MarkedSlabCornerChart R n m
      (⟨top (U:Set P) p,by
        change R.function (top (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
        rw [R.top_baseline,hp]; exact ⟨hab.le,le_rfl⟩⟩ : Slab R n m),
      C.cutSide=CutSide.upper ∧ C.physicalSide=PhysicalSide.top := by
  obtain ⟨χ,C,hχp,hχ,hC,hsrc,hread,hinv⟩ :=
    exists_actual_top_upper_slab_corner R n m hab p hp
  let a := R.inputs.level n
  let b := R.inputs.level m
  let O : Set (CappedCylinder (U:Set P)) :=
    (regularTopFootOpenChart R m p χ).source ∩ slabSet R n m
  let F : CappedCylinder (U:Set P)→Corner5 := fun w =>
    cornerOfCoordinates (b-R.function w) (χ ((nativeTopChart p) w).1).2 (1-(w.val.2:ℝ))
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
  let Rf := DifferentialGeometry.Topology.Manifold.unitIntervalReflection
  let eA := DifferentialGeometry.Topology.PartialDiffeomorph.prod
    (openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨p⟩) Rf.toPartialDiffeomorph
  let eB := (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U)
    ⟨top (U:Set P) p⟩).symm
  let e : PartialDiffeomorph nativeModel nativeModel (U×unitInterval)
      (CappedCylinder (U:Set P)) ∞ := eA.trans eB
  have heSrc (q : U×unitInterval) : q∈e.source := by
    change q∈eA.source ∧ eA q∈eB.source
    refine ⟨⟨mem_univ _,mem_univ _⟩,?_⟩
    change (q.1.val,Rf q.2)∈(openSubtypePartialDiffeomorph nativeModel
      (CappedBoundary.cappedOpen U) ⟨top (U:Set P) p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact Or.inr q.1.property
  have heVal (q : U×unitInterval) : (e q).val=(q.1.val,Rf q.2) :=
    eB.left_inv (heSrc q).2
  have heTgt (w : CappedCylinder (U:Set P)) (hw : w.val.1∈U) : w∈e.target := by
    change w∈eB.target ∧ eB.symm w∈eA.target
    refine ⟨mem_univ _,?_,mem_univ _⟩
    change w.val.1∈(openSubtypePartialDiffeomorph 𝓘(ℝ,Euclidean4) U ⟨p⟩).target
    rw [openSubtypePartialDiffeomorph_target]
    exact hw
  have hbaseEq (w : CappedCylinder (U:Set P)) (hw : w.val.1∈U) :
      (e.symm w).1=((nativeTopChart p) w).1 := by
    apply Subtype.ext
    have hh : e (e.symm w)=w := e.toPartialEquiv.right_inv (heTgt w hw)
    have h := congrArg (fun v : CappedCylinder (U:Set P) => v.val.1) hh
    rw [heVal] at h
    change (e.symm w).1.val=(nativeTopForward p w).1.val
    simpa only [nativeTopForward,dite_eq_left hw] using h
  have hχsrc : ∀w∈O,((nativeTopChart p) w).1∈χ.source := by
    intro w hw
    obtain ⟨_,hU,_,hs⟩ := (regularTopFootOpenChart_source R m p χ w).mp hw.1
    change (nativeTopForward p w).1∈χ.source
    simpa only [nativeTopForward,dite_eq_left hU] using hs
  have htopbase : ContMDiffOn nativeModel 𝓘(ℝ,Euclidean4) ∞
      (fun w => ((nativeTopChart p) w).1) O := by
    have heO : ∀w∈O,w∈e.target := by
      intro w hw
      obtain ⟨_,hU,_,_⟩ := (regularTopFootOpenChart_source R m p χ w).mp hw.1
      exact heTgt w hU
    apply (contMDiff_fst.comp_contMDiffOn (e.symm.contMDiffOn.mono heO)).congr
    intro w hw
    obtain ⟨_,hU,_,_⟩ := (regularTopFootOpenChart_source R m p χ w).mp hw.1
    exact (hbaseEq w hU).symm
  have hF : ContMDiffOn nativeModel cornerModel5 ∞ F O := by
    apply contMDiffOn_cornerOfCoordinates
      ((contMDiff_const.sub R.data.smooth).contMDiffOn)
      (contMDiff_snd.comp_contMDiffOn (χ.contMDiffOn.comp htopbase hχsrc))
      ((contMDiff_const.sub htime).contMDiffOn)
    · intro w hw; exact sub_nonneg.mpr hw.2.2
    · intro w hw; exact sub_nonneg.mpr w.val.2.property.2
  have htarget (u : Corner5) (hu : u∈C.target) :
      (b-u.1.val 0-u.2.2.val 0,u.2.1)∈χ.target ∧ u.2.2.val 0<1/2 := by
    let w := C.symm u
    have hw := C.map_target hu
    have hs := (hsrc w).mp hw
    have hs' := (regularTopFootOpenChart_source R m p χ w.val).mp hs.1
    have hr := hread w hw
    rw [C.right_inv hu] at hr
    obtain ⟨hU,ht,hχw⟩ := hs'.2
    have hform := R.data.top_form hs'.1
    change R.function w.val=(if hU : w.val.val.1∈U then
      R.top_function ⟨w.val.val.1,hU⟩+(1-(w.val.val.2:ℝ)) else 0) at hform
    rw [dite_eq_left hU] at hform
    have hpair : (b-u.1.val 0-u.2.2.val 0,u.2.1)=χ ((nativeTopChart p) w.val).1 := by
      apply Prod.ext
      · have hχw' := hχ ⟨w.val.val.1,hU⟩ hχw
        change b-u.1.val 0-u.2.2.val 0=(χ (nativeTopForward p w.val).1).1
        simp only [nativeTopForward,dite_eq_left hU]
        linarith [hr.1,hr.2.2]
      · exact hr.2.1
    have hχw' : ((nativeTopChart p) w.val).1∈χ.source := by
      change (nativeTopForward p w.val).1∈χ.source
      simpa only [nativeTopForward,dite_eq_left hU] using hχw
    exact ⟨hpair.symm ▸ χ.map_source hχw',by linarith [ht,hr.2.2]⟩
  have hInv : ContMDiffOn cornerModel5 nativeModel ∞
      (fun u => (C.symm u).val) C.target := by
    let G : Corner5→U×unitInterval := fun u =>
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
    apply (e.contMDiffOn.comp hG (fun u _ => heSrc (G u))).congr
    intro u hu
    change (C.symm u).val=e (G u)
    have hb : (nativeTopInverse
        (χ.symm (b-u.1.val 0-u.2.2.val 0,u.2.1),
          ⟨u.2.2.val 0,show u.2.2.val 0∈Ici (0:ℝ) from u.2.2.property⟩)).val=(e (G u)).val := by
      rw [heVal]
      dsimp only [nativeTopInverse,G]
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change 1-min (u.2.2.val 0) (1/2)=1-(projIcc (0:ℝ) 1 zero_le_one (u.2.2.val 0):ℝ)
        rw [min_eq_left (htarget u hu).2.le,projIcc_of_mem zero_le_one (ht u hu)]
    exact (hinv u hu).trans (Subtype.ext hb)
  refine ⟨{
    chart := C
    center_mem := hC
    cutSide := CutSide.upper
    physicalSide := PhysicalSide.top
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
    inactive_physical_pos := ?_ },rfl,rfl⟩
  · intro w hw
    exact ⟨((hsrc w).mp hw).1,w.property⟩
  · intro w hw
    have hr := hread w hw
    have hn : 0≤b-R.function w.val := sub_nonneg.mpr w.property.2
    have hd : 0≤1-(w.val.val.2:ℝ) := sub_nonneg.mpr w.val.val.2.property.2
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
    constructor
    · rintro ⟨q,hq⟩
      obtain ⟨_,_,ht,_⟩ := (regularTopFootOpenChart_source R m p χ w.val).mp ((hsrc w).mp hw).1
      have htime' := congrArg (fun x : CappedCylinder (U:Set P) => (x.val.2:ℝ)) hq
      change (0:ℝ)=(w.val.val.2:ℝ) at htime'
      linarith
    · rintro ⟨h,_⟩; cases h
  · intro w hw
    have hr := (hread w hw).2.2
    have hs := ((hsrc w).mp hw).1
    have hn := regularTopFootOpenChart_normal R m p χ w.val hs
    change w.val∈range (top (U:Set P)) ↔ PhysicalSide.top=PhysicalSide.top ∧ (C w).2.2.val 0=0
    rw [regularTopFootOpenChart_top_iff R m p χ w.val hs]
    constructor
    · intro h; exact ⟨rfl,by linarith⟩
    · rintro ⟨_,h⟩; linarith
  · intro h; cases h
  · intro h; cases h

end Poincare4D.ActualCompactSlabCorners
