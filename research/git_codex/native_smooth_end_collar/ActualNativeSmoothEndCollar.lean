import NativeProductEndCharts

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.NativeSmoothEndCollar
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
local notation "I4" => 𝓘(ℝ,Euclidean4)

def halfClock (s : unitInterval) : unitInterval :=
  compressedTime (1/2) (by norm_num) (by norm_num) s

theorem halfClock_continuous : Continuous halfClock := by unfold halfClock compressedTime; fun_prop

@[simp] theorem halfClock_zero : halfClock 0=0 := by
  apply Subtype.ext
  change (1/2:ℝ)*0=0
  ring

theorem halfClock_eq_zero_iff (s : unitInterval) : halfClock s=0 ↔ s=0 := by
  constructor
  · intro h
    apply Subtype.ext
    have ht := congrArg (fun t:unitInterval=>(t:ℝ)) h
    change (1/2:ℝ)*(s:ℝ)=0 at ht
    change (s:ℝ)=0
    linarith
  · rintro rfl
    exact halfClock_zero

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold I4 ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {K : Type*} [TopologicalSpace K]

/-- Genuine restriction of a chosen whole collar, preserving its entire base.
This supplies strict width margin without repeating compact-time selection. -/
def halfBottomCollar [CompactSpace K] {R : OriginalRealization U} {h : K→P}
    (C : BottomCompactCollar R h) : BottomCompactCollar R h := by
  let E := fun q : K×unitInterval => C.map (q.1,halfClock q.2)
  have hEc : Continuous E := C.continuous.comp
    (continuous_fst.prodMk (halfClock_continuous.comp continuous_snd))
  have ht (q : K×unitInterval) : ((E q).val.2:ℝ)=(C.width/2)*(q.2:ℝ) := by
    rw [C.native_time]
    change C.width*((1/2:ℝ)*(q.2:ℝ))=(C.width/2)*(q.2:ℝ)
    ring
  refine {
    width := C.width/2
    width_pos := half_pos C.width_pos
    width_le_half := by linarith [C.width_le_half]
    map := E
    continuous := hEc
    native_base := fun q => C.native_base (q.1,halfClock q.2)
    native_time := ht
    zero := by intro z; simpa [E] using C.zero z
    in_neighborhood := fun q => C.in_neighborhood (q.1,halfClock q.2)
    height := ?_
    recover_time := ?_
    mem_bottom := ?_
    not_top := fun q => C.not_top (q.1,halfClock q.2)
    closed_embedding := ?_ }
  · intro q
    rw [C.height]
    change R.bottom_function (h q.1)+C.width*((1/2:ℝ)*(q.2:ℝ))=
      R.bottom_function (h q.1)+(C.width/2)*(q.2:ℝ)
    ring
  · intro q
    rw [ht]
    apply (div_eq_iff (half_pos C.width_pos).ne').2
    ring
  · intro q
    exact (C.mem_bottom (q.1,halfClock q.2)).trans (halfClock_eq_zero_iff q.2)
  · intro hh
    apply hEc.isClosedEmbedding
    intro q r hqr
    apply Prod.ext
    · apply hh.injective
      exact (C.native_base (q.1,halfClock q.2)).symm.trans
        ((congrArg (fun w:CappedCylinder (U:Set P)=>w.val.1) hqr).trans
          (C.native_base (r.1,halfClock r.2)))
    · apply Subtype.ext
      have htime := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hqr
      rw [ht,ht] at htime
      exact mul_left_cancel₀ (half_pos C.width_pos).ne' htime

def halfTopCollar [CompactSpace K] {R : OriginalRealization U} {h : K→U}
    (C : TopCompactCollar R h) : TopCompactCollar R h := by
  let E := fun q : K×unitInterval => C.map (q.1,halfClock q.2)
  have hEc : Continuous E := C.continuous.comp
    (continuous_fst.prodMk (halfClock_continuous.comp continuous_snd))
  have ht (q : K×unitInterval) : ((E q).val.2:ℝ)=1-(C.width/2)*(q.2:ℝ) := by
    rw [C.native_time]
    change 1-C.width*((1/2:ℝ)*(q.2:ℝ))=1-(C.width/2)*(q.2:ℝ)
    ring
  refine {
    width := C.width/2
    width_pos := half_pos C.width_pos
    width_le_half := by linarith [C.width_le_half]
    map := E
    continuous := hEc
    native_base := fun q => C.native_base (q.1,halfClock q.2)
    native_time := ht
    zero := by intro z; simpa [E] using C.zero z
    in_neighborhood := fun q => C.in_neighborhood (q.1,halfClock q.2)
    height := ?_
    recover_time := ?_
    mem_top := ?_
    not_bottom := fun q => C.not_bottom (q.1,halfClock q.2)
    closed_embedding := ?_ }
  · intro q
    rw [C.height]
    change R.top_function (h q.1)+C.width*((1/2:ℝ)*(q.2:ℝ))=
      R.top_function (h q.1)+(C.width/2)*(q.2:ℝ)
    ring
  · intro q
    rw [ht]
    apply (div_eq_iff (half_pos C.width_pos).ne').2
    ring
  · intro q
    exact (C.mem_top (q.1,halfClock q.2)).trans (halfClock_eq_zero_iff q.2)
  · intro hh
    apply hEc.isClosedEmbedding
    intro q r hqr
    apply Prod.ext
    · apply hh.injective
      apply Subtype.ext
      exact (C.native_base (q.1,halfClock q.2)).symm.trans
        ((congrArg (fun w:CappedCylinder (U:Set P)=>w.val.1) hqr).trans
          (C.native_base (r.1,halfClock r.2)))
    · apply Subtype.ext
      have htime := congrArg (fun w:CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hqr
      rw [ht,ht] at htime
      have hm : (C.width/2)*(q.2:ℝ)=(C.width/2)*(r.2:ℝ) := by linarith
      exact mul_left_cancel₀ (half_pos C.width_pos).ne' hm

structure BottomNativeSmoothCollar (R : OriginalRealization U) (h : K→P) where
  collar : BottomCompactCollar R h
  width_lt_half : collar.width<1/2
  chart : PartialDiffeomorph endModel endModel (P×unitInterval) (CappedCylinder (U:Set P)) ∞
  native_coordinates : ∀q,(chart q).val.1=q.1 ∧
    ((chart q).val.2:ℝ)=2*collar.width*(q.2:ℝ)
  source_image : ∀q∈chart.source,chart q∈R.data.bottom_neighborhood
  whole_source : ∀q:K×unitInterval,(h q.1,halfClock q.2)∈chart.source
  restriction : ∀q:K×unitInterval,chart (h q.1,halfClock q.2)=collar.map q

structure TopNativeSmoothCollar (R : OriginalRealization U) (h : K→U) where
  collar : TopCompactCollar R h
  width_lt_half : collar.width<1/2
  chart : PartialDiffeomorph endModel endModel (U×unitInterval) (CappedCylinder (U:Set P)) ∞
  native_coordinates : ∀q,(chart q).val.1=q.1.val ∧
    ((chart q).val.2:ℝ)=1-2*collar.width*(q.2:ℝ)
  source_image : ∀q∈chart.source,chart q∈R.data.top_neighborhood
  whole_source : ∀q:K×unitInterval,(h q.1,halfClock q.2)∈chart.source
  restriction : ∀q:K×unitInterval,chart (h q.1,halfClock q.2)=collar.map q

/-- Original height on the WHOLE actual open source, in the native smooth
chart. This is stronger than height only on the compact restricted image. -/
theorem BottomNativeSmoothCollar.height_on_source {R : OriginalRealization U} {h : K→P}
    (C : BottomNativeSmoothCollar R h) (q : P×unitInterval) (hq : q∈C.chart.source) :
    R.function (C.chart q)=R.bottom_function q.1+2*C.collar.width*(q.2:ℝ) := by
  rw [R.data.bottom_form (C.source_image q hq)]
  dsimp only
  rw [(C.native_coordinates q).1,(C.native_coordinates q).2]

theorem TopNativeSmoothCollar.height_on_source {R : OriginalRealization U} {h : K→U}
    (C : TopNativeSmoothCollar R h) (q : U×unitInterval) (hq : q∈C.chart.source) :
    R.function (C.chart q)=R.top_function q.1+2*C.collar.width*(q.2:ℝ) := by
  classical
  rw [R.data.top_form (C.source_image q hq)]
  dsimp only
  rw [(C.native_coordinates q).1,(C.native_coordinates q).2]
  rw [dite_eq_left q.1.property]
  ring

theorem exists_original_bottom_native_smooth_collar [CompactSpace K]
    (R : OriginalRealization U) (h : K→P) (hc : Continuous h) :
    Nonempty (BottomNativeSmoothCollar R h) := by
  classical
  obtain ⟨C⟩ := exists_original_bottom_compact_collar R h hc
  obtain ⟨p,hp⟩ := R.cap_nonempty
  let u : U := ⟨p,hp⟩
  have hw1 : C.width<1 := by linarith [C.width_le_half]
  let A := bottomRawChart U u C.width C.width_pos hw1
  let D := halfBottomCollar C
  have hE (q : K×unitInterval) : A (h q.1,halfClock q.2)=D.map q := by
    symm
    apply C.map_unique (q.1,halfClock q.2)
    · exact (bottomRawChart_coordinates U u C.width C.width_pos hw1 _).1
    · exact (bottomRawChart_coordinates U u C.width C.width_pos hw1 _).2
  let A' := restrictNativeTarget A R.data.bottom_neighborhood R.data.bottom_open
  refine ⟨{
    collar := D
    width_lt_half := by change C.width/2<1/2; linarith [C.width_le_half]
    chart := A'
    native_coordinates := ?_
    source_image := ?_
    whole_source := ?_
    restriction := hE }⟩
  · intro q
    have hx := bottomRawChart_coordinates U u C.width C.width_pos hw1 q
    refine ⟨hx.1,?_⟩
    change ((bottomRawChart U u C.width C.width_pos hw1 q).val.2:ℝ)=
      2*(C.width/2)*(q.2:ℝ)
    rw [hx.2]
    ring
  · intro q hq
    exact ((restrictNativeTarget_source A R.data.bottom_neighborhood R.data.bottom_open q).mp hq).2
  · intro q
    apply (restrictNativeTarget_source A R.data.bottom_neighborhood R.data.bottom_open _).mpr
    refine ⟨(bottomRawChart_source U u C.width C.width_pos hw1 _).mpr ?_,?_⟩
    · change (1/2:ℝ)*(q.2:ℝ)<1
      nlinarith [q.2.property.2]
    · rw [hE]
      exact D.in_neighborhood q

theorem exists_original_top_native_smooth_collar [CompactSpace K]
    (R : OriginalRealization U) (h : K→U) (hc : Continuous h) :
    Nonempty (TopNativeSmoothCollar R h) := by
  classical
  obtain ⟨C⟩ := exists_original_top_compact_collar R h hc
  obtain ⟨p,hp⟩ := R.cap_nonempty
  let u : U := ⟨p,hp⟩
  have hw1 : C.width<1 := by linarith [C.width_le_half]
  let A := topRawChart U u C.width C.width_pos hw1
  let D := halfTopCollar C
  have hE (q : K×unitInterval) : A (h q.1,halfClock q.2)=D.map q := by
    symm
    apply C.map_unique (q.1,halfClock q.2)
    · exact (topRawChart_coordinates U u C.width C.width_pos hw1 _).1
    · exact (topRawChart_coordinates U u C.width C.width_pos hw1 _).2
  let A' := restrictNativeTarget A R.data.top_neighborhood R.data.top_open
  refine ⟨{
    collar := D
    width_lt_half := by change C.width/2<1/2; linarith [C.width_le_half]
    chart := A'
    native_coordinates := ?_
    source_image := ?_
    whole_source := ?_
    restriction := hE }⟩
  · intro q
    have hx := topRawChart_coordinates U u C.width C.width_pos hw1 q
    refine ⟨hx.1,?_⟩
    change ((topRawChart U u C.width C.width_pos hw1 q).val.2:ℝ)=
      1-2*(C.width/2)*(q.2:ℝ)
    rw [hx.2]
    ring
  · intro q hq
    exact ((restrictNativeTarget_source A R.data.top_neighborhood R.data.top_open q).mp hq).2
  · intro q
    apply (restrictNativeTarget_source A R.data.top_neighborhood R.data.top_open _).mpr
    refine ⟨(topRawChart_source U u C.width C.width_pos hw1 _).mpr ?_,?_⟩
    · change (1/2:ℝ)*(q.2:ℝ)<1
      nlinarith [q.2.property.2]
    · rw [hE]
      exact D.in_neighborhood q

end Poincare4D.NativeSmoothEndCollar
