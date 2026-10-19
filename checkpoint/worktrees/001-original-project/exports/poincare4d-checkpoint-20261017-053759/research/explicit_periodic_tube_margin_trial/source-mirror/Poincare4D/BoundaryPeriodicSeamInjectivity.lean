import Poincare4D.BoundaryPeriodicSeamSource
import Poincare4D.BoundaryPeriodicInteriorInjectivity
import Poincare4D.BoundaryPeriodicPortInverse

/-! Actual open inverse neighborhoods at the two seams of the full periodic
family. Both full transverse port formulas are identified with the actual
family, then the actual source and target open embeddings are composed. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicSeamInjectivity

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs BoundaryPeriodicSeamSource

theorem periodicFamily_local_time (negative : Bool) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative ((((t:ℝ)/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.localFamily negative (t,q) := by
  let a : I := ⟨(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
  have ha : (a:ℝ) ≤ 1/2 := by dsimp [a]; linarith [t.2.2]
  have he := BoundaryPeriodicInteriorInjectivity.periodicFamily_first negative a q ha
  exact he.trans (by congr 1; apply Prod.ext; apply Subtype.ext; change 2*((t:ℝ)/2) = (t:ℝ); ring; rfl)

theorem periodicFamily_outside_time (negative : Bool) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) :
    BoundaryPeriodicFamily.periodicFamily negative (((1-(t:ℝ)/2:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.outsideFamily negative (t,q) := by
  by_cases ht : t = 1
  · subst t
    have he := periodicFamily_local_time negative 1 q
    norm_num only [Set.Icc.coe_one,one_div] at he ⊢
    convert he.trans (BoundaryPeriodicFamily.faces_one negative q) using 1
  · let a : I := ⟨1-(t:ℝ)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
    have htlt : (t:ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    have ha : 1/2 < (a:ℝ) := by dsimp [a]; linarith
    have he := BoundaryPeriodicInteriorInjectivity.periodicFamily_second negative a q ha
    exact he.trans (by congr 1; apply Prod.ext; apply Subtype.ext; change 2-2*(1-(t:ℝ)/2) = (t:ℝ); ring; rfl)

theorem half_gap_lt_length (negative : Bool) : BoundaryPeriodicLocal.gap/2 < length negative := by
  cases negative <;> dsimp [length,BoundaryPeriodicLocal.leftParameter,
    BoundaryPeriodicLocal.rightParameter] <;> linarith [BoundaryPeriodicLocal.gap_pos,Real.pi_pos]

theorem localTime_mem (negative side : Bool) {τ : ℝ}
    (hτ : -(BoundaryPeriodicLocal.gap/2) ≤ 3*portRadius*τ) (hτ0 : τ ≤ 0) :
    localTime negative side τ ∈ Icc 0 1 := by
  have hp := length_pos negative
  have hn : 0 ≤ -3*portRadius*τ := by
    have hR : 0 < portRadius := by norm_num [portRadius]
    nlinarith
  have hh : -3*portRadius*τ ≤ length negative := by
    calc
      -3*portRadius*τ = -(3*portRadius*τ) := by ring
      _ ≤ BoundaryPeriodicLocal.gap/2 := by simpa only [neg_neg] using neg_le_neg hτ
      _ ≤ length negative := (half_gap_lt_length negative).le
  have hd : (-3*portRadius*τ)/length negative ∈ Icc 0 1 :=
    ⟨div_nonneg hn hp.le,(div_le_one hp).mpr hh⟩
  cases side
  · exact hd
  · change 0 ≤ 1+3*portRadius*τ/length negative ∧ 1+3*portRadius*τ/length negative ≤ 1
    have he : -3*portRadius*τ/length negative = -(3*portRadius*τ/length negative) := by ring
    rw [he] at hd
    constructor <;> linarith [hd.1,hd.2]

theorem longitudinal_localTime (negative side : Bool) (τ : ℝ)
    (ht : localTime negative side τ ∈ Icc 0 1) :
    BoundaryPeriodicLocal.longitudinal negative ⟨localTime negative side τ,ht⟩ =
      BoundaryPeriodicPortInverse.localLongitudinal negative side τ := by
  have hn := (length_pos negative).ne'
  cases side <;> dsimp [BoundaryPeriodicLocal.longitudinal,AffineMap.lineMap_apply_ring',
    localTime,BoundaryPeriodicPortInverse.localLongitudinal]
  all_goals change _ = _
  all_goals dsimp [length] at hn ⊢; field_simp; ring

def patchDomain (negative side : Bool) : Set Spatial :=
  (sourceDomain negative side ∩ BoundaryPeriodicPortInverse.portDomain negative side) ∩
    {p | -(BoundaryPeriodicLocal.gap/2) < 3*portRadius*p.1.1 ∧ p.1.1 < 1}

theorem isOpen_patchDomain (negative side : Bool) : IsOpen (patchDomain negative side) :=
  ((isOpen_sourceDomain negative side).inter
    (BoundaryPeriodicPortInverse.isOpen_portDomain negative side)).inter
    ((isOpen_lt continuous_const (show Continuous (fun p : Spatial => 3*portRadius*p.1.1) by fun_prop)).inter
      (isOpen_lt (show Continuous (fun p : Spatial => p.1.1) by fun_prop) continuous_const))

theorem zero_mem_patchDomain (negative side : Bool) : ((0,0),0) ∈ patchDomain negative side :=
  ⟨⟨zero_mem_sourceDomain negative side,BoundaryPeriodicPortInverse.center_mem_portDomain negative side⟩,
    by constructor <;> dsimp <;> linarith [BoundaryPeriodicLocal.gap_pos]⟩

def sourceInclusion (negative side : Bool) (p : patchDomain negative side) : sourceDomain negative side :=
  ⟨p,p.2.1.1⟩

theorem isOpenEmbedding_sourceInclusion (negative side : Bool) :
    IsOpenEmbedding (sourceInclusion negative side) := .of_comp _
  (isOpen_sourceDomain negative side).isOpenEmbedding_subtypeVal
  (isOpen_patchDomain negative side).isOpenEmbedding_subtypeVal

def sourcePatch (negative side : Bool) : patchDomain negative side →
    loopCircle × BoundaryPeriodicFamily.Transverse :=
  sourceMap negative side ∘ sourceInclusion negative side

theorem isOpenEmbedding_sourcePatch (negative side : Bool) : IsOpenEmbedding (sourcePatch negative side) :=
  (isOpenEmbedding_sourceMap negative side).comp (isOpenEmbedding_sourceInclusion negative side)

def targetInclusion (negative side : Bool) (p : patchDomain negative side) :
    BoundaryPeriodicPortInverse.portDomain negative side := ⟨p,p.2.1.2⟩

theorem isOpenEmbedding_targetInclusion (negative side : Bool) :
    IsOpenEmbedding (targetInclusion negative side) := .of_comp _
  (BoundaryPeriodicPortInverse.isOpen_portDomain negative side).isOpenEmbedding_subtypeVal
  (isOpen_patchDomain negative side).isOpenEmbedding_subtypeVal

def transverse (negative side : Bool) (p : patchDomain negative side) : BoundaryPeriodicFamily.Transverse :=
  (⟨p.1.1.2,p.2.1.1.2⟩,p.1.2)

/-- Equality on every point of an actual open three-dimensional patch,
including all transverse values rather than only the core. -/
theorem periodicFamily_sourcePatch (negative side : Bool) (p : patchDomain negative side) :
    BoundaryPeriodicFamily.periodicFamily negative (sourcePatch negative side p) =
      BoundaryPeriodicPortInverse.actualPortLocalMap negative side (targetInclusion negative side p) := by
  let τ := p.1.1.1
  let q := transverse negative side p
  have hs : sourcePatch negative side p = (((seamLift negative side τ:ℝ):loopCircle),q) := rfl
  rw [hs]
  by_cases hτ : τ ≤ 0
  · have ht := localTime_mem negative side p.2.2.1.le hτ
    rw [seamLift_low_eq_localTime negative side hτ]
    rw [periodicFamily_local_time negative ⟨localTime negative side τ,ht⟩ q]
    exact (BoundaryPeriodicPortInverse.actualPortLocalMap_eq_localFamily negative side τ q
      ⟨localTime negative side τ,ht⟩ p.2.2.1.le hτ
      (longitudinal_localTime negative side τ ht) p.2.1.2).symm
  · have hτ0 : 0 ≤ τ := (lt_of_not_ge hτ).le
    have ht : BoundaryPeriodicPortInverse.timeSide side τ ∈ Icc 0 1 := by
      have hup : τ < 1 := p.2.2.2
      cases side <;> dsimp [BoundaryPeriodicPortInverse.timeSide] <;>
        constructor <;> linarith
    have he : ((seamLift negative side τ:ℝ):loopCircle) =
        ((1-BoundaryPeriodicPortInverse.timeSide side τ/2:ℝ):loopCircle) := by
      cases side
      · exact seamLift_high_left negative hτ0
      · exact congrArg (fun x : ℝ => (x:loopCircle)) (seamLift_high_right negative hτ0)
    rw [he,periodicFamily_outside_time negative
      ⟨BoundaryPeriodicPortInverse.timeSide side τ,ht⟩ q]
    exact (BoundaryPeriodicPortInverse.actualPortLocalMap_eq_outsideFamily negative side τ q
      hτ0 ht p.2.1.2).symm

theorem isOpenEmbedding_periodicFamily_sourcePatch (negative side : Bool) : IsOpenEmbedding
    (BoundaryPeriodicFamily.periodicFamily negative ∘ sourcePatch negative side) := by
  convert (BoundaryPeriodicPortInverse.isOpenEmbedding_actualPortLocalMap negative side).comp
    (isOpenEmbedding_targetInclusion negative side) using 1
  exact funext (periodicFamily_sourcePatch negative side)

/-- Transfer an actual open inverse along an openly embedded source chart. -/
theorem isOpenEmbedding_on_range {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] (F : B → Y) (Q : A → B) (hQ : IsOpenEmbedding Q)
    (hF : IsOpenEmbedding (F ∘ Q)) : IsOpenEmbedding ((range Q).domRestrict F) := by
  let e : A ≃ₜ range Q := hQ.toIsEmbedding.toHomeomorph
  convert hF.comp e.symm.isOpenEmbedding using 1
  funext x
  change F x = F (Q (e.symm x))
  exact congrArg (fun y : range Q => F y) (e.apply_symm_apply x).symm

/-- A genuine open inverse neighborhood for the actual periodic family at
either seam, obtained from the proved source and target maps. -/
theorem exists_open_embedding_seam (negative side : Bool) :
    ∃ W : Set (loopCircle × BoundaryPeriodicFamily.Transverse), IsOpen W ∧
      (((centerTime side:ℝ):loopCircle),BoundaryPeriodicFamily.zeroTransverse) ∈ W ∧
      IsOpenEmbedding (W.domRestrict (BoundaryPeriodicFamily.periodicFamily negative)) := by
  let Q := sourcePatch negative side
  have hQ := isOpenEmbedding_sourcePatch negative side
  refine ⟨range Q,hQ.isOpen_range,?_,?_⟩
  · exact ⟨⟨((0,0),0),zero_mem_patchDomain negative side⟩,sourceMap_center negative side⟩
  · exact isOpenEmbedding_on_range (BoundaryPeriodicFamily.periodicFamily negative) Q hQ
      (isOpenEmbedding_periodicFamily_sourcePatch negative side)

end Poincare4D.BoundaryPeriodicSeamInjectivity
