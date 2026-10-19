import Poincare4D.BoundaryPeriodicLocalInverse
import Poincare4D.BoundaryPeriodicOutsideInverse

/-! Actual neighborhood injectivity of the periodic transverse family at
all points interior to either of its two parameter arcs. The circle quotient
chart and the previously constructed physical local inverses are used with
both transverse parameters retained. No local-injectivity hypothesis is added. -/

noncomputable section

namespace Poincare4D.BoundaryPeriodicInteriorInjectivity

open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

abbrev ArcSource := Ioo (0:ℝ) 1 × BoundaryPeriodicFamily.Transverse

def arcMap (p : ArcSource) : loopCircle × BoundaryPeriodicFamily.Transverse :=
  (((p.1:ℝ):loopCircle),p.2)

theorem isOpenEmbedding_arcMap : IsOpenEmbedding arcMap := by
  have h : IsOpenEmbedding (fun t : Ioo (0:ℝ) 1 => ((t:ℝ):loopCircle)) := by
    have hh := (AddCircle.openPartialHomeomorphCoe (1:ℝ) (0:ℝ)).isOpenEmbedding_restrict
    change IsOpenEmbedding (fun t : Ioo (0:ℝ) (0+1) => ((t:ℝ):loopCircle)) at hh
    let e : Ioo (0:ℝ) 1 ≃ₜ Ioo (0:ℝ) (0+1) := Homeomorph.setCongr (by norm_num)
    exact hh.comp e.isOpenEmbedding
  exact h.prodMap IsOpenEmbedding.id

theorem exists_open_inj_of_arc {X : Type*} [TopologicalSpace X]
    (F : loopCircle × BoundaryPeriodicFamily.Transverse → X)
    (U : Set ArcSource) (hU : IsOpen U) (p : ArcSource) (hp : p ∈ U)
    (hF : InjOn (F ∘ arcMap) U) :
    ∃ W, IsOpen W ∧ arcMap p ∈ W ∧ InjOn F W := by
  refine ⟨arcMap '' U,isOpenEmbedding_arcMap.isOpenMap _ hU,⟨p,hp,rfl⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
  exact congrArg arcMap (hF ha hb h)

theorem periodicFamily_first (negative : Bool) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) (ht : (t:ℝ) ≤ 1/2) :
    BoundaryPeriodicFamily.periodicFamily negative (((t:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.localFamily negative
        (⟨2*(t:ℝ),by constructor <;> linarith [t.2.1]⟩,q) := by
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply,dite_eq_left ht]
  rfl

theorem periodicFamily_second (negative : Bool) (t : I)
    (q : BoundaryPeriodicFamily.Transverse) (ht : 1/2 < (t:ℝ)) :
    BoundaryPeriodicFamily.periodicFamily negative (((t:ℝ):loopCircle),q) =
      BoundaryPeriodicFamily.outsideFamily negative
        (⟨2-2*(t:ℝ),by constructor <;> linarith [t.2.2]⟩,q) := by
  rw [BoundaryPeriodicFamily.periodicFamily_interval]
  simp only [ParametricCirclePasting.closedPath,Path.trans_apply,dite_eq_right (not_le.mpr ht)]
  change BoundaryPeriodicFamily.outsideFamily negative
      (unitInterval.symm ⟨2*(t:ℝ)-1,_⟩,q) = _
  congr 1
  apply Prod.ext
  · apply Subtype.ext
    change 1-(2*(t:ℝ)-1) = 2-2*(t:ℝ)
    ring
  · rfl

def localCoordinates (p : ArcSource) : BoundaryPeriodicLocal.Coordinates :=
  (2*(p.1:ℝ),(p.2.1:ℝ),p.2.2)

@[fun_prop] theorem continuous_localCoordinates : Continuous localCoordinates := by
  unfold localCoordinates
  fun_prop

def localDomain (negative : Bool) : Set ArcSource :=
  {p | (p.1:ℝ) < 1/2} ∩
    localCoordinates ⁻¹' BoundaryPeriodicLocalInverse.localDomain negative

theorem isOpen_localDomain (negative : Bool) : IsOpen (localDomain negative) :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    ((BoundaryPeriodicLocalInverse.isOpen_localDomain negative).preimage continuous_localCoordinates)

theorem injOn_localDomain (negative : Bool) : InjOn
    (BoundaryPeriodicFamily.periodicFamily negative ∘ arcMap) (localDomain negative) := by
  intro p hp q hq h
  have hpHalf : (p.1:ℝ) < 1/2 := hp.1
  have hqHalf : (q.1:ℝ) < 1/2 := hq.1
  let tp : I := ⟨2*(p.1:ℝ),by constructor <;> linarith [p.1.2.1,hpHalf]⟩
  let tq : I := ⟨2*(q.1:ℝ),by constructor <;> linarith [q.1.2.1,hqHalf]⟩
  have hep := periodicFamily_first negative ⟨p.1,⟨p.1.2.1.le,p.1.2.2.le⟩⟩ p.2 hp.1.le
  have heq := periodicFamily_first negative ⟨q.1,⟨q.1.2.1.le,q.1.2.2.le⟩⟩ q.2 hq.1.le
  have hm : BoundaryPeriodicFamily.localFamily negative (tp,p.2) =
      BoundaryPeriodicFamily.localFamily negative (tq,q.2) := hep.symm.trans (h.trans heq)
  have hmp := BoundaryPeriodicLocalInverse.localMap_eq_localFamily negative tp p.2 hp.2
  have hmq := BoundaryPeriodicLocalInverse.localMap_eq_localFamily negative tq q.2 hq.2
  have hc := congrArg Subtype.val
    ((BoundaryPeriodicLocalInverse.isOpenEmbedding_localMap negative).injective
      (hmp.trans (hm.trans hmq.symm)))
  apply Prod.ext
  · apply Subtype.ext
    have hh := congrArg Prod.fst hc
    change 2*(p.1:ℝ) = 2*(q.1:ℝ) at hh
    linarith
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : BoundaryPeriodicLocal.Coordinates => r.2.1) hc)
    · exact congrArg (fun r : BoundaryPeriodicLocal.Coordinates => r.2.2) hc

/-- A proved open injective neighborhood of every point of the first arc's
interior in the actual circle-times-transverse source. -/
theorem exists_open_inj_first (negative : Bool) {t : ℝ} (ht : t ∈ Ioo 0 (1/2:ℝ)) :
    ∃ W : Set (loopCircle × BoundaryPeriodicFamily.Transverse), IsOpen W ∧
      ((t:loopCircle),BoundaryPeriodicFamily.zeroTransverse) ∈ W ∧
      InjOn (BoundaryPeriodicFamily.periodicFamily negative) W := by
  let p : ArcSource := (⟨t,ht.1,by linarith [ht.2]⟩,BoundaryPeriodicFamily.zeroTransverse)
  apply exists_open_inj_of_arc (BoundaryPeriodicFamily.periodicFamily negative)
    (localDomain negative) (isOpen_localDomain negative) p ?_ (injOn_localDomain negative)
  exact ⟨ht.2,BoundaryPeriodicLocalInverse.core_mem_localDomain negative
    ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

def outsideCoordinates (p : ArcSource) : BoundaryPeriodicOutsideInverse.SpatialSource :=
  ((2-2*(p.1:ℝ),(p.2.1:ℝ)),p.2.2)

@[fun_prop] theorem continuous_outsideCoordinates : Continuous outsideCoordinates := by
  unfold outsideCoordinates
  fun_prop

theorem actualOutsideLocalMap_eq_family (negative : Bool) (a : ℝ) (ha : a ∈ Icc 0 1)
    (t : I) (q : BoundaryPeriodicFamily.Transverse)
    (h : (((t:ℝ),(q.1:ℝ)),q.2) ∈ BoundaryPeriodicOutsideInverse.outsideDomain negative a ha) :
    BoundaryPeriodicOutsideInverse.actualOutsideLocalMap negative a ha
      ⟨(((t:ℝ),(q.1:ℝ)),q.2),h⟩ = BoundaryPeriodicFamily.outsideFamily negative (t,q) := by
  apply Subtype.ext
  apply congrArg (outsideInclusion negative)
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change normalRadius • (Circle.exp (Real.pi/2+
      BoundaryPeriodicOutsideInverse.phaseOffset negative (((t:ℝ),(q.1:ℝ)),q.2)) : Plane) =
      normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative t q.1 q.2) : Plane)
    congr 3
    cases negative <;> dsimp [BoundaryPeriodicOutsideInverse.phaseOffset,
      BoundaryPeriodicOutsideInverse.phaseSign,BoundaryPeriodicFamily.normalAngle,
      BoundaryPeriodicLocal.epsilon] <;> ring

def outsideDomain (negative : Bool) (a : ℝ) (ha : a ∈ Icc 0 1) : Set ArcSource :=
  {p | 1/2 < (p.1:ℝ)} ∩
    outsideCoordinates ⁻¹' BoundaryPeriodicOutsideInverse.outsideDomain negative a ha

theorem isOpen_outsideDomain (negative : Bool) (a : ℝ) (ha : a ∈ Icc 0 1) :
    IsOpen (outsideDomain negative a ha) :=
  (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
    ((BoundaryPeriodicOutsideInverse.isOpen_outsideDomain negative a ha).preimage
      continuous_outsideCoordinates)

theorem injOn_outsideDomain (negative : Bool) (a : ℝ) (ha : a ∈ Icc 0 1) : InjOn
    (BoundaryPeriodicFamily.periodicFamily negative ∘ arcMap) (outsideDomain negative a ha) := by
  intro p hp q hq h
  have hpHalf : 1/2 < (p.1:ℝ) := hp.1
  have hqHalf : 1/2 < (q.1:ℝ) := hq.1
  let tp : I := ⟨2-2*(p.1:ℝ),by constructor <;> linarith [p.1.2.2,hpHalf]⟩
  let tq : I := ⟨2-2*(q.1:ℝ),by constructor <;> linarith [q.1.2.2,hqHalf]⟩
  have hep := periodicFamily_second negative ⟨p.1,⟨p.1.2.1.le,p.1.2.2.le⟩⟩ p.2 hp.1
  have heq := periodicFamily_second negative ⟨q.1,⟨q.1.2.1.le,q.1.2.2.le⟩⟩ q.2 hq.1
  have hm : BoundaryPeriodicFamily.outsideFamily negative (tp,p.2) =
      BoundaryPeriodicFamily.outsideFamily negative (tq,q.2) := hep.symm.trans (h.trans heq)
  have hmp := actualOutsideLocalMap_eq_family negative a ha tp p.2 hp.2
  have hmq := actualOutsideLocalMap_eq_family negative a ha tq q.2 hq.2
  have hc := congrArg Subtype.val
    ((BoundaryPeriodicOutsideInverse.isOpenEmbedding_actualOutsideLocalMap negative a ha).injective
      (hmp.trans (hm.trans hmq.symm)))
  apply Prod.ext
  · apply Subtype.ext
    have hh := congrArg (fun r : BoundaryPeriodicOutsideInverse.SpatialSource => r.1.1) hc
    change 2-2*(p.1:ℝ) = 2-2*(q.1:ℝ) at hh
    linarith
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : BoundaryPeriodicOutsideInverse.SpatialSource => r.1.2) hc)
    · exact congrArg (fun r : BoundaryPeriodicOutsideInverse.SpatialSource => r.2) hc

/-- A proved open injective neighborhood of every point of the second arc's
interior. Its actual parameter is reversed, as dictated by path concatenation. -/
theorem exists_open_inj_second (negative : Bool) {t : ℝ} (ht : t ∈ Ioo (1/2:ℝ) 1) :
    ∃ W : Set (loopCircle × BoundaryPeriodicFamily.Transverse), IsOpen W ∧
      ((t:loopCircle),BoundaryPeriodicFamily.zeroTransverse) ∈ W ∧
      InjOn (BoundaryPeriodicFamily.periodicFamily negative) W := by
  let a : ℝ := 2-2*t
  have ha : a ∈ Ioo 0 1 := by dsimp [a]; constructor <;> linarith [ht.1,ht.2]
  let p : ArcSource := (⟨t,by linarith [ht.1],ht.2⟩,BoundaryPeriodicFamily.zeroTransverse)
  apply exists_open_inj_of_arc (BoundaryPeriodicFamily.periodicFamily negative)
    (outsideDomain negative a ⟨ha.1.le,ha.2.le⟩)
    (isOpen_outsideDomain negative a _) p ?_ (injOn_outsideDomain negative a _)
  exact ⟨ht.1,BoundaryPeriodicOutsideInverse.center_mem_outsideDomain negative a ha⟩

/-- The two subtype interval coordinates are actual open real coordinates. -/
def flatten (p : ArcSource) : BoundaryPeriodicLocal.Coordinates :=
  ((p.1:ℝ),(p.2.1:ℝ),p.2.2)

theorem isOpenEmbedding_flatten : IsOpenEmbedding flatten :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap
    ((isOpen_Ioo.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id)

theorem isOpenEmbedding_localCoordinates : IsOpenEmbedding localCoordinates :=
  (((Homeomorph.mulLeft₀ (2:ℝ) (by norm_num)).prodCongr
    (Homeomorph.refl (ℝ × ℝ))).isOpenEmbedding).comp isOpenEmbedding_flatten

theorem isOpenEmbedding_outsideCoordinates : IsOpenEmbedding outsideCoordinates := by
  let h : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (-2:ℝ) (by norm_num)).trans (Homeomorph.addRight 2)
  have he := ((Homeomorph.prodAssoc ℝ ℝ ℝ).symm.isOpenEmbedding).comp
    (((h.prodCongr (Homeomorph.refl (ℝ × ℝ))).isOpenEmbedding).comp isOpenEmbedding_flatten)
  convert he using 1
  funext p
  apply Prod.ext
  · apply Prod.ext
    · change 2-2*(p.1:ℝ) = (-2)*(p.1:ℝ)+2
      ring
    · rfl
  · rfl

/-- Transport an actual inverse on an arc-coordinate open set through the
actual circle quotient chart. -/
theorem exists_open_embedding_of_arc {X : Type*} [TopologicalSpace X]
    (F : loopCircle × BoundaryPeriodicFamily.Transverse → X)
    (U : Set ArcSource) (hU : IsOpen U) (p : ArcSource) (hp : p ∈ U)
    (hF : IsOpenEmbedding (U.domRestrict (F ∘ arcMap))) :
    ∃ W, IsOpen W ∧ arcMap p ∈ W ∧ IsOpenEmbedding (W.domRestrict F) := by
  have hQ := isOpenEmbedding_arcMap.comp hU.isOpenEmbedding_subtypeVal
  let Q : U → loopCircle × BoundaryPeriodicFamily.Transverse := fun x => arcMap x
  let e : U ≃ₜ range Q := hQ.toIsEmbedding.toHomeomorph
  refine ⟨range Q,hQ.isOpen_range,⟨⟨p,hp⟩,rfl⟩,?_⟩
  convert hF.comp e.symm.isOpenEmbedding using 1
  funext x
  change F x = F (Q (e.symm x))
  exact congrArg (fun y : range Q => F y) (e.apply_symm_apply x).symm

theorem isOpenEmbedding_local_restriction (negative : Bool) :
    IsOpenEmbedding ((localDomain negative).domRestrict
      (BoundaryPeriodicFamily.periodicFamily negative ∘ arcMap)) := by
  let c : localDomain negative → BoundaryPeriodicLocalInverse.localDomain negative :=
    fun p => ⟨localCoordinates p,p.2.2⟩
  have hc : IsOpenEmbedding c := .of_comp _
    (BoundaryPeriodicLocalInverse.isOpen_localDomain negative).isOpenEmbedding_subtypeVal
    (isOpenEmbedding_localCoordinates.comp (isOpen_localDomain negative).isOpenEmbedding_subtypeVal)
  convert (BoundaryPeriodicLocalInverse.isOpenEmbedding_localMap negative).comp hc using 1
  funext p
  let t : I := ⟨2*(p.1.1:ℝ),by
    have ht : (p.1.1:ℝ) < 1/2 := p.2.1
    constructor <;> linarith [p.1.1.2.1]⟩
  have he := periodicFamily_first negative ⟨p.1.1,⟨p.1.1.2.1.le,p.1.1.2.2.le⟩⟩ p.1.2
    (show (p.1.1:ℝ) ≤ 1/2 from p.2.1.le)
  exact he.trans (BoundaryPeriodicLocalInverse.localMap_eq_localFamily negative t p.1.2 p.2.2).symm

theorem isOpenEmbedding_outside_restriction (negative : Bool) (a : ℝ) (ha : a ∈ Icc 0 1) :
    IsOpenEmbedding ((outsideDomain negative a ha).domRestrict
      (BoundaryPeriodicFamily.periodicFamily negative ∘ arcMap)) := by
  let c : outsideDomain negative a ha → BoundaryPeriodicOutsideInverse.outsideDomain negative a ha :=
    fun p => ⟨outsideCoordinates p,p.2.2⟩
  have hc : IsOpenEmbedding c := .of_comp _
    (BoundaryPeriodicOutsideInverse.isOpen_outsideDomain negative a ha).isOpenEmbedding_subtypeVal
    (isOpenEmbedding_outsideCoordinates.comp
      (isOpen_outsideDomain negative a ha).isOpenEmbedding_subtypeVal)
  convert (BoundaryPeriodicOutsideInverse.isOpenEmbedding_actualOutsideLocalMap negative a ha).comp hc using 1
  funext p
  let t : I := ⟨2-2*(p.1.1:ℝ),by
    have ht : 1/2 < (p.1.1:ℝ) := p.2.1
    constructor <;> linarith [p.1.1.2.2]⟩
  have he := periodicFamily_second negative ⟨p.1.1,⟨p.1.1.2.1.le,p.1.1.2.2.le⟩⟩ p.1.2 p.2.1
  exact he.trans (actualOutsideLocalMap_eq_family negative a ha t p.1.2 p.2.2).symm

/-- An actual open inverse neighborhood on the first circle arc. -/
theorem exists_open_embedding_first (negative : Bool) {t : ℝ} (ht : t ∈ Ioo 0 (1/2:ℝ)) :
    ∃ W : Set (loopCircle × BoundaryPeriodicFamily.Transverse), IsOpen W ∧
      ((t:loopCircle),BoundaryPeriodicFamily.zeroTransverse) ∈ W ∧
      IsOpenEmbedding (W.domRestrict (BoundaryPeriodicFamily.periodicFamily negative)) := by
  let p : ArcSource := (⟨t,ht.1,by linarith [ht.2]⟩,BoundaryPeriodicFamily.zeroTransverse)
  apply exists_open_embedding_of_arc (BoundaryPeriodicFamily.periodicFamily negative)
    (localDomain negative) (isOpen_localDomain negative) p ?_ (isOpenEmbedding_local_restriction negative)
  exact ⟨ht.2,BoundaryPeriodicLocalInverse.core_mem_localDomain negative
    ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩

/-- An actual open inverse neighborhood on the reversed outside circle arc. -/
theorem exists_open_embedding_second (negative : Bool) {t : ℝ} (ht : t ∈ Ioo (1/2:ℝ) 1) :
    ∃ W : Set (loopCircle × BoundaryPeriodicFamily.Transverse), IsOpen W ∧
      ((t:loopCircle),BoundaryPeriodicFamily.zeroTransverse) ∈ W ∧
      IsOpenEmbedding (W.domRestrict (BoundaryPeriodicFamily.periodicFamily negative)) := by
  let a : ℝ := 2-2*t
  have ha : a ∈ Ioo 0 1 := by dsimp [a]; constructor <;> linarith [ht.1,ht.2]
  let p : ArcSource := (⟨t,by linarith [ht.1],ht.2⟩,BoundaryPeriodicFamily.zeroTransverse)
  apply exists_open_embedding_of_arc (BoundaryPeriodicFamily.periodicFamily negative)
    (outsideDomain negative a ⟨ha.1.le,ha.2.le⟩)
    (isOpen_outsideDomain negative a _) p ?_ (isOpenEmbedding_outside_restriction negative a _)
  exact ⟨ht.1,BoundaryPeriodicOutsideInverse.center_mem_outsideDomain negative a ha⟩

end Poincare4D.BoundaryPeriodicInteriorInjectivity
