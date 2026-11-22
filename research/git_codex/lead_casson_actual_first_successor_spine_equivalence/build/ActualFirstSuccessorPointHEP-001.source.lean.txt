import ActualFirstSuccessorHEP

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph
open FiniteKinkFundamentalGroup

private def slip (c t x : ℝ) : ℝ :=
  let r := min (t / 4) (max 0 (1 / 2 - |x-c|))
  x - min (max 0 (x-c)) r + min (max 0 (c-x)) r

private theorem slip_zero (c x : ℝ) : slip c 0 x = x := by
  simp [slip]

private theorem slip_far {c t x : ℝ} (ht : 0 ≤ t) (h : 1/2 ≤ |x-c|) : slip c t x = x := by
  have hmax : max 0 (1/2-|x-c|) = 0 := max_eq_left (by linarith)
  rw [slip,hmax,min_eq_right (by linarith : (0:ℝ) ≤ t/4)]
  rw [min_eq_right (le_max_left _ _),min_eq_right (le_max_left _ _)]
  ring

private theorem slip_between {c t x : ℝ} (ht : 0 ≤ t) :
    min c x ≤ slip c t x ∧ slip c t x ≤ max c x := by
  let r := min (t / 4) (max 0 (1 / 2 - |x-c|))
  have hr : 0 ≤ r := le_min (by linarith) (le_max_left _ _)
  change min c x ≤ x - min (max 0 (x-c)) r + min (max 0 (c-x)) r ∧
    x - min (max 0 (x-c)) r + min (max 0 (c-x)) r ≤ max c x
  rcases le_total c x with h | h
  · simp only [min_eq_left h,max_eq_right h,max_eq_right (sub_nonneg.mpr h),
      max_eq_left (sub_nonpos.mpr h),min_eq_left hr,add_zero]
    constructor
    · linarith [min_le_left (x-c) r]
    · linarith [le_min (sub_nonneg.mpr h) hr]
  · simp only [min_eq_right h,max_eq_left h,max_eq_right (sub_nonneg.mpr h),
      max_eq_left (sub_nonpos.mpr h),min_eq_left hr,sub_zero]
    constructor
    · linarith [le_min (sub_nonneg.mpr h) hr]
    · linarith [min_le_left (c-x) r]

private theorem slip_at_tip {c x : ℝ} (t : I) (h : |x-c| ≤ (t:ℝ)/4) : slip c t x = c := by
  have hr : |x-c| ≤ min ((t:ℝ)/4) (max 0 (1/2-|x-c|)) := by
    refine le_min h ((?_ : |x-c| ≤ 1/2-|x-c|).trans (le_max_right _ _))
    linarith [t.2.2]
  have hr₀ := (abs_nonneg (x-c)).trans hr
  rcases le_total c x with hx | hx
  · dsimp only [slip]
    rw [max_eq_right (sub_nonneg.mpr hx),max_eq_left (sub_nonpos.mpr hx),
      min_eq_left hr₀, min_eq_left (by calc x-c = |x-c| := (abs_of_nonneg (sub_nonneg.mpr hx)).symm
                                     _ ≤ _ := hr)]
    ring
  · dsimp only [slip]
    rw [max_eq_left (sub_nonpos.mpr hx),max_eq_right (sub_nonneg.mpr hx),
      min_eq_left hr₀, min_eq_left (by calc c-x = |x-c| := by rw [abs_of_nonpos (sub_nonpos.mpr hx)]; ring
                                     _ ≤ _ := hr)]
    ring

section Mark
variable {n : ℕ} (c : AxisInterval n)
variable {Y : Type} [TopologicalSpace Y]
  (f : C(PinchedInterval n,Y)) (H : C(I,Y)) (hH : H 0 = f (quotientMap n c))

private def slipAxis (p : I × AxisInterval n) : AxisInterval n :=
  ⟨slip c p.1 p.2, by
    have h := slip_between (c := (c:ℝ)) (x := (p.2:ℝ)) p.1.2.1
    exact ⟨(le_min c.2.1 p.2.2.1).trans h.1,h.2.trans (max_le c.2.2 p.2.2.2)⟩⟩

private def cutPieces : Bool → Set (I × AxisInterval n)
  | false => {p | (p.1:ℝ)/4 ≤ |(p.2:ℝ)-c|}
  | true => {p | |(p.2:ℝ)-c| ≤ (p.1:ℝ)/4}

private def cutMaps : ∀ b : Bool, C(cutPieces c b,Y)
  | false => f.comp ((quotientMap n).comp ⟨fun p => slipAxis c p.val, by
      apply Continuous.subtype_mk
      unfold slip
      fun_prop⟩)
  | true => H.comp ⟨fun p =>
      ⟨(p.val.1:ℝ) - 4*|(p.val.2:ℝ)-c|,by
        have hp := p.property
        change |(p.val.2:ℝ)-c| ≤ (p.val.1:ℝ)/4 at hp
        exact ⟨by linarith,by linarith [abs_nonneg ((p.val.2:ℝ)-c),p.val.1.2.2]⟩⟩,by
        apply Continuous.subtype_mk
        fun_prop⟩

include hH in
private theorem cutMaps_overlap (p : I × AxisInterval n)
    (h : p ∈ cutPieces c false) (h' : p ∈ cutPieces c true) :
    cutMaps c f H false ⟨p,h⟩ = cutMaps c f H true ⟨p,h'⟩ := by
  change (p.1:ℝ)/4 ≤ |(p.2:ℝ)-c| at h
  change |(p.2:ℝ)-c| ≤ (p.1:ℝ)/4 at h'
  have hs : slipAxis c p = c := Subtype.ext (slip_at_tip p.1 h')
  have hu : (⟨(p.1:ℝ) - 4*|(p.2:ℝ)-c|,by
      constructor <;> linarith [p.1.2.2,abs_nonneg ((p.2:ℝ)-c)]⟩ : I) = 0 := by
    apply Subtype.ext
    change (p.1:ℝ)-4*|(p.2:ℝ)-c| = 0
    linarith
  change f (quotientMap n (slipAxis c p)) = H
    (⟨(p.1:ℝ) - 4*|(p.2:ℝ)-c|,by
      constructor <;> linarith [p.1.2.2,abs_nonneg ((p.2:ℝ)-c)]⟩ : I)
  rw [hs,hu,hH]

private def pointPrismRaw : C(I × AxisInterval n,Y) :=
  ContinuousMap.liftClosedCover (cutPieces c) (cutMaps c f H)
    (fun i j p hi hj => by
      cases i <;> cases j
      · rfl
      · exact cutMaps_overlap c f H hH p hi hj
      · exact (cutMaps_overlap c f H hH p hj hi).symm
      · rfl)
    (by
      apply eq_univ_of_forall
      intro p
      rcases le_total ((p.1:ℝ)/4) |(p.2:ℝ)-c| with h | h
      · exact mem_iUnion.mpr ⟨false,h⟩
      · exact mem_iUnion.mpr ⟨true,h⟩)
    (by intro i; cases i <;> exact isClosed_le (by fun_prop) (by fun_prop))
    (locallyFinite_of_finite _)

private theorem pointPrismRaw_far (t : I) (x : AxisInterval n)
    (h : 1/2 ≤ |(x:ℝ)-c|) :
    pointPrismRaw c f H hH (t,x) = f (quotientMap n x) := by
  have hd : (t:ℝ)/4 ≤ |(x:ℝ)-c| := by linarith [t.2.2]
  have he : pointPrismRaw c f H hH (t,x) = f (quotientMap n (slipAxis c (t,x))) :=
    ContinuousMap.liftClosedCover_coe (i := false) (⟨(t,x),hd⟩ : cutPieces c false)
  rw [he, show slipAxis c (t,x) = x from Subtype.ext (slip_far t.2.1 h)]

private def pointPrism (far : ∀ (k : Fin n) b, 1/2 ≤ |(centerParameter (k,b):ℝ)-c|) :
    C(I × PinchedInterval n,Y) :=
  ⟨fun p => Quotient.lift (fun s => pointPrismRaw c f H hH (p.1,s)) (by
    intro s t h
    rcases h with rfl | ⟨k,b,rfl,rfl⟩
    · rfl
    · rw [pointPrismRaw_far c f H hH _ _ (far _ _),pointPrismRaw_far c f H hH _ _ (far _ _)]
      exact congrArg f (Quotient.sound (Or.inr ⟨k,b,rfl,rfl⟩))) p.2,
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (pointPrismRaw c f H hH).continuous⟩

private theorem pointPrism_zero (far) (x : PinchedInterval n) :
    pointPrism c f H hH far (0,x) = f x := by
  induction x using Quotient.inductionOn with
  | _ s =>
    change pointPrismRaw c f H hH (0,s) = f (quotientMap n s)
    have hh : (0,s) ∈ cutPieces c false := by
      change (0:ℝ)/4 ≤ |(s:ℝ)-c|
      simp
    have he : pointPrismRaw c f H hH (0,s) = f (quotientMap n (slipAxis c (0,s))) :=
      ContinuousMap.liftClosedCover_coe (i := false) (⟨(0,s),hh⟩ : cutPieces c false)
    rw [he,show slipAxis c (0,s) = s from Subtype.ext (slip_zero _ _)]

private theorem pointPrism_mark (far) (t : I) :
    pointPrism c f H hH far (t,quotientMap n c) = H t := by
  change pointPrismRaw c f H hH (t,c) = H t
  have hh : (t,c) ∈ cutPieces c true := by
    change |(c:ℝ)-(c:ℝ)| ≤ (t:ℝ)/4
    simp [div_nonneg t.2.1]
  have he : pointPrismRaw c f H hH (t,c) = cutMaps c f H true ⟨(t,c),hh⟩ :=
    ContinuousMap.liftClosedCover_coe (i := true) (⟨(t,c),hh⟩ : cutPieces c true)
  have he' : pointPrismRaw c f H hH (t,c) =
      H (⟨(t:ℝ)-4*|(c:ℝ)-(c:ℝ)|,by simpa only [sub_self, abs_zero, mul_zero, sub_zero] using t.2⟩ : I) := he
  rw [he']
  exact congrArg H (Subtype.ext (by simp))

end Mark

variable (T : LevelTree) (v : Vertex T 6)

private theorem familyGraphTipHEP
    (a : ∀ w : BranchVertex T v 1, AxisInterval (FirstCount T v w))
    (far : ∀ w (k : Fin (FirstCount T v w)) b, 1/2 ≤ |(centerParameter (k,b):ℝ)-a w|)
    (mark : C(BranchVertex T v 1,FirstGraphFamily T v))
    (hm : ∀ w, mark w = ⟨w,quotientMap _ (a w)⟩) :
    GraphTipHEP mark := by
  intro Y _ g H hz
  let g' (w : BranchVertex T v 1) : C(PinchedInterval (FirstCount T v w),Y) :=
    g.comp (ContinuousMap.sigmaMk (X := fun w : BranchVertex T v 1 => PinchedInterval (FirstCount T v w)) w)
  let h' (w : BranchVertex T v 1) : C(I,Y) :=
    H.comp ⟨fun t => (t,w),continuous_id.prodMk continuous_const⟩
  have h₀ (w : BranchVertex T v 1) : h' w 0 = g' w (quotientMap _ (a w)) :=
    (hz w).trans (congrArg g (hm w))
  let E' (w : BranchVertex T v 1) : C(I × PinchedInterval (FirstCount T v w),Y) :=
    pointPrism (a w) (g' w) (h' w) (h₀ w) (far w)
  let e : I × FirstGraphFamily T v ≃ₜ
      Σ w : BranchVertex T v 1, PinchedInterval (FirstCount T v w) × I :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  let E : C(I × FirstGraphFamily T v,Y) :=
    ⟨fun p => E' p.2.1 (p.1,p.2.2), by
      change Continuous ((fun x : (Σ w : BranchVertex T v 1,PinchedInterval (FirstCount T v w) × I) =>
        E' x.1 (x.2.2,x.2.1)) ∘ e)
      exact (continuous_sigma fun w => (E' w).continuous.comp continuous_swap).comp e.continuous⟩
  refine ⟨E,?_,?_⟩
  · rintro ⟨w,x⟩
    exact pointPrism_zero (a w) (g' w) (h' w) (h₀ w) (far w) x
  · intro t w
    rw [hm]
    exact pointPrism_mark (a w) (g' w) (h' w) (h₀ w) (far w) t

private def positiveAxis (n : ℕ) : AxisInterval n :=
  ⟨FiniteKinkPorts.outerRadius n,neg_le_self (FiniteKinkPorts.outerRadius_pos n).le,le_rfl⟩

private theorem positiveAxis_graph {n : ℕ} (sgn : Fin n → Bool) :
    axisGraphEndpoint sgn = quotientMap n (positiveAxis n) := by
  apply (intervalQuotientHomeomorph sgn).injective
  change (intervalQuotientHomeomorph sgn)
    ((intervalQuotientHomeomorph sgn).symm ⟨graphMap sgn (positiveAxis n),mem_range_self _⟩) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem firstAxisTipHEP : GraphTipHEP (innerGraphTip T v) := by
  refine familyGraphTipHEP T v (fun w => positiveAxis (FirstCount T v w)) ?_ (innerGraphTip T v) ?_
  · intro w k b
    rw [centerParameter_value]
    have hk : (k : ℝ) ≤ (FirstCount T v w : ℝ) := by exact_mod_cast k.isLt.le
    have h : FiniteKinkPorts.centerReal (k,b) - (positiveAxis (FirstCount T v w):ℝ) ≤ -(1/2:ℝ) := by
      change FiniteKinkPorts.centerReal (k,b) - FiniteKinkPorts.outerRadius _ ≤ _
      cases b <;> simp [FiniteKinkPorts.centerReal,FiniteKinkPorts.outerRadius] <;> linarith
    rw [abs_of_nonpos (h.trans (by norm_num))]
    linarith
  · intro w
    exact congrArg (fun x : PinchedInterval (FirstCount T v w) => (⟨w,x⟩ : FirstGraphFamily T v))
      (positiveAxis_graph (FirstSign T v w))

theorem firstCenterTipHEP : GraphTipHEP (firstCenterGraphTip T v) := by
  refine familyGraphTipHEP T v (fun w => zeroParameter (FirstCount T v w)) ?_ (firstCenterGraphTip T v) ?_
  · intro w k b
    rw [centerParameter_value]
    change 1/2 ≤ |FiniteKinkPorts.centerReal (k,b) - 0|
    rw [sub_zero]
    have hk : (0:ℝ) ≤ (k:ℝ) := by positivity
    cases b
    · simp [FiniteKinkPorts.centerReal]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [FiniteKinkPorts.centerReal]
      by_cases h : k.val = 0
      · norm_num [h]
      · have hpos : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
        rw [abs_of_nonneg (by linarith)]
        linarith
  · intro w
    rfl

theorem firstAxisCoreCollapse_equiv :
    ∃ e : FirstGraphAdjunction T v ≃ₕ FirstAxisWedge T v, e.toFun = firstAxisCoreCollapse T v :=
  firstAxisCoreCollapse_of_tipHEP T v (firstAxisTipHEP T v)

theorem firstCenterCoreCollapse_equiv :
    ∃ e : FirstFilledGraphAdjunction T v ≃ₕ FirstCenterWedge T v, e.toFun = firstCenterCoreCollapse T v :=
  firstCenterCoreCollapse_of_tipHEP T v (firstCenterTipHEP T v)

/-- After the two literal collapse equivalences only the marked wedge
comparison, including its agreement with the physical map, is needed. -/
def FirstSuccessorMarkedWedgeLeaf : Prop :=
  ∃ e : FirstAxisWedge T v ≃ₕ FirstCenterWedge T v,
    ((firstCenterCoreCollapse T v).comp (firstMarkedGraphComparison T v)).Homotopic
      (e.toFun.comp (firstAxisCoreCollapse T v))

theorem firstSuccessorSpineEquivalence_of_markedWedge (h : FirstSuccessorMarkedWedgeLeaf T v) :
    ∃ e : FirstSuccessorComplex T v ≃ₕ Branch T v 1,
      e.toFun = firstSuccessorComplexMap T v :=
  firstSuccessorSpineEquivalence_of_wedge T v
    ⟨firstAxisCoreCollapse_equiv T v,firstCenterCoreCollapse_equiv T v,h⟩

end Poincare4D.ActualMitosis
