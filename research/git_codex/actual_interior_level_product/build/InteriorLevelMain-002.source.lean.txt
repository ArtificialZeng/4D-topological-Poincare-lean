import InteriorLevelRoom

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorLevelMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets InteriorCorridorUniform InteriorLevelTargets InteriorLevelRoom
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {K O : Set (CappedCylinder (U:Set P))}

/-- Build the actual whole product from the produced unit-flow tube. -/
theorem product_of_uniform (D₀ : OriginalMorseData U g f₀ f₁)
    (A : InteriorField g K O) (F : CompleteCorridorFlow A)
    {T : ℝ} (h : UniformCorridor A F T) (a : ℝ) (hLevel : ∀ x∈K,g x=a) :
    Nonempty (InteriorLevelProduct A F a) := by
  let tau := T/2
  have hp : 0<tau := half_pos h.positive
  have hsmall : tau<T := by dsimp [tau]; linarith [h.positive]
  let V := centralRoom A F T
  have hVo : IsOpen V := open_centralRoom A F T
  have hKV : K⊆V := contains_centralRoom A F h
  have hVN : V⊆A.N := centralRoom_subset A F h.positive.le
  have hheight : ∀ x∈V,∀ t : ℝ,|t|<tau→g (F.flow t x)=g x+t :=
    fun x hx t ht=>height_on_room D₀ A F h.positive x hx t ht
  have hinv (x : CappedCylinder (U:Set P)) (t : ℝ) :
      F.flow (-t) (F.flow t x)=x := by
    rw [F.add,add_neg_cancel,F.initial]
  have hinv' (x : CappedCylinder (U:Set P)) (t : ℝ) :
      F.flow t (F.flow (-t) x)=x := by
    rw [F.add,neg_add_cancel,F.initial]
  let Y : Set (CappedCylinder (U:Set P)) :=
    {y | |g y-a|<tau ∧ F.flow (-(g y-a)) y∈V}
  have hg : Continuous g := D₀.smooth.continuous
  have hb : Continuous (fun y=>F.flow (-(g y-a)) y) :=
    F.smooth.continuous.comp ((hg.sub continuous_const).neg.prodMk continuous_id)
  have hYo : IsOpen Y :=
    (isOpen_lt (hg.sub continuous_const).abs continuous_const).inter (hVo.preimage hb)
  have hKY : K⊆Y := by
    intro x hx
    change |g x-a|<tau ∧ F.flow (-(g x-a)) x∈V
    simpa only [hLevel x hx,sub_self,abs_zero,neg_zero,F.initial] using And.intro hp (hKV hx)
  have hbacklevel : ∀ y∈Y,g (F.flow (-(g y-a)) y)=a := by
    intro y hy
    have hh := hheight _ hy.2 (g y-a) hy.1
    rw [hinv'] at hh
    linarith
  have hYO : Y⊆O := by
    intro y hy
    apply A.subset
    have ht : g y-a∈Icc (-T) T := abs_le.mp (hy.1.le.trans hsmall.le)
    have hn := hy.2 (g y-a) ht
    rwa [hinv'] at hn
  have hforward : ∀ (t : Ioo (-tau) tau)
      (x : {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a}),F.flow t x∈Y := by
    intro t x
    have ht : |(t : ℝ)|<tau := abs_lt.mpr t.property
    have hh : g (F.flow t x)=a+(t : ℝ) := by
      rw [hheight x x.property.1 t ht,x.property.2]
    change |g (F.flow t x)-a|<tau ∧ F.flow (-(g (F.flow t x)-a)) (F.flow t x)∈V
    rw [hh,add_sub_cancel_left,hinv]
    exact ⟨ht,x.property.1⟩
  let forward : (Ioo (-tau) tau × {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a})→Y :=
    fun p=>⟨F.flow p.1 p.2,hforward p.1 p.2⟩
  let backward : Y→(Ioo (-tau) tau × {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a}) :=
    fun y=>(⟨g y-a,abs_lt.mp y.property.1⟩,
      ⟨F.flow (-(g y-a)) y,y.property.2,hbacklevel y y.property⟩)
  have hleft : Function.LeftInverse backward forward := by
    intro p
    have ht : |(p.1 : ℝ)|<tau := abs_lt.mpr p.1.property
    have hh : g (F.flow p.1 p.2)-a=(p.1 : ℝ) := by
      rw [hheight p.2 p.2.property.1 p.1 ht,p.2.property.2,add_sub_cancel_left]
    apply Prod.ext
    · apply Subtype.ext
      exact hh
    · apply Subtype.ext
      change F.flow (-(g (F.flow p.1 p.2)-a)) (F.flow p.1 p.2)=p.2
      rw [hh,hinv]
  have hright : Function.RightInverse backward forward := by
    intro y
    apply Subtype.ext
    exact hinv' y (g y-a)
  have hfc : Continuous forward := by
    apply Continuous.subtype_mk
    exact F.smooth.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hbc : Continuous backward := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact (hg.comp continuous_subtype_val).sub continuous_const
    · apply Continuous.subtype_mk
      exact hb.comp continuous_subtype_val
  let H : (Ioo (-tau) tau × {x : CappedCylinder (U:Set P) // x∈V ∧ g x=a}) ≃ₜ Y :=
    { toFun := forward
      invFun := backward
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hfc
      continuous_invFun := hbc }
  refine ⟨{
    T := T
    uniform := h
    tau := tau
    tau_eq := rfl
    positive := hp
    V := V
    room := rfl
    openV := hVo
    containsV := hKV
    subsetV := fun x hx=>A.subset (hVN hx)
    Y := Y
    image := rfl
    openY := hYo
    containsY := hKY
    subsetY := hYO
    H := H
    forward := fun _=>rfl
    inverse_time := fun _=>rfl
    inverse_base := fun _=>rfl
    height := ?_
    zero := ?_ }⟩
  · intro p
    exact (hheight p.2 p.2.property.1 p.1 (abs_lt.mpr p.1.property)).trans
      (congrArg (fun r : ℝ=>r+(p.1 : ℝ)) p.2.property.2)
  · intro x h0
    exact F.initial x

/-- TRUE raw producer: all successful structures are supplied internally. -/
theorem actualInteriorLevelProductTarget_holds :
    actualInteriorLevelProductTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ K hK O hO hKO hInt hReg a hLevel
  obtain ⟨A,F,T,h⟩ := interiorCorridorUnitFlowTarget_holds D₀ K hK O hO hKO hInt hReg
  exact ⟨A,F,product_of_uniform D₀ A F h a hLevel⟩

#print axioms actualInteriorLevelProductTarget_holds
end Poincare4D.InteriorLevelMain
