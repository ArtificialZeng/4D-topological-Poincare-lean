import AllStrataAdjunction
import ThickHandleFundamentalGroup

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualNativeHighHandlePi1
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

variable (T : CutFamily F c ε) (p : InteriorAt (g:=g) (u:=u) (v:=v) c)

/-- The original common-cut closed native handle, with its original map. -/
abbrev nativeCellUnion : Set (CappedCylinder (U:Set P)) :=
  T.lowerSet ∪ range (T.cellMap (.inl p))

/-- Full original attaching face, internally restricted to the actual lower
sublevel using the proved original cell-value criterion. -/
def nativeAttaching : Handle.AttachingRegion (F.interior.k p.val) (5-F.interior.k p.val)→T.lowerSet :=
  fun a=>⟨T.cellMap (.inl p) (Handle.attachingInclusion _ _ a),by
    apply (T.cellMap_lower_iff (.inl p) _).mpr
    change ‖(a.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖=1
    exact a.1.2⟩

omit [T2Space P] in
theorem continuous_nativeAttaching : Continuous (nativeAttaching T p) :=
  ((T.cellMap_embedding (.inl p)).continuous.comp
    (Handle.continuous_attachingInclusion _ _)).subtype_mk _

omit [T2Space P] in
theorem nativeCell_lower_meet :
    Disjoint ((T.cellMap (.inl p)) ''
      (univ \ Handle.attachingRegion (F.interior.k p.val) (5-F.interior.k p.val))) T.lowerSet := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨d,hd,rfl⟩ hdlower
  apply hd.2
  exact (T.cellMap_lower_iff (.inl p) d).mp hdlower

/-- The desired original closed-handle adjunction identification is PRODUCED,
not an input. The target is exactly the original lower union THIS whole cell. -/
def nativeHandleUnionHomeomorph (hg : Continuous g) :
    Handle.AdjunctionSpace (F.interior.k p.val) (5-F.interior.k p.val) (nativeAttaching T p) ≃ₜ
      nativeCellUnion T p :=
  Handle.adjunctionHomeomorphUnionImage (nativeAttaching T p) (T.cellMap (.inl p))
    (fun _=>rfl) (T.cellMap_embedding (.inl p)).injective
    (T.cellMap_embedding (.inl p)).continuous (nativeCell_lower_meet T p)
    (isClosed_le hg continuous_const)

/-- The actual original geometric inclusion, with its actual subspace topology. -/
def nativeUnionLower : C(T.lowerSet,nativeCellUnion T p) where
  toFun x:=⟨x.val,Or.inl x.property⟩
  continuous_toFun:=continuous_subtype_val.subtype_mk _

omit [T2Space P] in
@[simp] theorem nativeUnionLower_point (x : T.lowerSet) :
    (nativeUnionLower T p x).val=x.val := rfl

@[simp] theorem nativeHandleUnionHomeomorph_lower (hg : Continuous g) (x : T.lowerSet) :
    nativeHandleUnionHomeomorph T p hg (Handle.lower (nativeAttaching T p) x)=nativeUnionLower T p x := by
  apply Subtype.ext
  exact congrArg Subtype.val (Handle.adjunctionHomeomorphUnionImage_lower
    (nativeAttaching T p) (T.cellMap (.inl p)) (fun _=>rfl)
    (T.cellMap_embedding (.inl p)).injective (T.cellMap_embedding (.inl p)).continuous
    (nativeCell_lower_meet T p) (isClosed_le hg continuous_const) x)

@[simp] theorem nativeHandleUnionHomeomorph_cell (hg : Continuous g)
    (d : Handle.StandardHandle (F.interior.k p.val) (5-F.interior.k p.val)) :
    (nativeHandleUnionHomeomorph T p hg (Handle.cell (nativeAttaching T p) d)).val=
      T.cellMap (.inl p) d := rfl

/-- The fundamental group map of the LITERAL original geometric inclusion.
Connectivity of this genuine lower set is an explicit mathematical premise,
not inferred from unrelated simple connectivity of the original W. -/
theorem nativeUnionLower_pi1_bijective (hg : Continuous g)
    (hk : 3≤F.interior.k p.val) [PathConnectedSpace T.lowerSet] (x : T.lowerSet) :
    Bijective (FundamentalGroup.map (nativeUnionLower T p) x) := by
  let e:=nativeHandleUnionHomeomorph T p hg
  let φ:=nativeAttaching T p
  have hfirst := ThickHighHandlePi1.highHandleLower_bijective
    (F.interior.k p.val) (5-F.interior.k p.val) hk φ (continuous_nativeAttaching T p) x
  have hsecond : Bijective (FundamentalGroup.map e.toHomotopyEquiv.toFun (Handle.lower φ x)) := by
    have h:=fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
      e.toHomotopyEquiv (Handle.lower φ x) (e.toHomotopyEquiv.toFun (Handle.lower φ x)) rfl
    have heq : FundamentalGroup.mapOfEq e.toHomotopyEquiv.toFun rfl=
        FundamentalGroup.map e.toHomotopyEquiv.toFun (Handle.lower φ x) := by
      apply MonoidHom.ext
      intro z
      exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map
        e.toHomotopyEquiv.toFun (Handle.lower φ x) (e.toHomotopyEquiv.toFun (Handle.lower φ x)) rfl z)
    rw [heq] at h
    exact h
  have hfactor : nativeUnionLower T p=e.toHomotopyEquiv.toFun.comp
      (ThickHighHandlePi1.lowerContinuousMap (F.interior.k p.val) (5-F.interior.k p.val) φ) := by
    apply ContinuousMap.ext
    intro y
    exact (nativeHandleUnionHomeomorph_lower T p hg y).symm
  rw [hfactor]
  have hmap : FundamentalGroup.map (e.toHomotopyEquiv.toFun.comp
      (ThickHighHandlePi1.lowerContinuousMap (F.interior.k p.val) (5-F.interior.k p.val) φ)) x=
      (FundamentalGroup.map e.toHomotopyEquiv.toFun (Handle.lower φ x)).comp
        (FundamentalGroup.map (ThickHighHandlePi1.lowerContinuousMap
          (F.interior.k p.val) (5-F.interior.k p.val) φ) x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  exact hsecond.comp hfirst

def nativeUnionLowerPi1Equiv (hg : Continuous g)
    (hk : 3≤F.interior.k p.val) [PathConnectedSpace T.lowerSet] (x : T.lowerSet) :
    FundamentalGroup T.lowerSet x ≃*
      FundamentalGroup (nativeCellUnion T p) (nativeUnionLower T p x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (nativeUnionLower T p) x)
    (nativeUnionLower_pi1_bijective T p hg hk x)

@[simp] theorem nativeUnionLowerPi1Equiv_toMonoidHom (hg : Continuous g)
    (hk : 3≤F.interior.k p.val) [PathConnectedSpace T.lowerSet] (x : T.lowerSet) :
    (nativeUnionLowerPi1Equiv T p hg hk x).toMonoidHom=
      FundamentalGroup.map (nativeUnionLower T p) x := rfl

end Poincare4D.ActualNativeHighHandlePi1
