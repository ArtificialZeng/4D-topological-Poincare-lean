import UpperLevelNormalProductTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUpperLevelNormalProduct
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial ActualConstructedCellLevelTrace
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary ActualOriginalCommonDeepPair
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Literal same-vector sphere restriction on the positive source factor. -/
def sphereProductHomeomorph (X : Type) [TopologicalSpace X] :
    X×CoreSphere≃ₜ{w : X×ClosedCell 3 | ‖w.2.val‖=1} where
  toFun w := ⟨(w.1,closedPositiveSphere w.2),by
    change ‖w.2.val‖=1
    have hz : dist w.2.val 0=1 := w.2.property
    simpa only [dist_zero_right] using hz⟩
  invFun w := (w.val.1,coreBoundarySphere.symm ⟨w.val.2,w.property⟩)
  left_inv w := by
    apply Prod.ext rfl
    apply coreBoundarySphere.injective
    rw [Homeomorph.apply_symm_apply]
  right_inv w := by
    apply Subtype.ext
    apply Prod.ext rfl
    apply Subtype.ext
    exact congrArg (fun z : coreBoundary=>z.val.val)
      (coreBoundarySphere.apply_symm_apply ⟨w.val.2,w.property⟩)
  continuous_toFun := by
    have hs : Continuous closedPositiveSphere := continuous_subtype_val.subtype_mk _
    exact (continuous_fst.prodMk (hs.comp continuous_snd)).subtype_mk _
  continuous_invFun := by
    have hq : Continuous (fun w : {w : X×ClosedCell 3 | ‖w.2.val‖=1}=>
        (⟨w.val.2,w.property⟩ : coreBoundary)) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      (coreBoundarySphere.symm.continuous.comp hq)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

def normalLevelOpen (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (Q : Opens (upperCarrier F A)) : Opens (FullLevel U g (c+A.b/4)) :=
  ⟨(upperLevelInclusion F A) ⁻¹' (Q:Set _),Q.isOpen.preimage (upperLevelInclusion F A).continuous⟩

/-- Swap only the order of the literal upper-bound/open/level subtypes. -/
def levelSliceHomeomorph (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (Q : Opens (upperCarrier F A)) :
    {y : Q | g y.val.val=c+A.b/4}≃ₜnormalLevelOpen F A Q where
  toFun y := ⟨⟨y.val.val.val,y.property⟩,y.val.property⟩
  invFun y := ⟨⟨upperLevelInclusion F A y.val,y.property⟩,y.val.property⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  continuous_toFun := ((continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _).subtype_mk _

theorem closedDiskRead_closedCore (x : OpenCore) : closedDiskRead (closedCore x)=(x:OnePoint OpenCore) := by
  have hx : ‖x.val‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using x.property
  have hx' : ‖(closedCore x).val‖<1 := hx
  rw [closedDiskRead,dite_eq_left hx']
  rfl

theorem upperLevelNormalProductProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (htrace : constructedCellLevelTraceProperty F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (hR : upperSelectedReadSpecification A.cut a p h₂ R) :
    upperLevelNormalProductProperty F A a p h₂ R := by
  obtain ⟨⟨Q,E,hQ,hE⟩,hinfty,hread,_hfibres,_hlower⟩ := hR
  let V := normalLevelOpen F A Q
  let Ecut : {w : OpenCore×ClosedCell 3 | ‖w.2.val‖=1}≃ₜ
      {y : Q | g y.val.val=c+A.b/4} := E.subtype (fun w=>by
    change ‖w.2.val‖=1 ↔ g ((E w).val).val=c+A.b/4
    rw [hE w]
    exact (htrace p h₂ (closedCore w.1) w.2).symm)
  let e : OpenCore×CoreSphere≃ₜV :=
    (sphereProductHomeomorph OpenCore).trans (Ecut.trans (levelSliceHomeomorph F A Q))
  have hepoint (w : OpenCore×CoreSphere) : ((e w).val).val=
      (upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2)).val := by
    exact congrArg Subtype.val (hE (w.1,closedPositiveSphere w.2))
  have heupper (w : OpenCore×CoreSphere) : upperLevelInclusion F A (e w).val=
      upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2) :=
    Subtype.ext (hepoint w)
  have heread (w : OpenCore×CoreSphere) :
      R (upperLevelInclusion F A (e w).val)=(w.1:OnePoint OpenCore) := by
    exact (congrArg R (heupper w)).trans
      ((hread (closedCore w.1) (closedPositiveSphere w.2)).trans
        (closedDiskRead_closedCore w.1))
  have hV : (V:Set _)={y | R (upperLevelInclusion F A y)≠OnePoint.infty} := by
    ext y
    change upperLevelInclusion F A y∈Q ↔ R (upperLevelInclusion F A y)≠OnePoint.infty
    exact (Set.ext_iff.mp hQ (upperLevelInclusion F A y)).trans
      (not_congr (hinfty (upperLevelInclusion F A y))).symm
  refine ⟨V,e,hV,hepoint,heread,?_,?_⟩
  · intro x
    ext y
    constructor
    · intro hy
      have hyV : y∈V := by
        apply (Set.ext_iff.mp hV y).mpr
        change R (upperLevelInclusion F A y)≠OnePoint.infty
        rw [hy]
        exact OnePoint.coe_ne_infty x
      let w := e.symm ⟨y,hyV⟩
      have hew : (e w).val=y := congrArg Subtype.val (e.apply_symm_apply ⟨y,hyV⟩)
      have hx : w.1=x := OnePoint.coe_injective
        ((heread w).symm.trans ((congrArg (fun z=>R (upperLevelInclusion F A z)) hew).trans hy))
      refine ⟨w.2,?_⟩
      have hpair : (x,w.2)=w := Prod.ext hx.symm rfl
      exact (congrArg (fun u=>(e u).val) hpair).trans hew
    · rintro ⟨z,rfl⟩
      exact heread (x,z)
  · intro x
    have hc : Continuous (fun z : CoreSphere=>(e (x,z)).val) :=
      continuous_subtype_val.comp (e.continuous.comp (continuous_const.prodMk continuous_id))
    apply hc.isClosedEmbedding
    intro z w h
    exact congrArg Prod.snd (e.injective (Subtype.ext h))

#print axioms sphereProductHomeomorph
#print axioms levelSliceHomeomorph
#print axioms upperLevelNormalProductProperty_holds
end Poincare4D.ActualOriginalUpperLevelNormalProduct
