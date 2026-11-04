import SameBandDeformation
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameBandReadExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport
open RegularLevelSmoothTransport ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ActualNativeStageInclusionPi1 ActualOriginalTwoHandleCollapse
open NativeFlow NativeBoundaryFlow NativeRegularSlabProduct OrderedInteriorSlabs
open ActualNativeRegularSlabProducts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {lo hi : ℝ} {R : RegularBand U g lo hi}

omit [ChartedSpace Euclidean4 P] in
/-- The true identity-ambient pair inclusion, with the SAME physical deep point. -/
theorem sameBandDeepInclusion (α β d : ℝ) (hαβ : α≤β) :
    MapsTo (ActualNativeStageInclusionPi1.sublevelInclusion (g:=g) hαβ)
      (bandDeepSubset (g:=g) α d) (bandDeepSubset (g:=g) β d) := by
  intro x hx
  exact hx

/-- The actual restriction of sublevel inclusion on the deep subsets is a
physical-point identity homeomorphism. No chosen homology isomorphism enters. -/
def deepSublevelsHomeomorph (α β d : ℝ) (hαβ : α≤β) (hd : d≤α) :
    bandDeepSubset (g:=g) α d ≃ₜ bandDeepSubset (g:=g) β d where
  toFun x := ⟨ActualNativeStageInclusionPi1.sublevelInclusion hαβ x.val,x.property⟩
  invFun y := ⟨⟨y.val.val,y.property.trans hd⟩,y.property⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := ((ActualNativeStageInclusionPi1.sublevelInclusion hαβ).continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

omit [ChartedSpace Euclidean4 P] in
/-- ALL degrees including0: the actual inclusion is an absolute homology
bijection through its true strong deformation, and its deep restriction is the
actual identity homeomorphism. Actual relative chain comparison then applies. -/
theorem sameBand_relative_inclusion_bijective
    (α β d : ℝ) (hαβ : α≤β) (hd : d≤α)
    (S : StrongSublevelRetraction g α β hαβ) (n : ℕ) :
    Bijective (integralRelativeHomologyMap n
      (ActualNativeStageInclusionPi1.sublevelInclusion (g:=g) hαβ)
      (sameBandDeepInclusion (g:=g) α β d hαβ)) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
    (ActualNativeStageInclusionPi1.sublevelInclusion hαβ) (sameBandDeepInclusion α β d hαβ)
  · intro k
    exact (integralSingularHomologyHomotopyEquiv k S.toHomotopyEquiv).bijective
  · intro k
    let E := (deepSublevelsHomeomorph (g:=g) α β d hαβ hd).toHomotopyEquiv
    have heq : E.toFun=singularPairRestriction
        (ActualNativeStageInclusionPi1.sublevelInclusion hαβ) (sameBandDeepInclusion α β d hαβ) := by
      apply ContinuousMap.ext
      intro x
      apply Subtype.ext
      apply Subtype.ext
      rfl
    have hh := (integralSingularHomologyHomotopyEquiv k E).bijective
    change Bijective (integralSingularHomologyMap k E.toFun) at hh
    rw [heq] at hh
    exact hh

/-- Congruence retains the actual MapsTo proof of the actual pair map. -/
private theorem sameBand_relativeMap_congr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (A : Set X) (D : Set Y) (f h : C(X,Y))
    (hf : MapsTo f A D) (hh : MapsTo h A D) (e : f=h) :
    integralRelativeHomologyMap n f hf=integralRelativeHomologyMap n h hh := by
  cases e
  rfl

/-- Extend the SAME earlier read via the newly constructed SAME-B retraction.
The actual whole-old function equality induces the actual relative read square;
no abstract relative isomorphism is substituted for the literal inclusion. -/
theorem sameBandReadExtensionProperty_holds
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi R) (d : ℝ) (hd : d≤α)
    (readα : C(SublevelSpace g α,OnePoint OpenCore))
    (hreadDeep : ∀x : SublevelSpace g α,g x.val≤d → readα x=OnePoint.infty) :
    sameBandReadExtensionProperty hg α β hα hβ hαβ B d readα := by
  let _ := bandLevelChartedSpace R hg α hα
  let _ := bandLevelChartedSpace R hg β hβ
  let S := actualSameBandRetraction hg α β hα hβ hαβ B
  have hspec := actualSameBandRetraction_specification hg α β hα hβ hαβ B
  let readβ : C(SublevelSpace g β,OnePoint OpenCore) := readα.comp S.retract
  have hleft (x : SublevelSpace g α) : S.retract
      (ActualNativeStageInclusionPi1.sublevelInclusion hαβ x)=x :=
    congrArg (fun f : C(SublevelSpace g α,SublevelSpace g α)=>f x) S.left_inverse
  have hold (x : SublevelSpace g α) : readβ
      (ActualNativeStageInclusionPi1.sublevelInclusion hαβ x)=readα x :=
    congrArg readα (hleft x)
  have hdeep (x : SublevelSpace g β) (hx : g x.val≤d) : readβ x=OnePoint.infty := by
    let xα : SublevelSpace g α := ⟨x.val,hx.trans hd⟩
    have hxid : ActualNativeStageInclusionPi1.sublevelInclusion hαβ xα=x := Subtype.ext rfl
    exact (congrArg readβ hxid.symm).trans ((hold xα).trans (hreadDeep xα hx))
  have hreadα : MapsTo readα (bandDeepSubset (g:=g) α d)
      ({OnePoint.infty}:Set (OnePoint OpenCore)) := by
    intro x hx
    exact (Set.mem_singleton_iff).mpr (hreadDeep x hx)
  have hreadβ : MapsTo readβ (bandDeepSubset (g:=g) β d)
      ({OnePoint.infty}:Set (OnePoint OpenCore)) := by
    intro x hx
    exact (Set.mem_singleton_iff).mpr (hdeep x hx)
  have hfun : readβ.comp (ActualNativeStageInclusionPi1.sublevelInclusion hαβ)=readα :=
    ContinuousMap.ext hold
  refine ⟨S,hspec,readβ,rfl,hold,?_,hdeep,sameBandDeepInclusion α β d hαβ,hreadα,hreadβ,
    sameBand_relative_inclusion_bijective α β d hαβ hd S,?_⟩
  · intro x
    have hinv : S.retract ⟨(B.maps α hα β hβ x).val,(B.maps α hα β hβ x).property.le⟩=
        ⟨x.val,x.property.le⟩ := by
      rcases hspec with ⟨_,_,_,_,_,_,_,_,h,_⟩
      exact h x
    exact congrArg readα hinv
  · intro n
    calc
      (integralRelativeHomologyMap n readβ hreadβ).comp
          (integralRelativeHomologyMap n (ActualNativeStageInclusionPi1.sublevelInclusion hαβ)
            (sameBandDeepInclusion α β d hαβ))=
        integralRelativeHomologyMap n (readβ.comp (ActualNativeStageInclusionPi1.sublevelInclusion hαβ))
          (hreadβ.comp (sameBandDeepInclusion α β d hαβ)) :=
        (integralRelativeHomologyMap_comp n _ _ _ _).symm
      _=integralRelativeHomologyMap n readα hreadα :=
        sameBand_relativeMap_congr n _ _ _ _ _ _ hfun

#print axioms sameBandDeepInclusion
#print axioms deepSublevelsHomeomorph
#print axioms sameBand_relative_inclusion_bijective
#print axioms sameBandReadExtensionProperty_holds
end Poincare4D.ActualSameBandReadExtension
