import ActualRegularSublevelPi1
import ActualSingletonStageCells
import ReverseIndexedJointFamily

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport CountableMorseSupplier ActualNativeHighHandlePi1 ActualNativeStageInclusionPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

private theorem map_comp_bijective {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (h : C(Y,Z)) (x:X)
    (hf : Bijective (FundamentalGroup.map f x))
    (hh : Bijective (FundamentalGroup.map h (f x))) :
    Bijective (FundamentalGroup.map (h.comp f) x) := by
  have heq : FundamentalGroup.map (h.comp f) x=
      (FundamentalGroup.map h (f x)).comp (FundamentalGroup.map f x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp
  rw [heq]
  exact hh.comp hf

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- The real deep-comparison square with its exact geometric retraction
explicit. No global OriginalMorseData for g is assumed, so this applies to
-g using the REAL superlevel SDR from original proper data. This is an
intermediate lemma; the final original-data terminal must supply both S and
the comparison internally. The conclusion is the LITERAL original inclusion
at EVERY incoming basepoint, with genuine incoming path connectivity. -/
theorem stage_inclusion_pi1_of_deep_retraction
    (hg : Continuous g)
    (A : JointRoundings F c η)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (hk : 3≤F.interior.k p.val)
    (S : StrongSublevelRetraction g (c-A.b) (c-A.cut.δ)
      (by rw [A.cut_eq];linarith [A.positive]))
    (e : nativeCellUnion A.cut p≃ₜSublevelSpace g (c+A.b/4))
    (hefix : ∀z,g z.val≤c-A.b→(e z).val=z.val)
    [PathConnectedSpace A.cut.lowerSet] (x : A.cut.lowerSet) :
    Bijective (FundamentalGroup.map (actualStageInclusion A) x) := by
  have hdl : c-A.b<c-A.cut.δ := by rw [A.cut_eq];linarith [A.positive]
  let j:=actualStageInclusion A
  let i : C(SublevelSpace g (c-A.b),A.cut.lowerSet):=sublevelInclusion hdl.le
  let k : C(SublevelSpace g (c-A.b),SublevelSpace g (c+A.b/4)):=
    sublevelInclusion (by linarith [A.positive])
  let h:=nativeUnionLower A.cut p
  let eC:=e.toHomotopyEquiv.toFun
  let y : SublevelSpace g (c-A.b):=S.retract x
  have hiy : Bijective (FundamentalGroup.map i y):=S.inclusion_pi1_bijective y
  have hhy : Bijective (FundamentalGroup.map h (i y)):=
    nativeUnionLower_pi1_bijective A.cut p hg hk (i y)
  have hey : Bijective (FundamentalGroup.map eC (h (i y))) := by
    have hb:=fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
      e.toHomotopyEquiv (h (i y)) (eC (h (i y))) rfl
    have heq : FundamentalGroup.mapOfEq eC rfl=FundamentalGroup.map eC (h (i y)) := by
      apply MonoidHom.ext
      intro z
      exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map eC
        (h (i y)) (eC (h (i y))) rfl z)
    rw [heq] at hb
    exact hb
  have hkfactor : k=(eC.comp h).comp i := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hefix (h (i z)) z.property).symm
  have hky : Bijective (FundamentalGroup.map k y) := by
    rw [hkfactor]
    exact map_comp_bijective i (eC.comp h) y hiy
      (map_comp_bijective h eC (i y) hhy hey)
  have hcomp : FundamentalGroup.map k y=
      (FundamentalGroup.map j (i y)).comp (FundamentalGroup.map i y) := by
    apply MonoidHom.ext
    intro z
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp (p:=z.asHom) (f:=i) (g:=j)
  rw [hcomp] at hky
  have hjy : Bijective (FundamentalGroup.map j (i y)) := by
    constructor
    · intro z₁ z₂ hz
      obtain ⟨w₁,rfl⟩:=hiy.2 z₁
      obtain ⟨w₂,rfl⟩:=hiy.2 z₂
      exact congrArg (FundamentalGroup.map i y) (hky.1 hz)
    · intro z
      obtain ⟨w,hw⟩:=hky.2 z
      exact ⟨FundamentalGroup.map i y w,hw⟩
  exact fundamentalGroup_map_bijective_of_pathConnected j x (i y) hjy

end Poincare4D.ActualReverseNativeStagePi1
