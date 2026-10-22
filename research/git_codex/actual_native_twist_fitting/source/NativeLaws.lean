import NativeFit
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistFitting
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


theorem patch_injective (sg : Bool) : InjOn (patch sg) rectangle := by
  intro q hq p hp h
  cases sg
  · exact ClosedBoundaryTwistPatch.patch_injOn hq.2.1 hp.2.1 h
  · exact ClosedBoundaryTwistPatch.patch_injOn hq.2.1 hp.2.1 (T_injective h)

theorem patch_germ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane)
    (hq : q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2) : patch sg q=straightBaseline q := by
  cases sg
  · exact fixed_germs hq
  · change ActualPositiveBoundaryTwist.T (completePatch q)=_
    rw [fixed_germs hq,T_baseline]

theorem patch_bottom (sg : Bool) (u : ℝ) : patch sg (u,0)=straightBaseline (u,0) := by
  cases sg
  · simpa [patch,straightBaseline] using ClosedBoundaryTwistPatch.patch_bottom u
  · change ActualPositiveBoundaryTwist.T (completePatch (u,0))=_
    rw [ClosedBoundaryTwistPatch.patch_bottom]
    ext i; fin_cases i <;> simp [straightBaseline]

theorem patch_sheet {τ : ℝ} (ht : flatTime τ=1/4)
    (hu : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ) (sg : Bool) (u v : ℝ) (hv : 0≤v) :
    patch sg (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2) := by
  cases sg <;> simpa [patch,Fplus] using sheet_incidence ht hu u v hv

theorem affine_crossing {τ : ℝ} (ht : flatTime τ=1/4) (ε : ℝ) (sg : Bool) :
    affine τ ε (patch sg (τ,1/2))=![1/2,extraTransverse sg ε,0,0] := by
  cases sg
  · change affine τ ε (completePatch (τ,1/2))=_
    rw [ClosedBoundaryTwistPatch.crossing_value ht]
    ext i; fin_cases i <;> simp [affine,extraTransverse,div_eq_mul_inv]
  · change affine τ ε (ActualPositiveBoundaryTwist.T (completePatch (τ,1/2)))=_
    rw [ClosedBoundaryTwistPatch.crossing_value ht]
    ext i; fin_cases i <;> simp [affine,extraTransverse,div_eq_mul_inv]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}


theorem normalSlice_injective : Injective (normalSlice O T a) := by
  intro p q h
  have hh : T (a,p)=T (a,q) := Subtype.ext h
  exact congrArg Prod.snd (T.injective hh)

theorem baseline_original (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈rectangle) :
    nativeBaseline room τ ε q=B.beta (planeCoordinates.symm (oldSource τ ε q)) := by
  have hh := hf.2.2.2.2.2.2 q hq
  have hb := (room.baseline _ _ hh.1 hh.2.1).2.2
  simpa [nativeBaseline,affine_baseline,oldSource] using hb

theorem native_laws (room : NativeRoom A E W F N B) {U : Set X} {τ ε : ℝ}
    {V : Set ActualBoundaryTwistStrip.Plane} (h0 : 1/4<τ) (h1 : τ<3/4)
    (ht : flatTime τ=1/4) (hu : ∀ u : ℝ, flatTime u=1/4 ↔ u=τ)
    (hf : fittingData room U τ ε V) : nativeLaws room τ ε V := by
  rcases hf with ⟨he,hV,hrect,hL,hsource,hU,hbox⟩
  have hf : fittingData room U τ ε V := ⟨he,hV,hrect,hL,hsource,hU,hbox⟩
  have hcross : (τ,(1/2:ℝ))∈rectangle := ⟨⟨by linarith,by linarith⟩,⟨by norm_num,by norm_num⟩⟩
  have hvsmall : ∀ sg, |extraTransverse sg ε|<room.delta := by
    intro sg
    have hh := (hbox _ hcross).2.1
    cases sg <;> simpa [extraTransverse,div_eq_mul_inv] using hh
  refine ⟨?_,baseline_original room hf⟩
  intro sg
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hs : ContMDiff planeModel sourceModel ∞ (affine τ ε ∘ patch sg) :=
      ((affine_smooth τ ε).comp (ActualNativeTwistFitting.patch_smooth sg)).contMDiff
    exact room.smooth.comp hs.contMDiffOn (fun q hq=>(hsource q hq).2 sg)
  · intro q hq p hp hh
    apply patch_injective sg hq hp
    apply affine_injective he
    exact room.chart.injOn ((hsource q (hrect hq)).2 sg) ((hsource p (hrect hp)).2 sg) hh
  · intro q hq
    exact congrArg (fun x=>room.chart (affine τ ε x)) (patch_germ sg q hq.2)
  · intro u hu0
    have hq : (u,(0:ℝ))∈rectangle := ⟨hu0,⟨le_rfl,by norm_num⟩⟩
    have hb := baseline_original room hf _ hq
    change room.chart (affine τ ε (patch sg (u,0)))=_
    rw [patch_bottom]
    simpa [nativeBaseline,oldSource] using hb
  · intro u v hu0 hu1 hv0 hv1
    have hq : (u,v)∈rectangle := ⟨⟨hu0,hu1⟩,⟨hv0,hv1⟩⟩
    rw [nativePatch,room.sheet _ ((hsource _ (hrect hq)).2 sg)]
    change affine τ ε (patch sg (u,v))∈sheet ↔ _
    rw [affine_sheet he,patch_sheet ht hu sg u v hv0]
  · change room.chart (affine τ ε (patch sg (τ,1/2)))=_
    rw [affine_crossing ht]
    exact room.sheet_values _ _ (by simpa using room.positive) (hvsmall sg)
  · rw [show nativePatch room τ ε sg (τ,1/2)=normalSlice O T a (room.sphere.chart (1/2,extraTransverse sg ε)) by
      change room.chart (affine τ ε (patch sg (τ,1/2)))=_
      rw [affine_crossing ht]
      exact room.sheet_values _ _ (by simpa using room.positive) (hvsmall sg)]
    rintro ⟨p,⟨t,ht0,rfl⟩,hh⟩
    have hsp : (1/2,extraTransverse sg ε)∈room.sphere.chart.source :=
      room.sphere.source_box _ _ (by simpa using room.sphere.positive) ((hvsmall sg).trans_le room.delta_sphere)
    have htp : (t,(0:ℝ))∈room.sphere.chart.source :=
      room.sphere.source_box _ _ ht0 (by simpa using room.sphere.positive)
    have hvals := normalSlice_injective hh
    rw [←room.sphere.axis t ht0] at hvals
    have heq := room.sphere.chart.injOn htp hsp hvals
    have hz := congrArg Prod.snd heq
    have hn : extraTransverse sg ε≠0 := by cases sg <;> simp [extraTransverse,he.ne']
    exact hn hz.symm
  · intro q hq
    exact room.formula _ ((hsource q hq).2 sg)
end Poincare4D.ActualNativeTwistFitting
