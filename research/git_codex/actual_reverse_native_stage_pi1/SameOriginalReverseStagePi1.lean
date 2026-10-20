import ActualReverseStage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition SameOriginalSingletonDynamics
open ActualNativeStageInclusionPi1 AllStrataCommonCut ActualIsolatedCriticalValueGap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}
universe u

private theorem homeomorph_pi1_bijective {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Bijective (FundamentalGroup.map e.toHomotopyEquiv.toFun x) := by
  have hb:=fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e.toHomotopyEquiv.toFun x) rfl
  have heq : FundamentalGroup.mapOfEq e.toHomotopyEquiv.toFun rfl=
      FundamentalGroup.map e.toHomotopyEquiv.toFun x := by
    apply MonoidHom.ext
    intro z
    exact eq_of_heq (VanKampen.fundamentalGroup_mapOfEq_heq_map
      e.toHomotopyEquiv.toFun x (e.toHomotopyEquiv.toFun x) rfl z)
  rw [heq] at hb
  exact hb

private theorem map_comp_bijective {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X,Y)) (g : C(Y,Z)) (x:X)
    (hf : Bijective (FundamentalGroup.map f x))
    (hg : Bijective (FundamentalGroup.map g (f x))) :
    Bijective (FundamentalGroup.map (g.comp f) x) := by
  have hmap : FundamentalGroup.map (g.comp f) x=
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
    ext z
    exact Path.Homotopic.Quotient.map_comp
  rw [hmap]
  exact hg.comp hf

/-- For the SAME original Rgood and intrinsic native index<=2, arbitrarily
small symmetric ORIGINAL superlevel inclusions are pi1 isomorphisms, and
outgoing path connectivity is proved from genuine incoming PC. The original
endpoints are regular in ALL THREE strata and the WHOLE window has exactly
q as its native critical point. Every window/family/comparison/retraction is
internally produced; no negative global Morse-data or compact superlevel. -/
theorem exists_same_original_reverse_native_stage_pi1 (R : OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (q:CappedCylinder (U:Set P)) (hq:IsCriticalPointAt nativeModel R.function q)
    (hk:morseIndex nativeModel R.function q≤2)
    (a b:ℝ) (hqab:R.function q∈Ioo a b) (η:ℝ) (hη:0<η) :
    ∃ℓ r:ℝ,∃hℓr:ℓ<r,
      a<ℓ ∧ ℓ<R.function q ∧ R.function q<r ∧ r<b ∧
      r-ℓ≤η ∧ ℓ+r=2*R.function q ∧
      (∀x,R.function x∈Icc ℓ r→IsCriticalPointAt nativeModel R.function x→x=q) ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) ℓ ∧
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) r ∧
      ∀_hPC:PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-r)),
        PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-ℓ)) ∧
        ∀x:SublevelSpace (fun x=>-R.function x) (-r),
          Bijective (FundamentalGroup.map
            (sublevelInclusion (g:=fun x=>-R.function x) (neg_le_neg hℓr.le)) x) := by
  obtain ⟨S⟩:=exists_reverse_singleton_window R hinj q hq (hphysical q hq) hk a b hqab
  let c:ℝ:=R.function q
  let η₀:ℝ:=min η (min (c-S.window.lower) (S.window.upper-c))
  have hη₀:0<η₀:=lt_min hη (lt_min
    (sub_pos.mpr S.window.point_in_window.1) (sub_pos.mpr S.window.point_in_window.2))
  have hηη:η₀≤η:=min_le_left _ _
  have hηa:η₀≤c-S.window.lower:=(min_le_right _ _).trans (min_le_left _ _)
  have hηb:η₀≤S.window.upper-c:=(min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ,_hρ,hρη,A,hstage⟩:=exists_reverse_stage_connected_inclusion_pi1 R S η₀ hη₀
  let ℓ:ℝ:= -(-R.function q+A.b/4)
  let r:ℝ:= -(-R.function q-A.cut.δ)
  have hℓ:ℓ<c:=by dsimp [ℓ,c];linarith [A.positive]
  have hr:c<r:=by dsimp [r,c];linarith [A.cut.δ_pos]
  have hℓr:ℓ<r:=hℓ.trans hr
  have hℓwindow:S.window.lower<ℓ:=by
    dsimp [ℓ];have hb:=A.small;linarith [A.positive]
  have hrwindow:r<S.window.upper:=by
    dsimp [r];rw [A.cut_eq];have hb:=A.small;linarith [A.positive]
  have hℓband:ℓ∈Icc S.window.lower S.window.upper:=⟨hℓwindow.le,(hℓr.trans hrwindow).le⟩
  have hrband:r∈Icc S.window.lower S.window.upper:=⟨(hℓwindow.trans hℓr).le,hrwindow.le⟩
  have hwidth:r-ℓ≤η:=by dsimp [r,ℓ];rw [A.cut_eq];have hb:=A.small;linarith
  have hsym:ℓ+r=2*R.function q:=by dsimp [r,ℓ];rw [A.cut_eq];ring
  have honly:∀x,R.function x∈Icc ℓ r→IsCriticalPointAt nativeModel R.function x→x=q:=by
    intro x hx hc
    exact S.window.only_critical x ⟨hℓwindow.le.trans hx.1,hx.2.trans hrwindow.le⟩ hc
  have hregℓ:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) ℓ:=by
    refine ⟨?_,?_,?_⟩
    · intro x hx hc
      have heq:=honly x (by rw [hx];exact ⟨le_rfl,hℓr.le⟩) hc
      rw [heq] at hx
      linarith
    · intro x hx
      exact S.window.bottom_regular x (by rw [hx];exact hℓband)
    · intro x hx
      exact S.window.top_regular x (by rw [hx];exact hℓband)
  have hregr:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) r:=by
    refine ⟨?_,?_,?_⟩
    · intro x hx hc
      have heq:=honly x (by rw [hx];exact ⟨hℓr.le,le_rfl⟩) hc
      rw [heq] at hx
      linarith
    · intro x hx
      exact S.window.bottom_regular x (by rw [hx];exact hrband)
    · intro x hx
      exact S.window.top_regular x (by rw [hx];exact hrband)
  refine ⟨ℓ,r,hℓr,(S.window.window_in_band hℓband).1,hℓ,hr,
    (S.window.window_in_band hrband).2,hwidth,hsym,honly,hregℓ,hregr,?_⟩
  intro hPC
  dsimp only [r] at hPC
  rw [neg_neg] at hPC
  have hsourceSet : sublevel (fun x=>-R.function x) (-r) = A.cut.lowerSet := by
    ext z
    change -R.function z ≤ -r ↔ -R.function z ≤ -R.function q-A.cut.δ
    rw [show -r = -R.function q-A.cut.δ by dsimp [r]; ring]
  have htargetSet : sublevel (fun x=>-R.function x) (-R.function q+A.b/4) =
      sublevel (fun x=>-R.function x) (-ℓ) := by
    ext z
    change -R.function z ≤ -R.function q+A.b/4 ↔ -R.function z ≤ -ℓ
    rw [show -ℓ = -R.function q+A.b/4 by dsimp [ℓ]; ring]
  let eS : SublevelSpace (fun x=>-R.function x) (-r) ≃ₜ A.cut.lowerSet :=
    Homeomorph.setCongr hsourceSet
  let eT : SublevelSpace (fun x=>-R.function x) (-R.function q+A.b/4) ≃ₜ
      SublevelSpace (fun x=>-R.function x) (-ℓ) := Homeomorph.setCongr htargetSet
  let _ : PathConnectedSpace A.cut.lowerSet := hPC
  have hout:=hstage inferInstance
  refine ⟨?_,?_⟩
  · have hi : IsPathConnected (eT '' (Set.univ : Set _)) :=
      eT.isPathConnected_image.mpr (pathConnectedSpace_iff_univ.mp hout.1)
    rw [Set.image_univ_of_surjective eT.surjective] at hi
    exact pathConnectedSpace_iff_univ.mpr hi
  · intro x
    let j := actualStageInclusion A
    have hfirst:=homeomorph_pi1_bijective eS x
    have hmiddle:=map_comp_bijective eS.toHomotopyEquiv.toFun j x hfirst (hout.2 (eS x))
    have hlast:=map_comp_bijective (j.comp eS.toHomotopyEquiv.toFun)
      eT.toHomotopyEquiv.toFun x hmiddle
      (homeomorph_pi1_bijective eT (j (eS x)))
    have hfactor : eT.toHomotopyEquiv.toFun.comp
        (j.comp eS.toHomotopyEquiv.toFun) =
        sublevelInclusion (g:=fun x=>-R.function x) (neg_le_neg hℓr.le) := by
      apply ContinuousMap.ext
      intro y
      apply Subtype.ext
      rfl
    rw [hfactor] at hlast
    exact hlast

end Poincare4D.ActualReverseNativeStagePi1
