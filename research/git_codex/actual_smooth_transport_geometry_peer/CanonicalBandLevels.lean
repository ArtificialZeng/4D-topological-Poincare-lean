import NativeSmoothRegularFlow

noncomputable section
set_option autoImplicit false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RegularLevelSmoothTransport
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)

/-- Original three-stratum regularity, with the physical restrictions written
literally. This contains no flow, map or smooth-transport certificate. -/
structure RegularBand : Prop where
  native : ∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x
  bottom : ∀p : P,g (ProperCobordism.bottom (U:Set P) p)∈Icc a b→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P=>g (ProperCobordism.bottom (U:Set P) x)) p
  top : ∀p : U,g (ProperCobordism.top (U:Set P) p)∈Icc a b→
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U=>g (ProperCobordism.top (U:Set P) x)) p

variable {U g a b} (R : RegularBand U g a b)

include R in
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem bandInteriorRegular (s : ℝ) (hs : s∈Icc a b) :
    ∀w : FullLevel U g s,nativeModel.IsInteriorPoint w.val→
      ¬IsCriticalPointAt nativeModel g w.val :=
  fun w _ => R.native w.val (by rw [w.property]; exact hs)

include R in
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem bandBottomRegular (s : ℝ) (hs : s∈Icc a b) :
    ∀p : P,g (bottom (U:Set P) p)=s→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p :=
  fun p hp => R.bottom p (by rw [hp]; exact hs)

include R in
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem bandTopRegular (s : ℝ) (hs : s∈Icc a b) :
    ∀p : U,g (top (U:Set P) p)=s→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p :=
  fun p hp => R.top p (by rw [hp]; exact hs)

/-- Exactly the already accepted canonical actual full-level atlas. -/
@[reducible] def bandLevelChartedSpace
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (s : ℝ) (hs : s∈Icc a b) :
    ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g s) :=
  actualFullLevelSmoothChartedSpace U g hg s
    (bandInteriorRegular R s hs) (bandBottomRegular R s hs) (bandTopRegular R s hs)


def levelMap (B : SmoothRegularFlow U g a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (x : FullLevel U g s) : FullLevel U g t :=
  ⟨B.flow x.val (s-t), by
    have h := B.value x.val (s-t) (by rw [x.property]; exact hs)
      (by rw [x.property]; simpa using ht)
    rw [h,x.property]; ring⟩

@[simp] theorem levelMap_val (B : SmoothRegularFlow U g a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b)
    (x : FullLevel U g s) : (levelMap B s hs t ht x).val=B.flow x.val (s-t) := rfl

/-- The same actual complete flow is smooth into the canonical target level,
using the genuine ambient-to-level factor theorem, not inclusion reversal. -/
theorem levelMap_smooth (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (B : SmoothRegularFlow U g a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (levelMap B s hs t ht) := by
  let _ := bandLevelChartedSpace R hg s hs
  let _ := bandLevelChartedSpace R hg t ht
  have hincl := actualFullLevel_native_inclusion_smooth U g hg s
    (bandInteriorRegular R s hs) (bandBottomRegular R s hs) (bandTopRegular R s hs)
  have hpair : ContMDiff (𝓡∂ 4) (𝓘(ℝ,ℝ).prod nativeModel) ∞
      (fun x : FullLevel U g s => (s-t,x.val)) := contMDiff_const.prodMk hincl
  exact (actualFullLevel_contMDiff_iff U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    le_rfl).mpr (B.smooth.comp hpair)

/-- Genuine smooth level-to-level equivalence from this one actual flow. -/
def between (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (B : SmoothRegularFlow U g a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    FullLevel U g s ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ FullLevel U g t := by
  let _ := bandLevelChartedSpace R hg s hs
  let _ := bandLevelChartedSpace R hg t ht
  refine { toFun := levelMap B s hs t ht
           invFun := levelMap B t ht s hs
           left_inv := ?_
           right_inv := ?_
           contMDiff_toFun := levelMap_smooth R hg B s hs t ht
           contMDiff_invFun := levelMap_smooth R hg B t ht s hs }
  · intro x
    apply Subtype.ext
    change B.flow (B.flow x.val (s-t)) (t-s)=x.val
    rw [←B.add, show (t-s)+(s-t)=0 by ring, B.zero]
  · intro x
    apply Subtype.ext
    change B.flow (B.flow x.val (t-s)) (s-t)=x.val
    rw [←B.add, show (s-t)+(t-s)=0 by ring, B.zero]

@[simp] theorem between_apply_val
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (B : SmoothRegularFlow U g a b)
    (s : ℝ) (hs : s∈Icc a b) (t : ℝ) (ht : t∈Icc a b) (x : FullLevel U g s) :
    let _ := bandLevelChartedSpace R hg s hs
    let _ := bandLevelChartedSpace R hg t ht
    (between R hg B s hs t ht x).val=B.flow x.val (s-t) := rfl

end Poincare4D.RegularLevelSmoothTransport
