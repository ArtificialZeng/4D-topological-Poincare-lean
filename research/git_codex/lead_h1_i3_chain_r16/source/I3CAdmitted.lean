import I3CGeometry
import I3CReduction

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

variable (U) in
/-- Preserve the exact germ at the attaching sphere by retaining a smaller shell. -/
def AdmittedInteriorSiteLeaf : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∃ r', Q.r < r' ∧ r' < 1 ∧
        ∀ x : Disk 2, r' < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x

variable (U) in
def AdmittedInteriorGeneralPosition : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ (r' : ℝ) (f : Disk 2 → W U), Q.r < r' ∧ r' < 1 ∧
      ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f ∧ InjOn f (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f x)) ∧
      MapsTo f (closedBall 0 r') (O ∩ interiorStratum U ∩ coreSide X mode) ∧
      ∀ x, r' < ‖x‖ → f x = Q.seed x

theorem admittedInteriorSite_of_generalPosition
    (h : AdmittedInteriorGeneralPosition U) : AdmittedInteriorSiteLeaf U := by
  intro O X N mode Q
  obtain ⟨r', f, hr, hr₁, hf, hInj, hRank, hInner, hShell⟩ := h Q
  have hs : closedBall (0 : Disk 2) 1 ∩ {x | r' < ‖x‖} ⊆
      closedBall (0 : Disk 2) 1 ∩ {x | Q.r < ‖x‖} :=
    fun _ hx => ⟨hx.1, hr.trans hx.2⟩
  let Q' : InteriorDiskRequest O X N mode :=
    { Q with
      r := r'
      r_nonneg := Q.r_nonneg.trans hr.le
      r_lt_one := hr₁
      collar_smooth := Q.collar_smooth.mono (fun _ hx => hr.trans hx)
      collar_inj := Q.collar_inj.mono hs
      collar_rank := fun _ hx => Q.collar_rank _ (hs hx) }
  obtain ⟨S, hk, hp, hO, hEq⟩ := interiorSite_of_disk_data Q' f hf hInj hRank hInner hShell
  exact ⟨S, hk, hp, hO, r', hr, hr₁, hEq⟩

def AdmittedExchangeRoutingLeaf (R : OriginalRealization U) : Prop :=
  MarkedAnnulusLeaf U → MarkedSurfaceLeaf U → AdmittedInteriorSiteLeaf U → TerminalRouting R

theorem i3GeometryW_of_admitted_leaves (R : OriginalRealization U)
    (hFinite : FinitePresentationLeaf R) (hAnnulus : MarkedAnnulusLeaf U)
    (hMarked : MarkedRelativeGeneralPosition U) (hInterior : AdmittedInteriorGeneralPosition U)
    (hRoute : AdmittedExchangeRoutingLeaf R) (hEffect : InteriorTwoBatchEffectLeaf U) :
    i3GeometryW R :=
  i3GeometryW_of_terminalRouting R hFinite
    (hRoute hAnnulus (markedSurface_of_relativeGeneralPosition hMarked)
      (admittedInteriorSite_of_generalPosition hInterior)) hEffect

end Poincare4D.H1.Handle.I3C
