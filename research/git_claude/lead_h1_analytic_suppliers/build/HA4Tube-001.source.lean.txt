import HA3Collar

/-!
# HA4Tube — PROVED assemblies (no analytic content)

* `ht_oneCoreTubularTarget_of_parts`: the five frozen statements T1, T2a, T2b, T3, T4 of
  `HA2Statements` give the frozen one-core tubular supplier.  The mixed placement needs nothing
  (`HA1Mixed`); the support is the collar region `C.G` of the given `CollarData` (its flows are
  not used).
* `hcCompactLevelCollarsTarget_of_parts`: S1-L and S1-G give the compact level collars.
* `handleCollar_and_tubular_of_parts`: both frozen HA0 sub-leaves HA0a, HA0b from the seven parts.
None of the seven parts is proved here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Enlarging the support of a tube. -/
def HTLocalTube.mono {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
    {G V : Set (W U)} (T : HTLocalTube S G) (hGV : G ⊆ V) : HTLocalTube S V where
  tube := T.tube
  smooth := T.smooth
  isOpen_image := T.isOpen_image
  inv := T.inv
  inv_smooth := T.inv_smooth
  left_inv := T.left_inv
  core := T.core
  face := T.face
  off_face := T.off_face
  in_V := T.in_V.trans hGV
  adapted := T.adapted

/-- **PROVED assembly.** Supplier 2 from the five frozen parts. -/
theorem ht_oneCoreTubularTarget_of_parts (hflow : ha_flowRegularityTarget U)
    (hchart : ha_centerChartTarget U) (hfield : ha_radialFieldTarget U)
    (hshrink : ha_shrinkTubeTarget U) (hadapt : ha_adaptTubeTarget U) :
    ht_oneCoreTubularTarget U := by
  intro X N S V C
  have hdisk : S.disk ⊆ C.G := C.cores 0
  obtain ⟨χ⟩ := hchart X N S C.G C.isOpen hdisk
  obtain ⟨R⟩ := hfield X N S C.G C.isOpen hdisk
  obtain ⟨T0⟩ := hshrink hflow X N S C.G C.isOpen χ R
  obtain ⟨T⟩ := hadapt hflow X N S C.G C.isOpen T0
  exact ⟨T.mono C.sub⟩

/-- **PROVED assembly.** Supplier 1 from the local field statement and the gluing statement. -/
theorem hcCompactLevelCollarsTarget_of_parts (hlocal : ha_localLevelFieldTarget U)
    (hglue : ha_glueLevelFieldTarget U) : hcCompactLevelCollarsTarget U :=
  hcCompactLevelCollarsTarget_of_levelField (hglue hlocal)

/-- **PROVED assembly.** The frozen HA0a and HA0b from the seven frozen parts. -/
theorem handleCollar_and_tubular_of_parts (hlocal : ha_localLevelFieldTarget U)
    (hglue : ha_glueLevelFieldTarget U) (hflow : ha_flowRegularityTarget U)
    (hchart : ha_centerChartTarget U) (hfield : ha_radialFieldTarget U)
    (hshrink : ha_shrinkTubeTarget U) (hadapt : ha_adaptTubeTarget U) :
    handleCollarTarget U ∧ handleTubularTarget U :=
  ⟨handleCollarTarget_holds_of_compactLevelCollars
      (hcCompactLevelCollarsTarget_of_parts hlocal hglue),
    handleTubularTarget_of_oneCore
      (ht_oneCoreTubularTarget_of_parts hflow hchart hfield hshrink hadapt)⟩

end Poincare4D.H1.Handle
