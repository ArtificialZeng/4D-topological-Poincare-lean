import RequestBridgeTarget

/-! Elementary request assembly on supplied data. Original theorem INCOMPLETE.
No H3, request-production, placement or H4 existence node is proved. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.Section10RequestBridge
open Section10Skeleton Section10SkeletonR3 OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {B : BlueprintR3 E} {T : RawMiddle B} {N : PassNormalization T}
  {C : PostPassConfiguration N} {X : PostPassTowers N C}

/-- Compatibility restriction keeps the SAME normalization and passed D maps. -/
def PassNormalization.toLegacy (N : PassNormalization T) {C : PostPassConfiguration N}
    (X : PostPassTowers N C) : PassNormalizationR3 (T.withPostPass X) where
  basis := N.basis
  matching := N.matching
  delta := N.delta
  descending := N.descending
  embedded := N.embedded

theorem passed_descending_preserved (i : ℕ) (k : Fin (B.raw.Xhandles i).three) :
    (N.toLegacy X).descending i k = N.descending i k := rfl

theorem augmented_ascending_preserved (i : ℕ) (a : AIndex T i)
    (p : (T.Xsystem i).domain a) :
    (ascending T i a p).val = ((T.Xsystem i).ascending a p).val := rfl

/-- Restrict to the legacy H4 API with exactly these request records. -/
def RequestFamily.toLegacy (J : RequestFamily N C X) : RequestFamilyR3 (T.withPostPass X) where
  Brequest := J.Brequest
  Xrequest := J.Xrequest
  Bsource := J.Bsource
  Btarget := J.Btarget
  Xsource := X.source_tower
  Xtarget := X.target_tower

theorem requestBridgeTarget_holds (J : RequestFamily N C X) : requestBridgeTarget J :=
  ⟨J.toLegacy, fun _ _ => rfl, fun _ _ => rfl⟩

theorem bridge_Brequest (J : RequestFamily N C X) (i : ℕ) (j : Fin (T.Bconstructed i).count) :
    J.toLegacy.Brequest i j = J.Brequest i j := rfl

theorem bridge_Xrequest (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    J.toLegacy.Xrequest i j = J.Xrequest i j := rfl

theorem bridge_XsourceFrame (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.toLegacy.Xrequest i j).sourceFrame = X.sourceFrame i j := rfl

theorem bridge_XtargetFrame (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.toLegacy.Xrequest i j).targetFrame = X.targetFrame i j := rfl

theorem bridge_Xflow (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.toLegacy.Xrequest i j).flow = (J.Xmorse i j).flow := rfl

theorem bridge_Xradius (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.toLegacy.Xrequest i j).radius = (J.Xmorse i j).radius := rfl

theorem bridge_Xprotected (J : RequestFamily N C X) (i : ℕ) (j : Fin (X.XT i).count) :
    (J.toLegacy.Xrequest i j).protectedSet = (J.Xmorse i j).protectedSet := rfl

/-- Explicit conditional H4 transport; the supplied return family does all
of the geometric work. It is consumed without reselection. -/
theorem h4RequestTarget_of_returns (J : RequestFamily N C X)
    (H : ReturnedFamilyR3 J.toLegacy) : h4RequestTarget J :=
  ⟨J.toLegacy, fun _ _ => rfl, fun _ _ => rfl, ⟨H⟩⟩

end Poincare4D.Section10RequestBridge
