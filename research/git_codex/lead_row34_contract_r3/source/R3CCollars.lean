import R3CRow3

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (OrientedCharts FourSpace ImmersedSurface identityAmbient TransverseSingleOn)

export Thm51Rows34.R2 (EmbeddedShadowAnnulus EmbeddedShadowCollar ComponentAccess basedUpperImage
  upperInclusion upperInternalInclusion circlePath CommonWordSystem BasedImageContainment
  basedContainmentNoLinkingTarget theorem41Target theorem42Target theorem43Target theorem44Target
  embeddedShadowTarget AnnulusCircle rootIn annulusStrip closedCollar AnnulusUnionNegligible
  RootChartsCompatible UnmarkedInternalTower rootNormalizationTarget connectedExteriorNormalizationTarget)
export Row4Design (embeddedShadowStrong collarCount)

/-- Regularity and transverse incidence use the open strip. The ends retain their exact reads. -/
def annulusInterior (Q : LevelTree) (a : PortIndex Q 3) : Set (AnnulusCircle Q a × ℝ) :=
  {p | p.2 ∈ Ioo 0 1}

/-- An embedded one-sided push of the named torus inside the same closed collar. -/
structure CollarTorusPush {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    {A : Type} [TopologicalSpace A] (original : C(A,Stage Q 3)) where
  track : C(unitInterval × A, Stage Q 3)
  embedding : IsEmbedding track
  initial : ∀ z, track (0,z) = original z
  in_collar : range track ⊆ closedCollar I
  off_boundary : ∀ (t : unitInterval), 0 < (t : ℝ) → ∀ z, track (t,z) ∉ physicalBoundary Q 3

def CollarTorusPush.inward {Q T : LevelTree} {I : InternalTower Q 3 T 3}
    {A : Type} [TopologicalSpace A] {original : C(A,Stage Q 3)}
    (K : CollarTorusPush I original) : C(A,Stage Q 3) :=
  K.track.comp ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩

/-- Corrected annulus with prescribed shadow boundary. A smooth extension into the
containing root handle defines tangent planes even at the two boundary circles. -/
structure CorrectedAnnulus {Q T : LevelTree} (I : InternalTower Q 3 T 3)
    (charts : OrientedCharts FourSpace (Handle Q)) (a : PortIndex Q 3)
    (shadow : EmbeddedShadowAnnulus I 3 le_rfl a) where
  annulus : C(AnnulusCircle Q a × unitInterval,Stage Q 3)
  extension : C(AnnulusCircle Q a × ℝ,Handle Q)
  extension_eq : ∀ z (t : unitInterval), extension (z,(t : ℝ)) = (annulus (z,t)).val
  immersion : ImmersedSurface (identityAmbient charts) extension
  regular : annulusInterior Q a ⊆ immersion.source.regular
  boundary_eq : ∀ z, annulus (z,0) = shadow.annulus (z,0) ∧
    annulus (z,1) = shadow.annulus (z,1)
  in_collar : range annulus ⊆ closedCollar I

/-- One corrected collar at F1369–1378. Immersed annuli have transverse Kronecker
incidence with the named tori and geometric immersed spherical duals. -/
structure ImmersedCleanCollar {Q T : LevelTree} (S : SmoothStage Q 3) (I : InternalTower Q 3 T 3) where
  charts : OrientedCharts FourSpace (Handle Q)
  compatible : RootChartsCompatible S charts
  shadows : EmbeddedShadowCollar I 3 le_rfl
  annuli : ∀ a : PortIndex Q 3, CorrectedAnnulus I charts a (shadows.annuli a)
  torus : ∀ a : PortIndex Q 3,
    CollarTorusPush I (distinguishedTorus Q 3 3 le_rfl a.1 a.2)
  torus_immersion : ∀ a : PortIndex Q 3, ImmersedSurface (identityAmbient charts)
    ((rootIn Q 3).comp (torus a).inward)
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  incidence : ∀ a, TransverseSingleOn (annuli a).immersion (torus_immersion a)
    (annulusInterior Q a) univ
  other_torus : ∀ a b, a ≠ b →
    Disjoint (range (annuli a).annulus) (range (distinguishedTorus Q 3 3 le_rfl b.1 b.2))
  other_inward_torus : ∀ a b, a ≠ b →
    Disjoint (range (annuli a).annulus) (range (torus b).inward)
  disjoint : ∀ a b, a ≠ b → Disjoint (range (annuli a).annulus) (range (annuli b).annulus)
  sphere : PortIndex Q 3 → C(CylinderSphere,Stage Q 3)
  sphere_collar : ∀ a, range (sphere a) ⊆ closedCollar I
  sphere_immersion : ∀ a, ImmersedSurface (identityAmbient charts) ((rootIn Q 3).comp (sphere a))
  sphere_regular : ∀ a, (sphere_immersion a).source.regular = univ
  geometric_dual : ∀ a, TransverseSingleOn (sphere_immersion a) (annuli a).immersion
    univ (annulusInterior Q a)
  other_annulus : ∀ a b, a ≠ b → Disjoint (range (sphere a)) (range (annuli b).annulus)
  negligible_union : AnnulusUnionNegligible
    {x : I.Outside | ∃ a, x.val ∈ range (annuli a).annulus}

/-- The corrected single-collar configuration. Iteration into a compatible collar
chain is a separate open construction. -/
def cleanCollarTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∃ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      BlockPin G' ∧ I.IsSmooth G.smoothStage G'.smoothStage ∧
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) ∧ I.Negligible G.spines ∧
      BasedImageContainment I G.spines ∧ Nonempty (ImmersedCleanCollar G.smoothStage I)

/-- The `(m+1)`-stage tower of an `(m+2)`-stage tower with a compatible smooth structure. -/
structure RestrictedTower {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1)) where
  tower : GeometricTower Q m
  spines_eq : tower.spines = restrictSpines (Nat.le_succ m) G.spines

/-- **B8a.** -/
def restrictTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m+1)), BlockPin G → Nonempty (RestrictedTower G)

/-- **B8c.** Correction of the shadow annuli in ONE collar (F:1369–1378): same internal tower, same shadows. -/
def collarCorrectionTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∀ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      BlockPin G' → I.IsSmooth G.smoothStage G'.smoothStage →
      I.Agreement G.spines G'.spines 2 (by norm_num) (by norm_num) → I.Negligible G.spines →
      BasedImageContainment I G.spines → ∀ S : EmbeddedShadowCollar I 3 le_rfl,
        ∃ C : ImmersedCleanCollar G.smoothStage I, C.shadows = S

/-- The clean configuration of one collar with strong agreement. -/
def cleanCollarStrong : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G →
    ∃ R : Reembedding G 3, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible G.spines ∧
      BasedImageContainment R.into G.spines ∧ Nonempty (ImmersedCleanCollar G.smoothStage R.into)

/-- A corrected collar of `I' : T' ⊂ Q'` whose annuli are indexed by the fifth-stage ports of the ORIGINAL
tree `Q`; `p` sends an original port to the persisting port of `Q'`.  Field types follow
`R2.ImmersedCleanCollar`; the ends of the annuli lie on the two boundaries of the collar. -/
structure PortCollar {Q' T' : LevelTree} (S' : SmoothStage Q' 3) (I' : InternalTower Q' 3 T' 3)
    (Q : LevelTree) (p : PortIndex Q 3 → PortIndex Q' 3) where
  charts : OrientedCharts FourSpace (Handle Q')
  compatible : RootChartsCompatible S' charts
  annulus : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q' 3)
  extension : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × ℝ,Handle Q')
  extension_eq : ∀ a z (t : unitInterval), extension a (z,(t : ℝ)) = (annulus a (z,t)).val
  immersion : ∀ a, ImmersedSurface (identityAmbient charts) (extension a)
  regular : ∀ a, annulusInterior Q a ⊆ (immersion a).source.regular
  in_collar : ∀ a, range (annulus a) ⊆ closedCollar I'
  top_mem : ∀ a z, annulus a (z,1) ∈ physicalBoundary Q' 3
  bottom_mem : ∀ a z, annulus a (z,0) ∈ I'.into '' physicalBoundary T' 3
  torus : ∀ a : PortIndex Q 3,
    CollarTorusPush I' (distinguishedTorus Q' 3 3 le_rfl (p a).1 (p a).2)
  torus_immersion : ∀ a : PortIndex Q 3, ImmersedSurface (identityAmbient charts)
    ((rootIn Q' 3).comp (torus a).inward)
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  incidence : ∀ a, TransverseSingleOn (immersion a) (torus_immersion a) (annulusInterior Q a) univ
  other_torus : ∀ a b, a ≠ b →
    Disjoint (range (annulus a)) (range (distinguishedTorus Q' 3 3 le_rfl (p b).1 (p b).2))
  other_inward_torus : ∀ a b, a ≠ b →
    Disjoint (range (annulus a)) (range (torus b).inward)
  disjoint : ∀ a b, a ≠ b → Disjoint (range (annulus a)) (range (annulus b))
  sphere : PortIndex Q 3 → C(CylinderSphere,Stage Q' 3)
  sphere_collar : ∀ a, range (sphere a) ⊆ closedCollar I'
  sphere_immersion : ∀ a, ImmersedSurface (identityAmbient charts) ((rootIn Q' 3).comp (sphere a))
  sphere_regular : ∀ a, (sphere_immersion a).source.regular = univ
  geometric_dual : ∀ a, TransverseSingleOn (sphere_immersion a) (immersion a) univ (annulusInterior Q a)
  other_annulus : ∀ a b, a ≠ b → Disjoint (range (sphere a)) (range (annulus b))
  negligible_union : AnnulusUnionNegligible {x : I'.Outside | ∃ a, x.val ∈ range (annulus a)}

/-- The chain `T^{w+1} ⊂ … ⊂ T¹ ⊂ T⁰` of F:1344–1350 with its `w+1` corrected collars.
`stage j` is `T^{j+1}` inside `T⁰`; `step j` is `T^{j+2} ⊂ T^{j+1}`. -/
structure CollarChain {Q : LevelTree} (G : GeometricTower Q 3) (w : ℕ) where
  stage : Fin (w+1) → Reembedding G 3
  first_agrees : (stage 0).AgreesUpTo 2 (by norm_num) (by norm_num)
  first_negligible : (stage 0).into.Negligible G.spines
  first_based : BasedImageContainment (stage 0).into G.spines
  first_collar : ImmersedCleanCollar G.smoothStage (stage 0).into
  step : ∀ j : Fin w, InternalTower (stage j.castSucc).tree 3 (stage j.succ).tree 3
  step_comp : ∀ (j : Fin w) x,
    (stage j.succ).into.into x = (stage j.castSucc).into.into ((step j).into x)
  step_smooth : ∀ j : Fin w,
    (step j).IsSmooth (stage j.castSucc).tower.smoothStage (stage j.succ).tower.smoothStage
  step_agrees : ∀ (j : Fin w) (i : ℕ) (hi : i ≤ 2),
    (step j).Agreement (stage j.castSucc).tower.spines (stage j.succ).tower.spines i
      (hi.trans (by norm_num)) (hi.trans (by norm_num))
  step_negligible : ∀ j : Fin w, (step j).Negligible (stage j.castSucc).tower.spines
  step_based : ∀ j : Fin w, BasedImageContainment (step j) (stage j.castSucc).tower.spines
  port : ∀ j : Fin w, PortIndex Q 3 → PortIndex (stage j.castSucc).tree 3
  port_injective : ∀ j, Function.Injective (port j)
  later : ∀ j : Fin w, PortCollar (stage j.castSucc).tower.smoothStage (step j) Q (port j)
  annulus : Fin (w+1) → ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q 3)
  annulus_zero : ∀ a, annulus 0 a = (first_collar.annuli a).annulus
  annulus_succ : ∀ (j : Fin w) a q,
    annulus j.succ a q = (stage j.castSucc).into.into ((later j).annulus a q)
  matched : ∀ (j : Fin w) a z, annulus j.succ a (z,1) = annulus j.castSucc a (z,0)

/-- **B8 (step).** One more application of Theorem 4.2 with its corrected collar. -/
def collarChainStepTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → ∀ w : ℕ,
    Nonempty (CollarChain G w) → Nonempty (CollarChain G (w+1))

/-- **B8.** -/
def collarChainTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → ∀ w : ℕ, Nonempty (CollarChain G w)

/-! ## B9, B10: the triangular stage and the Addendum to Theorem 3.2 (F:1379–1471, F:1195–1202) -/

/-- Freedman's `V₅¹ = nbd(T₄^w ∪ δ¹ ∪ … ∪ δ^{m+s})` (F:1441–1446) by the properties that are used. -/
structure TriangularStage {Q : LevelTree} (G : GeometricTower Q 4) (G₃ : RestrictedTower (m := 3) G) where
  carrier : Set (Stage Q 4)
  compact : IsCompact carrier
  charts : ChartedSpace (EuclideanHalfSpace 4) ↥carrier
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ ↥carrier
  smooth : letI := charts; letI := G.smoothStage.charts
    SmoothEmbedding4 (Subtype.val : ↥carrier → Stage Q 4)
  spine_mem : lowerSpine G.spines 2 ⊆ carrier
  null : ∀ (x : Stage Q 4) (γ : Path x x), range γ ⊆ carrier → γ.Homotopic (Path.refl x)
  inner : Reembedding G₃.tower 3
  inner_agrees : inner.AgreesUpTo 2 (by norm_num) (by norm_num)
  inner_mem : stageMap Q (Nat.le_succ 3) '' range inner.into.into ⊆ carrier
  core_mem : lowerSpine G.spines 0 ⊆ stageMap Q (Nat.le_succ 3) '' range inner.into.into
  outside_connected : PathConnectedSpace ↥(carrier \ (stageMap Q (Nat.le_succ 3) '' range inner.into.into))
  outside_bijective : ∀ x, Function.Bijective (FundamentalGroup.map (diffInclusion carrier core_mem) x)
  upper_null : ∀ (x : ↥(carrier \ lowerSpine G.spines 0)) (γ : Path x x),
    (∀ t, (γ t).val ∈ stageMap Q (Nat.le_succ 3) '' (inner.into.into '' upperPart inner.tree 3)) →
      γ.Homotopic (Path.refl x)

/-- **B9.** From the collar chain to the triangular stage around its last tower. -/
def triangularStageTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G → ∀ G₃ : RestrictedTower (m := 3) G,
    ∀ C : CollarChain G₃.tower (collarCount Q),
      ∃ V : TriangularStage G G₃, V.inner = C.stage (Fin.last _)

/-- **B10 (five stages).** Addendum to Theorem 3.2 inside `V − C₁`; `T₅¹ = T₁⁰ ∪ T₂₋₅` (F:1453–1456). -/
def addendumFiveTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 4), BlockPin G → ∀ (G₃ : RestrictedTower (m := 3) G)
    (V : TriangularStage G G₃),
      ∃ R : Reembedding G 4, R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧
        R.into.Negligible G.spines ∧ range R.into.into ⊆ V.carrier

end Poincare4D.Row34R3
