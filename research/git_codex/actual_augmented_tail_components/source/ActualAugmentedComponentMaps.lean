import ActualAugmentedComponentGeometry
import ActualRetainedComponentMaps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualAugmentedTailComponents
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

variable {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
variable {m : ℕ}
variable {Db : Ib → Set P} {pb qb : Ib → P}
variable {Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i)}
variable {Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (R.inputs.level m)
  {x | bottom (U:Set P) x ∈ retainedSet R m}}
variable {Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P))}
variable {Dt : Jt → Set U} {pt qt : Jt → U}
variable {Tt : ∀ j, RegularArcTube (Dt j) (pt j) (qt j)}
variable {Ct : ∀ j, CollaredNeatTube (Tt j) R.top_function (R.inputs.level m)
  {x | top (U:Set P) x ∈ retainedSet R m}}
variable {Ht : ∀ j, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P))}

variable (F : FiniteSmoothRetainedFamily R m Tb Cb Hb Tt Ct Ht)


variable {X : Type} [TopologicalSpace X]

/-- The literal physical trace of SAME actual Aplus under a genuine end map. -/
def augmentedPhysicalTrace (e : C(X,CappedCylinder (U:Set P))) : Set X :=
  e ⁻¹' Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated)

/-- Genuine continuous inclusion of the actual physical trace into SAME Aplus. -/
def augmentedPhysicalToA (e : C(X,CappedCylinder (U:Set P))) :
    C(augmentedPhysicalTrace F e,Enlarged F) where
  toFun x := ⟨e x.val,x.property⟩
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _

/-- The ACTUAL natural connected-component map for the enlarged tail. Its target
is Enlarged F, not the OLD retained tail. The existing quotient adapter is reused. -/
def augmentedComponentMap (e : C(X,CappedCylinder (U:Set P))) :
    ConnectedComponents (augmentedPhysicalTrace F e) → ConnectedComponents (Enlarged F) :=
  ActualPhysicalForestConnectivity.componentMap (augmentedPhysicalToA F e)

@[simp] theorem augmentedComponentMap_mk (e : C(X,CappedCylinder (U:Set P)))
    (x : augmentedPhysicalTrace F e) :
    augmentedComponentMap F e (ConnectedComponents.mk x) =
      ConnectedComponents.mk (augmentedPhysicalToA F e x) := rfl

/-- True bottom component-surjectivity for the NEW actual enlarged tail.
It uses the newly proved added-branch-to-old component geometry above. -/
theorem augmented_bottom_component_map_surjective :
    Surjective (augmentedComponentMap F (bottom (U:Set P))) := by
  intro c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p,z,hz,hzp⟩ := (component_meets_both_ends F y).1
  have hpA : bottom (U:Set P) p ∈
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
    rw [← hzp]
    exact z.property
  let x : augmentedPhysicalTrace F (bottom (U:Set P)) := ⟨p,hpA⟩
  refine ⟨ConnectedComponents.mk x,?_⟩
  change ConnectedComponents.mk (augmentedPhysicalToA F (bottom (U:Set P)) x) =
    ConnectedComponents.mk y
  apply ConnectedComponents.coe_eq_coe'.mpr
  have heq : z = augmentedPhysicalToA F (bottom (U:Set P)) x := Subtype.ext hzp
  rwa [heq] at hz

/-- True U-valued top component-surjectivity for the SAME new Aplus. -/
theorem augmented_top_component_map_surjective :
    Surjective (augmentedComponentMap F (top (U:Set P))) := by
  intro c
  obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨p,z,hz,hzp⟩ := (component_meets_both_ends F y).2
  have hpA : top (U:Set P) p ∈
      Aplus R m (fun i => (F.Sb i).calibrated) (fun j => (F.St j).calibrated) := by
    rw [← hzp]
    exact z.property
  let x : augmentedPhysicalTrace F (top (U:Set P)) := ⟨p,hpA⟩
  refine ⟨ConnectedComponents.mk x,?_⟩
  change ConnectedComponents.mk (augmentedPhysicalToA F (top (U:Set P)) x) =
    ConnectedComponents.mk y
  apply ConnectedComponents.coe_eq_coe'.mpr
  have heq : z = augmentedPhysicalToA F (top (U:Set P)) x := Subtype.ext hzp
  rwa [heq] at hz

/-- ANY SAME selected F produces the genuine augmented-component conclusions:
new components contain actual old points, are noncompact, and both natural
physical component maps onto this NEW enlarged tail are surjective. -/
theorem actual_augmented_component_conclusions :
    (∀ y : Enlarged F, ∃ a : Aold R m,
      gluedOldPoint F a ∈ connectedComponent y) ∧
    (∀ y : Enlarged F, ¬ IsCompact (connectedComponent y)) ∧
    Surjective (augmentedComponentMap F (bottom (U:Set P))) ∧
    Surjective (augmentedComponentMap F (top (U:Set P))) :=
  ⟨component_contains_old F,component_noncompact F,
    augmented_bottom_component_map_surjective F,augmented_top_component_map_surjective F⟩

end Poincare4D.ActualAugmentedTailComponents
