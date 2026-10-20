import ActualEnlargedTailRelativeCollapse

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


/-- GENUINE added-branch geometry: keep the SAME whole normal and clock labels
and vary only the actual axial I-coordinate to the old zero foot. The actual
curve is continuous on ALL I and contains the original whole branchpoint. -/
theorem branch_component_contains_old (s : Sum Ib Jt)
    (z : WholeHalfHandleDomain (handleRadius F s)) :
    ∃ a : Aold R m, gluedOldPoint F a ∈ connectedComponent (gluedBranchPoint F s z) := by
  let γ : I → Enlarged F := fun t => gluedBranchPoint F s ((t,z.1.2),z.2)
  have hγ : Continuous γ := by
    apply Continuous.subtype_mk
    exact (handleClosedEmbedding F s).continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)
  let z0 : WholeHalfHandleDomain (handleRadius F s) := ((0,z.1.2),z.2)
  have hz0 : totalHandleMap F ⟨s,z0⟩ ∈ Aold R m :=
    (handle_mem_Aold_iff_foot F s z0).mpr (Or.inl rfl)
  let a : Aold R m := ⟨totalHandleMap F ⟨s,z0⟩,hz0⟩
  have hrange : range γ ⊆ connectedComponent (gluedBranchPoint F s z) :=
    (isPreconnected_range hγ).subset_connectedComponent ⟨z.1.1,rfl⟩
  have hsame : gluedOldPoint F a = γ 0 := Subtype.ext rfl
  refine ⟨a,?_⟩
  rw [hsame]
  exact hrange ⟨0,rfl⟩

/-- EVERY actual enlarged component contains an actual old-tail point.
The source of y is the genuine old-or-whole gluing quotient, not an assumed
connectedness statement or a replacement product model. -/
theorem component_contains_old (y : Enlarged F) :
    ∃ a : Aold R m, gluedOldPoint F a ∈ connectedComponent y := by
  obtain ⟨q,rfl⟩ := (glueHomeomorph F).surjective y
  refine Quotient.inductionOn q ?_
  intro x
  cases x with
  | inl a =>
    change ∃ b : Aold R m, gluedOldPoint F b ∈ connectedComponent (gluedOldPoint F a)
    exact ⟨a,mem_connectedComponent⟩
  | inr p =>
    rcases p with ⟨s,z⟩
    change ∃ a : Aold R m, gluedOldPoint F a ∈ connectedComponent (gluedBranchPoint F s z)
    exact branch_component_contains_old F s z

/-- The ENTIRE same old component embeds in the actual enlarged component,
not only its one selected old point. This is needed for both-end contact and
for transfer of the genuine old component's noncompactness. -/
theorem old_component_ambient_subset (y : Enlarged F) (a : Aold R m)
    (ha : gluedOldPoint F a ∈ connectedComponent y) :
    connectedComponentIn (Aold R m) a.val ⊆
      (Subtype.val : Enlarged F → CappedCylinder (U:Set P)) '' connectedComponent y := by
  have hold : Continuous (gluedOldPoint F) := continuous_subtype_val.subtype_mk _
  have heq : connectedComponent (gluedOldPoint F a) = connectedComponent y :=
    (connectedComponent_eq ha).symm
  rw [connectedComponentIn_eq_image a.property]
  rintro z ⟨b,hb,rfl⟩
  refine ⟨gluedOldPoint F b,?_,rfl⟩
  have h := hold.mapsTo_connectedComponent a hb
  rwa [heq] at h

/-- Each component of the NEW actual enlarged tail meets BOTH literal physical
ends. New-branch-to-old geometry above is genuine new input; the old component
both-end contact is faithfully reused from first-improvement geometry. -/
theorem component_meets_both_ends (y : Enlarged F) :
    (∃ p : P, bottom (U:Set P) p ∈
      (Subtype.val : Enlarged F → CappedCylinder (U:Set P)) '' connectedComponent y) ∧
    (∃ q : U, top (U:Set P) q ∈
      (Subtype.val : Enlarged F → CappedCylinder (U:Set P)) '' connectedComponent y) := by
  obtain ⟨a,ha⟩ := component_contains_old F y
  obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := retained_component_meets_both_ends R m a.val a.property
  have hsub := old_component_ambient_subset F y a ha
  exact ⟨⟨p,hsub hp⟩,⟨q,hsub hq⟩⟩

/-- No compact component has been created by adding the actual whole branches.
A compact NEW component would compactify its contained SAME old noncompact
closed component, contradicting the actual original retained predicate. -/
theorem component_noncompact (y : Enlarged F) : ¬ IsCompact (connectedComponent y) := by
  obtain ⟨a,ha⟩ := component_contains_old F y
  intro hc
  have hclosed : IsClosed (connectedComponentIn (Aold R m) a.val) := by
    rw [connectedComponentIn_eq_image a.property]
    exact (Aold_closed R m).isClosedMap_subtype_val _ isClosed_connectedComponent
  have hcompact : IsCompact (connectedComponentIn (Aold R m) a.val) :=
    (hc.image continuous_subtype_val).of_isClosed_subset hclosed
      (old_component_ambient_subset F y a ha)
  exact retained_component_noncompact R m a.val a.property hcompact

end Poincare4D.ActualAugmentedTailComponents
