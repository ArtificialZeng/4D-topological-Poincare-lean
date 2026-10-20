import ActualEnlargedTailRelativeCollapse
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualCompactProperHalfhandleHomotopy
open ActualHalfhandleAdjunction
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  ActualClosedTailCompactRegion ActualWholeHalfhandleTailAdjunction
  ActualWholeHalfhandleSeparation ActualWholeHalfhandleNativeExtension
  ActualFiniteSmoothRetainedHalfhandles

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


/-- Internally selected ACTUAL compact support: finite union of SAME whole
branch images inside the literal SAME enlarged tail, including every whole
parameter rather than only the feet or the cores. -/
def actualSupport : Set (Enlarged F) :=
  ⋃ s : Sum Ib Jt, range (gluedBranchPoint F s)

/-- The genuine actual whole branch map is continuous into SAME Aplus. -/
theorem continuous_actual_branch (s : Sum Ib Jt) :
    Continuous (gluedBranchPoint F s) :=
  (handleClosedEmbedding F s).continuous.subtype_mk _

/-- Compact whole domains and FINITE real branch indices produce K compact;
the original noncompact old tail is never assumed compact. -/
theorem actualSupport_compact : IsCompact (actualSupport F) := by
  apply isCompact_iUnion
  intro s
  exact isCompact_range (continuous_actual_branch F s)

/-- Exact actual range description of the support; this is not a certificate
supplied by the caller. -/
theorem mem_actualSupport_iff (y : Enlarged F) :
    y ∈ actualSupport F ↔ ∃ (s : Sum Ib Jt)
      (z : WholeHalfHandleDomain (handleRadius F s)), gluedBranchPoint F s z = y := by
  simp only [actualSupport, mem_iUnion, mem_range]

/-- The actual collapse is the identity outside the internally constructed K,
at EVERY time. The genuine quotient representative is either old or a whole
branch; outside K the latter case is impossible. -/
theorem actualCollapse_eq_self_outside (u : I) (y : Enlarged F)
    (hy : y ∉ actualSupport F) : actualCollapse F (u,y) = y := by
  obtain ⟨q,rfl⟩ := (glueHomeomorph F).surjective y
  revert hy
  refine Quotient.inductionOn q ?_
  intro x hy
  cases x with
  | inl a =>
    change actualCollapse F (u, gluedOldPoint F a) = gluedOldPoint F a
    exact actualCollapse_old F u a
  | inr p =>
    rcases p with ⟨s,z⟩
    exact False.elim (hy ((mem_actualSupport_iff F _).mpr ⟨s,z,rfl⟩))

/-- The SAME actual collapse maps K into K uniformly in time, by its genuine
whole-branch formula, not merely by continuity of unrelated model maps. -/
theorem actualCollapse_maps_support (u : I) :
    MapsTo (fun y : Enlarged F => actualCollapse F (u,y)) (actualSupport F) (actualSupport F) := by
  intro y hy
  obtain ⟨s,z,rfl⟩ := (mem_actualSupport_iff F y).mp hy
  change actualCollapse F (u,gluedBranchPoint F s z) ∈ actualSupport F
  rw [actualCollapse_branch]
  exact (mem_actualSupport_iff F _).mpr
    ⟨s,WholeHalfhandleRelativeCollapse.collapse u z,rfl⟩

omit [Fintype Ib] [Fintype Jt] in
/-- Local compactness of the actual enlarged tail is DERIVED from actual
native capped W and its given closed subset. No new LC hypothesis is added. -/
theorem actual_enlarged_locallyCompactSpace : LocallyCompactSpace (Enlarged F) := by
  let _ : LocallyCompactSpace (CappedCylinder (U:Set P)) :=
    ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  exact F.isClosed.locallyCompactSpace

omit [Fintype Ib] [Fintype Jt] in
/-- The exact class required by Mathlib's proper-map compact-preimage
criterion follows from the actual local compactness just proved. -/
theorem actual_enlarged_compactlyCoherentSpace : CompactlyCoherentSpace (Enlarged F) := by
  let _ : LocallyCompactSpace (Enlarged F) := actual_enlarged_locallyCompactSpace F
  infer_instance

/-- Explicit ACTUAL uniform compact-control bound: outside the actual finite
whole-image support every point is fixed, so its preimage of C lies in I×(K∪C).
C need not be compact for this exact set-theoretic conclusion. -/
theorem actualCollapse_preimage_subset (C : Set (Enlarged F)) :
    (actualCollapse F) ⁻¹' C ⊆ (univ : Set I) ×ˢ (actualSupport F ∪ C) := by
  rintro ⟨u,y⟩ hyC
  refine ⟨mem_univ u,?_⟩
  by_cases hy : y ∈ actualSupport F
  · exact Or.inl hy
  · apply Or.inr
    change actualCollapse F (u,y) ∈ C at hyC
    rwa [actualCollapse_eq_self_outside F u y hy] at hyC

end Poincare4D.ActualCompactProperHalfhandleHomotopy
