import SimultaneousFiniteTransversality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming TransverseSphereIntersections
  ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
  ActualRegularMiddleLevelBoundary ActualRegularMiddleLevelSmooth

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (t : ℝ)

/-- The literal TWO physical ends in the original full level. -/
def actualPhysicalEnds : Set (FullLevel U g t) :=
  {x | x.val∈range (bottom (U:Set P)) ∪ range (top (U:Set P))}

omit [T2Space P] in
/-- Closedness comes from the genuine boundary of the ORIGINAL native W,
then the literal original level inclusion. No desired support is assumed. -/
theorem actualPhysicalEnds_closed : IsClosed (actualPhysicalEnds U g t) := by
  change IsClosed ((Subtype.val : FullLevel U g t→CappedCylinder (U:Set P)) ⁻¹'
    (range (bottom (U:Set P)) ∪ range (top (U:Set P))))
  rw [←CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  exact (nativeModel.isClosed_boundary (M:=CappedCylinder (U:Set P))
    (n:=∞) (by norm_num)).preimage continuous_subtype_val

variable (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) {a b : ℝ}
  (R : RegularBand U g a b) (ht : t∈Icc a b)

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  (r : ι→ℝ) (hr : ∀i,0<r i) (O : ι→Opens (FullLevel U g t))

/-- On the SAME actual canonical full level, original native-interior zero
geometry supplies protection of BOTH physical ends internally. Original
same-level pairwise disjointness remains explicit; no global middle-family
placement or separation is invented. -/
theorem exists_actual_level_simultaneous_ambient_protecting_ends :
    let _ := bandLevelChartedSpace R hg t ht
    let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
      (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
    ∀(T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i)
    (f : κ→CellBoundary 3→FullLevel U g t) (ε : ι→ℝ)
    (_hpair : Pairwise (fun i j=>Disjoint (range (tubeZeroSphere (hr i) (O i) (T i)))
      (range (tubeZeroSphere (hr j) (O j) (T j)))))
    (_hNative : ∀i u,nativeModel.IsInteriorPoint (tubeZeroSphere (hr i) (O i) (T i) u).val)
    (_hε : ∀i,0<ε i) (_hf : ∀j,ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f j))
    (_Cf : ∀j,OriginalSmoothSphereTubes.ContinuousNormalFrame (f j)),
    ∃D : FiniteParallelData r O T (actualPhysicalEnds U g t) f ε,
      ContMDiff ((𝓡∂ 4).prod 𝓘(ℝ,ℝ)) (𝓡∂ 4) ∞
        (fun p : FullLevel U g t×ℝ=>simultaneousAmbient D p.2 p.1) ∧
      (∀τ x,x.val∈range (bottom (U:Set P)) ∪ range (top (U:Set P))→
        simultaneousAmbient D τ x=x) ∧
      (∀i u,simultaneousAmbient D 1 (tubeZeroSphere (hr i) (O i) (T i) u)=
        normalSlice (O i) (T i) (D.normal i) u) ∧
      (∀i j u v (h : movedSphere hr D i u=f j v),MeetTransverseAt (movedSphere hr D i) (f j) u v h) ∧
      (∀i j,{q : CellBoundary 3×CellBoundary 3 | movedSphere hr D i q.1=f j q.2}.Finite) ∧
      ∀i j,(range (movedSphere hr D i)∩range (f j)).Finite := by
  let _ := bandLevelChartedSpace R hg t ht
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g t) := actualFullLevel_isManifold U g hg t
    (bandInteriorRegular R t ht) (bandBottomRegular R t ht) (bandTopRegular R t ht)
  dsimp only
  intro T f ε hpair hNative hε hf Cf
  have hzero : ∀i u,tubeZeroSphere (hr i) (O i) (T i) u∉actualPhysicalEnds U g t := by
    intro i u hmem
    have hn := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint
      (tubeZeroSphere (hr i) (O i) (T i) u).val).mp (hNative i u)
    apply hn
    change (tubeZeroSphere (hr i) (O i) (T i) u).val∈nativeModel.boundary (CappedCylinder (U:Set P))
    rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hmem
  obtain ⟨D,_hcompact,_h0,hsm,_hoff,hpoint,_hpair,htrans,hparam,hpoints,hfixed⟩ :=
    exists_simultaneous_finite_ambient_transversality hr hpair
      (actualPhysicalEnds_closed U g t) hzero hε hf Cf
  exact ⟨D,hsm,hfixed,hpoint,htrans,hparam,hpoints⟩

end Poincare4D.SimultaneousFiniteAmbientTransversality
