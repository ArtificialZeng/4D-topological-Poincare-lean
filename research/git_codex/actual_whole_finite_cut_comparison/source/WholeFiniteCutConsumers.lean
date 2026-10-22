import WholeFiniteCutCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualWholeFiniteCutComparison
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology

/-- Literal expanded component-input target; no assumed whole-cut equivalence. -/
theorem raw_whole_finite_cut_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a)
    (n : ℕ) (sign : Fin n → Bool)
    (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
    (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign)
    (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n),
    (∀ t, L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t)) →
    (∀ t, O (outsidePort G ha t)=FiniteKinkPorts.outsidePort (T t)) →
    ∀ R : RealizedCut G a r ha, Nonempty (WholeFiniteCutComparison G a r ha n sign L O R) := wholeFiniteCutTarget_holds

/-- Literal expanded geometric-input target. The component maps and trace
squares are actual theorem outputs, not raw success inputs. -/
theorem raw_transported_whole_finite_cut_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hra : r/2<a)
    (h : S ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val=(h z.val).val)
    (χ : ℂ ≃ₜ ℂ) (hχ0 : χ 0=0)
    (hA : χ '' closedBall (0:ℂ) a=closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB : χ '' closedBall (0:ℂ) (r/2)=closedBall 0 GlobalSelfPlumbing.normalRadius)
    (hc : ∀ z, χ (Complex.conjCLE z)=Complex.conjCLE (χ z)),
    (∀ u, ‖u‖=a → χ u=(GlobalSelfPlumbing.portRadius/a) • star u) →
    (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖≤a),
      (h ⟨center (i,side)+u,interior_subset (source_interior_radius G ha (i,side)
        (by simpa [dist_eq_norm] using hu))⟩).val=
      FiniteKinkPorts.center (κ i,side)+(GlobalSelfPlumbing.portRadius/a) • star u) →
    ∀ (sign : Fin n → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change=
      KinkyPlumbing.signedSwap (sign (κ i))) →
    ∀ R : RealizedCut G a r ha,
    ∃ (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n)
      (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n)
      (L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign),
      (∀ p, (O p).1=B p.1 ∧ (O p).2.val=χ p.2.val) ∧
      (∀ (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
        (w : closedBall (0:ℂ) (r/2)),
        T ⟨(i,side),(u,w)⟩=⟨(κ i,side),(sphereTransport χ a _ hA u,setTransport χ _ _ hB w)⟩) ∧
      Nonempty (WholeFiniteCutComparison G a r ha n sign L O R) := transportedWholeFiniteCutTarget_holds

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
  {G : CompatiblePlumbingData d S P} {a r : ℝ} {ha : CutRadius G a}
  {n : ℕ} {sign : Fin n → Bool}
  {L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign}
  {O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n} {R : RealizedCut G a r ha}

/-- EVERY literal original compact parameter, not only a component trace. -/
theorem all_original_parameters_realized
    (C : WholeFiniteCutComparison G a r ha n sign L O R) (p : CompactParameters S r) :
    realizedMap R C.equiv (C.equiv (R.cut.symm (Quotient.mk _ p)))=G.H p.val := by
  unfold realizedMap
  simp only [Function.comp_apply]
  rw [C.equiv.symm_apply_apply,R.cut.apply_symm_apply,R.realization_mk]

/-- The SAME original zero section, without selecting a new ambient map. -/
theorem all_original_zero_parameters
    (C : WholeFiniteCutComparison G a r ha n sign L O R) (p : CompactParameters S r)
    (hp : p.val.2=0) :
    realizedMap R C.equiv (C.equiv (R.cut.symm (Quotient.mk _ p)))=d p.val.1 := by
  unfold realizedMap
  simp only [Function.comp_apply]
  rw [C.equiv.symm_apply_apply,R.cut.apply_symm_apply]
  exact R.zero p hp

/-- The exact original frontier remains marked on the WHOLE glued space. -/
theorem whole_source_frontier_square (C : WholeFiniteCutComparison G a r ha n sign L O R)
    (p : CompactParameters S r) (hp : p.val.1∈frontier S) :
    C.equiv (adjunctionLower (i:=localPort G ha) (outsidePort G ha)
      (originalBoundaryOutside G ha p hp))=
      FiniteKinkPlumbing.outsideInclusion sign (O (originalBoundaryOutside G ha p hp)) :=
  C.outside_eq _

/-- Precisely conditional final marking transport: root still owes the actual
SAME-e outside outerMark equation. No full standard marked-pair result is
silently asserted from an arbitrary source set or boundary range equality. -/
theorem realized_outer_mark_of_actual_frontier
    (C : WholeFiniteCutComparison G a r ha n sign L O R)
    (p : FiniteKinkPorts.OuterTorus n → CompactParameters S r)
    (hp : ∀ u, (p u).val.1∈frontier S)
    (hmark : ∀ u, O (originalBoundaryOutside G ha (p u) (hp u))=
      FiniteKinkPorts.outerMark u) :
    ∀ u, realizedMap R C.equiv (FiniteKinkPlumbing.outerMark sign u)=G.H (p u).val := by
  intro u
  change realizedMap R C.equiv
    (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark u))=G.H (p u).val
  rw [←hmark u]
  exact C.frontier (p u) (hp u)

#print axioms raw_whole_finite_cut_consumer
#print axioms raw_transported_whole_finite_cut_consumer
#print axioms all_original_parameters_realized
#print axioms all_original_zero_parameters
#print axioms whole_source_frontier_square
#print axioms realized_outer_mark_of_actual_frontier
end Poincare4D.ActualWholeFiniteCutComparison
