import BentHalfHandle

/-! Finite actual Morse data on BOTH full ends, realized as complete inward
half-handles for the unchanged capped function. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperMorseSlabCrossing
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts

def fourCoordinates : Euclidean4 ≃L[ℝ] MorseModel 4 :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,MorseModel])).toContinuousLinearEquiv
def fourModel : ModelWithCorners ℝ (MorseModel 4) Euclidean4 :=
  (𝓘(ℝ,Euclidean4)).transContinuousLinearEquiv fourCoordinates

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P]

private theorem end_handles (f : P→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f)
    (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    let A := {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}
    A.Finite ∧ ∃(k : A→ℕ) (hk : ∀p,k p≤4)
      (D : (p:A)→MorseChart 4 (k p) (hk p) (f p.val) fourModel f),
      (∀p,(D p).p=p.val ∧ IsClosedEmbedding (closedHandle (D p)) ∧
        ∀q,a<f (closedHandle (D p) q) ∧ f (closedHandle (D p) q)<b) ∧
      Pairwise (fun p q:A=>Disjoint (range (closedHandle (D p))) (range (closedHandle (D q)))) := by
  let I := 𝓘(ℝ,Euclidean4)
  let : IsManifold fourModel ∞ P := by
    change IsManifold (I.transContinuousLinearEquiv fourCoordinates) ∞ P
    infer_instance
  have hi (p:P) : I.IsInteriorPoint p := BoundarylessManifold.isInteriorPoint
  have hf4 : ContMDiff fourModel 𝓘(ℝ,ℝ) ∞ f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) fourCoordinates).mpr hf
  let d : P ≃ₘ^∞⟮I,fourModel⟯ P :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I P fourCoordinates
  let A := {p | f p∈Icc a b ∧ IsCriticalPointAt I f p}
  have hfin : A.Finite := finite_criticalPoints_inter_of_isCompact hf
    (hpf.isCompact_preimage isCompact_Icc) (fun p _=>hi p) (fun p _=>hnd p)
  refine ⟨hfin,?_⟩
  exact exists_finite_handles_in_band hf4 A hfin
    (fun p _=>(d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp) |>.mp (hi p))
    (fun p hp=>(isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fourCoordinates hf (hi p)).mpr (hnd p hp.2)) a b
    (fun p hp=>⟨lt_of_le_of_ne hp.1.1 (fun he=>ha p he.symm hp.2),
      lt_of_le_of_ne hp.1.2 (fun he=>hb p he hp.2)⟩)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P)
private local instance chartedCap : ChartedSpace Euclidean4 U :=
  TopologicalSpace.Opens.instChartedSpace (s:=U)

/-- Every actual boundary critical point in the closed layer band is included.
The returned native 4D core/attaching data and an actual inward interval form
full closed half-handles with the exact original-function product value. -/
def BottomMorseHalves (g : CappedCylinder (U:Set P)→ℝ) (f : P→ℝ) (a b : ℝ) : Prop :=
  let A := {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}
  A.Finite ∧ ∃(k : A→ℕ) (hk : ∀p,k p≤4)
    (D : (p:A)→MorseChart 4 (k p) (hk p) (f p.val) fourModel f)
    (e : A→unitInterval),
    (∀p,(D p).p=p.val ∧ 0<(e p:ℝ) ∧ (e p:ℝ)<1 ∧
      IsClosedEmbedding (bottomHalf U (closedHandle (D p)) (e p)) ∧
      (∀q,a<g (bottomHalf U (closedHandle (D p)) (e p) q) ∧
        g (bottomHalf U (closedHandle (D p)) (e p) q)<b) ∧
      (∀q,g (bottomHalf U (closedHandle (D p)) (e p) q)=
        f (closedHandle (D p) q.1)+(e p:ℝ)*(q.2:ℝ)/2) ∧
      (∀q,bottomHalf U (closedHandle (D p)) (e p) (q,0)=
        ProperCobordism.bottom (U:Set P) (closedHandle (D p) q : P)) ∧
      IsClosedEmbedding (bottomHalf U (closedHandle (D p)) (e p) ∘ bentParameters (D p) (e p)) ∧
      (∀q,a<g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q)) ∧
        g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))<b) ∧
      (∀q,g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))=
          halfNormalForm (D p) (e p) q ∧
        (g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))≤
          f p.val-handleHeight (D p)/2 ↔ ‖(q.1.1:EuclideanSpace ℝ (Fin (k p)))‖=1))) ∧
    Pairwise (fun p q:A=>Disjoint
      (range (bottomHalf U (closedHandle (D p)) (e p)))
      (range (bottomHalf U (closedHandle (D q)) (e q))))

def TopMorseHalves (g : CappedCylinder (U:Set P)→ℝ) (f : U→ℝ) (a b : ℝ) : Prop :=
  let A := {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}
  A.Finite ∧ ∃(k : A→ℕ) (hk : ∀p,k p≤4)
    (D : (p:A)→MorseChart 4 (k p) (hk p) (f p.val) fourModel f)
    (e : A→unitInterval),
    (∀p,(D p).p=p.val ∧ 0<(e p:ℝ) ∧ (e p:ℝ)<1 ∧
      IsClosedEmbedding (topHalf U (closedHandle (D p)) (e p)) ∧
      (∀q,a<g (topHalf U (closedHandle (D p)) (e p) q) ∧
        g (topHalf U (closedHandle (D p)) (e p) q)<b) ∧
      (∀q,g (topHalf U (closedHandle (D p)) (e p) q)=
        f (closedHandle (D p) q.1)+(e p:ℝ)*(q.2:ℝ)/2) ∧
      (∀q,topHalf U (closedHandle (D p)) (e p) (q,0)=
        ProperCobordism.top (U:Set P) (closedHandle (D p) q : U)) ∧
      IsClosedEmbedding (topHalf U (closedHandle (D p)) (e p) ∘ bentParameters (D p) (e p)) ∧
      (∀q,a<g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q)) ∧
        g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))<b) ∧
      (∀q,g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))=
          halfNormalForm (D p) (e p) q ∧
        (g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))≤
          f p.val-handleHeight (D p)/2 ↔ ‖(q.1.1:EuclideanSpace ℝ (Fin (k p)))‖=1))) ∧
    Pairwise (fun p q:A=>Disjoint
      (range (topHalf U (closedHandle (D p)) (e p)))
      (range (topHalf U (closedHandle (D q)) (e q))))

theorem bottom_morse_halves (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g)
    (f : P→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f) (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hBN : range (bottom (U:Set P))⊆N)
    (hform : EqOn g (fun z=>f z.val.1+(z.val.2:ℝ)) N)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    BottomMorseHalves U g f a b := by
  classical
  obtain ⟨hfin,k,hk,D,hD,hd⟩ := end_handles f hf hpf hnd a b ha hb
  have hex (p : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}) :=
    exists_bottom_half_handle U (closedHandle (D p)) (hD p).2.1.continuous
      (hD p).2.1.injective g hg f N hN hBN hform a b (hD p).2.2
  choose e he he1 hemb hband hvalue hzero using hex
  refine ⟨hfin,k,hk,D,e,?_,?_⟩
  · intro p
    refine ⟨(hD p).1,he p,he1 p,hemb p,fun q=>(hband p q).2,hvalue p,hzero p,
      (hemb p).comp (isClosedEmbedding_bentParameters (D p) (e p) (he p)),?_,?_⟩
    · intro q
      exact (hband p (bentParameters (D p) (e p) q)).2
    · intro q
      constructor
      · exact (hvalue p _).trans (bent_value (D p) (e p) (he p) q)
      · rw [hvalue p _]
        exact bent_lower_iff (D p) (e p) (he p) q
  · intro p q hpq
    exact disjoint_bottom_halves U _ _ _ _ (hd hpq)

theorem top_morse_halves (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g)
    (f : U→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f) (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hTN : range (top (U:Set P))⊆N)
    (hform : EqOn g (fun z=>if hp:z.val.1∈U then
      f ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0) N)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    TopMorseHalves U g f a b := by
  classical
  let : ChartedSpace Euclidean4 U := TopologicalSpace.Opens.instChartedSpace (s:=U)
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  obtain ⟨hfin,k,hk,D,hD,hd⟩ := end_handles f hf hpf hnd a b ha hb
  have hex (p : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}) :=
    exists_top_half_handle U (closedHandle (D p)) (hD p).2.1.continuous
      (hD p).2.1.injective g hg f N hN hTN hform a b (hD p).2.2
  choose e he he1 hemb hband hvalue hzero using hex
  refine ⟨hfin,k,hk,D,e,?_,?_⟩
  · intro p
    refine ⟨(hD p).1,he p,he1 p,hemb p,fun q=>(hband p q).2,hvalue p,hzero p,
      (hemb p).comp (isClosedEmbedding_bentParameters (D p) (e p) (he p)),?_,?_⟩
    · intro q
      exact (hband p (bentParameters (D p) (e p) q)).2
    · intro q
      constructor
      · exact (hvalue p _).trans (bent_value (D p) (e p) (he p) q)
      · rw [hvalue p _]
        exact bent_lower_iff (D p) (e p) (he p) q
  · intro p q hpq
    exact disjoint_top_halves U _ _ _ _ (hd hpq)
end Poincare4D.ProperMorseSlabCrossing
