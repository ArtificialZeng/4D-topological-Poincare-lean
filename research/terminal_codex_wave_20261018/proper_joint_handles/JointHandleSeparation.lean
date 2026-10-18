import BoundaryMorseHalves

/-! Joint closed-handle separation in the unchanged capped cobordism. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ProperJointHandles
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts
open ProperMorseSlabCrossing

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

/-- Full native end data, with its whole box retained inside N. -/
structure BottomFamily (g : CappedCylinder (U:Set P)→ℝ) (f : P→ℝ)
    (a b : ℝ) (N : Set (CappedCylinder (U:Set P))) where
  finite : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}.Finite
  k : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}→ℕ
  hk : ∀p,k p≤4
  D : (p:{p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p})→MorseChart 4 (k p) (hk p) (f p.val) fourModel f
  e : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}→unitInterval
  center : ∀p,(D p).p=p.val
  positive : ∀p,0<(e p:ℝ)
  small : ∀p,(e p:ℝ)<1
  embedding : ∀p,IsClosedEmbedding (bottomHalf U (closedHandle (D p)) (e p))
  band : ∀p q,a<g (bottomHalf U (closedHandle (D p)) (e p) q) ∧ g (bottomHalf U (closedHandle (D p)) (e p) q)<b
  value : ∀p q,g (bottomHalf U (closedHandle (D p)) (e p) q)=f (closedHandle (D p) q.1)+(e p:ℝ)*(q.2:ℝ)/2
  zero : ∀p q,bottomHalf U (closedHandle (D p)) (e p) (q,0)=ProperCobordism.bottom (U:Set P) (closedHandle (D p) q : P)
  bent_embedding : ∀p,IsClosedEmbedding (bottomHalf U (closedHandle (D p)) (e p) ∘ bentParameters (D p) (e p))
  bent_value : ∀p q,g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))=halfNormalForm (D p) (e p) q
  bent_lower : ∀p q,g (bottomHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))≤
    f p.val-handleHeight (D p)/2 ↔ ‖(q.1.1:EuclideanSpace ℝ (Fin (k p)))‖=1
  separated : Pairwise (fun p q=>Disjoint (range (bottomHalf U (closedHandle (D p)) (e p)))
    (range (bottomHalf U (closedHandle (D q)) (e q))))
  in_neighborhood : ∀p q,bottomHalf U (closedHandle (D p)) (e p) q∈N

private theorem exists_bottom_family
    (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g)
    (f : P→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f) (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hend : range (bottom (U:Set P))⊆N)
    (hform : EqOn g (fun z=>f z.val.1+(z.val.2:ℝ)) N)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    Nonempty (BottomFamily U g f a b N) := by
  classical
  obtain ⟨hfin,k,hk,D,hD,hd⟩ := end_handles f hf hpf hnd a b ha hb
  have hex (p : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}) :=
    exists_bottom_half_handle U (closedHandle (D p)) (hD p).2.1.continuous
      (hD p).2.1.injective g hg f N hN hend hform a b (hD p).2.2
  choose e he he1 hemb hband hvalue hzero using hex
  exact ⟨{
    finite := hfin
    k := k
    hk := hk
    D := D
    e := e
    center := fun p=>(hD p).1
    positive := he
    small := he1
    embedding := hemb
    band := fun p q=>(hband p q).2
    value := hvalue
    zero := hzero
    bent_embedding := fun p=>(hemb p).comp (isClosedEmbedding_bentParameters (D p) (e p) (he p))
    bent_value := fun p q=>(hvalue p _).trans (ProperMorseSlabCrossing.bent_value (D p) (e p) (he p) q)
    bent_lower := fun p q=>by rw [hvalue p _]; exact bent_lower_iff (D p) (e p) (he p) q
    separated := fun p q hpq=>disjoint_bottom_halves U _ _ _ _ (hd hpq)
    in_neighborhood := fun p q=>(hband p q).1 }⟩

/-- Full native end data, with its whole box retained inside N. -/
structure TopFamily (g : CappedCylinder (U:Set P)→ℝ) (f : U→ℝ)
    (a b : ℝ) (N : Set (CappedCylinder (U:Set P))) where
  finite : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}.Finite
  k : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}→ℕ
  hk : ∀p,k p≤4
  D : (p:{p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p})→MorseChart 4 (k p) (hk p) (f p.val) fourModel f
  e : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}→unitInterval
  center : ∀p,(D p).p=p.val
  positive : ∀p,0<(e p:ℝ)
  small : ∀p,(e p:ℝ)<1
  embedding : ∀p,IsClosedEmbedding (topHalf U (closedHandle (D p)) (e p))
  band : ∀p q,a<g (topHalf U (closedHandle (D p)) (e p) q) ∧ g (topHalf U (closedHandle (D p)) (e p) q)<b
  value : ∀p q,g (topHalf U (closedHandle (D p)) (e p) q)=f (closedHandle (D p) q.1)+(e p:ℝ)*(q.2:ℝ)/2
  zero : ∀p q,topHalf U (closedHandle (D p)) (e p) (q,0)=ProperCobordism.top (U:Set P) (closedHandle (D p) q : U)
  bent_embedding : ∀p,IsClosedEmbedding (topHalf U (closedHandle (D p)) (e p) ∘ bentParameters (D p) (e p))
  bent_value : ∀p q,g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))=halfNormalForm (D p) (e p) q
  bent_lower : ∀p q,g (topHalf U (closedHandle (D p)) (e p) (bentParameters (D p) (e p) q))≤
    f p.val-handleHeight (D p)/2 ↔ ‖(q.1.1:EuclideanSpace ℝ (Fin (k p)))‖=1
  separated : Pairwise (fun p q=>Disjoint (range (topHalf U (closedHandle (D p)) (e p)))
    (range (topHalf U (closedHandle (D q)) (e q))))
  in_neighborhood : ∀p q,topHalf U (closedHandle (D p)) (e p) q∈N

private theorem exists_top_family
    (g : CappedCylinder (U:Set P)→ℝ) (hg : Continuous g)
    (f : U→ℝ) (hf : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f) (hpf : IsProperMap f)
    (hnd : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hend : range (top (U:Set P))⊆N)
    (hform : EqOn g (fun z=>if hp:z.val.1∈U then f ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0) N)
    (a b : ℝ)
    (ha : ∀p,f p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p)
    (hb : ∀p,f p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p) :
    Nonempty (TopFamily U g f a b N) := by
  classical
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ U :=
    { U.instHasGroupoid (contDiffGroupoid ∞ (𝓘(ℝ,Euclidean4))) with }
  obtain ⟨hfin,k,hk,D,hD,hd⟩ := end_handles f hf hpf hnd a b ha hb
  have hex (p : {p | f p∈Icc a b ∧ IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f p}) :=
    exists_top_half_handle U (closedHandle (D p)) (hD p).2.1.continuous
      (hD p).2.1.injective g hg f N hN hend hform a b (hD p).2.2
  choose e he he1 hemb hband hvalue hzero using hex
  exact ⟨{
    finite := hfin
    k := k
    hk := hk
    D := D
    e := e
    center := fun p=>(hD p).1
    positive := he
    small := he1
    embedding := hemb
    band := fun p q=>(hband p q).2
    value := hvalue
    zero := hzero
    bent_embedding := fun p=>(hemb p).comp (isClosedEmbedding_bentParameters (D p) (e p) (he p))
    bent_value := fun p q=>(hvalue p _).trans (ProperMorseSlabCrossing.bent_value (D p) (e p) (he p) q)
    bent_lower := fun p q=>by rw [hvalue p _]; exact bent_lower_iff (D p) (e p) (he p) q
    separated := fun p q hpq=>disjoint_top_halves U _ _ _ _ (hd hpq)
    in_neighborhood := fun p q=>(hband p q).1 }⟩

/-- The finite union of the complete, unbent boxes; avoiding it also avoids
all normalized half-handles, including their entire attaching regions. -/
def endRegion {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (B : BottomFamily U g f₀ a b N) (T : TopFamily U g f₁ a b N) :
    Set (CappedCylinder (U:Set P)) :=
  (⋃p,range (bottomHalf U (closedHandle (B.D p)) (B.e p))) ∪
  (⋃p,range (topHalf U (closedHandle (T.D p)) (T.e p)))

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem endRegion_closed {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (B : BottomFamily U g f₀ a b N) (T : TopFamily U g f₁ a b N) :
    IsClosed (endRegion U B T) := by
  let := B.finite.fintype
  let := T.finite.fintype
  exact (isClosed_iUnion_of_finite (fun p=>(B.embedding p).isClosed_range)).union
    (isClosed_iUnion_of_finite (fun p=>(T.embedding p).isClosed_range))

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
private theorem endRegion_subset {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (B : BottomFamily U g f₀ a b N) (T : TopFamily U g f₁ a b N) :
    endRegion U B T⊆N := by
  rintro x (hx | hx)
  · obtain ⟨p,q,rfl⟩ := mem_iUnion.mp hx
    exact B.in_neighborhood p q
  · obtain ⟨p,q,rfl⟩ := mem_iUnion.mp hx
    exact T.in_neighborhood p q

/-- Interior native handles, shrunk together into the complement of the
entire end-box union. The full lower-sublevel equation is retained. -/
structure InteriorFamily (g : CappedCylinder (U:Set P)→ℝ) (a b : ℝ)
    (E : Set (CappedCylinder (U:Set P))) where
  finite : {p | g p∈Icc a b ∧
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p}.Finite
  k : {p | g p∈Icc a b ∧
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p}→ℕ
  hk : ∀p,k p≤5
  D : (p:{p | g p∈Icc a b ∧
    IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p})→
      MorseChart 5 (k p) (hk p) (g p.val) fiveModel g
  center : ∀p,(D p).p=p.val
  embedding : ∀p,IsClosedEmbedding (closedHandle (D p))
  band : ∀p q,a<g (closedHandle (D p) q) ∧ g (closedHandle (D p) q)<b
  interior : ∀p x,x∈(D p).χ.target→
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x
  lower : ∀p q,g (closedHandle (D p) q)≤g p.val-handleHeight (D p) ↔
    ‖(q.1:EuclideanSpace ℝ (Fin (k p)))‖=1
  separated : Pairwise (fun p q=>Disjoint
    (range (closedHandle (D p))) (range (closedHandle (D q))))
  avoids : ∀p,Disjoint (D p).χ.target E

/-- All three complete finite critical strata on one unchanged slab. -/
structure JointFamily (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (a b : ℝ) (N : Set (CappedCylinder (U:Set P))) where
  bottom : BottomFamily U g f₀ a b N
  top : TopFamily U g f₁ a b N
  interior : InteriorFamily U g a b (endRegion U bottom top)
  opposite : ∀p q,Disjoint
    (range (bottomHalf U (closedHandle (bottom.D p)) (bottom.e p)))
    (range (topHalf U (closedHandle (top.D q)) (top.e q)))

/-- Genuine simultaneous separation, using only the original Morse data,
regular endpoint levels and actual noncritical boundary/product neighborhoods. -/
theorem exists_joint_family
    (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hnd : ∀p,IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p→
      IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p)
    (hsub : ∀a : ℝ,IsCompact {p | g p≤a})
    (hfinite : ∀K : Set (CappedCylinder (U:Set P)),IsCompact K→
      {p | p∈K ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p}.Finite)
    (f₀ : P→ℝ) (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀) (hp₀ : IsProperMap f₀)
    (hm₀ : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)
    (f₁ : U→ℝ) (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁) (hp₁ : IsProperMap f₁)
    (hm₁ : ∀p,IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p→
      IsNondegenerateCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p)
    (N : Set (CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hbN : ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _⊆N)
    (hNC : ∀p∈N,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p)
    (NB NT : Set (CappedCylinder (U:Set P))) (hNB : IsOpen NB) (hNT : IsOpen NT)
    (hBN : range (ProperCobordism.bottom (U:Set P))⊆NB)
    (hTN : range (ProperCobordism.top (U:Set P))⊆NT)
    (hBform : EqOn g (fun z=>f₀ z.val.1+(z.val.2:ℝ)) NB)
    (hTform : EqOn g (fun z=>if hp:z.val.1∈U then
      f₁ ⟨z.val.1,hp⟩+(1-(z.val.2:ℝ)) else 0) NT)
    (a b : ℝ)
    (ha : ∀p,g p=a→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p)
    (hb : ∀p,g p=b→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p)
    (ha₀ : ∀p,f₀ p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)
    (hb₀ : ∀p,f₀ p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ p)
    (ha₁ : ∀p,f₁ p=a→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p)
    (hb₁ : ∀p,f₁ p=b→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ p) :
    Nonempty (JointFamily U g f₀ f₁ a b N) := by
  classical
  have hends : range (ProperCobordism.bottom (U:Set P)) ∪
      range (ProperCobordism.top (U:Set P))⊆N := by
    rwa [←CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  obtain ⟨B'⟩ := exists_bottom_family U g hg.continuous f₀ hf₀ hp₀ hm₀
    (NB∩N) (hNB.inter hN) (fun x hx=>⟨hBN hx,hends (Or.inl hx)⟩)
    (hBform.mono inter_subset_left) a b ha₀ hb₀
  obtain ⟨T'⟩ := exists_top_family U g hg.continuous f₁ hf₁ hp₁ hm₁
    (NT∩N) (hNT.inter hN) (fun x hx=>⟨hTN hx,hends (Or.inr hx)⟩)
    (hTform.mono inter_subset_left) a b ha₁ hb₁
  let B : BottomFamily U g f₀ a b N :=
    { B' with in_neighborhood := fun p q=>(B'.in_neighborhood p q).2 }
  let T : TopFamily U g f₁ a b N :=
    { T' with in_neighborhood := fun p q=>(T'.in_neighborhood p q).2 }
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let X := CappedCylinder (U:Set P)
  let : IsManifold I ∞ X := CappedBoundary.isManifold_capped U
  let : IsManifold fiveModel ∞ X := by
    change IsManifold (I.transContinuousLinearEquiv fiveCoordinates) ∞ X
    infer_instance
  let d : X ≃ₘ^∞⟮I,fiveModel⟯ X :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I X fiveCoordinates
  have hInt (p:X) : I.IsInteriorPoint p ↔ fiveModel.IsInteriorPoint p :=
    (d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)
  have hci (p:X) (hp:IsCriticalPointAt I g p) : I.IsInteriorPoint p := by
    by_contra hn
    exact hNC p (hbN ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn)) hp
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) fiveCoordinates).mpr hg
  let A : Set X := {p | g p∈Icc a b ∧ IsCriticalPointAt I g p}
  have hfin : A.Finite := (hfinite {p | g p≤b} (hsub b)).subset (fun p hp=>⟨hp.1.2,hp.2⟩)
  let E := endRegion U B T
  have hEO : IsOpen Eᶜ := (endRegion_closed U B T).isOpen_compl
  have hAE : ∀p∈A,p∉E := fun p hp he=>hNC p (endRegion_subset U B T he) hp.2
  have hband : ∀p∈A,g p∈Ioo a b := fun p hp=>
    ⟨lt_of_le_of_ne hp.1.1 (fun he=>ha p he.symm hp.2),
      lt_of_le_of_ne hp.1.2 (fun he=>hb p he hp.2)⟩
  obtain ⟨k,hk,D,hD,hd⟩ := exists_finite_disjoint_handle_charts fiveModel hg5 A hfin
    (fun p hp=>(hInt p).mp (hci p hp.2))
    (fun p hp=>(isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fiveCoordinates hg (hci p hp.2)).mpr (hnd p hp.2))
    (g ⁻¹' Ioo a b ∩ Eᶜ) ((isOpen_Ioo.preimage hg.continuous).inter hEO)
    (fun p hp=>⟨hband p hp,hAE p hp⟩)
  refine ⟨{ bottom := B, top := T, interior := ?_, opposite := ?_ }⟩
  · exact {
      finite := hfin
      k := k
      hk := hk
      D := D
      center := fun p=>(hD p).1
      embedding := fun p=>isClosedEmbedding_closedHandle (D p)
      band := fun p q=>((hD p).2.2.2.1 (closedHandle_mem_target (D p) q)).1
      interior := fun p x hx=>(hInt x).mpr ((hD p).2.2.2.2.1 x hx)
      lower := fun p q=>closedHandle_lower_iff (D p) q
      separated := fun p q hpq=>(hd hpq).mono
        (range_subset_iff.mpr (closedHandle_mem_target (D p)))
        (range_subset_iff.mpr (closedHandle_mem_target (D q)))
      avoids := fun p=>disjoint_left.mpr (fun x hx he=>((hD p).2.2.2.1 hx).2 he) }
  · intro p q
    exact disjoint_opposite_halves U _ _ _ _ (B.small p) (T.small q)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
/-- The complete interior handle avoids every complete bottom box. -/
theorem interior_disjoint_bottom {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (J : JointFamily U g f₀ f₁ a b N) (p) (q) :
    Disjoint (range (closedHandle (J.interior.D p)))
      (range (bottomHalf U (closedHandle (J.bottom.D q)) (J.bottom.e q))) := by
  apply (J.interior.avoids p).mono (range_subset_iff.mpr (closedHandle_mem_target _))
  intro x hx
  exact Or.inl (mem_iUnion.mpr ⟨q,hx⟩)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
/-- The complete interior handle avoids every complete top box. -/
theorem interior_disjoint_top {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (J : JointFamily U g f₀ f₁ a b N) (p) (q) :
    Disjoint (range (closedHandle (J.interior.D p)))
      (range (topHalf U (closedHandle (J.top.D q)) (J.top.e q))) := by
  apply (J.interior.avoids p).mono (range_subset_iff.mpr (closedHandle_mem_target _))
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨q,hx⟩)

/-- The existing actual adjunction consumer applies to each newly separated
interior chart, with its same original lower sublevel and whole closed handle. -/
def interiorAdjunction {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (J : JointFamily U g f₀ f₁ a b N) (hg : Continuous g) (p) :
    AdjunctionSpace (J.interior.k p) (5-J.interior.k p)
        (attachingToLower (J.interior.D p)) ≃ₜ
      {x : CappedCylinder (U:Set P) |
        g x≤g p.val-handleHeight (J.interior.D p) ∨
        x∈range (closedHandle (J.interior.D p))} :=
  handleAdjunctionHomeomorph (J.interior.D p) hg

/-- Joint choices for every original adjacent slab, inside one genuine
noncritical boundary neighborhood of the unchanged function. -/
def HasJointSlabHandles (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (ℓ : ℕ→ℝ) : Prop :=
  ∃ N : Set (CappedCylinder (U:Set P)),IsOpen N ∧
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _⊆N ∧
    (∀p∈N,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g p) ∧
    ∀j,Nonempty (JointFamily U g f₀ f₁ (ℓ j) (ℓ (j+1)) N)

private theorem finite_positive_bound {ι : Type*} (s : Finset ι) (f : ι→ℝ)
    (hf : ∀i∈s,0<f i) : ∃δ : ℝ,0<δ ∧ ∀i∈s,δ≤f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨δ,hδ,hbound⟩ := ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))
    refine ⟨min δ (f i),lt_min hδ (hf i (Finset.mem_insert_self _ _)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hbound j hj)

omit [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] in
/-- The finite simultaneous choice has a single positive lower bound on
both end thickness families and every interior chart's handle scale.
This remains nonvacuous when some or all critical strata are empty. -/
theorem uniform_scale {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
    (J : JointFamily U g f₀ f₁ a b N) :
    ∃δ : ℝ,0<δ ∧
      (∀p,δ≤(J.bottom.e p:ℝ)) ∧ (∀p,δ≤(J.top.e p:ℝ)) ∧
      (∀p,δ≤handleHeight (J.interior.D p) ∧ δ≤handleRadius (J.interior.D p)) := by
  classical
  let := J.bottom.finite.fintype
  let := J.top.finite.fintype
  let := J.interior.finite.fintype
  obtain ⟨δB,hδB,hB⟩ := finite_positive_bound Finset.univ
    (fun p=>(J.bottom.e p:ℝ)) (fun p _=>J.bottom.positive p)
  obtain ⟨δT,hδT,hT⟩ := finite_positive_bound Finset.univ
    (fun p=>(J.top.e p:ℝ)) (fun p _=>J.top.positive p)
  have hscale (p) : 0<min (handleHeight (J.interior.D p)) (handleRadius (J.interior.D p)) := by
    have hpos := lt_min (J.interior.D p).radius_pos (J.interior.D p).smoothRadius_pos
    unfold handleHeight handleRadius
    positivity
  obtain ⟨δI,hδI,hI⟩ := finite_positive_bound Finset.univ
    (fun p=>min (handleHeight (J.interior.D p)) (handleRadius (J.interior.D p)))
    (fun p _=>hscale p)
  refine ⟨min δB (min δT δI),lt_min hδB (lt_min hδT hδI),?_,?_,?_⟩
  · intro p
    exact (min_le_left _ _).trans (hB p (Finset.mem_univ p))
  · intro p
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hT p (Finset.mem_univ p))
  · intro p
    have hb := ((min_le_right δB (min δT δI)).trans (min_le_right δT δI)).trans
      (hI p (Finset.mem_univ p))
    exact ⟨hb.trans (min_le_left _ _),hb.trans (min_le_right _ _)⟩

end Poincare4D.ProperJointHandles
