import DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanLocalAttachment

/-! Codimension-free Newman interfaces for the M0 decision experiment.
The original geometric fields are retained verbatim; only the numerical
codimension field / local premise is removed. The four-dimensional local
input below is an UNPROVED proposition definition, not an axiom or theorem.
No four-dimensional attachment or engulfing theorem is established here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.M0Engulfing
open Set Metric _root_.Geometry _root_.Topology
open DifferentialGeometry.Topology.Engulfing
open scoped ContinuousMap

section Problem
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

structure NewmanProblem (n p q : ℕ) where
  source : SimplicialComplex ℝ E
  fixed : SimplicialComplex ℝ E
  target : SimplicialComplex ℝ E
  source_finite : source.faces.Finite
  fixed_subcomplex : fixed.faces ⊆ source.faces
  target_subcomplex : target.faces ⊆ source.faces
  source_dimension : ∀ s ∈ source.faces, s.card ≤ p + 2
  target_dimension : ∀ s ∈ target.faces, s.card ≤ p + 1
  map : C(source.space, M)
  fixed_injective : InjOn map (Subtype.val ⁻¹' fixed.space)
  obstacle : Set M
  openSet : Set M
  obstacle_closed : IsClosed obstacle
  open_openSet : IsOpen openSet
  obstacle_subset : obstacle ⊆ openSet
  localData : hasAdaptedPiecewiseLinearCharts source fixed map obstacle n p
  connectivity : NewmanConnectivity M openSet p
  decomposition : engulfingDecomposition source target map openSet q


variable {E M}

def NewmanProblem.conclusion {n p q:ℕ} (P:NewmanProblem E M n p q) (ε:ℝ) : Prop :=
  newmanConclusion P.source P.fixed P.target P.map P.obstacle P.openSet ε

/-- Forget precisely the original codimension proof, preserving every
actual source, map, obstacle, adapted chart and connectivity field. -/
def NewmanProblem.ofOriginal {n p q:ℕ}
    (P:DifferentialGeometry.Topology.Engulfing.NewmanProblem E M n p q) :
    NewmanProblem E M n p q where
  source := P.source
  fixed := P.fixed
  target := P.target
  source_finite := P.source_finite
  fixed_subcomplex := P.fixed_subcomplex
  target_subcomplex := P.target_subcomplex
  source_dimension := P.source_dimension
  target_dimension := P.target_dimension
  map := P.map
  fixed_injective := P.fixed_injective
  obstacle := P.obstacle
  openSet := P.openSet
  obstacle_closed := P.obstacle_closed
  open_openSet := P.open_openSet
  obstacle_subset := P.obstacle_subset
  localData := P.localData
  connectivity := P.connectivity
  decomposition := P.decomposition

/-- Returning to the old interface requires the actual numerical proof.
In particular this bridge is unavailable at n=4,p=2. -/
def NewmanProblem.toOriginal {n p q:ℕ} (P:NewmanProblem E M n p q)
    (hp:p+3≤n) : DifferentialGeometry.Topology.Engulfing.NewmanProblem E M n p q where
  source := P.source
  fixed := P.fixed
  target := P.target
  source_finite := P.source_finite
  fixed_subcomplex := P.fixed_subcomplex
  target_subcomplex := P.target_subcomplex
  source_dimension := P.source_dimension
  target_dimension := P.target_dimension
  map := P.map
  fixed_injective := P.fixed_injective
  obstacle := P.obstacle
  openSet := P.openSet
  obstacle_closed := P.obstacle_closed
  open_openSet := P.open_openSet
  obstacle_subset := P.obstacle_subset
  localData := P.localData
  codimension := hp
  connectivity := P.connectivity
  decomposition := P.decomposition

@[simp] theorem NewmanProblem.ofOriginal_toOriginal {n p q:ℕ}
    (P:NewmanProblem E M n p q) (hp:p+3≤n) :
    ofOriginal (P.toOriginal hp)=P := by cases P; rfl

@[simp] theorem NewmanProblem.toOriginal_ofOriginal {n p q:ℕ}
    (P:DifferentialGeometry.Topology.Engulfing.NewmanProblem E M n p q) :
    (ofOriginal P).toOriginal P.codimension=P := by cases P; rfl

@[simp] theorem NewmanProblem.conclusion_ofOriginal {n p q:ℕ}
    (P:DifferentialGeometry.Topology.Engulfing.NewmanProblem E M n p q) (ε:ℝ) :
    (ofOriginal P).conclusion ε ↔ P.conclusion ε := Iff.rfl

@[simp] theorem NewmanProblem.conclusion_toOriginal {n p q:ℕ}
    (P:NewmanProblem E M n p q) (hp:p+3≤n) (ε:ℝ) :
    (P.toOriginal hp).conclusion ε ↔ P.conclusion ε := Iff.rfl

end Problem

variable (M:Type*) [MetricSpace M]

def relativeNewmanAt (n p q:ℕ) : Prop :=
  ∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P:NewmanProblem E M n p q,∀ ε:ℝ,0<ε → P.conclusion ε

def singleSimplexNewmanAt (n p q:ℕ) : Prop :=
  ∀ (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ P:NewmanProblem E M n p (q+1),∀ s:Finset E,
      s∈P.target.faces → s.card=q+1 →
      (∀t∈P.target.faces,t≠s →
        ∀x:P.source.space,x.1∈convexHull ℝ (t:Set E) → P.map x∈P.openSet) →
      Disjoint (P.map '' (Subtype.val ⁻¹' convexHull ℝ (s:Set E))) P.obstacle →
      ∀ ε:ℝ,0<ε → P.conclusion ε

def localSkeletalAttachmentAt (n p q : ℕ) : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E],
    ∀ (K L : SimplicialComplex ℝ E), K.faces.Finite → L.faces ⊆ K.faces →
      (∀ s ∈ K.faces, s.card ≤ p + 2) →
    ∀ (g : C(K.space, M)) (X U : Set M), IsClosed X → IsOpen U →
      NewmanConnectivity M U p →
      InjOn g (Subtype.val ⁻¹' L.space) → hasAdaptedPiecewiseLinearCharts K L g X n p →
    ∀ (b : AdaptedPiecewiseLinearChart K L g X n p) (C : Set E) (V B : Finset E),
      IsCompact C → isSubcomplexSpace K C → C ⊆ (skeleton K p).space →
      V ∈ K.faces → V.card ≤ q + 2 → SimplexAttachment C V B →
      (∀ x : K.space, x.val ∈ convexHull ℝ (V : Set E) → g x ∈ b.toBufferedChart.core) →
      (∀ x : K.space, x.val ∈ convexHull ℝ (V : Set E) → x.val ∈ L.space → g x ∉ X) →
      X ∪ g '' (Subtype.val ⁻¹' C) ⊆ U →
    ∀ ε : ℝ, 0 < ε → ∃ (g' : C(K.space, M)) (G : M ≃ₜ M),
      (∀ x : K.space, x.val ∈ L.space → g' x = g x) ∧
      (∀ x, dist (g' x) (g x) < ε) ∧
      X ∪ g' '' (Subtype.val ⁻¹' (C ∪
        (convexHull ℝ (V : Set E) ∩ (skeleton K q).space))) ⊆ G '' U ∧
      IsCompact (closure {x | G x ≠ x})


/-- A candidate four-dimensional local input, deliberately only a proposition
definition. Its complete non-vacuous geometric content must still be proved.
The uniform assertion for arbitrary ambient manifolds is not assumed valid;
ambient contractibility alone does not supply it. An input suitable for the
original problem may require additional end or relative geometric conditions.
No formal counterexample to this exact local contract is asserted here. -/
def FourDimensionalLocalInput : Prop :=
  ∀ q:ℕ,q≤2 → localSkeletalAttachmentAt M 4 2 q

/-- A single proposed local attachment input, with no codimension field. -/
structure LocalAttachmentInput (n p q:ℕ) : Prop where
  attach : localSkeletalAttachmentAt M n p q

variable {M}

theorem relativeNewmanAt_to_original {n p q:ℕ}
    (h:relativeNewmanAt M n p q) :
    DifferentialGeometry.Topology.Engulfing.relativeNewmanAt M n p q := by
  intro E _ _ _ P ε hε
  exact h E (NewmanProblem.ofOriginal P) ε hε

theorem relativeNewmanAt_of_original {n p q:ℕ} (hp:p+3≤n)
    (h:DifferentialGeometry.Topology.Engulfing.relativeNewmanAt M n p q) :
    relativeNewmanAt M n p q := by
  intro E _ _ _ P ε hε
  exact h E (P.toOriginal hp) ε hε

theorem relativeNewmanAt_iff_original {n p q:ℕ} (hp:p+3≤n) :
    relativeNewmanAt M n p q ↔
      DifferentialGeometry.Topology.Engulfing.relativeNewmanAt M n p q :=
  ⟨relativeNewmanAt_to_original,relativeNewmanAt_of_original hp⟩

theorem localSkeletalAttachmentAt_to_original {n p q:ℕ}
    (h:localSkeletalAttachmentAt M n p q) :
    DifferentialGeometry.Topology.Engulfing.localSkeletalAttachmentAt M n p q := by
  intro E _ _ _ _ K L hK hLK hd g X U hX hU _ hconn hfixed hdata
    b C V B hC hCpoly hCp hV hVq ha hVcore havoid hcover ε hε
  exact h E K L hK hLK hd g X U hX hU hconn hfixed hdata
    b C V B hC hCpoly hCp hV hVq ha hVcore havoid hcover ε hε

theorem localSkeletalAttachmentAt_of_original {n p q:ℕ} (hp:p+3≤n)
    (h:DifferentialGeometry.Topology.Engulfing.localSkeletalAttachmentAt M n p q) :
    localSkeletalAttachmentAt M n p q := by
  intro E _ _ _ _ K L hK hLK hd g X U hX hU hconn hfixed hdata
    b C V B hC hCpoly hCp hV hVq ha hVcore havoid hcover ε hε
  exact h E K L hK hLK hd g X U hX hU hp hconn hfixed hdata
    b C V B hC hCpoly hCp hV hVq ha hVcore havoid hcover ε hε

theorem localSkeletalAttachmentAt_iff_original {n p q:ℕ} (hp:p+3≤n) :
    localSkeletalAttachmentAt M n p q ↔
      DifferentialGeometry.Topology.Engulfing.localSkeletalAttachmentAt M n p q :=
  ⟨localSkeletalAttachmentAt_to_original,localSkeletalAttachmentAt_of_original hp⟩

/- A genuine inhabited four-dimensional problem type. This does not prove
the unproved universal local input: the example has a nonempty point source
whose image is already in the open set. It only rules out the previous
impossible-field mechanism. -/
abbrev FourSpace := EuclideanSpace ℝ (Fin 4)

private def pointComplex (v:FourSpace) : SimplicialComplex ℝ FourSpace := by
  classical
  refine { faces := {({v}:Finset FourSpace)}
           isRelLowerSet_faces := ?_
           indep := ?_
           inter_subset_convexHull := ?_ }
  · intro s hs
    have hs:s=({v}:Finset FourSpace) := hs
    subst s
    refine ⟨Finset.singleton_nonempty v,?_⟩
    intro t htv ht
    obtain ⟨x,hxt⟩ := ht
    have hx:x=v := Finset.mem_singleton.mp (htv hxt)
    apply Set.mem_singleton_iff.mpr
    apply Finset.Subset.antisymm htv
    exact Finset.singleton_subset_iff.mpr (hx ▸ hxt)
  · intro s hs
    have hs:s=({v}:Finset FourSpace) := hs
    subst s
    exact affineIndependent_of_subsingleton ℝ _
  · intro s t hs ht
    have hs:s=({v}:Finset FourSpace) := hs
    have ht:t=({v}:Finset FourSpace) := ht
    subst s
    subst t
    simp only [Set.inter_self,subset_refl]

/-- An actual nonempty Euclidean four-dimensional problem with p=2.
It has no codimension proof and none is silently manufactured. -/
def euclideanPointProblem (q:ℕ) : NewmanProblem FourSpace FourSpace 4 2 q := by
  classical
  let K := pointComplex 0
  have hK:K.faces.Finite := Set.finite_singleton _
  have hdim:∀s∈K.faces,s.card≤3 := by
    intro s hs
    have hs:s=({0}:Finset FourSpace) := hs
    simp only [hs,Finset.card_singleton]
    norm_num
  let f:C(K.space,FourSpace) := ⟨Subtype.val,continuous_subtype_val⟩
  have hlocal:hasAdaptedPiecewiseLinearCharts K K f ∅ 4 2 :=
    hasAdaptedPiecewiseLinearCharts_of_chart K K ⊥ hK hK finite_empty
      (fun _ hs => hs.elim) f (Homeomorph.refl FourSpace).toOpenPartialHomeomorph
      (fun _ => mem_univ _) (fun _ => rfl) isClosed_empty (empty_subset _)
      (by simp only [image_empty,SimplicialComplex.space_bot,subset_refl])
  have hconn:NewmanConnectivity FourSpace (univ:Set FourSpace) 2 := by
    let : ContractibleSpace (univ:Set FourSpace) :=
      (convex_univ:Convex ℝ (univ:Set FourSpace)).contractibleSpace univ_nonempty
    exact ⟨univ_nonempty,(fun _ _ h => (id_nullhomotopic FourSpace).comp_left h),
      fun _ _ h => (id_nullhomotopic (univ:Set FourSpace)).comp_left h⟩
  exact { source := K
          fixed := K
          target := K
          source_finite := hK
          fixed_subcomplex := subset_rfl
          target_subcomplex := subset_rfl
          source_dimension := fun s hs => (hdim s hs).trans (by norm_num)
          target_dimension := hdim
          map := f
          fixed_injective := fun _ _ _ _ h => Subtype.ext h
          obstacle := ∅
          openSet := univ
          obstacle_closed := isClosed_empty
          open_openSet := isOpen_univ
          obstacle_subset := empty_subset _
          localData := hlocal
          connectivity := hconn
          decomposition := ⟨K,⊥,subset_rfl,empty_subset _,by rw [SimplicialComplex.faces_bot,union_empty],
            fun _ hs => hs.elim,fun _ _ => mem_univ _⟩ }

theorem euclideanPointProblem_source_nonempty (q:ℕ) :
    (euclideanPointProblem q).source.space.Nonempty := by
  refine ⟨0,?_⟩
  apply SimplicialComplex.convexHull_subset_space (K:=pointComplex 0)
    (s:=({0}:Finset FourSpace)) (by exact Set.mem_singleton _)
  simp

end Poincare4D.M0Engulfing
