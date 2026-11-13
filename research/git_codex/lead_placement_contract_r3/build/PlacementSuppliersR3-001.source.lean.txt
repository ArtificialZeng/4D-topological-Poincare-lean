import RawComparisonTargetR3
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
variable {n : ℕ}

def edgeEvaluation (s : Fin n → Bool) (count : Fin n → ℕ) : EdgeSource s count → CoreCassonTarget.StandardCompactHandle n :=
  Sum.elim (block s) (fun x => cap s x.1 (count x.1) x.2)
theorem edgeEvaluation_continuous (s : Fin n → Bool) (count : Fin n → ℕ) : Continuous (edgeEvaluation s count) :=
  continuous_sum_dom.mpr ⟨(block s).continuous,continuous_sigma (fun k => (cap s k (count k)).continuous)⟩
theorem edgeEvaluation_relation (s : Fin n → Bool) (count : Fin n → ℕ) (x y : EdgeSource s count)
    (h : edgeRelation s count x y) : edgeEvaluation s count x = edgeEvaluation s count y := by
  obtain ⟨k,a,h⟩ := h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (cap_trace s k (count k) a).symm
  · exact cap_trace s k (count k) a

def edgeDescend (s : Fin n → Bool) (count : Fin n → ℕ) : EdgeFilled s count → CoreCassonTarget.StandardCompactHandle n :=
  Quot.lift (edgeEvaluation s count) (edgeEvaluation_relation s count)
theorem edgeDescend_continuous (s : Fin n → Bool) (count : Fin n → ℕ) : Continuous (edgeDescend s count) :=
  continuous_quot_lift _ (edgeEvaluation_continuous s count)
theorem edgeDescend_surjective (s : Fin n → Bool) (count : Fin n → ℕ) : Function.Surjective (edgeDescend s count) := by
  intro z
  have hm : z ∈ range (block s) ∪ ⋃ k, range (cap s k (count k)) := by rw [block_caps_cover]; trivial
  rcases hm with ⟨p,rfl⟩ | hm
  · exact ⟨Quot.mk _ (Sum.inl p),rfl⟩
  · obtain ⟨k,x,hx⟩ := mem_iUnion.mp hm
    exact ⟨Quot.mk _ (Sum.inr ⟨k,x⟩),hx⟩
theorem edge_mixed (s : Fin n → Bool) (count : Fin n → ℕ) (p : Block s) (k : Fin n)
    (x : CoreCassonTarget.StandardCompactHandle (count k)) (h : block s p = cap s k (count k) x) :
    Quot.mk (edgeRelation s count) (Sum.inl p) = Quot.mk _ (Sum.inr ⟨k,x⟩) := by
  obtain ⟨a,ha⟩ := (block_mem_cap_iff s k (count k) p).mp ⟨x,h.symm⟩
  subst p
  have hx : standardMark (count k) a = x :=
    (isClosedEmbedding_cap s k (count k)).injective ((cap_trace s k (count k) a).trans h)
  subst x
  exact Quot.sound ⟨k,a,Or.inl ⟨rfl,rfl⟩⟩
theorem edgeDescend_injective (s : Fin n → Bool) (count : Fin n → ℕ) : Function.Injective (edgeDescend s count) := by
  intro u v h
  induction u using Quot.inductionOn with
  | h x =>
    induction v using Quot.inductionOn with
    | h y =>
      cases x with
      | inl p =>
        cases y with
        | inl q =>
          apply congrArg (fun z : Block s => Quot.mk (edgeRelation s count) (Sum.inl z))
          exact (isClosedEmbedding_block s).injective h
        | inr y => exact edge_mixed s count p y.1 y.2 h
      | inr x =>
        cases y with
        | inl p => exact (edge_mixed s count p x.1 x.2 h.symm).symm
        | inr y =>
          rcases x with ⟨k,x⟩
          rcases y with ⟨l,y⟩
          by_cases hkl : k = l
          · subst l
            have he : x = y := (isClosedEmbedding_cap s k (count k)).injective h
            subst y
            rfl
          · exact (disjoint_left.mp (disjoint_caps s hkl (count k) (count l)) ⟨x,rfl⟩ ⟨y,h.symm⟩).elim

def correctedEdgeHomeomorph (s : Fin n → Bool) (count : Fin n → ℕ) :
    EdgeFilled s count ≃ₜ CoreCassonTarget.StandardCompactHandle n :=
  (Equiv.ofBijective (edgeDescend s count) ⟨edgeDescend_injective s count,edgeDescend_surjective s count⟩).toHomeomorphOfContinuousClosed (edgeDescend_continuous s count) (edgeDescend_continuous s count).isClosedMap

def correctedCalibration : CorrectedCalibration where
  fill := fun _ s => CassonDesignRealization.ArbitraryFinite.finitePair s
  outer_eq := fun _ s a => CassonDesignRealization.ArbitraryFinite.finitePair_outer s a
  edgeFill := fun _ s count => correctedEdgeHomeomorph s count
  edge_outer_eq := fun _ s _ a => block_outer s a

theorem correctedCalibrationTarget_holds : correctedCalibrationTarget := ⟨correctedCalibration⟩

/-- The accepted four-case supplier retains exactly its frozen type. -/
theorem acceptedOneOneCalibration : EdgeCalibration.edgeCalibrationOneOneCorrectedTarget :=
  EdgeCalibration.edgeCalibrationOneOneCorrected_holds

def spinesOfEdges (T : LevelTree) (m : ℕ)
    (e : ∀ d : Fin m, ∀ a : PortIndex T d.val,
      C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a)),PlacementContract.PositiveBoundary (T.sign d.val a.1)))
    (he : ∀ d a z, (e d a z).val = generatorCircle T d.val a z) : Spines T m where
  block := fun _ _ => BlockSpineInstances.blockSpine _
  edge := e
  edge_eq := he
end Poincare4D.PlacementContractR3
