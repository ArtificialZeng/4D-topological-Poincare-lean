import H3AssemblyR4
import H3SanityR3
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.SanityR4
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}


-- Exact reduced incidence from RevH3R3Model, with global parity grading restored.
def reviewIncR4 (r c : ℕ) : ℤ :=
  if r = 0 then (if c = 1 then 1 else 0)
  else if r = 1 then (if c = 0 ∨ c = 1 then 1 else 0)
  else if c = r then 1 else 0

def globalRowR4 (n : ℕ) : ℕ ⊕ ℕ := if n % 2 = 1 then .inl n else .inr n
def globalColR4 (n : ℕ) : ℕ ⊕ ℕ := if n % 2 = 1 then .inr n else .inl n
def handleIndexR4 : ℕ ⊕ ℕ → ℕ := Sum.elim id id
def reducedIncR4 (σ τ : ℕ ⊕ ℕ) : ℤ :=
  if σ = globalRowR4 (handleIndexR4 σ) ∧ τ = globalColR4 (handleIndexR4 τ)
    then reviewIncR4 (handleIndexR4 σ) (handleIndexR4 τ) else 0

/-- The review's cross-X entry survives the grading but violates Q2 support. -/
theorem review_model_rejectedR4 :
    ¬ IncidenceSupportR4 (fun i : ℕ => ({Sum.inl i} : Set (ℕ ⊕ ℕ)))
      (fun i => {Sum.inr i}) (fun i => i % 2 = 1) reducedIncR4 := by
  intro h
  have hn : reducedIncR4 (Sum.inr 0) (Sum.inr 1) ≠ 0 := by
    norm_num [reducedIncR4, globalRowR4, globalColR4, handleIndexR4, reviewIncR4]
  obtain ⟨i, hi | hi⟩ := h _ _ hn
  · simpa using hi.2.1
  · simpa using hi.2.2

/-- Nonvacuous algebraic consistency of the support law, in both parity directions.
One identity block at every chunk: globalD is identity in the global grading. -/
def identityIncR4 (σ τ : ℕ ⊕ ℕ) : ℤ :=
  by
    classical
    exact if ∃ i, σ = globalRowR4 i ∧ τ = globalColR4 i then 1 else 0

theorem identity_supportR4 :
    IncidenceSupportR4 (fun i : ℕ => ({Sum.inl i} : Set (ℕ ⊕ ℕ)))
      (fun i => {Sum.inr i}) (fun i => i % 2 = 1) identityIncR4 := by
  intro σ τ hn
  have he : ∃ i, σ = globalRowR4 i ∧ τ = globalColR4 i := by
    by_contra h
    simp [identityIncR4, h] at hn
  obtain ⟨i, rfl, rfl⟩ := he
  refine ⟨i, ?_⟩
  by_cases ho : i % 2 = 1
  · exact Or.inl ⟨ho, by simp [globalRowR4, ho], by simp [globalColR4, ho]⟩
  · exact Or.inr ⟨ho, by simp [globalColR4, globalRowR4, ho], by simp [globalColR4, globalRowR4, ho]⟩

theorem even_identity_signR4 : identityIncR4 (Sum.inr 0) (Sum.inl 0) = 1 := by
  have h : ∃ i, Sum.inr 0 = globalRowR4 i ∧ Sum.inl 0 = globalColR4 i :=
    ⟨0, by norm_num [globalRowR4], by norm_num [globalColR4]⟩
  simp [identityIncR4, h]

theorem odd_identity_signR4 : identityIncR4 (Sum.inl 1) (Sum.inr 1) = 1 := by
  have h : ∃ i, Sum.inl 1 = globalRowR4 i ∧ Sum.inr 1 = globalColR4 i :=
    ⟨1, by norm_num [globalRowR4], by norm_num [globalColR4]⟩
  simp [identityIncR4, h]

/-- Two distinct formulas cannot describe the same time/point of one motion. -/
theorem two_formulas_rejectedR4 {Y Z : Type} (motion : Y → Z) (f g : Y → Z)
    (hf : ∀ y, motion y = f y) (hg : ∀ y, motion y = g y) : f = g := by
  funext y
  exact (hf y).symm.trans (hg y)

/-- A pair already removed by the first returned handle cannot be removed again
by the other returned handle. This is the exact set-level two-return obstruction. -/
theorem two_tricks_rejectedR4 {Y : Type} {D A : Set Y} {h h' : Y → Y} {p q : Y}
    (first : h '' D ∩ A = (D ∩ A) \ {p,q}) :
    ¬ (p ∈ h '' D ∩ A ∧ h' '' (h '' D) ∩ A = ((h '' D) ∩ A) \ {p,q}) := by
  rintro ⟨hp, _⟩
  rw [first] at hp
  exact hp.2 (mem_insert _ _)

section Blueprint
variable {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
theorem zeroFlow_rejectedR4 (Q : JointExportR4 B) (hnc : ∃ w, w ∉ criticalSet B) :
    Q.flowExport.flow ≠ Sanity.zeroFlow R := Sanity.zeroFlow_not_export Q.flowExport hnc

theorem two_returns_same_towerR4 (Q : JointExportR4 B) (p : PackageR4 B Q)
    (i : ℕ) (j : Fin (p.toR3.T.Bconstructed (i+1)).count) :
    (p.toR3.J.BtargetFrame (i+1) j).framed.tower =
      (p.toR3.d.base.minusRequest i j).targetFrame.framed.tower :=
  two_returns_same_towerR3 p.toR3 i j
end Blueprint

section EmptyPair
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
/-- The new relative-pair fields are jointly satisfiable in the empty case. This
is conditional on an exported blueprint, not a constructed geometric blueprint. -/
def emptyPairR4 (Γ : CellularExportR3 Bc) (i : ℕ)
    (hrow : (Bc.raw.Xhandles i).three = 0) (hcol : IsEmpty (ExchangedTwo Bc i)) :
    PairCompatibilityR4 Γ i := by
  letI := hcol
  refine { rowLift := 0
           colLift := 0
           row_support := ?_
           row_eval := ?_
           col_support := ?_
           col_eval := ?_
           include_d := ?_
           restrict_d := ?_ }
  · intro v σ hσ
    simpa using hσ
  · intro v k
    exact (Fin.cast hrow k).elim0
  · intro v σ hσ
    simpa using hσ
  · intro v β
    exact isEmptyElim β
  · intro v τ ht hge
    simp [tailBoundaryR4]
  · intro b hb β
    exact isEmptyElim β
end EmptyPair

section OneMove
open Sanity
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
theorem oneMove_trivialR4 (Φ : ThreadingContract.LocalMorseFlow R) {T : RawMiddle Bc}
    {A : H3aCertificateR3 T} {N : PassNormalization T} {C : PostPassConfiguration N}
    {X : PostPassTowers N C} {J : RequestFamily N C X} (D : H3dCertificateR3 Φ A X J)
    (H : ReturnedFamilyR3 J.toLegacy) (Hm : MinusReturned D.base)
    (h0 : ∀ m, (T.Bconstructed m).count = 0)
    (hc : ∀ m t x, (A.bsys m).casson.map t x = x) :
    Nonempty (OneMoveActionR4 Φ D H Hm) := by
  refine ⟨{ Bmove := fun _ => idIsotopy U
            whitney := fun _ => idIsotopy U
            half_casson := fun m t x => (hc m t x).symm
            half_whitney := fun m t x => (hc m 1 x).symm
            formula0 := fun j => (Fin.cast (h0 0) j).elim0
            formula := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            start0 := fun j => (Fin.cast (h0 0) j).elim0
            start := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            action0 := fun j => (Fin.cast (h0 0) j).elim0
            action := fun i j => (Fin.cast (h0 (i+1)) j).elim0
            support := ⟨empty_subset _, fun i => empty_subset _⟩
            level := fun m t => idIsotopy_image t _
            offB := ?_ }⟩
  intro m k j
  rw [idIsotopy_image, Set.disjoint_left]
  rintro p ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨_, ⟨s', rfl⟩, hEq⟩
  have e : (A.bsys m).d k s = (A.bsys m).a j s' :=
    Subtype.ext (by rw [(A.bsys m).d_eq, (A.bsys m).a_eq, hc]; exact hEq.symm)
  exact (Fin.cast (h0 m) ((A.bsys m).cover.coverage.symm ⟨k, j, ⟨s, s', e⟩⟩).1).elim0

end OneMove
end Poincare4D.H3.SanityR4
