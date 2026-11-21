import H3XStatementsR5
import H3XC2Gen
import H3XC4Algebra

/-! T2 — H3c part 1: intermediate `PassState`, PROVED `PassState.applySwap` (ZERO geometry),
and the 4 named irreducible geometric residue leaves of C3 with exact Freedman 1982 lines:
- `InitialTransverseLiftLeaf` (F:3826–3840)
- `InitialJointNegligibleLeaf` (F:3830–3833, 3846–3852)
- `OneSignFlipStep` (F:3843)
- `OneSlideStep` (F:3843). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.Passes
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21)
open Poincare4D.H3 Poincare4D.H3X.R5 Poincare4D.H3X.C2
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
open Thm51Rows34.R2 (ImmersedSurface TransverseAt intersectionSign)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R}

/-- Preimage intersection pair between a candidate descending sphere family and `ascending M.T i a`. -/
abbrev HitOf {B : BlueprintR21 O} {F : FlowExportR3 B} (M : CanonicalMiddleR5 B F) (i : ℕ)
    (desc : Fin (B.raw.Xhandles i).three → C(Sphere2, M.T.M2 i))
    (k : Fin (B.raw.Xhandles i).three) (a : AIndex M.T i) :=
  { p : Sphere2 × (M.T.Xsystem i).domain a // desc k p.1 = ascending M.T i a p.2 }

/-- Intermediate handle-pass state at chunk `i` after a cumulative `basis` change. -/
structure PassState {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) where
  basis : (Fin (B.raw.Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (B.raw.Xhandles i).three → ℤ)
  passed : Relative23 (B.raw.X i)
  passedExport : PresentationExportR21 passed
  three_eq : passed.three = (B.raw.Xhandles i).three
  two_eq : passed.two = (B.raw.Xhandles i).two
  middle_eq : passed.middle = (B.raw.Xhandles i).middle
  ascending_eq : ∀ (j : Fin passed.two) s, (passed.ascending j s).val =
    ((B.raw.Xhandles i).ascending (Fin.cast two_eq j) s).val
  descending : Fin (B.raw.Xhandles i).three → C(Sphere2, M.T.M2 i)
  embedded : ∀ k, IsClosedEmbedding (descending k)
  descending_eq : ∀ (k : Fin passed.three) s, (passed.descending k s).val =
    (descending (Fin.cast three_eq k) s).val
  boundary_eq : ∀ (v : Fin (B.raw.Xhandles i).three → ℤ) (j : Fin passed.two),
    passed.boundary (fun k => v (Fin.cast three_eq k)) j =
      (B.raw.Xhandles i).boundary (basis v) (Fin.cast two_eq j)
  passedD : ∀ k, ImmersedSurface (M.a.xsys i).orient.ambient (descending k)
  passedD_regular : ∀ k x, x ∈ (passedD k).source.regular
  finite : ∀ k a, Fintype (HitOf M i descending k a)
  sign : ∀ k a, HitOf M i descending k a → ℤ
  sign_unit : ∀ k a p, sign k a p = 1 ∨ sign k a p = -1
  on_main : ∀ k a (p : HitOf M i descending k a), p.val.2 ∈ (M.T.Xsystem i).mainSection a
  transverse : ∀ k a (p : HitOf M i descending k a),
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (M.T.M2 i)
      (Subtype.val '' range (ascending M.T i a)) (Subtype.val '' range (descending k))
      (descending k p.val.1).val)
  agrees : ∀ k a (p : HitOf M i descending k a),
    TransverseAt (passedD k) ((M.a.xsys i).orient.A a) p.val.1 p.val.2 ∧
      sign k a p = intersectionSign (passedD k) ((M.a.xsys i).orient.A a) p.val.1 p.val.2
  entry_eq : ∀ k a, letI := finite k a;
    (M.T.unverifiedCoefficients i).intersectionMap (basis (Pi.single k 1)) a =
      ∑ p : HitOf M i descending k a, sign k a p
  off_plus_collar : ∀ j st k,
    ((M.plus_pushed i j).collar st).val ∉ Subtype.val '' range (descending k)
  off_minus_collar : ∀ j st k,
    ((M.minus_pushed i j).collar st).val ∉ Subtype.val '' range (descending k)
  negligible : Pi1Negligible (X := M.T.M2 i)
    {x | (∃ k, x ∈ range (descending k)) ∨ ∃ α, x ∈ range (ascending M.T i α)}

/-- PROVED C3 swap step (ZERO geometry): applies `ElemOp.swap a b` to `PassState M i`. -/
def PassState.applySwap {B : BlueprintR21 O} {F : FlowExportR3 B}
    {M : CanonicalMiddleR5 B F} {i : ℕ} (S : PassState M i)
    (a b : Fin (B.raw.Xhandles i).three) : PassState M i :=
  let σ : Equiv.Perm (Fin (B.raw.Xhandles i).three) := Equiv.swap a b
  let e3 : Fin S.passed.three ≃ Fin (B.raw.Xhandles i).three := finCongr S.three_eq
  let σ' : Equiv.Perm (Fin S.passed.three) := e3.trans (σ.trans e3.symm)
  { basis := (ElemOp.swap a b).toEquiv.trans S.basis
    passed := reindexRelative23 S.passed σ'
    passedExport := reindexExportR21 S.passedExport σ'
    three_eq := S.three_eq, two_eq := S.two_eq, middle_eq := S.middle_eq
    ascending_eq := S.ascending_eq
    descending := fun k => S.descending (σ k)
    embedded := fun k => S.embedded (σ k)
    descending_eq := fun k s => by
      change (S.passed.descending (σ' k) s).val = (S.descending (σ (Fin.cast S.three_eq k)) s).val
      rw [S.descending_eq (σ' k) s]
      have hc : Fin.cast S.three_eq (σ' k) = σ (Fin.cast S.three_eq k) := by
        change e3 (e3.symm (σ (e3 k))) = σ (e3 k); exact e3.apply_symm_apply _
      rw [hc]
    boundary_eq := fun v j => by
      change S.passed.boundary (fun k => v (Fin.cast S.three_eq (σ'.symm k))) j =
        (B.raw.Xhandles i).boundary (S.basis (fun l => v (σ l))) (Fin.cast S.two_eq j)
      have hcast : ∀ k : Fin S.passed.three, Fin.cast S.three_eq (σ'.symm k) = σ (Fin.cast S.three_eq k) := by
        intro k; change e3 (e3.symm (σ.symm (e3 k))) = σ (e3 k)
        rw [e3.apply_symm_apply]; simp [σ]
      simpa only [hcast] using S.boundary_eq (fun l => v (σ l)) j
    passedD := fun k => S.passedD (σ k), passedD_regular := fun k => S.passedD_regular (σ k)
    finite := fun k α => S.finite (σ k) α, sign := fun k α => S.sign (σ k) α
    sign_unit := fun k α => S.sign_unit (σ k) α, on_main := fun k α => S.on_main (σ k) α
    transverse := fun k α => S.transverse (σ k) α, agrees := fun k α => S.agrees (σ k) α
    entry_eq := fun k α => by
      change (M.T.unverifiedCoefficients i).intersectionMap
        (S.basis ((ElemOp.swap a b).toEquiv (Pi.single k 1))) α = _
      rw [swap_single a b k]; exact S.entry_eq (σ k) α
    off_plus_collar := fun j st k => S.off_plus_collar j st (σ k)
    off_minus_collar := fun j st k => S.off_minus_collar j st (σ k)
    negligible := by
      have hset : {x : M.T.M2 i | (∃ k, x ∈ range (S.descending (σ k))) ∨
          ∃ α, x ∈ range (ascending M.T i α)} =
          {x : M.T.M2 i | (∃ k, x ∈ range (S.descending k)) ∨
          ∃ α, x ∈ range (ascending M.T i α)} := by
        ext x; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro (⟨k, hk⟩ | hα); exact Or.inl ⟨σ k, hk⟩; exact Or.inr hα
        · rintro (⟨k, hk⟩ | hα)
          · exact Or.inl ⟨σ.symm k, by simpa using hk⟩
          · exact Or.inr hα
      rw [hset]; exact S.negligible }

/-! ## Named Irreducible Geometric Residue Leaves of C3 (Freedman 1982 lines) -/

/-- OPEN (C3-Lift, F:3826–3840): invariance-of-domain lift of standard transverse charts
from `M¹_i` to `M²_i` along `M¹_i ⊆ M²_i`. -/
def InitialTransverseLiftLeaf {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) : Prop :=
  ∀ k a (p : M.T.M1 i), p ∈ (M.T.unverifiedCoefficients i).hits k a →
    Nonempty (Section10SkeletonR2.StandardTransversePointR2 (M.T.M2 i)
      (Subtype.val '' range (ascending M.T i a))
      (Subtype.val '' range ((inc (M.T.M1 i) (M.T.M2 i) (M.T.M1inM2 i)).comp
        ((M.T.Xsystem i).descending k))) p.val)

/-- OPEN (C3-InitNeg, F:3830–3833, 3846–3852): joint `π₁`-negligibility of `{D_orig} ∪ {A}` in `M²_i`. -/
def InitialJointNegligibleLeaf {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) : Prop :=
  Pi1Negligible (X := M.T.M2 i)
    {x | (∃ k, x ∈ range ((inc (M.T.M1 i) (M.T.M2 i) (M.T.M1inM2 i)).comp
        ((M.T.Xsystem i).descending k))) ∨ ∃ α, x ∈ range (ascending M.T i α)}

/-- OPEN (C3-SignFlip, F:3843): geometric orientation reversal of one 3-handle `k` of `X_i`
(updates `Relative23`, `PresentationExportR21`, and `ImmersedSurface` orientation). -/
def OneSignFlipStep {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) : Prop :=
  ∀ (S : PassState M i) (k : Fin (B.raw.Xhandles i).three),
    ∃ S' : PassState M i, S'.basis = (ElemOp.signFlip k).toEquiv.trans S.basis

/-- OPEN (C3-Slide, F:3843): one geometric 3-handle slide of `k₁` over `k₂` (`±1`) in `X_i`
along a clean guide arc in `(Xhandles i).middle` avoiding `A` and both pushed B-tower collars. -/
def OneSlideStep {B : BlueprintR21 O} {F : FlowExportR3 B}
    (M : CanonicalMiddleR5 B F) (i : ℕ) : Prop :=
  ∀ (S : PassState M i) (k₁ k₂ : Fin (B.raw.Xhandles i).three) (hne : k₁ ≠ k₂) (add : Bool),
    ∃ S' : PassState M i, S'.basis = (ElemOp.unitSlide k₁ k₂ hne add).toEquiv.trans S.basis

end Poincare4D.H3X.Passes
