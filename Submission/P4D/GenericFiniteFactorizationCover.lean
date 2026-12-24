import Submission.P4D.Port436
import Submission.P4D.GenericLocalRegularFactorization
import Mathlib.Topology.Compactness.Compact

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
The FixedChart/center-preserving finite-subcover pattern is adapted from only
the first 97 lines of `FiniteFixedFactorizationCover.lean` at producer commit
2d8abc9b1c63e889fbca6ce9317aebfaa63825f7. No physical collar geometry is used.
The data below are outputs for the original g and fixed C, before any later
front, attaching germ or handle model.
-/

noncomputable section
set_option autoImplicit false
open Set Topology Metric Function Poincare4D LashofHandleContract
open scoped ContinuousMap

namespace LashofGenericRegularAmbient

variable {P E Q : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace Q] [T2Space Q]
  {U : TopologicalSpace.Opens E}

/-- Output of the actual local producer, before any future front or germ choice.
The source changes act on the SAME whole original open source U in both directions. -/
structure FixedChart (g : RegularFamily P U Q) (C : Set E) where
  center : P
  V : TopologicalSpace.Opens P
  center_mem : center ∈ V
  support : Set U
  compact_support : IsCompact support
  R : V → U ≃ₜ U
  continuous_forward : Continuous (fun z : V × U => R z.1 z.2)
  continuous_inverse : Continuous (fun z : V × U => (R z.1).symm z.2)
  base_identity : R ⟨center,center_mem⟩ = Homeomorph.refl U
  fixed_off_support : ∀ p (x : U), x ∉ support → R p x = x ∧ (R p).symm x = x
  L : TopologicalSpace.Opens E
  window_subset : C ⊆ L
  source_subset : L ≤ U
  factorization : ∀ (p : V) (x : L),
    g.eval (center,R p ⟨x.val,source_subset x.property⟩) =
      g.eval (p.val,⟨x.val,source_subset x.property⟩)

namespace FixedChart
variable {g : RegularFamily P U Q} {C : Set E}

/-- The chart map is the original fiber, not a chosen inverse branch. -/
def tau (c : FixedChart g C) : U → Q := fun x => g.eval (c.center,x)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LocallyCompactSpace E] [T2Space Q] in
theorem tau_isLocalHomeomorph (c : FixedChart g C) : IsLocalHomeomorph c.tau :=
  IsLocalHomeomorph.fiber_of_prod g.regular c.center

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [LocallyCompactSpace E] [T2Space Q] in
theorem tau_factorization (c : FixedChart g C) (p : c.V) (x : c.L) :
    c.tau (c.R p ⟨x.val,c.source_subset x.property⟩) =
      g.eval (p.val,⟨x.val,c.source_subset x.property⟩) := c.factorization p x

end FixedChart

/-- A chart with its ORIGINAL chosen center is produced by the actual local
source-ambient theorem; no global injectivity of g is required. -/
theorem exists_centered_chart [T2Space P] (g : RegularFamily P U Q)
    (h4 : Module.finrank ℝ E = 4) (p₀ : P) (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ c : FixedChart g C, c.center = p₀ := by
  obtain ⟨V,hp₀,S,hS,R,hR,hRi,hRzero,hRfix,L,hCL,hLU,hfactor⟩ :=
    LashofGenericRegularAmbient.exists_local_regular_ambient_factorization
      h4 U g p₀ C hC hCU
  exact ⟨{
    center := p₀
    V := V
    center_mem := hp₀
    support := S
    compact_support := hS
    R := R
    continuous_forward := hR
    continuous_inverse := hRi
    base_identity := hRzero
    fixed_off_support := hRfix
    L := L
    window_subset := hCL
    source_subset := hLU
    factorization := hfactor },rfl⟩

/-- Finite fixed charts are constructed from the SAME g and fixed compact C.
All their data precede every later front domain, attaching germ or cubical map. -/
theorem exists_finite_fixed_factorization_cover [T2Space P] [CompactSpace P]
    (h4 : Module.finrank ℝ E = 4) (g : RegularFamily P U Q)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ (s : Finset P) (c : s → FixedChart g C),
      (∀ j, (c j).center = j.val) ∧ (∀ p : P, ∃ j : s, p ∈ (c j).V) := by
  classical
  choose c hc using fun p => exists_centered_chart g h4 p C hC hCU
  have hp (p : P) : p ∈ (c p).V := by
    have h := (c p).center_mem
    rw [hc p] at h
    exact h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p => ((c p).V : Set P)) (fun p => (c p).V.isOpen)
    (fun p _ => mem_iUnion.mpr ⟨p,hp p⟩)
  refine ⟨s,fun j => c j.val,fun j => hc j.val,?_⟩
  intro p
  obtain ⟨j,hj,hpV⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  exact ⟨⟨j,hj⟩,hpV⟩

/-- A literal inclusion on the whole normed source, with Unit parameter and
nonempty compact singleton window. This specializes the general producer. -/
theorem inclusion_unit_nonvacuity (h4 : Module.finrank ℝ E = 4) :
    ({0} : Set E).Nonempty ∧
      ∃ (s : Finset Unit)
        (c : s → FixedChart
          (RegularFamily.inclusion Unit (⊤ : TopologicalSpace.Opens E)) ({0} : Set E)),
        (∀ j, (c j).center = j.val) ∧
          (∀ p : Unit, ∃ j : s, p ∈ (c j).V) := by
  refine ⟨⟨0, mem_singleton 0⟩, ?_⟩
  exact exists_finite_fixed_factorization_cover h4
    (RegularFamily.inclusion Unit (⊤ : TopologicalSpace.Opens E))
    {0} isCompact_singleton (by intro x _; trivial)

/-- Concrete four-dimensional instance of the signature/nonvacuity check. -/
theorem unit_euclidean4_inclusion_witness :
    ({0} : Set Euclidean4).Nonempty ∧
      ∃ (s : Finset Unit)
        (c : s → FixedChart
          (RegularFamily.inclusion Unit (⊤ : TopologicalSpace.Opens Euclidean4))
          ({0} : Set Euclidean4)),
        (∀ j, (c j).center = j.val) ∧
          (∀ p : Unit, ∃ j : s, p ∈ (c j).V) := by
  exact inclusion_unit_nonvacuity (by simp)

end LashofGenericRegularAmbient
