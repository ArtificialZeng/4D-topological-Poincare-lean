import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Finset.Sort

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Classical

/-- The literal set of parameters in `[0,1]` at which `phi` takes the fixed
value `a`. -/
def levelCrossingSet (phi : ℝ → ℝ) (a : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a}

/-- A `C¹` real function crosses a fixed level `a` only finitely often on the
compact interval `[0,1]`, provided every crossing in that interval is
transverse (`deriv phi t ≠ 0`).  No finiteness, discreteness, or enumeration of
the crossing set is assumed. -/
theorem finite_transverse_level_crossings (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ 1 phi) (a : ℝ)
    (htrans : ∀ t ∈ Set.Icc (0 : ℝ) 1, phi t = a → deriv phi t ≠ 0) :
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a}.Finite := by
  classical
  let S : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a}
  have hclosed : IsClosed S := by
    have hIcc : IsClosed (Set.Icc (0 : ℝ) 1) := isClosed_Icc
    have hpre : IsClosed (phi ⁻¹' ({a} : Set ℝ)) :=
      isClosed_singleton.preimage hphi.continuous
    have hset : S = Set.Icc (0 : ℝ) 1 ∩ phi ⁻¹' ({a} : Set ℝ) := by
      ext t
      simp [S]
    rw [hset]
    exact hIcc.inter hpre
  have hcompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hclosed (fun t ht => ht.1)
  have hdiscrete : IsDiscrete S := by
    rw [isDiscrete_iff_nhdsNE]
    intro x hx
    rw [Filter.inf_principal_eq_bot]
    have hderiv : HasDerivAt phi (deriv phi x) x :=
      (hphi.differentiable_one x).hasDerivAt
    have hne : deriv phi x ≠ 0 := htrans x hx.1 hx.2
    have hev : ∀ᶠ z in 𝓝[≠] x, phi z ≠ a := hderiv.eventually_ne hne
    filter_upwards [hev] with z hz
    exact fun hzS => hz hzS.2
  exact hcompact.finite hdiscrete

/-- The transverse crossing set is strictly increasingly enumerated by a map
on `Fin N`, and the range is exactly the literal crossing set.  The
construction uses the finite cardinality of the crossing set; in particular,
the empty crossing set gives `N = 0`. -/
theorem exists_strictMono_ordered_crossings (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ 1 phi) (a : ℝ)
    (htrans : ∀ t ∈ Set.Icc (0 : ℝ) 1, phi t = a → deriv phi t ≠ 0) :
    ∃ (N : ℕ) (tau : Fin N → ℝ), StrictMono tau ∧
      Set.range tau = {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a} := by
  classical
  have hS : {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a}.Finite :=
    finite_transverse_level_crossings phi hphi a htrans
  let s : Finset ℝ := hS.toFinset
  refine ⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin, hS.coe_toFinset]

/-- If neither endpoint crosses the level, the strict enumeration of the
transverse crossing set is supported entirely in the open interval `(0,1)`.
The enumeration itself is the same one produced by
`exists_strictMono_ordered_crossings`. -/
theorem exists_strictMono_ordered_crossings_interior (phi : ℝ → ℝ)
    (hphi : ContDiff ℝ 1 phi) (a : ℝ)
    (htrans : ∀ t ∈ Set.Icc (0 : ℝ) 1, phi t = a → deriv phi t ≠ 0)
    (h0 : phi 0 ≠ a) (h1 : phi 1 ≠ a) :
    ∃ (N : ℕ) (tau : Fin N → ℝ), StrictMono tau ∧
      Set.range tau = {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a} ∧
      (∀ i : Fin N, tau i ∈ Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨N, tau, hmono, hrange⟩ :=
    exists_strictMono_ordered_crossings phi hphi a htrans
  refine ⟨N, tau, hmono, hrange, ?_⟩
  intro i
  have hi : tau i ∈ {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ phi t = a} := by
    rw [← hrange]
    exact Set.mem_range_self i
  rcases hi with ⟨hIcc, hphi_i⟩
  constructor
  · rcases lt_or_eq_of_le hIcc.1 with hlt | heq
    · exact hlt
    · exfalso
      exact h0 (by simpa [← heq] using hphi_i)
  · rcases lt_or_eq_of_le hIcc.2 with hlt | heq
    · exact hlt
    · exfalso
      exact h1 (by simpa [heq] using hphi_i)

end
