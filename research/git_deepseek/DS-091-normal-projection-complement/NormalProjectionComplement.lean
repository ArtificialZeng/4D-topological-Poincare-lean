/-
DS-091: exact linear normal-projection/complement equivalence.

For real normed spaces `E F` with `E` finite-dimensional and a continuous
linear map `B : E →L[ℝ] (E × F)`, the normal reading `fst.comp B` is
surjective if and only if the literal vertical slice `(inr ℝ E F).range`
and the literal image `B.range` are complementary submodules of `E × F`.

This is the bounded linear-algebra block used by Codex's independently owned
`normal_tube_parallel_transversality` consumer.  It is not the nonlinear
tube/Sard geometry and it assumes no injectivity of `B`, no desired
complementarity, and no inverse.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

set_option autoImplicit false

namespace Poincare4D.NormalTubeParallelTransversality

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a finite-dimensional real normed space `E` and arbitrary real normed
`F`, surjectivity of the normal projection `fst.comp B` of a continuous linear
map `B : E →L[ℝ] (E × F)` is equivalent to the literal submodule
complementarity `IsCompl (inr ℝ E F).range B.range` in `E × F`.

The forward direction uses that the endomorphism `fst.comp B` of the
finite-dimensional space `E` is injective when it is surjective.  The reverse
direction uses the actual supremum decomposition, with no rank notation. -/
theorem surjective_fst_comp_iff_isCompl_inr_range [FiniteDimensional ℝ E]
    (B : E →L[ℝ] (E × F)) :
    Function.Surjective ((ContinuousLinearMap.fst ℝ E F).comp B) ↔
      IsCompl (ContinuousLinearMap.inr ℝ E F).range B.range := by
  constructor
  · intro hB
    -- A surjective endomorphism of finite-dimensional `E` is injective.
    have hInj : Function.Injective ((ContinuousLinearMap.fst ℝ E F).comp B) := by
      have hB' : Function.Surjective
          (((ContinuousLinearMap.fst ℝ E F).comp B : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
        intro y
        obtain ⟨x, hx⟩ := hB y
        exact ⟨x, hx⟩
      exact (LinearMap.injective_iff_surjective
        (f := (((ContinuousLinearMap.fst ℝ E F).comp B : E →L[ℝ] E) : E →ₗ[ℝ] E))).2 hB'
    refine isCompl_iff.mpr ⟨?_, ?_⟩
    · -- Disjointness: a vector in the vertical slice and in `B.range` is zero.
      rw [disjoint_iff]
      refine (Submodule.eq_bot_iff _).mpr ?_
      intro z hz
      rw [Submodule.mem_inf] at hz
      obtain ⟨hz_inr, hz_B⟩ := hz
      obtain ⟨y, rfl⟩ := hz_inr
      obtain ⟨u, hu⟩ := hz_B
      have hfirst : (B u).1 = 0 := by
        have h := congrArg Prod.fst hu
        simpa using h
      have hBu : (ContinuousLinearMap.fst ℝ E F).comp B u = 0 := by
        simpa using hfirst
      have hu0 : u = 0 := hInj (a₁ := u) (a₂ := 0) (by simpa using hBu)
      calc
        (ContinuousLinearMap.inr ℝ E F) y = B u := hu.symm
        _ = B 0 := by rw [hu0]
        _ = 0 := map_zero B
    · -- Codisjointness: subtract the `B`-part from an arbitrary pair.
      rw [codisjoint_iff]
      refine Submodule.eq_top_iff'.mpr ?_
      intro z
      obtain ⟨u, hu⟩ := hB z.1
      have hu' : (B u).1 = z.1 := by simpa using hu
      refine Submodule.mem_sup.mpr
        ⟨(ContinuousLinearMap.inr ℝ E F) (z.2 - (B u).2),
          ⟨z.2 - (B u).2, rfl⟩, B u, ⟨u, rfl⟩, ?_⟩
      ext <;> simp [hu']
  · intro h x
    -- The vertical and `B` ranges span the product, so they span `(x, 0)`.
    have hx : (x, (0 : F)) ∈
        (ContinuousLinearMap.inr ℝ E F).range ⊔ B.range := by
      rw [h.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨u, rfl⟩ := hb
    refine ⟨u, ?_⟩
    have h1 := congrArg Prod.fst hab
    simpa using h1

end Poincare4D.NormalTubeParallelTransversality
