import Poincare4DModern.Core.BKKPR15_16Stage3ForeignWhitneyPatches4D
import Poincare4DModern.Core.BKKPR15_16Stage3FullMasterSourceClassification4D
import Poincare4DModern.Core.BKKPR15_16Stage3SphereStripPatchTransport4D

/-!
Exact foreign Whitney source transport through the merged finite local
master probes. The moving model surface may hit a foreign Whitney
core, but its hit is transverse and strictly interior, at a unique
actual foreign source. No moved self-double point and no moved hit on
an original stationary sphere can lie on a foreign Whitney core.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Model
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {τ : Type} {n t : ℕ}
  (β : τ → Euc 2 → M)
  (source : Fin t → τ × Euc 2) (c : Fin t → Euc 2) (rad : Fin t → ℝ)
  (surf : Fin t → Euc 2 → M) (oldSurf : Fin n → Euc 2 → M) (oldDom : Fin n → Set (Euc 2))
  (f : Euc 2 → M) (PG : Set (Euc 2))

local notation "dom" => (fun j : Fin t => Metric.closedBall (c j) (rad j))
local notation "ext" => (Fin.addCases oldSurf surf : Fin (n+t) → Euc 2 → M)
local notation "extDom" => (Fin.addCases oldDom dom : Fin (n+t) → Set (Euc 2))

/-- The actual foreign-core exclusion set covers every source outside
the selected exact patches. Thus a moved surface avoiding that closed
set has the following four actual geometric properties. The hypotheses
are exactly the added finite source-patch certificate and the corresponding
merged master clauses; no new general-position assumption is used. -/
theorem stage3_full_master_foreign_hit_geometry
    (orient : SmoothOrientation4D M) {Q : Set M}
    (hrad : ∀ j, 0 < rad j)
    (hEqOn : ∀ j, Set.EqOn (surf j) (β (source j).1) (Metric.ball (c j) (2*rad j)))
    (hLens : ∀ j, dom j ⊆ parabLensInt2D)
    (hCover : ∀ i q, q ∈ parabLens2D → β i q ∉ Q →
      ∃ j, (source j).1 = i ∧ q ∈ Metric.ball (c j) (rad j))
    (hMoveQ : ∀ p ∈ PG, f p ∉ Q)
    (hBal : ∀ j : Fin (n+t), IsAlgebraicallyBalanced
      {py : Euc 2 × Euc 2 | py.1 ∈ PG ∧ py.2 ∈ extDom j ∧ f py.1 = ext j py.2}
      (fun py => manifoldTransverseSign4D orient f (ext j) py.1 py.2))
    (hInt : ∀ j p, p ∈ PG → ∀ y ∈ extDom j, f p = ext j y → p ∈ interior PG)
    (hMoveDouble : ∀ p₁ ∈ PG, ∀ p₂ ∈ PG, p₁ ≠ p₂ → f p₁ = f p₂ →
      ∀ j, ∀ y ∈ extDom j, f p₁ ≠ ext j y)
    (hMoveExt : ∀ p ∈ PG, ∀ j₁ j₂, ∀ y₁ ∈ extDom j₁, ∀ y₂ ∈ extDom j₂,
      (j₁ ≠ j₂ ∨ y₁ ≠ y₂) → f p = ext j₁ y₁ → f p ≠ ext j₂ y₂) :
    (∀ p ∈ PG, ∀ i q, q ∈ parabLens2D → f p = β i q →
      ∃ j, (source j).1 = i ∧ q ∈ Metric.ball (c j) (rad j) ∧ f p = surf j q) ∧
    (∀ p ∈ PG, ∀ i q, q ∈ parabLens2D → f p = β i q →
      p ∈ interior PG ∧ q ∈ parabLensInt2D ∧ IsManifoldTransverseAt 4 f (β i) p q) ∧
    (∀ p₁ ∈ PG, ∀ p₂ ∈ PG, p₁ ≠ p₂ → f p₁ = f p₂ →
      ∀ i q, q ∈ parabLens2D → f p₁ ≠ β i q) ∧
    (∀ p ∈ PG, ∀ i q l v, q ∈ parabLens2D → v ∈ parabLens2D →
      f p = β i q → f p = β l v → i=l ∧ q=v) ∧
    (∀ p ∈ PG, ∀ i q, q ∈ parabLens2D → f p = β i q →
      ∀ j : Fin n, ∀ y ∈ oldDom j, f p ≠ oldSurf j y) := by
  have hc (p : Euc 2) (hp : p ∈ PG) (i : τ) (q : Euc 2) (hq : q ∈ parabLens2D)
      (he : f p = β i q) : ∃ j, (source j).1 = i ∧ q ∈ Metric.ball (c j) (rad j) ∧ f p = surf j q := by
    have hn : β i q ∉ Q := by rw [← he]; exact hMoveQ p hp
    obtain ⟨j,hj,hqj⟩ := hCover i q hq hn
    refine ⟨j,hj,hqj,?_⟩
    rw [hEqOn j (Metric.ball_subset_ball (by linarith [hrad j]) hqj),hj]
    exact he
  refine ⟨hc,?_,?_,?_,?_⟩
  · intro p hp i q hq he
    obtain ⟨j,hj,hqj,hEq⟩ := hc p hp i q hq he
    have hqC : q ∈ dom j := Metric.ball_subset_closedBall hqj
    have hQ : q ∈ extDom (Fin.natAdd n j) := by simpa only [Fin.addCases_right] using hqC
    have hF : f p = ext (Fin.natAdd n j) q := by simpa only [Fin.addCases_right] using hEq
    refine ⟨hInt _ p hp q hQ hF,hLens j hqC,?_⟩
    have hn : manifoldTransverseSign4D orient f (ext (Fin.natAdd n j)) p q ≠ 0 := by
      rcases (hBal (Fin.natAdd n j)).2.1 (p,q) ⟨hp,hQ,hF⟩ with h|h
      · rw [h]; norm_num
      · rw [h]; norm_num
    have ht := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hF).mp hn
    have ht' : IsManifoldTransverseAt 4 f (surf j) p q := by simpa only [Fin.addCases_right] using ht
    have hEv : surf j =ᶠ[𝓝 q] β i := by
      filter_upwards [Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith [hrad j]) hqj)] with z hz
      rw [hEqOn j hz,hj]
    intro h
    have ht'' := ht' hEq
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (f p) ∘ f) p).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (f p) ∘ surf j) q).toLinearMap = ⊤ at ht''
    rw [(hEv.fun_comp (chartAt Euc4 (f p))).fderiv_eq] at ht''
    exact ht''
  · intro p₁ hp₁ p₂ hp₂ hne h i q hq he
    obtain ⟨j,hj,hqj,hEq⟩ := hc p₁ hp₁ i q hq he
    have hdom' : q ∈ extDom (Fin.natAdd n j) := by simpa only [Fin.addCases_right] using Metric.ball_subset_closedBall hqj
    exact hMoveDouble p₁ hp₁ p₂ hp₂ hne h _ q hdom'
      (by simpa only [Fin.addCases_right] using hEq)
  · intro p hp i q l v hq hv he he'
    obtain ⟨j,hj,hqj,hEq⟩ := hc p hp i q hq he
    obtain ⟨j',hj',hvj,hEq'⟩ := hc p hp l v hv he'
    have hqC : q ∈ extDom (Fin.natAdd n j) := by simpa only [Fin.addCases_right] using Metric.ball_subset_closedBall hqj
    have hvC : v ∈ extDom (Fin.natAdd n j') := by simpa only [Fin.addCases_right] using Metric.ball_subset_closedBall hvj
    have hf : f p = ext (Fin.natAdd n j) q := by simpa only [Fin.addCases_right] using hEq
    have hf' : f p = ext (Fin.natAdd n j') v := by simpa only [Fin.addCases_right] using hEq'
    by_contra hne
    have hn : Fin.natAdd n j ≠ Fin.natAdd n j' ∨ q ≠ v := by
      by_contra hn
      push Not at hn
      have hfin : j = j' := by
        apply Fin.ext
        have hv := congrArg Fin.val hn.1
        simp only [Fin.val_natAdd] at hv
        omega
      have hi : i = l := by rw [← hj,← hj',hfin]
      exact hne ⟨hi,hn.2⟩
    exact hMoveExt p hp _ _ q hqC v hvC hn hf hf'
  · intro p hp i q hq he l y hy hOld
    obtain ⟨j,hj,hqj,hEq⟩ := hc p hp i q hq he
    have hqC : q ∈ extDom (Fin.natAdd n j) := by simpa only [Fin.addCases_right] using Metric.ball_subset_closedBall hqj
    have hyC : y ∈ extDom (Fin.castAdd t l) := by simpa only [Fin.addCases_left] using hy
    have hne : Fin.natAdd n j ≠ Fin.castAdd t l := by
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_natAdd,Fin.val_castAdd] at hv
      omega
    exact hMoveExt p hp _ _ q hqC y hyC (Or.inl hne)
      (by simpa only [Fin.addCases_right] using hEq)
      (by simpa only [Fin.addCases_left] using hOld)

end Model

section ActualSphere
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {K : Set M} {τ : Type}

/-- Actual transversality of the new sphere to a foreign Whitney
core, transported from the full master model via its fixed smooth
spherical source chart. The model hit must be in the strict patch
interior, exactly as established by the merged master. -/
theorem stage3_foreign_transverse_actual_moved_sphere
    (orient : SmoothOrientation4D M) (G : CInfFramedSphere M K)
    (north : SphereS2) (φ : Euc 2 → Euc 2)
    (hφ : ContDiff ℝ ∞ φ) (hφbij : ∀ p, Function.Bijective (fderiv ℝ φ p))
    (f : Euc 2 → M) (A : Set (Euc 2))
    (heq : ∀ p ∈ A, f p = G.core (p1aSphereStripSource north φ p))
    (β : τ → Euc 2 → M)
    (hmodel : ∀ p ∈ A, ∀ i q, q ∈ parabLens2D → f p = β i q →
      p ∈ interior A ∧ q ∈ parabLensInt2D ∧ IsManifoldTransverseAt 4 f (β i) p q) :
    ∀ p ∈ A, ∀ i q, q ∈ parabLens2D →
      IsManifoldTransverseAt 4 (β i) (sphereLocalCoreMap4D G (p1aSphereStripSource north φ p))
        q (sphereLocalCoord4D (p1aSphereStripSource north φ p)) := by
  obtain ⟨ε,hε,hsign⟩ := p1a_sphere_patch_constant_sign orient G north φ hφ hφbij
    isOpen_interior f (fun p hp => heq p (interior_subset hp))
  intro p hp i q hq h
  let u := p1aSphereStripSource north φ p
  have hlocal : sphereLocalCoreMap4D G u (sphereLocalCoord4D u) = G.core u := by
    unfold sphereLocalCoreMap4D
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact G.extMap_eq u ⟨0,mem_closedBall_self zero_le_one⟩
  have hfp : f p = β i q := (heq p hp).trans (hlocal.symm.trans h.symm)
  have hM := hmodel p hp i q hq hfp
  have hNz := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hfp).mpr hM.2.2
  have hEqSign := hsign p hM.1 (β i) q hfp
  have hNz' : manifoldTransverseSign4D orient (sphereLocalCoreMap4D G u) (β i)
      (sphereLocalCoord4D u) q ≠ 0 := by
    intro hh
    apply hNz
    change manifoldTransverseSign4D orient f (β i) p q = ε *
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G u) (β i) (sphereLocalCoord4D u) q at hEqSign
    rw [hEqSign,hh,mul_zero]
  have ht := (manifoldTransverseSign4D_ne_zero_iff_transverse orient h.symm).mp hNz' h.symm
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (β i q) ∘ β i) q).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (β i q) ∘ sphereLocalCoreMap4D G u)
      (sphereLocalCoord4D u)).toLinearMap = ⊤
  rw [h,sup_comm]
  exact ht

end ActualSphere

#print axioms stage3_full_master_foreign_hit_geometry
#print axioms stage3_foreign_transverse_actual_moved_sphere

end Poincare4DModern.Core
