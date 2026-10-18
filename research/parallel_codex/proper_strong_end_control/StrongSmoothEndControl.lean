import ActualStrongEndControl
import ControlledSmoothBarriers

/-! Conditional smooth barriers for the very same two end-fixed deformations.
Only compatibility of the explicitly supplied puncture smooth atlas is added.
The barrier theorem is generic; no second existential cap is selected. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperStrongEndControl
open Set Topology DifferentialGeometry.Topology
open ProperCobordism ProperEndExhaustion RegularProperEnds
open scoped ContinuousMap Manifold ContDiff
universe u

/-- Preserve the exact relative end deformations and their five controls
through genuine ambient smooth-superlevel refinement on the same U and W.
The threshold is not claimed regular, and smoothing existence is not proved. -/
theorem exists_actual_strong_smooth_controlled_barriers
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M),
      (U : Set ({p}ᶜ : Set M)).Nonempty ∧ Nonempty (U ≃ₜ Euclidean4) ∧
      (∃ b : Disk 4 → ({p}ᶜ : Set M), IsClosedEmbedding b ∧
        b '' diskInterior 4 = (U : Set ({p}ᶜ : Set M)) ∧
        ∃ φ : OpenPartialHomeomorph ({p}ᶜ : Set M) Euclidean4,
          φ.source = (U : Set ({p}ᶜ : Set M)) ∧ φ.target = UnitCap Euclidean4) ∧
      ContractibleSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) ∧
      ∃ (r : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (s : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((bottom (U : Set ({p}ᶜ : Set M))).comp r) (range (bottom (U : Set ({p}ᶜ : Set M)))))
        (S : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((top (U : Set ({p}ᶜ : Set M))).comp s) (range (top (U : Set ({p}ᶜ : Set M)))))
        (E D : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M))))
        (f : ℕ → ({p}ᶜ : Set M) × ℝ → ℝ),
        r.comp (bottom (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id ({p}ᶜ : Set M) ∧
        s.comp (top (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id U ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap r ∧ IsProperMap s ∧ IsProperMap R ∧ IsProperMap S ∧
        (∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (E n) (E (n+1))) ∧
        ∀ n,
          D n = {z | (1/2 : ℝ) ≤ f n (ambientInclusion U z)} ∧
          E (2*n) ⊆ interior (D n) ∧ D n ⊆ interior (E (2*n+1)) ∧
          ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ (f n) ∧
          HasCompactSupport (f n) ∧ (∀ z, 0 ≤ f n z) ∧
          (∀ z ∈ E (2*n), 1 ≤ f n (ambientInclusion U z)) ∧
          (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f n (x,t)) ∧
            HasCompactSupport (fun x => f n (x,t))) ∧
          frontier (D n) ⊆ {z | f n (ambientInclusion U z) = (1/2 : ℝ)} ∧
          (bottom (U : Set ({p}ᶜ : Set M))) ⁻¹' D n = {x | (1/2 : ℝ) ≤ f n (x,0)} ∧
          (top (U : Set ({p}ᶜ : Set M))) ⁻¹' D n = {x : U | (1/2 : ℝ) ≤ f n (x.val,1)} ∧
          StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
            R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (D n) (D (n+1)) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨U,hUn,hUe,hcap,hcontract,hsc,hsci,r,s,R,S,E,
    hrb,hst,hi,hj,hr,hs,hR,hS,hE⟩ := exists_actual_strong_controlled_ends h p
  obtain ⟨D,f,hD⟩ := exists_capped_smooth_controlled_refinement U
    R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap E hE
  exact ⟨U,hUn,hUe,hcap,hcontract,hsc,hsci,r,s,R,S,E,D,f,
    hrb,hst,hi,hj,hr,hs,hR,hS,hE,hD⟩

end Poincare4D.ProperStrongEndControl
