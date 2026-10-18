import CompactFrontierNeighborhoods
import ActualStrongEndControl

/-! Regular compact frontier manifolds on the SAME controlled exhaustion and
SAME end-fixed proper deformations. No second existential cap is selected. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open DifferentialGeometry.Topology
open Set Topology ProperCobordism ProperEndExhaustion ProperStrongEndControl
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]

/-- Constructed stagewise conclusions: separated compact barriers, genuine
regular levels at both faces, all five controls, and their actual compact
frontier manifolds. This predicate is used only as a theorem conclusion. -/
def RegularFrontierExhaustion (U : TopologicalSpace.Opens P)
    (H J : C(unitInterval × CappedCylinder (U : Set P),CappedCylinder (U : Set P)))
    (E D : CompactExhaustion (CappedCylinder (U : Set P)))
    (f : ℕ → P × ℝ → ℝ) (r : ℕ → ℝ) : Prop := ∀ n,
D n = {z | r n ≤ f n (ambientInclusion U z)} ∧
  E (2*n) ⊆ interior (D n) ∧ D n ⊆ interior (E (2*n+1)) ∧
  ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ (f n) ∧
  HasCompactSupport (f n) ∧ (∀ z, 0 ≤ f n z) ∧
  (∀ z ∈ E (2*n), 1 ≤ f n (ambientInclusion U z)) ∧
  (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f n (x,t)) ∧
    HasCompactSupport (fun x => f n (x,t))) ∧ r n ∈ Ioo (0 : ℝ) 1 ∧
  interior (D n) = {z | r n < f n (ambientInclusion U z)} ∧
  closure {z | r n < f n (ambientInclusion U z)} = D n ∧
  frontier (D n) = {z | f n (ambientInclusion U z) = r n} ∧
  (bottom (U : Set P)) ⁻¹' D n = {x | r n ≤ f n (x,0)} ∧
  (top (U : Set P)) ⁻¹' D n = {x : U | r n ≤ f n (x.val,1)} ∧
  (∀ z, f n z = r n → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) (f n) z ≠ 0) ∧
  (∀ x, f n (x,0) = r n → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f n (y,0)) x ≠ 0) ∧
  (∀ x, f n (x,1) = r n → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f n (y,1)) x ≠ 0) ∧
  StepControl (bottom (U : Set P)) (top (U : Set P)) H J (D n) (D (n+1)) ∧
  CompactFrontierManifold U (D n)

variable [T2Space P] [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Attach the global frontier manifolds to the regular refinement of the
SUPPLIED exhaustion and homotopies. All maps are retained exactly. -/
theorem exists_capped_regular_frontier_exhaustion
    (U : TopologicalSpace.Opens P)
    (H J : C(unitInterval × CappedCylinder (U : Set P),CappedCylinder (U : Set P)))
    (E : CompactExhaustion (CappedCylinder (U : Set P)))
    (hE : ∀ n, StepControl (bottom (U : Set P)) (top (U : Set P)) H J (E n) (E (n+1))) :
    ∃ (D : CompactExhaustion (CappedCylinder (U : Set P)))
      (f : ℕ → P × ℝ → ℝ) (r : ℕ → ℝ),
      RegularFrontierExhaustion U H J E D f r := by
  obtain ⟨D,f,r,hD⟩ := exists_capped_regular_controlled_exhaustion U H J E hE
  refine ⟨D,f,r,fun n => ?_⟩
  rcases hD n with ⟨heq,hEi,hDE,hf,hc,hn,hk,hface,hr,hi,hcl,hfr,hb,ht,ha,h0,h1,hcontrol⟩
  refine ⟨heq,hEi,hDE,hf,hc,hn,hk,hface,hr,hi,hcl,hfr,hb,ht,ha,h0,h1,hcontrol,?_⟩
  rw [heq]
  exact compactFrontierManifold_of_regular U (f n) hf (r n) ha h0 h1
    (by rw [← heq]; exact D.isCompact n)

/-- ORIGINAL h,p consumer: choose one actual cap and its strong end-fixed
proper deformations, then refine THEIR E,R,S. Only the explicitly chosen
compatible smooth puncture atlas is added. All regularity and frontier atlas
data are constructed, and full-cylinder properness is retained. -/
theorem exists_actual_strong_regular_frontier_ends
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
      ∃ (a : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (b : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((bottom (U : Set ({p}ᶜ : Set M))).comp a) (range (bottom (U : Set ({p}ᶜ : Set M)))))
        (S : (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))).HomotopyRel
          ((top (U : Set ({p}ᶜ : Set M))).comp b) (range (top (U : Set ({p}ᶜ : Set M)))))
        (E D : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M))))
        (f : ℕ → ({p}ᶜ : Set M) × ℝ → ℝ) (r : ℕ → ℝ),
        a.comp (bottom (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id ({p}ᶜ : Set M) ∧
        b.comp (top (U : Set ({p}ᶜ : Set M))) = ContinuousMap.id U ∧
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap a ∧ IsProperMap b ∧ IsProperMap R ∧ IsProperMap S ∧
        (∀ n, StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap (E n) (E (n+1))) ∧
        RegularFrontierExhaustion U R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap E D f r := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨U,hUn,hUe,hcap,hcontract,hsc,hsci,a,b,R,S,E,
    hab,hbt,hi,hj,ha,hb,hR,hS,hE⟩ := exists_actual_strong_controlled_ends h p
  obtain ⟨D,f,r,hD⟩ := exists_capped_regular_frontier_exhaustion U
    R.toHomotopy.toContinuousMap S.toHomotopy.toContinuousMap E hE
  exact ⟨U,hUn,hUe,hcap,hcontract,hsc,hsci,a,b,R,S,E,D,f,r,
    hab,hbt,hi,hj,ha,hb,hR,hS,hE,hD⟩

end Poincare4D.RegularProperEnds
