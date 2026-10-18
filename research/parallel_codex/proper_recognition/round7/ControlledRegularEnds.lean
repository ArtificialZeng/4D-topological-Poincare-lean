import CappedRegularFrontiers

/-! Actual common-regular-level refinement of the SAME controlled capped
cobordism exhaustion. All five simultaneous controls survive the separated
indices. This does not assert a Morse function or proper product structure. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology ProperCobordism ProperEndExhaustion
open scoped Manifold ContDiff ContinuousMap
universe u
variable {P : Type u} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Refine the actual W exhaustion using levels genuinely regular in the
ambient space and along BOTH full faces. Frontiers/interiors/closures are exact. -/
theorem exists_capped_regular_controlled_exhaustion
    (U : TopologicalSpace.Opens P)
    (H J : C(unitInterval × CappedCylinder (U : Set P),CappedCylinder (U : Set P)))
    (E : CompactExhaustion (CappedCylinder (U : Set P)))
    (hE : ∀ n, StepControl (bottom (U : Set P)) (top (U : Set P)) H J (E n) (E (n+1))) :
    ∃ (D : CompactExhaustion (CappedCylinder (U : Set P)))
      (f : ℕ → P × ℝ → ℝ) (r : ℕ → ℝ), ∀ n,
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
      StepControl (bottom (U : Set P)) (top (U : Set P)) H J (D n) (D (n+1)) := by
  have hex (n : ℕ) := exists_capped_regular_barrier U
    (E.isCompact (2*n)) isOpen_interior (E.subset_interior_succ (2*n))
  choose f r hf hc hn hk hface hr hd hki hdo hfr hb ht ha h0 h1 using hex
  let A (n : ℕ) : Set (CappedCylinder (U : Set P)) := {z | r n ≤ f n (ambientInclusion U z)}
  let D : CompactExhaustion (CappedCylinder (U : Set P)) := {
    toFun := A
    isCompact' := hd
    subset_interior_succ' := by
      intro n z hz
      exact hki (n+1) (E.subset (by omega) (interior_subset (hdo n hz)))
    iUnion_eq' := by
      apply iUnion_eq_univ_iff.mpr
      intro z
      obtain ⟨n,hz⟩ := E.exists_mem z
      exact ⟨n,interior_subset (hki n (E.subset (by omega) hz))⟩ }
  refine ⟨D,f,r,fun n => ?_⟩
  obtain ⟨hi,hcl,hfront⟩ := capped_regular_frontier_formulas U (f n) (hf n).continuous
    (r n) (ha n) (h0 n) (h1 n)
  refine ⟨rfl,hki n,hdo n,hf n,hc n,hn n,hk n,hface n,hr n,hi,hcl,hfront,
    hb n,ht n,ha n,h0 n,h1 n,?_⟩
  exact stepControl_refine (bottom (U : Set P)) (top (U : Set P)) H J
    (fun z hz => interior_subset (hdo n hz))
    (fun z hz => interior_subset (hki (n+1) (by convert hz using 1))) (hE (2*n+1))

/-- Original h,p consumer on the SAME U/W from the reviewed controlled-end
construction. The explicitly chosen smooth atlas is on the unchanged puncture
topology. All regular levels and both face derivatives are conclusions. -/
theorem exists_actual_regular_controlled_ends
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M), Nonempty (U ≃ₜ Euclidean4) ∧
      ∃ (a : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (b : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : ((bottom (U : Set ({p}ᶜ : Set M))).comp a).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (S : ((top (U : Set ({p}ᶜ : Set M))).comp b).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (E D : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M))))
        (f : ℕ → ({p}ᶜ : Set M) × ℝ → ℝ) (r : ℕ → ℝ),
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap a ∧ IsProperMap b ∧ IsProperMap R ∧ IsProperMap S ∧ ∀ n,
        StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toContinuousMap S.toContinuousMap (E n) (E (n+1)) ∧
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
        (bottom (U : Set ({p}ᶜ : Set M))) ⁻¹' D n = {x | r n ≤ f n (x,0)} ∧
        (top (U : Set ({p}ᶜ : Set M))) ⁻¹' D n = {x : U | r n ≤ f n (x.val,1)} ∧
        (∀ z, f n z = r n → mfderiv ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) (f n) z ≠ 0) ∧
        (∀ x, f n (x,0) = r n → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f n (y,0)) x ≠ 0) ∧
        (∀ x, f n (x,1) = r n → mfderiv (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) (fun y => f n (y,1)) x ≠ 0) ∧
        StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toContinuousMap S.toContinuousMap (D n) (D (n+1)) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨U,hU,_,a,b,_,R,_,S,E,hi,hj,ha,hb,_,hR,_,hS,hE⟩ := exists_actual_controlled_ends h p
  obtain ⟨D,f,r,hD⟩ := exists_capped_regular_controlled_exhaustion U
    R.toContinuousMap S.toContinuousMap E hE
  exact ⟨U,hU,a,b,R,S,E,D,f,r,hi,hj,ha,hb,hR,hS,fun n => ⟨hE n,hD n⟩⟩

end Poincare4D.RegularProperEnds
