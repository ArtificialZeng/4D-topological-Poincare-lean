import CappedSmoothBarriers

/-! Consume the constructed ambient smooth barriers on the SAME literal W and
refine the independently checked controlled exhaustion. These are smooth
superlevel barriers, not yet regular hypersurfaces or Morse neighborhoods. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RegularProperEnds
open Set Topology ProperCobordism ProperEndExhaustion
open scoped Manifold ContDiff ContinuousMap
universe u v w

/-- The five existing conditions survive shrinking the forbidden output set
and enlarging the excluded input set. Used below at the separated indices. -/
theorem stepControl_refine
    {W : Type u} {X : Type v} {Y : Type w}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,W)) (j : C(Y,W)) (H J : C(unitInterval × W,W))
    {K L A B : Set W} (hA : A ⊆ K) (hB : L ⊆ B)
    (h : StepControl i j H J K L) : StepControl i j H J A B := by
  obtain ⟨hH,hJ,hW,hX,hY⟩ := h
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro t x hx hz
    exact hH t x (fun h => hx (hB h)) (hA hz)
  · intro t x hx hz
    exact hJ t x (fun h => hx (hB h)) (hA hz)
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hW x γ (fun t hz => hγ t (hB hz))
    exact ⟨F,fun t hz => hF t (hA hz)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hX x γ (fun t hz => hγ t (hB hz))
    exact ⟨F,fun t hz => hF t (hA hz)⟩
  · intro x γ hγ
    obtain ⟨F,hF⟩ := hY x γ (fun t hz => hγ t (hB hz))
    exact ⟨F,fun t hz => hF t (hA hz)⟩

variable {P : Type u} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]

/-- Concrete smooth-superlevel refinement of the ACTUAL controlled W exhaustion.
The whole-time and all three loop controls hold for consecutive new stages.
No regularity assertion is made about the fixed threshold 1/2. -/
theorem exists_capped_smooth_controlled_refinement
    (U : TopologicalSpace.Opens P)
    (H J : C(unitInterval × CappedCylinder (U : Set P),CappedCylinder (U : Set P)))
    (E : CompactExhaustion (CappedCylinder (U : Set P)))
    (hE : ∀ n, StepControl (bottom (U : Set P)) (top (U : Set P)) H J (E n) (E (n+1))) :
    ∃ (D : CompactExhaustion (CappedCylinder (U : Set P))) (f : ℕ → P × ℝ → ℝ), ∀ n,
      D n = {z | (1/2 : ℝ) ≤ f n (ambientInclusion U z)} ∧
      E (2*n) ⊆ interior (D n) ∧ D n ⊆ interior (E (2*n+1)) ∧
      ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓘(ℝ,ℝ))) 𝓘(ℝ,ℝ) ∞ (f n) ∧
      HasCompactSupport (f n) ∧ (∀ z, 0 ≤ f n z) ∧
      (∀ z ∈ E (2*n), 1 ≤ f n (ambientInclusion U z)) ∧
      (∀ t : ℝ, ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ (fun x => f n (x,t)) ∧
        HasCompactSupport (fun x => f n (x,t))) ∧
      frontier (D n) ⊆ {z | f n (ambientInclusion U z) = (1/2 : ℝ)} ∧
      (bottom (U : Set P)) ⁻¹' D n = {x | (1/2 : ℝ) ≤ f n (x,0)} ∧
      (top (U : Set P)) ⁻¹' D n = {x : U | (1/2 : ℝ) ≤ f n (x.val,1)} ∧
      StepControl (bottom (U : Set P)) (top (U : Set P)) H J (D n) (D (n+1)) := by
  have hex (n : ℕ) := exists_capped_smooth_barrier U
    (E.isCompact (2*n)) isOpen_interior (E.subset_interior_succ (2*n))
  choose f hf hc hn hk hface hlevel using hex
  have hhalf : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let A (n : ℕ) : Set (CappedCylinder (U : Set P)) :=
    {z | (1/2 : ℝ) ≤ f n (ambientInclusion U z)}
  have hAc (n : ℕ) : IsCompact (A n) := (hlevel n _ hhalf).1
  have hEi (n : ℕ) : E (2*n) ⊆ interior (A n) := (hlevel n _ hhalf).2.1
  have hAi (n : ℕ) : A n ⊆ interior (E (2*n+1)) := (hlevel n _ hhalf).2.2.1
  let D : CompactExhaustion (CappedCylinder (U : Set P)) := {
    toFun := A
    isCompact' := hAc
    subset_interior_succ' := by
      intro n z hz
      exact hEi (n+1) (E.subset (by omega) (interior_subset (hAi n hz)))
    iUnion_eq' := by
      apply iUnion_eq_univ_iff.mpr
      intro z
      obtain ⟨n,hz⟩ := E.exists_mem z
      exact ⟨n,interior_subset (hEi n (E.subset (by omega) hz))⟩ }
  refine ⟨D,f,fun n => ⟨rfl,hEi n,hAi n,hf n,hc n,hn n,hk n,hface n,
    (hlevel n _ hhalf).2.2.2.1,(hlevel n _ hhalf).2.2.2.2.1,
    (hlevel n _ hhalf).2.2.2.2.2,?_⟩⟩
  apply stepControl_refine (bottom (U : Set P)) (top (U : Set P)) H J
    (fun z hz => interior_subset (hAi n hz))
    (fun z hz => interior_subset (hEi (n+1) (by convert hz using 1)))
    (hE (2*n+1))

/-- Instantiate the smooth-barrier precursor on the actual original W chosen
by the reviewed controlled-end theorem. A compatible smooth atlas is chosen
explicitly on the SAME puncture topology; its existence is not proved. The
returned frontiers are only known to be contained in smooth level sets. -/
theorem exists_actual_smooth_controlled_barriers
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M))
    (hc : letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
      IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M)) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
    ∃ U : TopologicalSpace.Opens ({p}ᶜ : Set M), Nonempty (U ≃ₜ Euclidean4) ∧
      ∃ (r : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),({p}ᶜ : Set M)))
        (s : C(CappedCylinder (U : Set ({p}ᶜ : Set M)),U))
        (R : ((bottom (U : Set ({p}ᶜ : Set M))).comp r).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (S : ((top (U : Set ({p}ᶜ : Set M))).comp s).Homotopy
          (ContinuousMap.id (CappedCylinder (U : Set ({p}ᶜ : Set M)))))
        (E D : CompactExhaustion (CappedCylinder (U : Set ({p}ᶜ : Set M))))
        (f : ℕ → ({p}ᶜ : Set M) × ℝ → ℝ),
        IsProperMap (bottom (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap (top (U : Set ({p}ᶜ : Set M))) ∧
        IsProperMap r ∧ IsProperMap s ∧ IsProperMap R ∧ IsProperMap S ∧ ∀ n,
        StepControl (bottom (U : Set ({p}ᶜ : Set M))) (top (U : Set ({p}ᶜ : Set M)))
          R.toContinuousMap S.toContinuousMap (E n) (E (n+1)) ∧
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
          R.toContinuousMap S.toContinuousMap (D n) (D (n+1)) := by
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold (𝓘(ℝ,Euclidean4)) ∞ ({p}ᶜ : Set M) := hc
  obtain ⟨U,hU,_,r,s,_,R,_,S,E,hi,hj,hr,hs,_,hR,_,hS,hE⟩ := exists_actual_controlled_ends h p
  obtain ⟨D,f,hD⟩ := exists_capped_smooth_controlled_refinement U
    R.toContinuousMap S.toContinuousMap E hE
  exact ⟨U,hU,r,s,R,S,E,D,f,hi,hj,hr,hs,hR,hS,fun n => ⟨hE n,hD n⟩⟩

end Poincare4D.RegularProperEnds
