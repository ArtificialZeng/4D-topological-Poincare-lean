import H1I3TipInsertion

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle (I)
open I3StrictLower
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem reverse_time_depth (t : I) : ((unitInterval.symm t : I) : ℝ) = 1-(t:ℝ) := rfl

def reverseTipHomotopy {M : Type} [TopologicalSpace M] {p q : M} {L : Path p q}
    {Q : Path q p} (F : L.symm.Homotopy Q) : L.Homotopy Q.symm where
  toFun z := F (z.1,unitInterval.symm z.2)
  continuous_toFun := F.continuous.comp
    (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  map_zero_left t := by
    have h : F (0,unitInterval.symm t) = L (unitInterval.symm (unitInterval.symm t)) := F.apply_zero _
    rw [unitInterval.symm_symm] at h
    change F (0,unitInterval.symm t) = L t
    exact h
  map_one_left t := F.apply_one _
  prop' u t ht := by
    rcases ht with h0 | h1
    · subst t
      change F (u,unitInterval.symm 0) = L 0
      rw [unitInterval.symm_zero,F.target,L.source]
    · have ht' : t = 1 := h1
      subst t
      change F (u,unitInterval.symm 1) = L 1
      rw [unitInterval.symm_one,F.source,L.target]

theorem trans_homotopy_pointwise {M : Type} [TopologicalSpace M] {p q : M}
    {A B C : Path p q} (H : A.Homotopy B) (J : B.Homotopy C) (P : I → M → Prop)
    (hH : ∀ u t, P t (H (u,t))) (hJ : ∀ u t, P t (J (u,t))) :
    ∀ u t, P t ((H.trans J) (u,t)) := by
  intro u t
  rw [Path.Homotopy.trans_apply]
  split
  · exact hH _ t
  · exact hJ _ t

theorem endpoint_regions_read {M : Type} [TopologicalSpace M] {p q : M} (L : Path p q)
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hp : p ∈ A) (hq : q ∈ B) :
    ∃ r > 0, ∀ t : I, (t:ℝ) < r → L t ∈ A ∧ L.symm t ∈ B := by
  have hp' : L 0 ∈ A := L.source.symm ▸ hp
  have hq' : L.symm 0 ∈ B := L.symm.source.symm ▸ hq
  have hOpen := (hA.preimage L.continuous).inter (hB.preimage L.symm.continuous)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hOpen (0:I) ⟨hp',hq'⟩
  refine ⟨r,hr,?_⟩
  intro t ht
  apply hball
  change |(t:ℝ)-0| < r
  rwa [sub_zero,abs_of_nonneg t.property.1]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
variable {s : Side} {p q : W U} {G₀ G₁ : Set (W U)}

/-- Use the same cut length at both tips, preserving the middle throughout.
At the second tip the signed convention and the path read are reversed. -/
theorem insert_both_tips (C₀ : NativeTipBox U s p G₀) (C₁ : NativeTipBox U s q G₁)
    {v₀ v₁ : Euclidean4} (h₀ : ‖v₀‖ = C₀.radius/2) (h₁ : ‖v₁‖ = C₁.radius/2)
    (lower : Bool) (L : Path p q) {ε : ℝ} (hε : 0 < ε) (hshort : ε < 1/8)
    (hreads : ∀ t : I, (t:ℝ) ≤ 2*ε → L t ∈ C₀.region ∧ L.symm t ∈ C₁.region)
    (hside : ∀ t, if lower then (t ≠ 0 → t ≠ 1 → L t ∈ interiorStratum U)
      else L t ∈ sideSet U s) :
    ∃ L' : Path p q, ∃ H : L.Homotopy L',
      (∀ (u t : I), 2*ε ≤ (t:ℝ) → (t:ℝ) ≤ 1-2*ε → H (u,t) = L t) ∧
      (∀ u t, H (u,t) = L t ∨ H (u,t) ∈ G₀ ∪ G₁) ∧
      (∀ u t, if lower then (t ≠ 0 → t ≠ 1 → H (u,t) ∈ interiorStratum U)
        else H (u,t) ∈ sideSet U s) ∧
      (∀ t : I, (t:ℝ) ≤ ε → L' t = tipGerm C₀ v₀ true (insertedTipTime true lower ε t)) ∧
      (∀ t : I, (t:ℝ) ≤ ε → L'.symm t =
        tipGerm C₁ v₁ false (insertedTipTime false lower ε t)) := by
  obtain ⟨A,H,hfix,hmem,hkind,hgerm⟩ :=
    insert_initial_tip C₀ h₀ true lower L hε hshort (fun t ht => (hreads t ht).1) hside
  have hfixed (t : I) (ht : 2*ε ≤ (t:ℝ)) : A t = L t := by
    have h : H (1,t) = A t := H.apply_one t
    exact h.symm.trans (hfix 1 t ht)
  have rread (t : I) (ht : (t:ℝ) ≤ 2*ε) : A.symm t ∈ C₁.region := by
    have h := hfixed (unitInterval.symm t) (by rw [reverse_time_depth]; linarith)
    change A (unitInterval.symm t) ∈ C₁.region
    rw [h]
    exact (hreads t ht).2
  have hflip : ∀ t, if lower then (t ≠ 0 → t ≠ 1 → A.symm t ∈ interiorStratum U)
      else A.symm t ∈ sideSet U s := by
    intro t
    have he : H (1,unitInterval.symm t) = A.symm t := H.apply_one _
    rw [← he]
    cases lower with
    | false => exact hkind 1 _
    | true =>
      intro h0 h1'
      apply hkind 1 (unitInterval.symm t)
      · intro e
        exact h1' (by simpa using congrArg unitInterval.symm e)
      · intro e
        exact h0 (by simpa using congrArg unitInterval.symm e)
  obtain ⟨Q,J,jfix,jmem,jkind,jgerm⟩ :=
    insert_initial_tip C₁ h₁ false lower A.symm hε hshort rread hflip
  let J' := reverseTipHomotopy J
  have jfixed (u t : I) (ht : (t:ℝ) ≤ 1-2*ε) : J' (u,t) = A t := by
    change J (u,unitInterval.symm t) = A t
    have h := jfix u (unitInterval.symm t) (by rw [reverse_time_depth]; linarith)
    simpa [Path.symm] using h
  have jread (u t : I) : J' (u,t) = A t ∨ J' (u,t) ∈ G₁ := by
    change J (u,unitInterval.symm t) = A t ∨ J (u,unitInterval.symm t) ∈ G₁
    simpa [Path.symm] using jmem u (unitInterval.symm t)
  refine ⟨Q.symm,H.trans J',?_,?_,?_,?_,?_⟩
  · apply trans_homotopy_pointwise _ _
      (fun t w => 2*ε ≤ (t:ℝ) → (t:ℝ) ≤ 1-2*ε → w = L t)
    · exact fun u t h _ => hfix u t h
    · exact fun u t h h' => (jfixed u t h').trans (hfixed t h)
  · apply trans_homotopy_pointwise _ _ (fun t w => w = L t ∨ w ∈ G₀ ∪ G₁)
    · intro u t
      rcases hmem u t with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · intro u t
      rcases jread u t with h | h
      · have e : H (1,t) = A t := H.apply_one t
        rw [h,←e]
        rcases hmem 1 t with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · apply trans_homotopy_pointwise _ _
      (fun t w => if lower then (t ≠ 0 → t ≠ 1 → w ∈ interiorStratum U) else w ∈ sideSet U s)
    · exact hkind
    · intro u t
      change if lower then (t ≠ 0 → t ≠ 1 → J (u,unitInterval.symm t) ∈ interiorStratum U)
        else J (u,unitInterval.symm t) ∈ sideSet U s
      cases lower with
      | false => exact jkind u _
      | true =>
        intro h0 h1'
        apply jkind u (unitInterval.symm t)
        · intro e
          exact h1' (by simpa using congrArg unitInterval.symm e)
        · intro e
          exact h0 (by simpa using congrArg unitInterval.symm e)
  · intro t ht
    have he : J' (1,t) = Q.symm t := J'.apply_one t
    exact he.symm.trans ((jfixed 1 t (by linarith)).trans (hgerm t ht))
  · simpa only [Path.symm_symm] using jgerm

end Poincare4D.H1.Handle.I3SmoothMiddle
