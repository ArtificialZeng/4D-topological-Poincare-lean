import H1I3FlowLocalization

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

section FlowPath
variable {M : Type} [TopologicalSpace M] {p q : M}
variable (Φ : M → ℝ → M) (hzero : ∀ w, Φ w 0 = w)
variable (hΦ : Continuous (fun z : ℝ × M => Φ z.2 z.1))

def flowedPath (κ : Path p q) (a : ℝ) : Path p q where
  toFun t := Φ (κ t) (pathTime a (1,t))
  continuous_toFun := hΦ.comp
    (((pathTime_continuous a).comp (continuous_const.prodMk continuous_id)).prodMk κ.continuous)
  source' := by simp [hzero]
  target' := by simp [hzero]

def flowPathHomotopy (κ : Path p q) (a : ℝ) : κ.Homotopy (flowedPath Φ hzero hΦ κ a) where
  toFun z := Φ (κ z.2) (pathTime a z)
  continuous_toFun := hΦ.comp ((pathTime_continuous a).prodMk (κ.continuous.comp continuous_snd))
  map_zero_left t := by simp [hzero]
  map_one_left _ := rfl
  prop' u t ht := by
    rcases ht with h | h
    · subst t
      simp [hzero]
    · have h' : t = 1 := h
      subst t
      simp [hzero]

end FlowPath

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- Uniform flow on the union of the actual lower images. Both tips must
already be strict, and their homotopy tracks are fixed. -/
theorem strictify_original_lower_family
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {ι : Type} [Finite ι] (p q : ι → W U) (κ : ∀ i, Path (p i) (q i))
    (hκ : ∀ i t, κ i t ∈ X ∩ H1.band R m b)
    (hp : ∀ i, N.c < N.ρ (p i)) (hq : ∀ i, N.c < N.ρ (q i)) :
    ∃ κ' : ∀ i, Path (p i) (q i), ∃ H : ∀ i, (κ i).Homotopy (κ' i),
      (∀ i z, H i z ∈ X ∩ H1.band R m b) ∧
      (∀ i t, κ' i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) := by
  let K : Set (W U) := ⋃ i, range (κ i)
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_range (κ i).continuous)
  have hKB : K ⊆ X ∩ H1.band R m b := by
    intro w hw
    obtain ⟨i,⟨t,rfl⟩⟩ := mem_iUnion.mp hw
    exact hκ i t
  obtain ⟨Φ,hzero,hΦ,a,ha,hpush⟩ := actual_normalized_flow_push N hK
    (hKB.trans inter_subset_left) (original_band_open R m b) (hKB.trans inter_subset_right)
  have hsmall (z : I3DiskSource.Square) : pathTime (a/2) z ∈ Ico 0 a :=
    let h := pathTime_bounds (half_pos ha).le z
    ⟨h.1,h.2.trans_lt (half_lt_self ha)⟩
  have hall (i : ι) (z : I3DiskSource.Square) :=
    hpush (κ i z.2) (mem_iUnion.mpr ⟨i,⟨z.2,rfl⟩⟩) _ (hsmall z)
  refine ⟨fun i => flowedPath Φ hzero hΦ (κ i) (a/2),
    fun i => flowPathHomotopy Φ hzero hΦ (κ i) (a/2),fun i z => (hall i z).1,?_⟩
  intro i t
  refine ⟨?_, (hall i (1,t)).1.2⟩
  by_cases ht0 : t = 0
  · subst t
    change N.c < N.ρ (Φ (κ i 0) (pathTime (a/2) (1,0)))
    rw [pathTime_left,hzero,(κ i).source]
    exact hp i
  by_cases ht1 : t = 1
  · subst t
    change N.c < N.ρ (Φ (κ i 1) (pathTime (a/2) (1,1)))
    rw [pathTime_right,hzero,(κ i).target]
    exact hq i
  exact (hall i (1,t)).2 (pathTime_pos_at_one (half_pos ha) ht0 ht1)

/-- First raise the original lower composite, then squeeze the prepared
strict path. Every point of the combined homotopy stays in old X and band. -/
theorem strict_lower_representatives_interior
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {ι : Type} [Finite ι] (p q : ι → W U) (κ : ∀ i, Path (p i) (q i))
    (hκ : ∀ i t, κ i t ∈ X ∩ H1.band R m b)
    (hp : ∀ i, N.c < N.ρ (p i)) (hq : ∀ i, N.c < N.ρ (q i)) :
    ∃ κ' : ∀ i, Path (p i) (q i), ∃ H : ∀ i, (κ i).Homotopy (κ' i),
      (∀ i z, H i z ∈ X ∩ H1.band R m b) ∧
      (∀ i t, κ' i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ i t, t ≠ 0 → t ≠ 1 → κ' i t ∈ interiorStratum U) := by
  obtain ⟨κ₁,H₁,hH₁,hκ₁⟩ := strictify_original_lower_family R m b N p q κ hκ hp hq
  obtain ⟨ε,_,hH₂,hκ₂,hint⟩ := finite_squeeze_strict_prepared_paths R m b N p q κ₁ hκ₁
  refine ⟨fun i => squeezedPath (κ₁ i) (ε/2),
    fun i => (H₁ i).trans (squeezeHomotopy (κ₁ i) (ε/2)),?_,hκ₂,hint⟩
  intro i z
  apply I3Collar.trans_mem _ _ (hH₁ i) ?_ z
  intro w
  have h := hH₂ i w
  have hs : N.c < N.ρ (squeezeHomotopy (κ₁ i) (ε/2) w) := h.1
  exact ⟨(Set.ext_iff.mp N.eq _).mpr hs.le,h.2⟩

end Poincare4D.H1.Handle.I3StrictLower
