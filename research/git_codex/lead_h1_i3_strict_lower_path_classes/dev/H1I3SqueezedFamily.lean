import H1I3DepthSqueeze

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3StrictLower
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def pathTime (a : ℝ) (z : I3DiskSource.Square) : ℝ :=
  (z.1 : ℝ)*a*(z.2 : ℝ)*(1-(z.2 : ℝ))

theorem pathTime_continuous (a : ℝ) : Continuous (pathTime a) := by
  have hc : Continuous (Subtype.val : unitInterval → ℝ) := continuous_subtype_val
  exact (((hc.comp continuous_fst).mul continuous_const).mul
    (hc.comp continuous_snd)).mul (continuous_const.sub (hc.comp continuous_snd))

@[simp] theorem pathTime_zero_row (a : ℝ) (t : unitInterval) : pathTime a (0,t) = 0 := by
  simp [pathTime]

@[simp] theorem pathTime_left (a : ℝ) (u : unitInterval) : pathTime a (u,0) = 0 := by
  simp [pathTime]

@[simp] theorem pathTime_right (a : ℝ) (u : unitInterval) : pathTime a (u,1) = 0 := by
  simp [pathTime]

theorem pathTime_bounds {a : ℝ} (ha : 0 ≤ a) (z : I3DiskSource.Square) :
    0 ≤ pathTime a z ∧ pathTime a z ≤ a := by
  have h0 := z.1.property.1
  have h1 := z.1.property.2
  have ht0 := z.2.property.1
  have ht1 := z.2.property.2
  have htime0 := mul_nonneg (mul_nonneg h0 ha) ht0
  have hupper := mul_le_mul_of_nonneg_left ht1 (mul_nonneg h0 ha)
  have hupper' := mul_le_mul_of_nonneg_right h1 ha
  have hlast := mul_le_mul_of_nonneg_left (show 1-(z.2:ℝ) ≤ 1 by linarith) htime0
  rw [mul_one] at hlast hupper
  rw [one_mul] at hupper'
  exact ⟨mul_nonneg htime0 (sub_nonneg.mpr ht1),hlast.trans (hupper.trans hupper')⟩

theorem pathTime_pos_at_one {a : ℝ} (ha : 0 < a) {t : unitInterval}
    (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < pathTime a (1,t) := by
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => h0 (Subtype.ext h.symm))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun h => h1 (Subtype.ext h))
  simpa [pathTime] using mul_pos (mul_pos ha ht0) (sub_pos.mpr ht1)

section Cylinder
variable {P : Type*} [TopologicalSpace P] {U : Set P} {p q : CappedCylinder U}

/-- Read the exact end-time squeeze at the original endpoint parameters. -/
def squeezedPath (κ : Path p q) (a : ℝ) : Path p q where
  toFun t := depthSqueeze (pathTime a (1,t),κ t)
  continuous_toFun := depthSqueeze_continuous.comp
    (((pathTime_continuous a).comp (continuous_const.prodMk continuous_id)).prodMk κ.continuous)
  source' := by simp
  target' := by simp

/-- The full relative homotopy, including the stays-fixed endpoint tracks. -/
def squeezeHomotopy (κ : Path p q) (a : ℝ) : κ.Homotopy (squeezedPath κ a) where
  toFun z := depthSqueeze (pathTime a z,κ z.2)
  continuous_toFun := depthSqueeze_continuous.comp
    ((pathTime_continuous a).prodMk (κ.continuous.comp continuous_snd))
  map_zero_left t := by simp
  map_one_left _ := rfl
  prop' u t ht := by
    rcases ht with h | h
    · subst t
      simp
    · have h' : t = 1 := h
      subst t
      simp

theorem finite_squeeze_in_open {ι : Type} [Finite ι] (p q : ι → CappedCylinder U)
    (κ : ∀ i, Path (p i) (q i)) {G : Set (CappedCylinder U)} (hG : IsOpen G)
    (hκ : ∀ i t, κ i t ∈ G) :
    ∃ ε > 0, (∀ i z, squeezeHomotopy (κ i) (ε/2) z ∈ G) ∧
      (∀ i t, squeezedPath (κ i) (ε/2) t ∈ G) := by
  let K : Set (CappedCylinder U) := ⋃ i, range (κ i)
  have hK : IsCompact K := isCompact_iUnion (fun i => isCompact_range (κ i).continuous)
  have hKG : K ⊆ G := by
    intro w hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    obtain ⟨t,rfl⟩ := hi
    exact hκ i t
  have he : ∀ᶠ a : ℝ in 𝓝 0, ∀ w ∈ K, depthSqueeze (a,w) ∈ G :=
    hK.eventually_forall_of_forall_eventually (fun w hw =>
      (hG.preimage depthSqueeze_continuous).mem_nhds (by
        change depthSqueeze (0,w) ∈ G
        simpa using hKG hw))
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp he
  have hall (i) (z : I3DiskSource.Square) :
      depthSqueeze (pathTime (ε/2) z,κ i z.2) ∈ G := by
    have ht := pathTime_bounds (half_pos hε).le z
    have hb : pathTime (ε/2) z ∈ ball 0 ε := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
      exact ht.2.trans_lt (half_lt_self hε)
    exact hball hb _ (mem_iUnion.mpr ⟨i,⟨z.2,rfl⟩⟩)
  exact ⟨ε,hε,hall,fun i t => hall i (1,t)⟩

end Cylinder

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

theorem original_band_open (R : OriginalRealization U) (m b : ℕ) :
    IsOpen (H1.band R m b) :=
  (isOpen_lt continuous_const R.data.smooth.continuous).inter
    (isOpen_lt R.data.smooth.continuous continuous_const)

theorem finite_squeeze_strict_prepared_paths
    (R : OriginalRealization U) (m b : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {ι : Type} [Finite ι] (p q : ι → W U) (κ : ∀ i, Path (p i) (q i))
    (hκ : ∀ i t, κ i t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) :
    ∃ ε > 0,
      (∀ i z, squeezeHomotopy (κ i) (ε/2) z ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ i t, squeezedPath (κ i) (ε/2) t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b) ∧
      (∀ i t, t ≠ 0 → t ≠ 1 → squeezedPath (κ i) (ε/2) t ∈ interiorStratum U) := by
  have hG : IsOpen ({w | N.c < N.ρ w} ∩ H1.band R m b) :=
    (isOpen_lt continuous_const N.smooth.continuous).inter (original_band_open R m b)
  obtain ⟨ε,hε,hH,hP⟩ := finite_squeeze_in_open p q κ hG hκ
  refine ⟨ε,hε,hH,hP,?_⟩
  intro i t h0 h1
  exact depthSqueeze_interior (pathTime_pos_at_one (half_pos hε) h0 h1).ne' (κ i t)

end Poincare4D.H1.Handle.I3StrictLower
