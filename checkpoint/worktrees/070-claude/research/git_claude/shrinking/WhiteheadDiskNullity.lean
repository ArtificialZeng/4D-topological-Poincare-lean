import WhiteheadPlacedFlat
import PrototypeQuotientNullity

/-!
# Radial and spatial bounds for the levelwise images of the placed disks (threading-disk nullity, my halves)

The image of a placed disk under the actual `levelCollapse` has two coordinates. This file proves the two bounds
that are mine:

* **Radial:** a sub-induction disk over the gap `v` with `ε + κ < (1/3)^(|v|+1)` has all its heights in a window of
  width `< (1/3)^|v|` (`placedDisk_radial_diam_lt`).
* **Spatial:** its spatial parts lie in `rotStage |v|`. The collapse distance of two such points is at most the sum
  of their `infDist` to `whSpatial` (`dist_levelCollapse_le`).

The uniform convergence `rotStage n → whSpatial` in `infDist` is DeepSeek's DS068
`PrototypeQuotientNullityContract.uniform_infDist_eventually`. It is imported read-only from its object bank (source
sha256 `fb930aba…`) and not re-proved here. Together they give **`exists_outer_family_null`**: the prototype outer
family, whose placed-disk images under `levelCollapse` are uniformly null by depth, with only finitely many images of
diameter `≥ η`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology PrototypeLimitQuotientContract

section DiskNullityHalves

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- **Radial half.** Two points of a placed sub-induction disk over `v` with `ε + κ < (1/3)^(|v|+1)` have radial
coordinates within `(1/3)^|v|`. -/
theorem placedDisk_radial_diam_lt {v : List Bool} {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ} (hd : SubinductionDisk v κ W θ)
    (hW0 : 0 ≤ W) (hWε : W < gapHalfWidth v + ε) (hsmall : ε + κ < (1 / 3 : ℝ) ^ (v.length + 1))
    {x y : Ambient} (hx : x ∈ placedDisk v θ) (hy : y ∈ placedDisk v θ) :
    |x.2.1 - y.2.1| < (1 / 3 : ℝ) ^ v.length := by
  have wx := placedDisk_height_mem_window hd hW0 hWε hx
  have wy := placedDisk_height_mem_window hd hW0 hWε hy
  have hg := gap_width v
  have hpow : (1 / 3 : ℝ) ^ v.length = 3 * (1 / 3 : ℝ) ^ (v.length + 1) := by rw [pow_succ]; ring
  rw [abs_sub_lt_iff, hpow]
  constructor <;> linarith [wx.1, wx.2, wy.1, wy.2]

/-- **Spatial half.** The collapse distance of two points is at most the sum of their distances to `whSpatial`. -/
theorem dist_collapse_whSpatial_le (a b : Real.Angle × ℂ) :
    dist (collapseMap whSpatial a) (collapseMap whSpatial b) ≤ infDist a whSpatial + infDist b whSpatial := by
  rw [dist_collapseMap]
  exact min_le_right _ _

/-- The levelwise collapse distance is at most the larger of the spatial and radial bounds. -/
theorem dist_levelCollapse_le (x y : Ambient) :
    dist (levelCollapse x) (levelCollapse y) ≤
      max (infDist (x.1, x.2.2) whSpatial + infDist (y.1, y.2.2) whSpatial) |x.2.1 - y.2.1| := by
  rw [Prod.dist_eq]
  exact max_le_max (dist_collapse_whSpatial_le _ _) (le_of_eq (Real.dist_eq _ _))

/-- The spatial parts of a placed disk over `v` lie in `rotStage |v|`. -/
theorem placedDisk_spatial_mem_rotStage {v : List Bool} {θ : ℝ × ℝ → ℝ} {x : Ambient}
    (hx : x ∈ placedDisk v θ) : (x.1, x.2.2) ∈ rotStage v.length := by
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hx
  exact placedDisk_spatial_mem hp

/-- Uniformly by depth, two points of a placed disk have close levelwise images (radial `ε + κ < (1/3)^(|v|+1)`). -/
theorem placedDisk_levelCollapse_null {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ (v : List Bool) {κ W ε : ℝ} {θ : ℝ × ℝ → ℝ}, SubinductionDisk v κ W θ → 0 ≤ W →
      W < gapHalfWidth v + ε → ε + κ < (1 / 3 : ℝ) ^ (v.length + 1) → N ≤ v.length →
      ∀ x ∈ placedDisk v θ, ∀ y ∈ placedDisk v θ, dist (levelCollapse x) (levelCollapse y) < η := by
  obtain ⟨N₁, hN₁⟩ := PrototypeQuotientNullityContract.uniform_infDist_eventually (η / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨max N₁ N₂, fun v κ W ε θ hd hW0 hWε hsmall hN x hx y hy => ?_⟩
  have hsx := hN₁ v.length (le_of_max_le_left hN) _ (placedDisk_spatial_mem_rotStage hx)
  have hsy := hN₁ v.length (le_of_max_le_left hN) _ (placedDisk_spatial_mem_rotStage hy)
  have hrad := placedDisk_radial_diam_lt hd hW0 hWε hsmall hx hy
  have hpow : (1 / 3 : ℝ) ^ v.length ≤ (1 / 3 : ℝ) ^ N₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_max_le_right hN)
  refine lt_of_le_of_lt (dist_levelCollapse_le x y) (max_lt ?_ ?_)
  · linarith
  · linarith

/-- **The prototype outer family with null placed-disk images.** The output of `exists_outer_family_flat` (tagged
output, flat placed disks, (1), (2), (3)/(4) for the components), together with:
* the levelwise images of the placed disks are uniformly null by depth;
* for every `η > 0`, only finitely many tagged disks have image diameter `≥ η`. -/
theorem exists_outer_family_null (I : List Bool → Type*) [∀ v, Finite (I v)] :
    ∃ (W : List Bool → ℝ) (θ : (v : List Bool) → I v → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
      (∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
        TaggedOutput (I v) v (ε v) (κ v) (W v) (θ v)) ∧
      (∀ v (t : I v), IsFlatTwoCell (placedDisk v (θ v t))) ∧
      (∀ v (t : I v), ∀ x ∈ placedDisk v (θ v t),
        x.2.1 ∈ Ioo 0 1 ∧ x ∉ middleThirdBoxes ∧ x ∉ futureUpperBoxes v) ∧
      (∀ v v' : List Bool, v ≠ v' → ∀ (t : I v) (t' : I v'),
        Disjoint (placedDisk v (θ v t)) (placedDisk v' (θ v' t'))) ∧
      (∀ v (t : I v), ∀ x ∈ whSet, (placedDisk v (θ v t) ∩ connectedComponentIn whSet x).Subsingleton) ∧
      (∀ x ∈ whSet, ∀ (a b : Σ v, I v), (placedDisk a.1 (θ a.1 a.2) ∩ connectedComponentIn whSet x).Nonempty →
        (placedDisk b.1 (θ b.1 b.2) ∩ connectedComponentIn whSet x).Nonempty → a = b) ∧
      (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ v (t : I v), N ≤ v.length →
        ∀ x ∈ placedDisk v (θ v t), ∀ y ∈ placedDisk v (θ v t), dist (levelCollapse x) (levelCollapse y) < η) ∧
      (∀ η : ℝ, 0 < η →
        {a : Σ v, I v | η ≤ Metric.diam (levelCollapse '' placedDisk a.1 (θ a.1 a.2))}.Finite) := by
  obtain ⟨W, θ, ε, κ, hgood, hflat, h1, h2, h3, h4⟩ := exists_outer_family_flat I
  have hdisk : ∀ v (t : I v), SubinductionDisk v (κ v) (W v) (θ v t) ∧ 0 ≤ W v ∧ W v < gapHalfWidth v + ε v := by
    intro v t
    obtain ⟨-, -, -, hout⟩ := hgood v
    obtain ⟨hW1, hW2, -, -, hd, -⟩ := hout
    exact ⟨hd t, by linarith [gapHalfWidth_pos v], hW2⟩
  have hnull : ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ v (t : I v), N ≤ v.length →
      ∀ x ∈ placedDisk v (θ v t), ∀ y ∈ placedDisk v (θ v t), dist (levelCollapse x) (levelCollapse y) < η := by
    intro η hη
    obtain ⟨N, hN⟩ := placedDisk_levelCollapse_null hη
    exact ⟨N, fun v t hv => hN v (hdisk v t).1 (hdisk v t).2.1 (hdisk v t).2.2 (hgood v).2.2.1 hv⟩
  refine ⟨W, θ, ε, κ, hgood, hflat, h1, h2, h3, h4, hnull, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := hnull (η / 2) (by positivity)
  -- the large images all have depth `< N`
  have hsub : {a : Σ v, I v | η ≤ Metric.diam (levelCollapse '' placedDisk a.1 (θ a.1 a.2))} ⊆
      ⋃ v ∈ {v : List Bool | v.length < N}, Sigma.mk v '' (univ : Set (I v)) := by
    rintro ⟨v, t⟩ ha
    by_contra hno
    have hv : N ≤ v.length := by
      by_contra hlt
      exact hno (mem_biUnion (show v ∈ {v : List Bool | v.length < N} from not_le.1 hlt) ⟨t, mem_univ _, rfl⟩)
    have hd : Metric.diam (levelCollapse '' placedDisk v (θ v t)) ≤ η / 2 := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact (hN v t hv x hx y hy).le
    have ha' : η ≤ Metric.diam (levelCollapse '' placedDisk v (θ v t)) := ha
    linarith
  refine Set.Finite.subset ?_ hsub
  exact (finite_words_length_lt N).biUnion fun v _ => Set.finite_univ.image _

end DiskNullityHalves

end Poincare4D.BingShrinking.Whitehead
