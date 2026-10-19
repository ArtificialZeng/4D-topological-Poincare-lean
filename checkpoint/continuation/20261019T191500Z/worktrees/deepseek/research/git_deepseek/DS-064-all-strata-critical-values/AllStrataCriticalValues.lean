import AllStrataCriticalValueContract

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.HCAllStrataCriticalValueContract
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Checkpoint 1: the finite union of the three original critical-value sets is
exactly the set of values realised by an actual critical point of one of the three
original strata with value in the original slab `Icc u v`. -/
theorem exact_membership_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    ExactMembershipCheckpoint F := by
  intro c
  simp only [allCriticalValues, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_image]
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inl ⟨x, hx.1, hx.2, hc⟩
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inr (Or.inl ⟨x, hx.1, hx.2, hc⟩)
    · obtain ⟨x, hx, hc⟩ := h
      exact Or.inr (Or.inr ⟨x, hx.1, hx.2, hc⟩)
  · rintro (⟨x, hv, hcrit, hc⟩ | ⟨x, hv, hcrit, hc⟩ | ⟨x, hv, hcrit, hc⟩)
    · exact Or.inl (Or.inl ⟨x, ⟨hv, hcrit⟩, hc⟩)
    · exact Or.inl (Or.inr ⟨x, ⟨hv, hcrit⟩, hc⟩)
    · exact Or.inr ⟨x, ⟨hv, hcrit⟩, hc⟩

/-- Checkpoint 2: one common closed band isolates the entire value fiber across all
three original strata; several points (and several strata) may share the same value. -/
theorem common_band_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    CommonBandCheckpoint F := by
  classical
  intro hreg c hc
  have hmem := (exact_membership_checkpoint F c).mp hc
  have hcIcc : c ∈ Icc u v := by
    rcases hmem with ⟨x, hx, -, hval⟩ | ⟨x, hx, -, hval⟩ | ⟨x, hx, -, hval⟩
    · exact hval ▸ hx
    · exact hval ▸ hx
    · exact hval ▸ hx
  have hcu : c ≠ u := by
    rintro rfl
    rcases hmem with ⟨x, -, hcrit, hval⟩ | ⟨x, -, hcrit, hval⟩ | ⟨x, -, hcrit, hval⟩
    · exact hreg.1 x hval hcrit
    · exact hreg.2.2.1 x hval hcrit
    · exact hreg.2.2.2.2.1 x hval hcrit
  have hcv : c ≠ v := by
    rintro rfl
    rcases hmem with ⟨x, -, hcrit, hval⟩ | ⟨x, -, hcrit, hval⟩ | ⟨x, -, hcrit, hval⟩
    · exact hreg.2.1 x hval hcrit
    · exact hreg.2.2.2.1 x hval hcrit
    · exact hreg.2.2.2.2.2 x hval hcrit
  have huc : u < c := lt_of_le_of_ne hcIcc.1 (Ne.symm hcu)
  have hcv' : c < v := lt_of_le_of_ne hcIcc.2 hcv
  -- the other critical values
  set T : Finset ℝ := (allCriticalValues F).erase c with hT
  -- a positive radius that stays inside the slab and misses every other critical value
  obtain ⟨ε, hεpos, hεu, hεv, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ (c - u) / 2 ∧ ε ≤ (v - c) / 2 ∧
      ∀ d ∈ T, ε < |d - c| := by
    by_cases hTne : T.Nonempty
    · -- positive distance to the finite set of the remaining critical values
      obtain ⟨d₀, hd₀⟩ := hTne
      set D : Finset ℝ := T.image (fun d => |d - c|) with hD
      have hDne : D.Nonempty := ⟨|d₀ - c|, Finset.mem_image.mpr ⟨d₀, hd₀, rfl⟩⟩
      have hδpos : 0 < D.min' hDne := by
        obtain ⟨d, hd, hdδ⟩ := Finset.mem_image.mp (Finset.min'_mem D hDne)
        rw [← hdδ]
        exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hd).1)
      refine ⟨min (D.min' hDne / 2) (min ((c - u) / 2) ((v - c) / 2)), ?_, ?_, ?_, ?_⟩
      · have h1 : 0 < D.min' hDne / 2 := by linarith
        have h2 : 0 < min ((c - u) / 2) ((v - c) / 2) :=
          lt_min (by linarith) (by linarith)
        exact lt_min h1 h2
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · intro d hd
        have hle : D.min' hDne ≤ |d - c| :=
          Finset.min'_le D _ (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
        have hlt : min (D.min' hDne / 2) (min ((c - u) / 2) ((v - c) / 2)) ≤ D.min' hDne / 2 :=
          min_le_left _ _
        linarith
    · -- no other critical value at all
      refine ⟨min ((c - u) / 2) ((v - c) / 2), ?_, ?_, ?_, ?_⟩
      · exact lt_min (by linarith) (by linarith)
      · exact min_le_left _ _
      · exact min_le_right _ _
      · intro d hd
        exact absurd ⟨d, hd⟩ hTne
  have hband : Icc (c - ε) (c + ε) ⊆ Ioo u v := by
    rintro x ⟨hx1, hx2⟩
    constructor
    · nlinarith
    · nlinarith
  refine ⟨ε, hεpos, hband, ?_, ?_, ?_⟩
  · intro x hx hcrit
    have hxIoo : g x ∈ Ioo u v := hband hx
    have hxIcc : g x ∈ Icc u v := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hmemx : g x ∈ allCriticalValues F :=
      (exact_membership_checkpoint F (g x)).mpr (Or.inl ⟨x, hxIcc, hcrit, rfl⟩)
    by_contra hne
    have hTmem : g x ∈ T := Finset.mem_erase.mpr ⟨hne, hmemx⟩
    have hlt : ε < |g x - c| := hεT (g x) hTmem
    have hle : |g x - c| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    linarith
  · intro x hx hcrit
    have hxIoo : f₀ x ∈ Ioo u v := hband hx
    have hxIcc : f₀ x ∈ Icc u v := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hmemx : f₀ x ∈ allCriticalValues F :=
      (exact_membership_checkpoint F (f₀ x)).mpr (Or.inr (Or.inl ⟨x, hxIcc, hcrit, rfl⟩))
    by_contra hne
    have hTmem : f₀ x ∈ T := Finset.mem_erase.mpr ⟨hne, hmemx⟩
    have hlt : ε < |f₀ x - c| := hεT (f₀ x) hTmem
    have hle : |f₀ x - c| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    linarith
  · intro x hx hcrit
    have hxIoo : f₁ x ∈ Ioo u v := hband hx
    have hxIcc : f₁ x ∈ Icc u v := ⟨hxIoo.1.le, hxIoo.2.le⟩
    have hmemx : f₁ x ∈ allCriticalValues F :=
      (exact_membership_checkpoint F (f₁ x)).mpr (Or.inr (Or.inr ⟨x, hxIcc, hcrit, rfl⟩))
    by_contra hne
    have hTmem : f₁ x ∈ T := Finset.mem_erase.mpr ⟨hne, hmemx⟩
    have hlt : ε < |f₁ x - c| := hεT (f₁ x) hTmem
    have hle : |f₁ x - c| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    linarith


end Poincare4D.HCAllStrataCriticalValueContract

#print axioms Poincare4D.HCAllStrataCriticalValueContract.exact_membership_checkpoint
#print axioms Poincare4D.HCAllStrataCriticalValueContract.common_band_checkpoint
