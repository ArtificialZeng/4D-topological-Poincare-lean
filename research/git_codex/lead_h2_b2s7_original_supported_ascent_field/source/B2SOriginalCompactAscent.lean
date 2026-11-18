import B2SOriginalLocalAscent

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical BigOperators

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- A single smooth correction on the original carrier, supported in the
specified room. Finite compact gluing preserves the nonnegative rate
everywhere and achieves at least unit ascent on the compact set. -/
theorem exists_original_compact_ascent {L : W U → ℝ}
    (hL : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ L)
    {E O : Set (W U)} (hE : IsCompact E) (hO : IsOpen O) (hEO : E ⊆ O)
    (hregular : ∀ x ∈ E, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (V : (x : W U) → TangentSpace fiveModel x) (K : Set (W U)),
      ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
        (fun x => (⟨x,V x⟩ : TangentBundle fiveModel (W U))) ∧
      IsCompact K ∧ K ⊆ O ∧ tsupport V ⊆ K ∧
      (∀ x, 0 ≤ dfV fiveModel L V x) ∧
      ∀ x ∈ E, 1 ≤ dfV fiveModel L V x := by
  have hl (x : E) :
      ∃ (Y : (y : W U) → TangentSpace fiveModel y) (V : Set (W U)),
        IsOpen V ∧ x.1 ∈ V ∧ V ⊆ O ∧
        ContMDiffOn fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
          (fun y => (⟨y,Y y⟩ : TangentBundle fiveModel (W U))) V ∧
        ∀ y ∈ V, 1 < dfV fiveModel L Y y :=
    original_local_ascent hL hO (hEO x.2) (hregular x.1 x.2)
  choose Y V hVo hVm hVO hYs hYg using hl
  have hbump (x : E) : ∃ b : SmoothBumpFunction fiveModel x.1, tsupport b ⊆ V x := by
    obtain ⟨b,_,hb⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := fiveModel) x.1).mem_iff.mp
        ((hVo x).mem_nhds (hVm x))
    exact ⟨b,hb⟩
  choose b hb using hbump
  let A : E → Set (W U) := fun z => interior {x | (b z : W U → ℝ) x = 1}
  have hA (z : E) : z.1 ∈ A z :=
    mem_interior_iff_mem_nhds.mpr (b z).eventuallyEq_one
  obtain ⟨F,hcover⟩ := hE.elim_finite_subcover A (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hA ⟨z,hz⟩⟩)
  let W' : (x : W U) → TangentSpace fiveModel x := fun x => ∑ z ∈ F, (b z : W U → ℝ) x • Y z x
  let K : Set (W U) := ⋃ z ∈ F, tsupport (b z : W U → ℝ)
  have hK : IsCompact K := F.isCompact_biUnion fun z _ => (b z).hasCompactSupport
  have hKO : K ⊆ O := by
    intro x hx
    obtain ⟨z,_,hz⟩ := mem_iUnion₂.mp hx
    exact hVO z (hb z hz)
  have hW : ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5 → ℝ)) ∞
      (fun x => (⟨x,W' x⟩ : TangentBundle fiveModel (W U))) :=
    ContMDiff.sum_section (I := fiveModel) (F := Fin 5 → ℝ)
      (V := TangentSpace fiveModel) (n := ∞) (s := F)
      (t := fun z x => (b z : W U → ℝ) x • Y z x) (fun z _ =>
        ContMDiffOn.smul_section_of_tsupport (I := fiveModel) (F := Fin 5 → ℝ)
          (V := TangentSpace fiveModel) (n := ∞) (s := Y z)
          ((b z).contMDiff.contMDiffOn (s := V z)) (hVo z) (hb z) (hYs z))
  have hsupport : tsupport W' ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    apply hx
    apply Finset.sum_eq_zero
    intro z hz
    have hbz : (b z : W U → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hxz => h (mem_iUnion₂.mpr ⟨z,hz,hxz⟩))
    rw [hbz, zero_smul]
  have hrate (x : W U) : dfV fiveModel L W' x =
      ∑ z ∈ F, (b z : W U → ℝ) x * dfV fiveModel L (Y z) x := by
    change mfderiv fiveModel 𝓘(ℝ,ℝ) L x (∑ z ∈ F, (b z : W U → ℝ) x • Y z x) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [map_smul]
    rfl
  have hnon (x : W U) (z : E) : 0 ≤ (b z : W U → ℝ) x * dfV fiveModel L (Y z) x := by
    by_cases h : x ∈ tsupport (b z : W U → ℝ)
    · exact mul_nonneg ((b z).nonneg) ((by norm_num : (0:ℝ) < 1).le.trans (hYg z x (hb z h)).le)
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  refine ⟨W',K,hW,hK,hKO,hsupport,fun x => hrate x ▸ Finset.sum_nonneg (fun z _ => hnon x z),?_⟩
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hcover hx)
  have hb1 : (b z : W U → ℝ) x = 1 :=
    interior_subset (s := {y : W U | (b z : W U → ℝ) y = 1}) hxz
  have hbmem : x ∈ tsupport (b z : W U → ℝ) := subset_closure (by rw [mem_support,hb1]; norm_num)
  rw [hrate]
  calc
    1 ≤ (b z : W U → ℝ) x * dfV fiveModel L (Y z) x := by
      rw [hb1,one_mul]
      exact (hYg z x (hb z hbmem)).le
    _ ≤ _ := Finset.single_le_sum (fun i _ => hnon x i) hz

end Poincare4D.B2S
