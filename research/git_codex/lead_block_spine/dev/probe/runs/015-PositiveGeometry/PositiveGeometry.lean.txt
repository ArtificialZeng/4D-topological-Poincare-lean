import ZeroRelative

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open PlacementContract
variable {n : ℕ}

 theorem negative_outside (s : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ negativeFace s ↔
      ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n := by
  change _ ∈ range (FiniteCorrectedOuterMark.correctedMark s) ↔ _
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  constructor
  · rintro ⟨a, ha⟩
    have h := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective ha
    have hb := congrArg (fun q : FiniteKinkPorts.Outside n => (q.1 : Plane)) h
    change (a.1 : Plane) = (p.1 : Plane) at hb
    rw [← hb]
    exact mem_sphere_zero_iff_norm.mp a.1.2
  · intro hp
    exact ⟨(⟨(p.1 : Plane), mem_sphere_zero_iff_norm.mpr hp⟩, p.2), rfl⟩

 theorem local_not_negative (s : Fin n → Bool) (q : FiniteKinkPlumbing.LocalPatches s) :
    FiniteKinkPlumbing.localsInclusion s q ∉ negativeFace s := by
  change _ ∉ range (FiniteCorrectedOuterMark.correctedMark s)
  rw [FiniteCorrectedOuterMark.range_correctedMark]
  intro h
  exact disjoint_left.mp (FiniteKinkPlumbing.disjoint_outerMark_locals s) h (mem_range_self q)

 def positiveModel (s : Fin n → Bool) : Set (Block s) :=
  FiniteKinkPlumbing.localsInclusion s '' FiniteKinkBoundary.localBoundary s ∪
    FiniteKinkPlumbing.outsideInclusion s '' {p | ‖(p.2 : Plane)‖ = normalRadius}

 theorem positiveModel_closed (s : Fin n → Bool) : IsClosed (positiveModel s) :=
  ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).isClosedMap _
    (FiniteKinkBoundary.isClosed_localBoundary s)).union
    ((FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isClosedMap _
      (isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const))

 theorem boundary_diff_subset_positiveModel (s : Fin n → Bool) :
    FiniteKinkBoundary.boundarySet s \ negativeFace s ⊆ positiveModel s := by
  intro x hx
  have hcover : x ∈ range (FiniteKinkPlumbing.localsInclusion s) ∪
      range (FiniteKinkPlumbing.outsideInclusion s) :=
    FiniteKinkPlumbing.inclusions_cover s ▸ mem_univ x
  rcases hcover with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · exact Or.inl ⟨q, (FiniteKinkBoundary.localsInclusion_mem_iff s q).mp hx.1, rfl⟩
  · have hb := (FiniteKinkBoundary.outsideInclusion_mem_iff s p).mp hx.1
    rcases (FiniteKinkBoundary.outsideBoundary_iff p).mp hb with hb | hn
    · exact (hx.2 ((negative_outside s p).mpr hb)).elim
    · exact Or.inr ⟨p, hn, rfl⟩

 theorem outside_rim_mem_positive (s : Fin n → Bool) (p : FiniteKinkPorts.Outside n)
    (hp : ‖(p.2 : Plane)‖ = normalRadius) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ positiveFace s := by
  have hbase := mem_closedBall_zero_iff.mp p.1.2.1
  by_cases hb : ‖(p.1 : Plane)‖ = FiniteKinkPorts.outerRadius n
  · let R := FiniteKinkPorts.outerRadius n
    have hR : 0 < R := FiniteKinkPorts.outerRadius_pos n
    have hR4 : 4 ≤ R := by
      dsimp [R, FiniteKinkPorts.outerRadius]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    let c : I → ℝ := fun t => (R - (1 - (t : ℝ))/2) / R
    have hc0 (t : I) : 0 ≤ c t := by
      apply div_nonneg _ hR.le
      linarith [t.2.1]
    have hnorm (t : I) : ‖c t • (p.1 : Plane)‖ = R - (1-(t : ℝ))/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 t), hb]
      exact div_mul_cancel₀ _ hR.ne'
    have hmem (t : I) : c t • (p.1 : Plane) ∈ FiniteKinkPorts.outsideBase n := by
      apply FiniteKinkPorts.outer_band_mem_base
      · rw [hnorm]
        linarith [t.2.2]
      · rw [hnorm]
        dsimp [FiniteKinkPorts.bandRadius]
        change FiniteKinkPorts.outerRadius n - 1 ≤ R - (1-(t : ℝ))/2
        linarith [t.2.1]
    let f : I → Block s := fun t => FiniteKinkPlumbing.outsideInclusion s (⟨c t • (p.1 : Plane), hmem t⟩,p.2)
    have hc : Continuous c :=
      (continuous_const.sub ((continuous_const.sub continuous_subtype_val).div_const 2)).div_const R
    have hf : Continuous f := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).continuous.comp
      (((hc.smul continuous_const).subtype_mk _).prodMk continuous_const)
    have ht : (1 : I) ∈ closure (Iio (1 : I)) := by
      rw [closure_Iio' (show (Iio (1 : I)).Nonempty from ⟨0, by norm_num⟩)]
      exact (show (1 : I) ≤ 1 from le_rfl)
    have hm : f 1 ∈ closure (f '' Iio (1 : I)) :=
      (image_closure_subset_closure_image hf) ⟨1,ht,rfl⟩
    have hsub : f '' Iio (1 : I) ⊆ FiniteKinkBoundary.boundarySet s \ negativeFace s := by
      rintro _ ⟨t,ht,rfl⟩
      constructor
      · apply (FiniteKinkBoundary.outsideInclusion_mem_iff s _).mpr
        exact (FiniteKinkBoundary.outsideBoundary_iff _).mpr (Or.inr hp)
      · rw [negative_outside]
        change ‖c t • (p.1 : Plane)‖ ≠ FiniteKinkPorts.outerRadius n
        rw [hnorm]
        have htt : (t : ℝ) < 1 := ht
        change R - (1-(t : ℝ))/2 ≠ R
        linarith
    have hend : f 1 = FiniteKinkPlumbing.outsideInclusion s p := by
      apply congrArg (FiniteKinkPlumbing.outsideInclusion s)
      refine Prod.ext (Subtype.ext ?_) rfl
      change c 1 • (p.1 : Plane) = _
      have hc1 : c 1 = 1 := by dsimp [c]; simp [hR.ne']
      rw [hc1, one_smul]
    rw [← hend]
    exact closure_mono hsub hm
  · apply subset_closure
    refine ⟨?_, ?_⟩
    · exact (FiniteKinkBoundary.outsideInclusion_mem_iff s p).mpr
        ((FiniteKinkBoundary.outsideBoundary_iff p).mpr (Or.inr hp))
    · exact fun h => hb ((negative_outside s p).mp h)

 theorem positiveModel_subset_positive (s : Fin n → Bool) : positiveModel s ⊆ positiveFace s := by
  rintro _ (⟨q,hq,rfl⟩ | ⟨p,hp,rfl⟩)
  · exact subset_closure ⟨(FiniteKinkBoundary.localsInclusion_mem_iff s q).mpr hq,
      local_not_negative s q⟩
  · exact outside_rim_mem_positive s p hp

 theorem positive_eq_model (s : Fin n → Bool) : positiveFace s = positiveModel s :=
  subset_antisymm (closure_minimal (boundary_diff_subset_positiveModel s) (positiveModel_closed s))
    (positiveModel_subset_positive s)

 theorem positive_local_iff (s : Fin n → Bool) (q : FiniteKinkPlumbing.LocalPatches s) :
    FiniteKinkPlumbing.localsInclusion s q ∈ positiveFace s ↔
      q ∈ FiniteKinkBoundary.localBoundary s := by
  constructor
  · intro h
    apply (FiniteKinkBoundary.localsInclusion_mem_iff s q).mp
    exact ActualReembeddingContract.positiveBoundary_subset_boundary s h
  · intro h
    exact positiveModel_subset_positive s (Or.inl ⟨q,h,rfl⟩)

 theorem positive_outside_iff (s : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ positiveFace s ↔ ‖(p.2 : Plane)‖ = normalRadius := by
  constructor
  · rw [positive_eq_model]
    rintro (⟨q,hq,he⟩ | ⟨v,hv,he⟩)
    · obtain ⟨a,ha,hp⟩ := (adjunction_cell_eq_lower_iff (FiniteKinkPlumbing.localPorts s)
        FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n) q p).mp he
      have hb := (FiniteKinkBoundary.localPorts_mem_boundary_iff s a).mp (ha ▸ hq)
      rw [← hp]
      exact hb
    · have he' := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).injective he
      exact he' ▸ hv
  · exact outside_rim_mem_positive s p

 theorem corner_eq (s : Fin n → Bool) :
    positiveFace s ∩ negativeFace s =
      FiniteCorrectedOuterMark.correctedMark s '' FiniteCorrectedOuterMark.torusBoundary n := by
  rw [FiniteCorrectedOuterMark.correctedMark_boundary_image]
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    change x ∈ range (FiniteCorrectedOuterMark.correctedMark s) at hn
    rw [FiniteCorrectedOuterMark.range_correctedMark] at hn
    obtain ⟨a,ha⟩ := hn
    rw [← ha] at hx ⊢
    exact ⟨a, (positive_outside_iff s (FiniteKinkPorts.outerMark a)).mp hx, rfl⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨outside_rim_mem_positive s (FiniteKinkPorts.outerMark a) ha,
      (negative_outside s _).mpr (mem_sphere_zero_iff_norm.mp a.1.2)⟩

end Poincare4D.BlockSpineConstruction
