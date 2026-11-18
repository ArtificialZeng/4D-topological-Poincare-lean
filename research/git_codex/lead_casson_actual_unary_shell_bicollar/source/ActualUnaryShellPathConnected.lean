import ActualUnaryShellOpenCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open scoped unitInterval
open FiniteBranchingPlumbingTower (LevelTree)
open CassonGeometricControl (End)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualBoundaryPsi (continuous_signedTubeParam₀)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase actualInnerBoundary
  wholeInnerBoundaryParameter originalMeridianNormalHomeomorph prototypeExterior
  signedTube_strict_mem_interior signedTube_mark_mem_exterior zeroTubeParam)

private theorem frontier_mem_closedExterior {X : Type*} [TopologicalSpace X]
    {K : Set X} {x : X} (h : x ∈ frontier K) : x ∈ (interior K)ᶜ := h.2

/-- Follow a path only as far as its first hit of the compactly indexed
closed obstacle. The initial segment stays in the original exterior. -/
theorem closedExterior_pathConnected_of_frontier {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] {K : Set X}
    (hK : IsClosed K) (hInt : (interior K).Nonempty) (hF : IsPathConnected (frontier K)) :
    IsPathConnected (interior K)ᶜ := by
  obtain ⟨a,ha⟩ := hF.nonempty
  obtain ⟨y,hy⟩ := hInt
  refine ⟨a,ha.2,?_⟩
  intro x hx
  have meetRim (z : X) (hz : z ∈ frontier K) : JoinedIn (interior K)ᶜ a z :=
    (hF.joinedIn a ha z hz).mono (fun _ h => frontier_mem_closedExterior h)
  by_cases h : x ∈ K
  · exact meetRim x ⟨hK.closure_eq.symm ▸ h,hx⟩
  let p := PathConnectedSpace.somePath x y
  let S : Set unitInterval := p ⁻¹' K
  have hSc : IsCompact S := (hK.preimage p.continuous).isCompact
  have hS : S.Nonempty := ⟨1,show p 1 ∈ K by rw [p.target]; exact interior_subset hy⟩
  obtain ⟨t,ht,hmin⟩ := hSc.exists_isMinOn hS continuous_id.continuousOn
  have hz0 : (0 : unitInterval) < t := by
    apply lt_of_le_of_ne (by exact t.property.1)
    intro ht0
    apply h
    change p t ∈ K at ht
    rw [← ht0,p.source] at ht
    exact ht
  have hbefore (u : unitInterval) (hu : u < t) : p u ∉ K :=
    fun hpu => (not_le_of_gt hu) (hmin (show u ∈ S from hpu))
  have htf : p t ∈ frontier K := by
    refine ⟨subset_closure ht,?_⟩
    intro hti
    have hclose : t ∈ closure (Iio t : Set unitInterval) := by
      rw [closure_Iio' (α := unitInterval) (a := t) ⟨0,hz0⟩]
      exact Set.mem_Iic.mpr (le_refl t)
    obtain ⟨u,hu,hut⟩ := mem_closure_iff.mp hclose (p ⁻¹' interior K)
      (isOpen_interior.preimage p.continuous) hti
    exact hbefore u hut (interior_subset hu)
  let k : unitInterval → unitInterval := fun s =>
    ⟨(t:ℝ)*(s:ℝ),mul_nonneg t.property.1 s.property.1,
      (mul_le_mul_of_nonneg_left s.property.2 t.property.1).trans (by simpa using t.property.2)⟩
  have hk : Continuous k := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hk0 : k 0 = 0 := by apply Subtype.ext; simp [k]
  have hk1 : k 1 = t := by apply Subtype.ext; simp [k]
  let q : Path x (p t) :=
    ⟨⟨p ∘ k,p.continuous.comp hk⟩,by change p (k 0) = x; rw [hk0,p.source],
      by change p (k 1) = p t; rw [hk1]⟩
  have hq : JoinedIn (interior K)ᶜ x (p t) := by
    refine ⟨q,?_⟩
    intro s
    have hs : k s ≤ t := by
      change (t:ℝ)*(s:ℝ) ≤ (t:ℝ)
      simpa using mul_le_mul_of_nonneg_left s.property.2 t.property.1
    change p (k s) ∉ interior K
    rcases lt_or_eq_of_le hs with hlt | he
    · exact fun hp => hbefore (k s) hlt (interior_subset hp)
    · rw [he]
      exact htf.2
  exact (meetRim _ htf).trans hq.symm

theorem actualParameters_pathConnected : PathConnectedSpace Parameters := by
  let : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := ((↑) : ℝ → Real.Angle))
      QuotientAddGroup.mk_surjective Real.Angle.continuous_coe
  let : PathConnectedSpace (closedBall (0:ℂ) 2) :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_closedBall (0:ℂ) 2).isPathConnected
      ⟨0,mem_closedBall_self (by norm_num)⟩)
  infer_instance

theorem innerBoundaryParameters_pathConnected : PathConnectedSpace InnerBoundaryParameters := by
  let : PathConnectedSpace Real.Angle :=
    Function.Surjective.pathConnectedSpace (f := ((↑) : ℝ → Real.Angle))
      QuotientAddGroup.mk_surjective Real.Angle.continuous_coe
  let : PathConnectedSpace ActualDesignDatum.LongitudeNormal :=
    originalMeridianNormalHomeomorph.surjective.pathConnectedSpace originalMeridianNormalHomeomorph.continuous
  infer_instance

theorem prototype_frontier_eq_innerMark (s : Bool) :
    frontier (range (signedTubeParam₀ s)) = range (fun p => (actualInnerBoundary s p).val) := by
  rw [frontier,(isCompact_range (continuous_signedTubeParam₀ s)).isClosed.closure_eq]
  ext z
  constructor
  · rintro ⟨⟨p,rfl⟩,hp⟩
    have hnorm : ‖(p.2 : ℂ)‖ = 2 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp p.2.property)
      by_contra h
      exact hp (signedTube_strict_mem_interior s p (lt_of_not_ge h))
    let q : InnerBoundaryParameters := (p.1,⟨p.2.val,mem_sphere_zero_iff_norm.mpr hnorm⟩)
    exact ⟨q,rfl⟩
  · rintro ⟨p,rfl⟩
    exact ⟨⟨wholeInnerBoundaryParameter p,rfl⟩,
      signedTube_mark_mem_exterior s _ (mem_sphere_zero_iff_norm.mp p.2.property)⟩

theorem prototypeExterior_pathConnected (s : Bool) : PathConnectedSpace (prototypeExterior s) := by
  let := actualParameters_pathConnected
  let := innerBoundaryParameters_pathConnected
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply closedExterior_pathConnected_of_frontier
    ((isCompact_range (continuous_signedTubeParam₀ s)).isClosed)
  · refine ⟨signedTubeParam₀ s (zeroTubeParam 0),signedTube_strict_mem_interior s _ ?_⟩
    change ‖(0 : ℂ)‖ < 2
    norm_num
  · rw [prototype_frontier_eq_innerMark]
    exact isPathConnected_range (continuous_subtype_val.comp (actualInnerBoundary s).continuous)

theorem signedClosedShell_pathConnected (T : LevelTree) (b : End T) (n : ℕ)
    (hu : T.kinkCount n (b.val n) = 1) : PathConnectedSpace (signedClosedShell T b n) := by
  let := prototypeExterior_pathConnected (xor (signedBranchPortSign T b n) true)
  let h := signedClosedShellHomeomorph T b n hu
  exact h.surjective.pathConnectedSpace h.continuous

theorem signedFiniteShell_pathConnected (T : LevelTree) (b : End T) (d : ℕ)
    (hu : UnarySignedTail T b d) (e : ℕ) : PathConnectedSpace (signedFiniteShell T b d e) := by
  induction e with
  | zero => exact signedClosedShell_pathConnected T b d (hu d le_rfl)
  | succ e he =>
    apply isPathConnected_iff_pathConnectedSpace.mp
    rw [signedFiniteShell_succ]
    have hh := signedClosedShell_pathConnected T b (d+e+1) (hu _ (by omega))
    apply (isPathConnected_iff_pathConnectedSpace.mpr he).union
      (isPathConnected_iff_pathConnectedSpace.mpr hh)
    rw [signedFiniteShell_inter_next_eq_frontier]
    exact ⟨_,(signedSharedTorusHomeomorph T b (d+e) (hu _ (by omega)) innerPeripheralBase).property⟩

end Poincare4D.ActualFrontier
