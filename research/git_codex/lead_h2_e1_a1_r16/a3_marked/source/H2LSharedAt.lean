import H2LSharedPaste

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport DifferentialGeometry.Topology

private def sharedCoordinates : ShellE ≃ₜ ((Fin 3 → ℝ) × (ℝ × ℝ)) where
  toEquiv := {
    toFun := fun z => ((shellFour.symm z.1).2,(shellOne.symm z.2,(shellFour.symm z.1).1))
    invFun := fun z => (shellFour (z.2.2,z.1),shellOne z.2.1)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  continuous_toFun := by
    have h := shellFour.symm.continuous.comp (continuous_fst : Continuous (Prod.fst : ShellE → Euclidean4))
    exact h.snd.prodMk ((shellOne.symm.continuous.comp continuous_snd).prodMk h.fst)
  continuous_invFun := by
    exact (shellFour.continuous.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)).prodMk
      (shellOne.continuous.comp (continuous_fst.comp continuous_snd))

private theorem sharedCoordinates_read (z : ShellE) :
    (sharedCoordinates z).2 = (z.2 0,z.1 0) := by
  apply Prod.ext
  · have h := shellOne_coord (shellOne.symm z.2)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm
  · have h := shellFour_coord (shellFour.symm z.1).1 (shellFour.symm z.1).2
    rw [Prod.eta,ContinuousLinearEquiv.apply_symm_apply] at h
    exact h

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- An actual shared-cut correction, on a nonempty chart patch, using
one ambient motion for both fitted pieces and fixing all the slabs. -/
theorem sharp_shared_correction_at (O : AnchoredOutput seed) :
    let w := canonicalWindows O
    ∃ (D : SharpFittedPatches w 0) (x : W U)
        (e : OpenPartialHomeomorph (W U) ((Fin 3 → ℝ) × (ℝ × ℝ)))
        (r : ℝ) (G : Opens (W U)) (M : C(unitInterval × W U,W U)),
      0 < r ∧ x ∈ G ∧ (G : Set (W U)) ⊆ e.source ∧ (e x).2 = (0,0) ∧
      (∀ y, M (0,y) = y) ∧ (∀ t, Injective (fun y => M (t,y))) ∧
      (∀ t y, y ∉ range (boundaryCollar U).map → M (t,y) = y) ∧
      (∀ t y, y ∈ D.toFittedPatches.Yslabs.carrier ∪ D.toFittedPatches.Qslabs.carrier → M (t,y) = y) ∧
      (∀ y ∈ G, (y ∈ (fun z => M (1,z)) '' (D.toFittedPatches.Yplus
          ((canonical_selection O).1.2.2.1 0).2.1.le).carrier ↔ (e y).2 ∈ sharedRounded r false) ∧
        (y ∈ (fun z => M (1,z)) '' (D.toFittedPatches.Qplus
          ((canonical_selection O).1.2.2.1 0).1.le).carrier ↔ (e y).2 ∈ sharedRounded r true)) := by
  obtain ⟨D,x,E,hx,hcut,hnorm,hEC,hES,hY,hQ⟩ := sharp_shared_chart O
  let e := E.toOpenPartialHomeomorph.trans sharedCoordinates.toOpenPartialHomeomorph
  have hsource : e.source = E.source := by
    change E.source ∩ E ⁻¹' (univ : Set ShellE) = _
    simp
  have hread (y : W U) : (e y).2 = ((E y).2 0,(E y).1 0) := sharedCoordinates_read (E y)
  have hxe : x ∈ e.source := hsource.symm ▸ hx
  let q := (e x).1
  have he0 : e x = (q,(0,0)) := Prod.ext rfl (by rw [hread x,hcut,hnorm])
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxe)
  let r := ε/32
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Metric.closedBall q (ε/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbox : ridgeChamferBox (4*r) K ⊆ e.target := by
    intro z hz
    apply hball
    change dist z (e x) < ε
    rw [he0,Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_lt_iff,max_lt_iff]
    have hd : dist z.1 q ≤ ε/2 := hz.1
    have h₁ : |z.2.1| ≤ 8*r := abs_le.2 ⟨by linarith [hz.2.1.1],by linarith [hz.2.1.2]⟩
    have h₂ : |z.2.2| ≤ 8*r := abs_le.2 ⟨by linarith [hz.2.2.1],by linarith [hz.2.2.2]⟩
    exact ⟨by linarith,by dsimp [r] at h₁; linarith,by dsimp [r] at h₂; linarith⟩
  let b : (Fin 3 → ℝ) → unitInterval := fun a => ⟨rimGate (ε/16) (dist a q),
    le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  have hbc : Continuous b := by
    apply Continuous.subtype_mk
    unfold rimGate
    fun_prop
  have hb0 : ∀ a ∉ K, b a = 0 := by
    intro a ha
    have hd : ε/2 < dist a q := lt_of_not_ge ha
    apply Subtype.ext
    exact rimGate_zero (show 0 < ε/16 by positivity) (by rw [abs_of_nonneg dist_nonneg]; linarith)
  let M := sharedChartMotion e hr hK hbox hbc hb0
  let V : Set ((Fin 3 → ℝ) × (ℝ × ℝ)) :=
    Metric.ball q (ε/4) ×ˢ (Ioo (-r/8) (r/8) ×ˢ Ioo (-r/8) (r/8))
  have hVo : IsOpen V := Metric.isOpen_ball.prod (isOpen_Ioo.prod isOpen_Ioo)
  let G : Opens (W U) := ⟨e.source ∩ e ⁻¹' V,e.continuousOn.isOpen_inter_preimage e.open_source hVo⟩
  have hxG : x ∈ G := by
    refine ⟨hxe,?_⟩
    change e x ∈ V
    rw [he0]
    exact ⟨Metric.mem_ball_self (by positivity),⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩⟩
  have hsupp : M.cylinderSupport ⊆ E.source := hsource ▸ M.cylinderSupport_in
  refine ⟨D,x,e,r,G,M.paste,hr,hxG,inter_subset_left,by rw [hread x,hcut,hnorm],
    M.paste_start,M.paste_injective,?_,?_,?_⟩
  · exact fun t y hy => M.paste_off_support t (fun h => hy (hEC (hsupp h)))
  · exact fun t y hy => M.paste_off_support t (fun h => disjoint_left.1 hES (hsupp h) hy)
  · intro y hy
    have hys : y ∈ e.source := hy.1
    have hyV : e y ∈ V := hy.2
    have hb : b (e y).1 = 1 := by
      apply Subtype.ext
      have hd : dist (e y).1 q < ε/4 := hyV.1
      exact rimGate_plateau (show 0 < ε/16 by positivity) (by rw [abs_of_nonneg dist_nonneg]; linarith)
    have hv₁ : (e y).2.1 ∈ Ioo (-r/8) (r/8) := hyV.2.1
    have hv₂ : (e y).2.2 ∈ Ioo (-r/8) (r/8) := hyV.2.2
    have hs : (e y).2 ∈ rimSquare r :=
      ⟨abs_le.2 ⟨by linarith [hv₁.1],hv₁.2.le⟩,abs_le.2 ⟨by linarith [hv₂.1],hv₂.2.le⟩⟩
    refine ⟨sharedChart_image hr hK hbox hbc hb0 false _ ?_ y hys hb hs,
      sharedChart_image hr hK hbox hbc hb0 true _ ?_ y hys hb hs⟩
    · intro z hz
      rw [hY z (hsource ▸ hz),show (e z).2 ∈ sharedHalf false ↔
        0 ≤ (E z).2 0 ∧ (E z).1 0 ≤ 0 by rw [hread z]; rfl]
    · intro z hz
      rw [hQ z (hsource ▸ hz),show (e z).2 ∈ sharedHalf true ↔
        0 ≤ (E z).2 0 ∧ 0 ≤ (E z).1 0 by rw [hread z]; rfl]

end Poincare4D.H2L
