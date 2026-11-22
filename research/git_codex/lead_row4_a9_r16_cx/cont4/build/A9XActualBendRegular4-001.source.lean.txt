import A9XPolarSource4

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private theorem regular_of_source_read {Q : LevelTree} (S : SmoothStage Q 2)
    (f : Plane → Stage Q 2) (Φ : ℝ × ℝ → Plane) (G : ℝ × ℝ → Stage Q 2) (p : ℝ × ℝ)
    (hΦ : ContDiffAt ℝ ∞ Φ p) (hD : Function.Bijective (fderiv ℝ Φ p))
    (hread : f ∘ Φ =ᶠ[𝓝 p] G)
    (hG : letI := S.charts
      ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ G p ∧
      Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) G p)) :
    letI := S.charts
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f (Φ p) ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f (Φ p)) := by
  letI := S.charts
  letI := S.manifold
  let L := (LinearEquiv.ofBijective (fderiv ℝ Φ p).toLinearMap hD).toContinuousLinearEquiv
  have hd : HasFDerivAt Φ (L : (ℝ × ℝ) →L[ℝ] Plane) p :=
    (hΦ.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hΦ.toOpenPartialHomeomorph Φ hd hn
  have ht : Φ p ∈ e.target := hΦ.image_mem_toOpenPartialHomeomorph_target hd hn
  have hpt : e.symm (Φ p) = p := hΦ.localInverse_apply_image hd hn
  have heInv : ContDiffAt ℝ ∞ e.symm (Φ p) := hΦ.to_localInverse hd hn
  have heD : HasFDerivAt e.symm (L.symm : Plane →L[ℝ] (ℝ × ℝ)) (Φ p) :=
    ((hΦ.hasStrictFDerivAt' hd hn).to_localInverse).hasFDerivAt
  have hE : f =ᶠ[𝓝 (Φ p)] G ∘ e.symm := by
    have hnear : ∀ᶠ z in 𝓝 (Φ p), e.symm z ∈ {x | (f ∘ Φ) x = G x} := by
      apply heInv.continuousAt.preimage_mem_nhds
      rwa [hpt]
    filter_upwards [hnear,e.open_target.mem_nhds ht] with z hz htz
    have hr := e.right_inv htz
    change Φ (e.symm z) = z at hr
    change f (Φ (e.symm z)) = G (e.symm z) at hz
    exact (congrArg f hr.symm).trans hz
  have hm : ContMDiffAt 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ × ℝ) ∞ e.symm (Φ p) :=
    contMDiffAt_iff_contDiffAt.mpr heInv
  have hG' : ContMDiffAt 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) ∞ G (e.symm (Φ p)) := hpt.symm ▸ hG.1
  refine ⟨(hG'.comp (Φ p) hm).congr_of_eventuallyEq hE,?_⟩
  rw [hE.mfderiv_eq,
    mfderiv_comp (Φ p) (hG'.mdifferentiableAt (by simp)) (hm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv,heD.fderiv]
  exact (tangentSpaceCast (𝓡∂ 4) ((G ∘ e.symm) (Φ p)) (f (Φ p))).injective.comp
    ((show Function.Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (𝓡∂ 4) G (e.symm (Φ p))) from
      hpt.symm ▸ hG.2).comp L.symm.injective)

private theorem profile_matches_near {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : |s.val| ≤ bendWidth u.val)
    (M : LeftBendParameter → BendMarkSphere a) (F : ℝ × ℝ → FourSpace) (α β : ℝ)
    (hF : ContinuousAt F (u.val,s.val)) (hstrict : unscaleGenerator (F (u.val,s.val)) ∈ strictStrip)
    (hpolar : ∀ u s, bendSourcePoint (M s) u =
      polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a)) α β (u.val,s.val))
    (hread : ∀ (u : unitInterval) (_hu : 0 < u.val) (s : LeftBendParameter),
      unscaleGenerator (F (u.val,s.val)) ∈ strictStrip →
      (negativeRoundedCore a hb (bendSourcePoint (M s) u)).val = strictRawCoreRead a F (u.val,s.val)) :
    (fun z => (negativeRoundedCore a hb
      (polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a)) α β z)).val)
      =ᶠ[𝓝 (u.val,s.val)] strictRawCoreRead a F := by
  have hmap : Continuous (unscaleGenerator : FourSpace → FourSpace) := by
    change Continuous (fun v : FourSpace => ((8 : ℝ) • v.1,(16/3 : ℝ) • v.2))
    fun_prop
  have hstrict' := (hmap.continuousAt.comp hF).preimage_mem_nhds (strictStrip_open.mem_nhds hstrict)
  have hs' : |s.val| < (1/64 : ℝ) := hs.trans_lt (by linarith [(bendWidth_bounds u).2.1,u.property.2])
  have hband : (u.val,s.val) ∈ Ioo (0 : ℝ) 1 ×ˢ leftBendOpenInterval :=
    ⟨⟨hu₀,hu₁⟩,abs_lt.mp hs'⟩
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hband,hstrict'] with q hq hq'
  rcases q with ⟨t,x⟩
  let t' : unitInterval := ⟨t,hq.1.1.le,hq.1.2.le⟩
  let x' : LeftBendParameter := ⟨x,hq.2.1.le,hq.2.2.le⟩
  change (negativeRoundedCore a hb
    (polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a)) α β (t'.val,x'.val))).val = _
  rw [← hpolar t' x']
  exact hread t' hq.1.1 x' hq'

/-- Full local regularity in the original source plane, for both bends
on the same terminal proper core, in every supplied stage structure. -/
theorem negativeRoundedCore_regular_at_bends {Q : LevelTree} (S : SmoothStage Q 2)
    (a : PortIndex Q 1) (hb : Q.sign 1 a.1 a.2 = true)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (s : LeftBendParameter) (hs : |s.val| ≤ bendWidth u.val) :
    letI := S.charts
    let f := fun z : Plane => (negativeRoundedCore a hb z).val
    ∀ z ∈ ({bendSourcePoint (leftBendMark a s) u,bendSourcePoint (rightBendMark a s) u} : Set Plane),
      ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
        Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z) := by
  letI := S.charts
  let f := fun z : Plane => (negativeRoundedCore a hb z).val
  let r := FiniteKinkPorts.outerRadius (childCount Q 1 a)
  have hr := FiniteKinkPorts.outerRadius_pos (childCount Q 1 a)
  change ∀ z ∈ ({bendSourcePoint (leftBendMark a s) u,bendSourcePoint (rightBendMark a s) u} : Set Plane),
    ContMDiffAt 𝓘(ℝ,Plane) (𝓡∂ 4) ∞ f z ∧
      Function.Injective (mfderiv 𝓘(ℝ,Plane) (𝓡∂ 4) f z)
  intro z hz
  rcases hz with hz | hz
  · change z = _ at hz
    subst z
    rw [leftBendSourcePoint_polar]
    obtain ⟨hc,hd⟩ := polarCoreSource_regular r leftBendAngleOffset leftBendSlope hr
      leftBendSlope_pos.ne' (u.val,s.val) hu₀
    apply regular_of_source_read S f _ (strictRawCoreRead a leftTerminalRaw) (u.val,s.val) hc hd
    · apply profile_matches_near a hb u hu₀ hu₁ s hs (leftBendMark a) leftTerminalRaw
      · exact (leftBend_terminal_regular u hu₀ hu₁ s.val).1.continuousAt
      · exact leftBendRaw_strict 1 u hu₀ hu₁ hs
      · exact leftBendSourcePoint_polar a
      · exact negativeRoundedCore_left_read a hb
    · exact leftBend_stage_regular S a u hu₀ hu₁ s.val hs
  · change z = _ at hz
    subst z
    rw [rightBendSourcePoint_polar]
    obtain ⟨hc,hd⟩ := polarCoreSource_regular r (Real.pi-leftBendAngleOffset) (-leftBendSlope) hr
      (neg_ne_zero.mpr leftBendSlope_pos.ne') (u.val,s.val) hu₀
    apply regular_of_source_read S f _ (strictRawCoreRead a rightTerminalRaw) (u.val,s.val) hc hd
    · apply profile_matches_near a hb u hu₀ hu₁ s hs (rightBendMark a) rightTerminalRaw
      · exact (rightBend_terminal_regular u hu₀ hu₁ s.val).1.continuousAt
      · exact rightBendRaw_strict 1 u hu₀ hu₁ hs
      · exact rightBendSourcePoint_polar a
      · exact negativeRoundedCore_right_read a hb
    · exact rightBend_stage_regular S a u hu₀ hu₁ s.val hs

end Poincare4D.A9X
