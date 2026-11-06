import NativeWhitneyMiddleRibbonLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyMiddleRibbon
open ManifoldRelativeImmersion (IPlane JFour)

private theorem real_linear_apply (L : ℝ →L[ℝ] ℂ) (t : ℝ) : L t = t • L 1 := by
  simpa only [smul_eq_mul,mul_one] using L.map_smul t (1 : ℝ)

/-- Differentiate the actual two-column ribbon in its unchanged tube coordinates. -/
private theorem ribbon_coord_derivatives
    (γ N : ℝ → ℂ) (z v : ℝ × ℝ)
    (hγ : DifferentiableAt ℝ γ z.1) (hN : DifferentiableAt ℝ N z.1) :
    let C : ℝ × ℝ → ℂ × ℂ := fun p => (γ p.1,p.2 • N p.1)
    let D := (v.1 • fderiv ℝ γ z.1 1,
      z.2 • (v.1 • fderiv ℝ N z.1 1) + v.2 • N z.1)
    fderiv ℝ C z v = D ∧ mfderiv 𝓘(ℝ,ℝ × ℝ) (IPlane.prod IPlane) C z v = D := by
  let L := (fderiv ℝ γ z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let K := (fderiv ℝ N z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let J := z.2 • K + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (N z.1)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => γ p.1) L z :=
    hγ.hasFDerivAt.comp z hasFDerivAt_fst
  have hK : HasFDerivAt (fun p : ℝ × ℝ => N p.1) K z :=
    hN.hasFDerivAt.comp z hasFDerivAt_fst
  have hJ : HasFDerivAt (fun p : ℝ × ℝ => p.2 • N p.1) J z :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).smul hK
  have hv : (L.prod J) v = (v.1 • fderiv ℝ γ z.1 1,
      z.2 • (v.1 • fderiv ℝ N z.1 1) + v.2 • N z.1) := by
    change (fderiv ℝ γ z.1 v.1,z.2 • fderiv ℝ N z.1 v.1 + v.2 • N z.1) = _
    rw [real_linear_apply (fderiv ℝ γ z.1) v.1,
        real_linear_apply (fderiv ℝ N z.1) v.1]
  constructor
  · rw [(hL.prodMk hJ).fderiv]
    exact hv
  · rw [(hL.hasMFDerivAt.prodMk hJ.hasMFDerivAt).mfderiv]
    exact hv

theorem nativeWhitneyMiddleRibbonTarget_holds : nativeWhitneyMiddleRibbonTarget := by
  intro X _ _ _ _ Φ W ρ sheet γ N l a b u hρ hΦSource hSheet hl ha hb
    hγ hγinj hγreg hγW hN hNnz
  let c := (l + a) / 2
  let d := (b + u) / 2
  have hc : c < a := by dsimp [c]; linarith
  have hd : b < d := by dsimp [d]; linarith
  have hRoom : Icc c d ⊆ Ioo l u := by
    intro t ht
    have hcl : l < c := by dsimp [c]; linarith
    have hdu : d < u := by dsimp [d]; linarith
    exact ⟨hcl.trans_le ht.1,ht.2.trans_lt hdu⟩
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hN.continuousOn.mono hRoom)
  let L := max M 1
  have hL : 1 ≤ L := le_max_right _ _
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let δ := ρ / (2 * L)
  have hδ : 0 < δ := div_pos hρ (mul_pos (by norm_num) hLp)
  have hHalf : δ * L = ρ / 2 := by
    dsimp [δ]
    field_simp
  have hδρ : δ < ρ := by
    have hle := mul_le_mul_of_nonneg_left hL hδ.le
    rw [mul_one,hHalf] at hle
    linarith
  let box : Set (ℝ × ℝ) := Icc c d ×ˢ Icc (-δ) δ
  let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-δ) δ
  let coord : ℝ × ℝ → ℂ × ℂ := fun p => (γ p.1,p.2 • N p.1)
  let R : ℝ × ℝ → X := Φ ∘ coord
  have hOpen : IsOpen band := isOpen_Ioo.prod isOpen_Ioo
  have hSub : band ⊆ box := fun _ hp => ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  have hSource (p : ℝ × ℝ) (hp : p ∈ box) : coord p ∈ Φ.source := by
    rw [hΦSource]
    refine ⟨hγW _ (hRoom hp.1),?_⟩
    change p.2 • N p.1 ∈ ball (0 : ℂ) ρ
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
    exact (calc
      |p.2| * ‖N p.1‖ ≤ δ * L :=
        mul_le_mul (abs_le.mpr hp.2) ((hM _ hp.1).trans (le_max_left _ _))
          (norm_nonneg _) hδ.le
      _ = ρ / 2 := hHalf
      _ < ρ := by linarith)
  have hγBox : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => γ p.1) box :=
    hγ.comp contDiff_fst.contDiffOn (fun _ hp => hRoom hp.1)
  have hNBox : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => N p.1) box :=
    hN.comp contDiff_fst.contDiffOn (fun _ hp => hRoom hp.1)
  have hNormalBox : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => p.2 • N p.1) box :=
    contDiff_snd.contDiffOn.smul hNBox
  have hCoordMDiff : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (IPlane.prod IPlane) ∞ coord box :=
    hγBox.contMDiffOn.prodMk hNormalBox.contMDiffOn
  have hRBox : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ R box :=
    Φ.contMDiffOn.comp hCoordMDiff hSource
  have hInj : InjOn R box := by
    intro p hp q hq he
    have h := Φ.toPartialEquiv.injOn (hSource p hp) (hSource q hq) he
    have ht : p.1 = q.1 := hγinj (hRoom hp.1) (hRoom hq.1) (congrArg Prod.fst h)
    have hn : p.2 • N q.1 = q.2 • N q.1 := by
      simpa only [coord,ht] using congrArg Prod.snd h
    exact Prod.ext ht (smul_left_injective ℝ (hNnz _ (hRoom hq.1)) hn)
  let : CompactSpace box := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  have hCont : Continuous (fun p : box => R p.val) :=
    hRBox.continuousOn.comp_continuous continuous_subtype_val (fun p => p.property)
  have hClosed : IsClosedEmbedding (fun p : box => R p.val) :=
    hCont.isClosedEmbedding (injOn_iff_injective.mp hInj)
  have hEmbed : IsEmbedding (fun p : band => R p.val) :=
    hClosed.isEmbedding.comp (IsEmbedding.inclusion hSub)
  have hRead (p : ℝ × ℝ) (hp : p ∈ band) :
      coord p ∈ Φ.source ∧ R p ∈ Φ.target ∧ Φ.symm (R p) = coord p :=
    let hs := hSource p (hSub hp)
    ⟨hs,Φ.map_source hs,Φ.left_inv hs⟩
  refine ⟨c,d,δ,hc,hd,hRoom,hδ,hδρ,hRBox.mono hSub,hEmbed,hRead,?_,?_,?_,?_⟩
  · intro t _
    change Φ (γ t,(0 : ℝ) • N t) = Φ (γ t,(0 : ℂ))
    rw [zero_smul]
  · intro p hp
    change Φ (coord p) ∈ sheet ↔ p.2 = 0
    rw [hSheet _ (hRead p hp).1]
    change p.2 • N p.1 = 0 ↔ p.2 = 0
    constructor
    · intro h
      by_contra hs
      exact smul_ne_zero hs (hNnz _ (hRoom (hSub hp).1)) h
    · intro hs
      rw [hs,zero_smul]
  · intro p hp
    have ht := hRoom (hSub hp).1
    have hγd := (hγ.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hNd := (hN.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt (by simp)
    have hCoordRank : Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (IPlane.prod IPlane) coord p) := by
      intro v w hv
      rw [(ribbon_coord_derivatives γ N p v hγd hNd).2,
          (ribbon_coord_derivatives γ N p w hγd hNd).2] at hv
      have hFirst : v.1 • fderiv ℝ γ p.1 1 = w.1 • fderiv ℝ γ p.1 1 :=
        congrArg Prod.fst hv
      have hvw : v.1 = w.1 := smul_left_injective ℝ (hγreg _ ht) hFirst
      have hSecond := congrArg Prod.snd hv
      change p.2 • (v.1 • fderiv ℝ N p.1 1) + v.2 • N p.1 =
        p.2 • (w.1 • fderiv ℝ N p.1 1) + w.2 • N p.1 at hSecond
      rw [hvw] at hSecond
      exact Prod.ext hvw (smul_left_injective ℝ (hNnz _ ht) (add_left_cancel hSecond))
    have hCoordD := ((hCoordMDiff.mono hSub).contMDiffAt
      (hOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hΦD := Φ.mdifferentiableAt (by simp) (hRead p hp).1
    obtain ⟨D,hD⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      Φ (by simp) (hRead p hp).1
    change Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (Φ ∘ coord) p)
    rw [mfderiv_comp p hΦD hCoordD,← hD]
    exact D.injective.comp hCoordRank
  · intro t ht
    have hz : (t,0) ∈ band := ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
    have he : (fun p : ℝ × ℝ => Φ.symm (R p)) =ᶠ[𝓝 (t,0)] coord := by
      filter_upwards [hOpen.mem_nhds hz] with p hp
      exact (hRead p hp).2.2
    have htl := hRoom (Ioo_subset_Icc_self ht)
    have hγd := (hγ.contDiffAt (isOpen_Ioo.mem_nhds htl)).differentiableAt (by simp)
    have hNd := (hN.contDiffAt (isOpen_Ioo.mem_nhds htl)).differentiableAt (by simp)
    rw [he.fderiv_eq]
    exact (ribbon_coord_derivatives γ N (t,0) (0,1) hγd hNd).1.trans (by
      change ((0 : ℝ) • fderiv ℝ γ t 1,
        (0 : ℝ) • ((0 : ℝ) • fderiv ℝ N t 1) + (1 : ℝ) • N t) = (0,N t)
      simp only [zero_smul,zero_add,one_smul])

end Poincare4D.ActualNativeWhitneyMiddleRibbon
#print axioms Poincare4D.ActualNativeWhitneyMiddleRibbon.nativeWhitneyMiddleRibbonTarget_holds
