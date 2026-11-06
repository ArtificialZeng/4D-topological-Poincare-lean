import NativeWhitneyPhysicalSeamLiteral
import NativeWhitneyUniformSeamEmbeddingCore
import NativeWhitneySeamBlendCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyPhysicalSeam
open ManifoldRelativeImmersion (IPlane JFour)

/-- Restrict the literal blend to a single regular strip in the original tube.
The inverse read and incidence apply to the entire original sheet there. -/
theorem nativeWhitneyPhysicalSeamTarget_holds : nativeWhitneyPhysicalSeamTarget := by
  intro X _ _ _ _ Φ sheet a b r J γ N θ C M hab hJ hKJ hr hSheet hAxisSource hγinj
    hγ hN hReg hθ hC hM hAxis hJet
  let K : Set ℝ := Icc a b
  let coord : ℝ × ℝ → ℂ × ℂ := fun p => (1 - θ p.1) • C p + θ p.1 • M p
  let B : ℝ × ℝ → X := Φ ∘ coord
  obtain ⟨hCoord,hCutC,hCutM,hAxisCoord,U,η,hU,hKU,hUJ,hη,hηr,hIncidence⟩ :=
    ActualNativeWhitneySeamBlend.nativeWhitneySeamBlendTarget_holds
      J K r γ N θ C M hJ isCompact_Icc hKJ hr hγ hN hReg hθ hC hM hAxis hJet
  have hSmall : U ×ˢ Ioo (-η) η ⊆ J ×ˢ Ioo (-r) r := by
    intro p hp
    exact ⟨hUJ hp.1,(neg_le_neg hηr).trans_lt hp.2.1,hp.2.2.trans_le hηr⟩
  obtain ⟨c,d,δ,hc,hd,hδ,hδη,hAxisBand,hBandRoom,hCoordSource,hCoordSmooth,hCoordRank,
      hCoordEmbed⟩ :=
    ActualNativeWhitneyUniformSeamEmbedding.nativeWhitneyUniformSeamEmbedding
      a b η U coord γ Φ.source hab hη hU hKU Φ.open_source (hCoord.mono hSmall)
      (fun t ht => (hAxisCoord t (hKJ ht)).1) hγinj
      (fun t ht => (hAxisCoord t (hKJ ht)).2.2.2)
      (fun t ht => by
        have he : coord (t,0) = (γ t,0) := (hAxisCoord t (hKJ ht)).1
        rw [he]
        exact hAxisSource t ht)
  let band : Set (ℝ × ℝ) := Ioo c d ×ˢ Ioo (-δ) δ
  have hOpen : IsOpen band := isOpen_Ioo.prod isOpen_Ioo
  have hCoordMDiff : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) (IPlane.prod IPlane) ∞ coord band :=
    hCoordSmooth.fst.contMDiffOn.prodMk hCoordSmooth.snd.contMDiffOn
  have hSmooth : ContMDiffOn 𝓘(ℝ,ℝ × ℝ) JFour ∞ B band :=
    Φ.contMDiffOn.comp hCoordMDiff hCoordSource
  have hEmbed : IsEmbedding (fun p : band => B p.val) :=
    Φ.toOpenPartialHomeomorph.isEmbedding_restrict.comp
      (hCoordEmbed.codRestrict Φ.source (fun p => hCoordSource p.property))
  have hRead (p : ℝ × ℝ) (hp : p ∈ band) :
      coord p ∈ Φ.source ∧ B p ∈ Φ.target ∧ Φ.symm (B p) = coord p :=
    let hs := hCoordSource hp
    ⟨hs,Φ.map_source hs,Φ.left_inv hs⟩
  refine ⟨c,d,δ,hc,hd,hδ,hδη.trans_le hηr,hAxisBand,hBandRoom.trans hSmall,
    hSmooth,hEmbed,?_,hRead,?_,?_,?_,?_⟩
  · intro p hp
    have hDiff := (hCoordSmooth.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by simp)
    have hF := hDiff.hasFDerivAt
    have hM := hF.fst.hasMFDerivAt.prodMk hF.snd.hasMFDerivAt
    have hCoordRank' : Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) (IPlane.prod IPlane) coord p) := by
      rw [hM.mfderiv]
      exact hCoordRank p hp
    have hCoordD := (hCoordMDiff.contMDiffAt (hOpen.mem_nhds hp)).mdifferentiableAt (by simp)
    have hΦD := Φ.mdifferentiableAt (by simp) (hCoordSource hp)
    obtain ⟨D,hD⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      Φ (by simp) (hCoordSource hp)
    change Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (Φ ∘ coord) p)
    rw [mfderiv_comp p hΦD hCoordD,← hD]
    exact D.injective.comp hCoordRank'
  · intro p hp
    change Φ (coord p) ∈ sheet ↔ p.2 = 0
    exact (hSheet _ (hCoordSource hp)).trans (hIncidence p (hBandRoom hp))
  · intro t ht
    have h0 : (t,0) ∈ band := ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
    have hAxisAt := hAxisCoord t (hSmall (hBandRoom h0)).1
    refine ⟨congrArg Φ hAxisAt.1,?_⟩
    have he : (fun p : ℝ × ℝ => Φ.symm (B p)) =ᶠ[𝓝 (t,0)] coord := by
      filter_upwards [hOpen.mem_nhds h0] with p hp
      exact (hRead p hp).2.2
    rw [he.fderiv_eq]
    exact hAxisAt.2.2.1
  · intro p hp
    exact congrArg Φ (hCutC p hp)
  · intro p hp
    exact congrArg Φ (hCutM p hp)

end Poincare4D.ActualNativeWhitneyPhysicalSeam
