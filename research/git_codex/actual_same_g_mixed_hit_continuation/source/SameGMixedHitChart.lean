import SameGMixedHitTarget
import SmoothInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGMixedHitContinuation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open CoreReembedding.WhitneyGeneralPosition ActualImmersionSelfPairs ManifoldRelativeCompletion
open ActualDoublePointNormalForm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The actual SAME G.H is a full four-dimensional local coordinate map near
any original interior zero-section point. This uses its true rank, not an
assumed chart or an unrelated plumbing parameterization. -/
theorem same_g_zero_inverse_chart {cap : ℂ → X}
    {P0 : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P0) (x : ℂ) (hx : x ∈ G.Omega)
    (hi : JFour.IsInteriorPoint (cap x)) :
    ∃ c : PartialDiffeomorph JFour ICoord X Ambient ∞,
      cap x ∈ c.source ∧ c (cap x) = 0 ∧
      ∃ r : ℝ, 0 < r ∧ r < G.rho ∧
        ∀ z ∈ ball (0 : Ambient) r,
          (x+z.1,z.2) ∈ G.Omega ×ˢ ball (0 : ℂ) G.rho ∧
          G.H (x+z.1,z.2) ∈ c.source ∧
          c (G.H (x+z.1,z.2)) = z ∧
          z ∈ c.target ∧ c.symm z = G.H (x+z.1,z.2) := by
  let e := nativeInteriorChart (cap x)
  let a : Ambient → Ambient := fun z => (x,0)+z
  let D : Set Ambient := a ⁻¹' (G.Omega ×ˢ ball (0 : ℂ) G.rho)
  let V : Set Ambient := D ∩ (G.H ∘ a) ⁻¹' e.source
  let F : Ambient → Ambient := e ∘ G.H ∘ a
  have hp : (x,(0 : ℂ)) ∈ G.Omega ×ˢ ball (0 : ℂ) G.rho := ⟨hx,mem_ball_self G.rho_pos⟩
  have hG0 : G.H (x,0) = cap x := G.zero x hx
  have hGn : ContMDiffOn ICoord JFour ∞ G.H (G.Omega ×ˢ ball (0 : ℂ) G.rho) := by
    have hh := G.smooth
    unfold IPlane at hh
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
    exact hh
  have hRank : Injective (mfderiv ICoord JFour G.H (x,0)) := by
    have hh := G.rank (x,0) hp
    unfold IPlane at hh
    rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod] at hh
    exact hh
  have he : cap x ∈ e.source := mem_nativeInteriorChart_source (cap x) hi
  have ha : ContDiff ℝ ∞ a := contDiff_const.add contDiff_id
  have hD : IsOpen D := (G.open_Omega.prod isOpen_ball).preimage ha.continuous
  have hGs : ContMDiffOn ICoord JFour ∞ (G.H ∘ a) D :=
    hGn.comp ha.contMDiff.contMDiffOn (fun _ hz => hz)
  have hV : IsOpen V := hGs.continuousOn.isOpen_inter_preimage hD e.open_source
  have hV0 : (0 : Ambient) ∈ V := by
    exact ⟨by simpa [D,a] using hp,by simpa [Function.comp_def,a,hG0] using he⟩
  have hFs : ContDiffOn ℝ ∞ F V := by
    have hs : ContMDiffOn ICoord ICoord ∞ F V :=
      e.contMDiffOn.comp (hGs.mono inter_subset_left) (fun _ hz => hz.2)
    exact hs.contDiffOn
  have hGd : MDifferentiableAt ICoord JFour G.H (x,0) :=
    (hGn.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt (by simp)
  have hed : MDifferentiableAt JFour ICoord e (G.H (x,0)) := by
    rw [hG0]
    exact e.mdifferentiableAt (by simp) he
  have hfg : ContDiffAt ℝ ∞ (e ∘ G.H) (x,0) :=
    ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (hG0.symm ▸ he))).comp (x,0)
      (hGn.contMDiffAt ((G.open_Omega.prod isOpen_ball).mem_nhds hp))).contDiffAt
  obtain ⟨Ce,hCe⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    e (by simp) he
  have hchain := mfderiv_comp (x,(0 : ℂ)) hed hGd
  have hn : (show Ambient →L[ℝ] Ambient from mfderiv ICoord ICoord (e ∘ G.H) (x,0)) =
      fderiv ℝ (e ∘ G.H) (x,0) := by rw [mfderiv_eq_fderiv]; rfl
  have hpost : (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
      mfderiv JFour ICoord e (G.H (x,0))) = Ce.toContinuousLinearMap := by
    rw [hG0]
    exact hCe.symm
  have hchainN : fderiv ℝ (e ∘ G.H) (x,0) = Ce.toContinuousLinearMap.comp
      (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv ICoord JFour G.H (x,0)) :=
    hn.symm.trans (hchain.trans (congrArg
      (fun A : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient => A.comp
        (show Ambient →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv ICoord JFour G.H (x,0))) hpost))
  have hderF : fderiv ℝ F 0 = fderiv ℝ (e ∘ G.H) (x,0) := by
    have h : HasFDerivAt (e ∘ G.H) (fderiv ℝ (e ∘ G.H) (x,0))
        ((x,0)+(0 : Ambient)) := by
      simpa only [add_zero] using (hfg.differentiableAt (by simp)).hasFDerivAt
    have h' := h.comp (0 : Ambient) ((hasFDerivAt_id (0 : Ambient)).const_add (x,(0 : ℂ)))
    simpa only [F,a,Function.comp_def,ContinuousLinearMap.comp_id] using h'.fderiv
  have hinj : Injective (fderiv ℝ F 0) := by
    rw [hderF,hchainN]
    exact Ce.injective.comp hRank
  have hsur : Surjective (fderiv ℝ F 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  have hInv : (fderiv ℝ F 0).IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hinj)
      (LinearMap.range_eq_top.mpr hsur),rfl⟩
  obtain ⟨R,hR0,hRF⟩ := smooth_inverse_on_open F V hV hV0 hFs hInv
  let c := e.trans R.symm
  have hF0 : F 0 = e (cap x) := by simp [F,a,Function.comp_def,hG0]
  have hRq : e (cap x) ∈ R.target := hF0 ▸ (hRF 0 ▸ R.map_source hR0)
  have hc : cap x ∈ c.source := ⟨he,hRq⟩
  have hcz : c (cap x) = 0 := by
    change R.symm (e (cap x)) = 0
    rw [← hF0,← hRF 0]
    exact R.left_inv hR0
  obtain ⟨b,hb,hball⟩ := Metric.mem_nhds_iff.mp ((R.open_source.inter hV).mem_nhds ⟨hR0,hV0⟩)
  let r := min b G.rho / 2
  have hρ : 0 < G.rho := G.rho_pos
  have hr : 0 < r := by dsimp [r]; positivity
  have hrb : r < b := by dsimp [r]; have := min_le_left b G.rho; linarith
  have hrr : r < G.rho := by dsimp [r]; have := min_le_right b G.rho; linarith
  refine ⟨c,hc,hcz,r,hr,hrr,?_⟩
  intro z hz
  have hzv := hball (ball_subset_ball (le_of_lt hrb) hz)
  have hDom : (x+z.1,z.2) ∈ G.Omega ×ˢ ball (0 : ℂ) G.rho := by
    simpa [D,a] using hzv.2.1
  have haz : a z = (x+z.1,z.2) := by ext <;> simp [a]
  have heG : G.H (x+z.1,z.2) ∈ e.source := by
    have h := hzv.2.2
    change G.H (a z) ∈ e.source at h
    rw [haz] at h
    exact h
  have hEq : e (G.H (x+z.1,z.2)) = R z := by
    rw [hRF]
    change e (G.H (x+z.1,z.2)) = e (G.H (a z))
    rw [haz]
  have hmem : G.H (x+z.1,z.2) ∈ c.source := by
    refine ⟨heG,?_⟩
    change e (G.H (x+z.1,z.2)) ∈ R.target
    rw [hEq]
    exact R.map_source hzv.1
  have hval : c (G.H (x+z.1,z.2)) = z := by
    change R.symm (e (G.H (x+z.1,z.2))) = z
    rw [hEq]
    exact R.left_inv hzv.1
  refine ⟨hDom,hmem,hval,hval ▸ c.map_source hmem,?_⟩
  exact (congrArg (fun w => c.symm w) hval).symm.trans (c.left_inv hmem)

end Poincare4D.ActualSameGMixedHitContinuation
#print axioms Poincare4D.ActualSameGMixedHitContinuation.same_g_zero_inverse_chart
