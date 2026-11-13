import HTP2RadialInChart
import ProductEndHorizontalSeed
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open DifferentialGeometry.VectorField RegularSlabFields NativeEndHorizontalSeed
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The projection is injective on either physical end. -/
theorem htp2_pi_inj_side (s : Side) : InjOn (haPi U) (sideSet U s) := by
  cases s with
  | bottom =>
    rintro w ⟨p,rfl⟩ z ⟨q,rfl⟩ h
    change p = q at h
    rw [h]
  | top =>
    rintro w ⟨p,rfl⟩ z ⟨q,rfl⟩ h
    have hpq : p = q := Subtype.ext h
    rw [hpq]

/-- Lift a smooth local field of P horizontally through the capped subtype. -/
theorem htp2_horizontal_section (w0 : W U) (O : Set P) (hO : IsOpen O)
    (V : (p : P) → TangentSpace 𝓘(ℝ,Euclidean4) p)
    (hV : ContMDiffOn 𝓘(ℝ,Euclidean4) (𝓘(ℝ,Euclidean4)).tangent ∞
      (fun p => (⟨p,V p⟩ : TangentBundle 𝓘(ℝ,Euclidean4) P)) O) :
    ∃ R : (w : W U) → TangentSpace nativeModel w,
      ContMDiffOn nativeModel nativeModel.tangent ∞
        (fun w => (⟨w,R w⟩ : TangentBundle nativeModel (W U))) ((haPi U) ⁻¹' O) ∧
      (∀ w, haD (haHeight U) w (R w) = 0) ∧
      ∀ w, mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) w (R w) = V (haPi U w) := by
  let e := openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w0⟩
  have hsrc (w : W U) : w ∈ e.source := by rw [openSubtypePartialDiffeomorph_source]; exact mem_univ _
  let R : (w : W U) → TangentSpace nativeModel w :=
    fun w => _root_.VectorField.mpullback nativeModel nativeModel e (horizontalLift V) w
  have he (w : W U) : mfderiv nativeModel nativeModel e w (R w) = horizontalLift V (e w) := by
    convert! (isInvertible_mfderiv_partialDiffeomorph e (by simp) (hsrc w)).self_apply_inverse
      (horizontalLift V (e w)) using 1
  refine ⟨R,?_,?_,?_⟩
  · intro w hw
    apply ContMDiffAt.contMDiffWithinAt
    apply contMDiffAt_mpullback_partialDiffeomorph e (by simp) (hsrc w)
    exact horizontalLift_smoothAt V (e w) ((hV _ hw).contMDiffAt (hO.mem_nhds hw))
  · intro w
    have h := pullback_rate e (fun q : P × unitInterval => (q.2 : ℝ))
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd) (horizontalLift V) w (hsrc w)
    exact h.trans (horizontalLift_height_rate V (e w))
  · intro w
    have h := DFunLike.congr_fun (mfderiv_comp w
      (mdifferentiableAt_fst (I := 𝓘(ℝ,Euclidean4)) (I' := 𝓡∂ 1))
      (e.mdifferentiableAt (by simp) (hsrc w))) (R w)
    have hh : mfderiv nativeModel 𝓘(ℝ,Euclidean4) (haPi U) w (R w) =
        mfderiv nativeModel 𝓘(ℝ,Euclidean4) (Prod.fst : P × unitInterval → P) (e w)
          (mfderiv nativeModel nativeModel e w (R w)) := by
      convert! h using 1
    refine hh.trans ((congrArg (fun z => mfderiv nativeModel 𝓘(ℝ,Euclidean4)
      (Prod.fst : P × unitInterval → P) (e w) z) (he w)).trans ?_)
    rw [mfderiv_fst]
    rfl


/-- Local radial supplier for a half site, obtained by a horizontal lift from P. -/
theorem htp2_radial_half {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (s : Side) (hp : S.placement = .half s) : HTP2LocalRadial S := by
  rintro w ⟨a,ha,rfl⟩
  have hs (x : Disk S.k) (hx : x ∈ closedBall 0 1) : S.core x ∈ sideSet U s := by
    have h := S.in_stratum
    rw [hp] at h
    exact h ⟨x,hx,rfl⟩
  let c : Disk S.k → P := haPi U ∘ S.core
  have hc : ContMDiff 𝓘(ℝ,Disk S.k) 𝓘(ℝ,Euclidean4) ∞ c := haPi_smooth.comp S.smooth
  have hci : InjOn c (closedBall 0 1) := by
    intro x hx y hy hxy
    apply S.injOn (by rw [htp2_coreDom S]; exact hx) (by rw [htp2_coreDom S]; exact hy)
    exact htp2_pi_inj_side s (hs x hx) (hs y hy) hxy
  have haB : a ∈ closedBall (0 : Disk S.k) 1 := by rwa [htp2_coreDom S] at ha
  have hdi := htp_projected_core_immersion S a ha s (hs a haB)
  obtain ⟨d,hda,_hdint,_hd,_hdi⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ,Euclidean4)) (x := c a))
  obtain ⟨O,hO,haO,_hOd,V,hV,hVc⟩ := htp2_radial_in_chart c hc (closedBall 0 1)
    (isCompact_closedBall _ _) hci a haB hdi d hda
  obtain ⟨R,hR,hRh,hRp⟩ := htp2_horizontal_section (S.core a) O hO V hV
  refine ⟨(haPi U) ⁻¹' O,hO.preimage haPi_smooth.continuous,haO,R,hR,
    (fun y _ _ => hRh y),?_⟩
  intro x hx hxO
  apply sub_eq_zero.mp
  apply ha_tangent_eq_zero (S.core x)
  · rw [map_sub,hRp]
    apply sub_eq_zero.mpr
    have h := DFunLike.congr_fun (mfderiv_comp x
      (haPi_smooth.mdifferentiableAt (by simp)) (S.smooth.mdifferentiableAt (by simp))) (-x)
    exact (hVc x hx hxO).trans h
  · rw [map_sub]
    change haD (haHeight U) (S.core x) (R (S.core x)) - _ = 0
    have hh := ha_core_height_deriv_zero S.core S.smooth x s (hs x hx) (-x)
    change haD (haHeight U) (S.core x) (R (S.core x)) -
      haD (haHeight U) (S.core x) (mfderiv 𝓘(ℝ,Disk S.k) nativeModel S.core x (-x)) = 0
    change haD (haHeight U) (S.core x) (mfderiv 𝓘(ℝ,Disk S.k) nativeModel S.core x (-x)) = 0 at hh
    rw [hRh,hh]
    exact sub_self _
end Poincare4D.H1.Handle
