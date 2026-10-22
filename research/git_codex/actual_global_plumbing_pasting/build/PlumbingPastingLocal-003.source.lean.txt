import PlumbingPastingCoordinateRoom
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Concrete supported branch paste. Coordinates and uniform invertible
zero-section jets are OUTPUTS, computed from the original free H and chart. -/
structure SupportedBranchPiece (F : FreeImmersion d S) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X)) (room_radius : ℝ) where
  radius : ℝ
  radius_pos : 0<radius
  radius_bound : radius≤room_radius
  g : Ambient → Ambient
  H : Ambient → X
  coordinate_smooth : ContDiffOn ℝ ∞ g (openPolydisk radius)
  coordinate_target : MapsTo g (openPolydisk radius) c.target
  coordinate_axis : ∀ u∈ball (0:ℂ) radius, g (u,0)=(u,0)
  coordinate_rank : ∀ u∈ball (0:ℂ) radius, (fderiv ℝ g (u,0)).IsInvertible
  smooth : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H
    ((fun p : Ambient=>(x+p.1,p.2)) ⁻¹' (F.Omega ×ˢ ball (0:ℂ) F.rho))
  inside : EqOn H (c.symm ∘ g) (openPolydisk radius)
  outside : EqOn H (fun p : Ambient=>F.H (x+p.1,p.2)) (closedPolydisk (radius/2))ᶜ
  zero : ∀ u, x+u∈F.Omega → H (u,0)=d (x+u)
  plateau : ∀ p∈openPolydisk (radius/4), H p=c.symm (B.change.Lambda p)

/-- ACTUAL chart-supported branch construction with normal support outside
the final normal core. Source cutoff is independent of the normal variable;
the auxiliary normal cutoff is identically one throughout the inner core. -/
theorem actual_supported_branch_piece (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (B : BranchJet F.H d x (c.symm : Ambient → X))
    (r : ℝ) (hr : 0<r)
    (hm : ∀ u∈ball (0:ℂ) r, d (x+u)∈c.source)
    (ha : ∀ u∈ball (0:ℂ) r, c (d (x+u))=(u,0))
    (hinv : ∀ u∈ball (0:ℂ) r, c.symm (u,0)=d (x+u))
    (R : ℝ) (hR : 0<R) (hRt : closedPolydisk R⊆c.target) :
    Nonempty (SupportedBranchPiece F x c B r) := by
  have h0 : (0:ℂ)∈ball 0 r := mem_ball_self hr
  have hs : d x∈c.source := by simpa only [add_zero] using hm 0 h0
  have haxis : c (d x)=(0,0) := by simpa only [add_zero] using ha 0 h0
  let f : Ambient → Ambient := fun p=>c (F.H (x+p.1,p.2))
  obtain ⟨a,ha0,hasub,hasource,hasmooth⟩ := actual_joint_coordinate_room F x hx c hs
  have hf0 : f 0=0 := by
    change c (F.H (x+0,0))=(0,0)
    rw [add_zero,F.zero x hx,haxis]
  have hfcont : ContinuousAt f 0 :=
    (actual_coordinate_smooth_at_axis F x 0 c
      (by simpa only [add_zero] using hx) (by simpa only [add_zero] using hs)).continuousAt
  obtain ⟨b,hb0,hb⟩ := continuous_polydisk_mixing_room f B.change.Lambda R hR
    hfcont B.change.Lambda.continuous.continuousAt hf0 B.change.Lambda.map_zero
  obtain ⟨e,he0,he⟩ := actual_branch_uniform_convex_room F x hx c B hs haxis
  let δ : ℝ := min a (min b (min e r))
  have hδ : 0<δ := lt_min ha0 (lt_min hb0 (lt_min he0 hr))
  have hδa : δ≤a := min_le_left _ _
  have hδb : δ≤b := (min_le_right _ _).trans (min_le_left _ _)
  have hδe : δ≤e := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδr : δ≤r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hpoly {q t : ℝ} (hqt : q≤t) : openPolydisk q⊆openPolydisk t :=
    fun _ hp=>⟨ball_subset_ball hqt hp.1,ball_subset_ball hqt hp.2⟩
  let α := sourceOnlyBump (0:ℂ) δ hδ
  let coeff : Ambient → ℝ := fun p=>α p.1*α p.2
  have hcoeff : ContDiff ℝ ∞ coeff := (α.contDiff.comp contDiff_fst).mul (α.contDiff.comp contDiff_snd)
  have hbounds : ∀ p, coeff p∈Icc (0:ℝ) 1 := by
    intro p
    exact ⟨mul_nonneg α.nonneg α.nonneg,
      (mul_le_mul α.le_one α.le_one α.nonneg (by norm_num)).trans (by norm_num)⟩
  let G : Ambient → Ambient := fun p=>f p+coeff p • (B.change.Lambda p-f p)
  have hG : ContDiffOn ℝ ∞ G (openPolydisk δ) :=
    (hasmooth.mono (hpoly hδa)).add
      (hcoeff.contDiffOn.smul (B.change.Lambda.contDiff.contDiffOn.sub (hasmooth.mono (hpoly hδa))))
  have hGt : MapsTo G (openPolydisk δ) c.target := by
    intro p hp
    exact hRt (openPolydisk_subset_closed R (hb p (hpoly hδb hp) (coeff p) (hbounds p)))
  have hGaxis : ∀ u∈ball (0:ℂ) δ, G (u,0)=(u,0) := by
    intro u hu
    have hp : (u,0)∈openPolydisk a := hpoly hδa ⟨hu,mem_ball_self hδ⟩
    have huΩ := (hasub hp).1
    change f (u,0)+coeff (u,0) • (B.change.Lambda (u,0)-f (u,0))=(u,0)
    have hfaxis : f (u,0)=(u,0) := by
      change c (F.H (x+u,0))=(u,0)
      rw [F.zero (x+u) huΩ]
      exact ha u (ball_subset_ball hδr hu)
    rw [hfaxis,triangular_axis,sub_self,smul_zero,add_zero]
  have hGrank : ∀ u∈ball (0:ℂ) δ, (fderiv ℝ G (u,0)).IsInvertible := by
    intro u hu
    have hp : (u,0)∈openPolydisk δ := ⟨hu,mem_ball_self hδ⟩
    have hf := ((hasmooth.mono (hpoly hδa)).contDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
    have hval : f (u,0)=B.change.Lambda (u,0) := by
      change c (F.H (x+u,0))=B.change.Lambda (u,0)
      rw [F.zero (x+u) (hasub (hpoly hδa hp)).1,ha u (ball_subset_ball hδr hu),triangular_axis]
    have hjet := interpolate_common_value_jet f B.change.Lambda coeff (u,0)
      (fderiv ℝ f (u,0)) B.change.Lambda.toContinuousLinearMap hf.hasFDerivAt
      B.change.Lambda.hasFDerivAt (hcoeff.differentiable (by simp)).differentiableAt hval
    have hfd : fderiv ℝ G (u,0)=
      (1-coeff (u,0)) • fderiv ℝ f (u,0)+coeff (u,0) • B.change.Lambda.toContinuousLinearMap := hjet.fderiv
    rw [hfd]
    exact he (u,0) (hpoly hδe hp) (coeff (u,0)) (hbounds (u,0))
  let shift : Ambient → Ambient := fun p=>(x+p.1,p.2)
  let V := shift ⁻¹' (F.Omega ×ˢ ball (0:ℂ) F.rho)
  let U := openPolydisk δ
  let K := closedPolydisk (δ/2)
  have hshift : ContMDiff (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ shift :=
    (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
  have hV : IsOpen V := (F.open_Omega.prod isOpen_ball).preimage hshift.continuous
  have hUV : U⊆V := fun _ hp=>hasub (hpoly hδa hp)
  have hKU : K⊆U := fun _ hp=>
    ⟨lt_of_le_of_lt hp.1 (half_lt_self hδ),lt_of_le_of_lt hp.2 (half_lt_self hδ)⟩
  have hsource : MapsTo (F.H ∘ shift) U c.source := fun _ hp=>hasource (hpoly hδa hp)
  have hmatch : EqOn G (c ∘ (F.H ∘ shift)) (U \ K) := by
    intro p hp
    have hzero : coeff p=0 := by
      by_cases h1 : p.1∈closedBall (0:ℂ) (δ/2)
      · have h2 : p.2∉closedBall (0:ℂ) (δ/2) := fun h2=>hp.2 ⟨h1,h2⟩
        have hz : α p.2=0 := α.zero_of_le_dist (le_of_lt (not_le.mp h2))
        exact mul_eq_zero.mpr (Or.inr hz)
      · have hz : α p.1=0 := α.zero_of_le_dist (le_of_lt (not_le.mp h1))
        exact mul_eq_zero.mpr (Or.inl hz)
    change f p+coeff p • (B.change.Lambda p-f p)=f p
    rw [hzero,zero_smul,add_zero]
  have hfV : ContMDiffOn (IPlane.prod IPlane) JFour ∞ (F.H ∘ shift) V :=
    F.smooth.comp hshift.contMDiffOn (fun _ hp=>hp)
  obtain ⟨hsm,hin,hout,houtK,hgin,hgout⟩ :=
    NativeChartSupportedPasting.nativeChartSupportedPastingTarget_holds
      Ambient (ModelProd ℂ ℂ) (IPlane.prod IPlane) Ambient X c (F.H ∘ shift) G V U K
      hV (isOpen_ball.prod isOpen_ball) hUV (isClosed_closedBall.prod isClosed_closedBall) hKU
      hfV (normed_smooth_on_to_product G U hG) hsource hGt hmatch
  let H := NativeChartSupportedPasting.chartSupportedPatch c (F.H ∘ shift) G U
  refine ⟨{
    radius := δ
    radius_pos := hδ
    radius_bound := hδr
    g := G
    H := H
    coordinate_smooth := hG
    coordinate_target := hGt
    coordinate_axis := hGaxis
    coordinate_rank := hGrank
    smooth := hsm
    inside := hin
    outside := houtK
    zero := ?_
    plateau := ?_
  }⟩
  · intro u hu
    by_cases hp : (u,0)∈U
    · exact (hin hp).trans ((congrArg c.symm (hGaxis u hp.1)).trans
        (hinv u (ball_subset_ball hδr hp.1)))
    · exact (hout hp).trans (F.zero (x+u) hu)
  · intro p hp
    have hpU : p∈U := hpoly (by linarith : δ/4≤δ) hp
    have h1 : α p.1=1 := α.one_of_mem_closedBall (ball_subset_closedBall hp.1)
    have h2 : α p.2=1 := α.one_of_mem_closedBall (ball_subset_closedBall hp.2)
    have hGlocal : G p=B.change.Lambda p := by
      change f p+(α p.1*α p.2) • (B.change.Lambda p-f p)=B.change.Lambda p
      rw [h1,h2,one_mul,one_smul]
      abel
    exact (hin hpU).trans (congrArg c.symm hGlocal)

end Poincare4D.ActualGlobalPlumbingPasting
