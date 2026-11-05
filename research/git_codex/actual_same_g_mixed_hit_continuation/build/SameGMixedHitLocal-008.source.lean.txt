import SameGMixedHitTarget
import SameGMixedHitChart
import ComplexTwoOpenInverseMain
import SameGMixedHitNative

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual SAME-G local branch, including source exhaustion for ALL small
parameters, cross-parameter physical injectivity and arbitrary caller rooms.
No projection inverse, perturbed branch, rank or framing success is an input. -/
def sameGMixedLocalBranchTarget : Prop :=
  ∀ (cap g : ℂ → X)
    (_hc : ContMDiff IPlane JFour ∞ cap) (_hg : ContMDiff IPlane JFour ∞ g)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (x y : ℂ) (_hx : x∈G.Omega) (_hy : g y=cap x)
    (_hi : JFour.IsInteriorPoint (cap x))
    (_D : DoublePointNormalForm cap g x y (cap x))
    (A0 B0 : Set ℂ) (_hA0 : IsOpen A0) (_hB0 : IsOpen B0)
    (_hx0 : x∈A0) (_hy0 : y∈B0)
    (N0 : Set X) (_hN0 : IsOpen N0) (_hqN0 : cap x∈N0)
    (caller : ℝ) (_hcaller : 0<caller),
    ∃ A B : Set ℂ,IsOpen A ∧ IsOpen B ∧ x∈A ∧ y∈B ∧
      A⊆A0∩G.Omega ∧ B⊆B0 ∧
      ∃ ε : ℝ,0<ε ∧ ε<min caller G.rho ∧
      ∃ a b : ℂ → ℂ,
        ContDiffOn ℝ ∞ a (ball (0:ℂ) ε) ∧
        ContDiffOn ℝ ∞ b (ball (0:ℂ) ε) ∧
        a 0=x ∧ b 0=y ∧
        (∀ v∈ball (0:ℂ) ε,a v∈A ∧ b v∈B ∧ G.H (a v,v)=g (b v)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,G.H (z,v)∈N0) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,∀ t∈B,
          G.H (z,v)=g t ↔ z=a v ∧ t=b v) ∧
        (∀ v∈ball (0:ℂ) ε,
          PlaneMixedSurjectiveOn (fun z=>G.H (z,v)) g (A ×ˢ B)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ w∈ball (0:ℂ) ε,∀ z∈A,∀ t∈A,
          G.H (z,v)=G.H (t,w) → z=t ∧ v=w)

#print axioms sameGMixedLocalBranchTarget
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualDoublePointNormalForm
open ActualComplexTwoOpenInverse
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def sameGNormalProjection (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (g : ℂ → X) (y t : ℂ) : ℂ := (c (g (y+t))).2

/-- The normal derivative is COMPUTED from the actual transition between the
old two-sheet normal form and the SAME-G inverse chart. The existing triangular
block theorem supplies its invertible real block; no favorable frame is chosen. -/
theorem same_g_normal_projection_data
    {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}
    (g : ℂ → X) (hg : ContMDiff IPlane JFour ∞ g)
    (G : CompatiblePlumbingData cap sourceDisk P) (x y : ℂ)
    (hy : g y=cap x) (D : DoublePointNormalForm cap g x y (cap x))
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hcs : cap x∈c.source) (_hcz : c (cap x)=0)
    (r : ℝ) (hr : 0<r)
    (hcoord : ∀ z∈ball (0:Ambient) r,
      (x+z.1,z.2)∈G.Omega ×ˢ ball (0:ℂ) G.rho ∧
      G.H (x+z.1,z.2)∈c.source ∧ c (G.H (x+z.1,z.2))=z ∧
      z∈c.target ∧ c.symm z=G.H (x+z.1,z.2)) :
    ∃ V : Set ℂ,IsOpen V ∧ (0:ℂ)∈V ∧
      V=(fun t : ℂ=>g (y+t)) ⁻¹' c.source ∧
      ContDiffOn ℝ ∞ (sameGNormalProjection c g y) V ∧
      (fderiv ℝ (sameGNormalProjection c g y) 0).IsInvertible := by
  let T:=D.chart.symm.trans c
  have hD0 : D.chart.symm (0:Ambient)=cap x := by
    change D.chart.symm ((0:ℂ),(0:ℂ))=cap x
    simpa only [add_zero] using D.left_inverse 0 (mem_ball_self D.radius_pos)
  have hDt : (0:Ambient)∈D.chart.target := by
    rw [←D.center_eq]
    exact D.chart.map_source D.center_mem
  have hT0 : (0:Ambient)∈T.source := by
    refine ⟨hDt,?_⟩
    change D.chart.symm (0:Ambient)∈c.source
    rw [hD0]
    exact hcs
  obtain ⟨M,hM⟩:=DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    T (by simp) hT0
  have hTs : ContDiffAt ℝ ∞ T (0:Ambient) :=
    (T.contMDiffOn.contMDiffAt (T.open_source.mem_nhds hT0)).contDiffAt
  have hMordinary : M.toContinuousLinearMap=fderiv ℝ T (0:Ambient) := by
    have hn : (show Ambient →L[ℝ] Ambient from mfderiv ICoord ICoord T 0)=
        fderiv ℝ T 0 := by rw [mfderiv_eq_fderiv];rfl
    exact hM.trans hn
  have hTd : HasFDerivAt T M.toContinuousLinearMap (0:Ambient) := by
    rw [hMordinary]
    exact (hTs.differentiableAt (by simp)).hasFDerivAt
  have haxis : (fun u : ℂ=>T (u,0)) =ᶠ[𝓝 (0:ℂ)] fun u=>(u,0) := by
    have hδ : 0<min r D.radius := lt_min hr D.radius_pos
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) hδ] with u hu
    have hur : u∈ball (0:ℂ) r := ball_subset_ball (min_le_left _ _) hu
    have huD : u∈ball (0:ℂ) D.radius := ball_subset_ball (min_le_right _ _) hu
    have hp : (u,(0:ℂ))∈ball (0:Ambient) r := by simpa using hur
    have hdata:=hcoord (u,0) hp
    change c (D.chart.symm (u,0))=(u,0)
    rw [D.left_inverse u huD,←G.zero (x+u) hdata.1.1]
    exact hdata.2.2.1
  let L : ℂ →L[ℝ] Ambient:=ContinuousLinearMap.inl ℝ ℂ ℂ
  have hL : HasFDerivAt (fun u : ℂ=>(u,(0:ℂ))) L 0 := L.hasFDerivAt
  have hTdL : HasFDerivAt T M.toContinuousLinearMap (L (0:ℂ)) := by
    exact hTd
  have hcomp0 := hTdL.comp (0:ℂ) (show HasFDerivAt L L (0:ℂ) from L.hasFDerivAt)
  have hcomp : HasFDerivAt (fun u : ℂ=>T (u,0)) (M.toContinuousLinearMap.comp L) 0 := by
    exact hcomp0
  have hsame : M.toContinuousLinearMap.comp L=L :=
    hcomp.unique (hL.congr_of_eventuallyEq haxis)
  have hfix (u : ℂ) : M (u,0)=(u,0) := by
    have ha:=congrArg (fun A : ℂ →L[ℝ] Ambient=>A u) hsame
    change M (u,0)=(u,0) at ha
    exact ha
  obtain ⟨B,hBM,hBA,hBB⟩:=triangular_of_axis_fixing M hfix
  let R : ℂ →L[ℝ] Ambient:=ContinuousLinearMap.inr ℝ ℂ ℂ
  let S : Ambient →L[ℝ] ℂ:=ContinuousLinearMap.snd ℝ ℂ ℂ
  have hR : HasFDerivAt (fun t : ℂ=>((0:ℂ),t)) R 0 := R.hasFDerivAt
  have hvd : HasFDerivAt (fun t : ℂ=>T (0,t)) (M.toContinuousLinearMap.comp R) 0 :=
    hTd.comp 0 hR
  have hsd : HasFDerivAt (fun t : ℂ=>(T (0,t)).2)
      (S.comp (M.toContinuousLinearMap.comp R)) 0 :=
    S.hasFDerivAt.comp 0 hvd
  have hblock : S.comp (M.toContinuousLinearMap.comp R)=B.B.toContinuousLinearMap := by
    ext t
    change (M (0,t)).2=B.B t
    exact (hBB t).symm
  rw [hblock] at hsd
  have hnormal : sameGNormalProjection c g y =ᶠ[𝓝 (0:ℂ)] fun t=>(T (0,t)).2 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) D.radius_pos] with t ht
    change (c (g (y+t))).2=(c (D.chart.symm (0,t))).2
    rw [D.right_inverse t ht]
  have hnormalD:=hsd.congr_of_eventuallyEq hnormal
  have hInv : (fderiv ℝ (sameGNormalProjection c g y) 0).IsInvertible := by
    rw [hnormalD.fderiv]
    exact ⟨B.B,rfl⟩
  let V : Set ℂ:=(fun t : ℂ=>g (y+t)) ⁻¹' c.source
  have hgy : ContMDiff IPlane JFour ∞ (fun t : ℂ=>g (y+t)) :=
    hg.comp (contDiff_const.add contDiff_id).contMDiff
  have hV : IsOpen V := c.open_source.preimage hgy.continuous
  have hV0 : (0:ℂ)∈V := by simpa only [V,mem_preimage,add_zero,hy] using hcs
  have hFs : ContDiffOn ℝ ∞ (sameGNormalProjection c g y) V := by
    have hcg : ContMDiffOn IPlane ICoord ∞ (fun t : ℂ=>c (g (y+t))) V :=
      c.contMDiffOn.comp hgy.contMDiffOn (fun _ ht=>ht)
    exact hcg.contDiffOn.snd
  exact ⟨V,hV,hV0,rfl,hFs,hInv⟩

#print axioms same_g_normal_projection_data
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualDoublePointNormalForm
open ActualComplexTwoOpenInverse CoreReembedding.WhitneyGeneralPosition ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def sameGCoordinateFacts {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (r : ℝ) : Prop :=
  ∀ z∈ball (0:Ambient) r,
    (x+z.1,z.2)∈G.Omega ×ˢ ball (0:ℂ) G.rho ∧
    G.H (x+z.1,z.2)∈c.source ∧ c (G.H (x+z.1,z.2))=z ∧
    z∈c.target ∧ c.symm z=G.H (x+z.1,z.2)

/-- Consume the actual Root chart and actual real-two inverse theorem on the
computed SAME normal projection, retaining the whole source of that inverse. -/
theorem same_g_projection_inverse
    {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}
    (g : ℂ → X) (hg : ContMDiff IPlane JFour ∞ g)
    (G : CompatiblePlumbingData cap sourceDisk P) (x y : ℂ)
    (hx : x∈G.Omega) (hy : g y=cap x) (hi : JFour.IsInteriorPoint (cap x))
    (D : DoublePointNormalForm cap g x y (cap x)) :
    ∃ c : PartialDiffeomorph JFour ICoord X Ambient ∞,
      cap x∈c.source ∧ c (cap x)=0 ∧
      ∃ r : ℝ,0<r ∧ r<G.rho ∧ sameGCoordinateFacts G x c r ∧
      ∃ J : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
        (0:ℂ)∈J.source ∧
        J.source⊆(fun t : ℂ=>g (y+t)) ⁻¹' c.source ∧
        (∀ t : ℂ,J t=sameGNormalProjection c g y t) ∧ J 0=0 := by
  obtain ⟨c,hcs,hcz,r,hr,hrr,hcoord⟩:=same_g_zero_inverse_chart G x hx hi
  obtain ⟨V,hV,hV0,hVeq,hFs,hInv⟩:=
    same_g_normal_projection_data g hg G x y hy D c hcs hcz r hr hcoord
  obtain ⟨J,hJ0,hJV,hJ⟩:=actual_complex_two_open_inverse
    (sameGNormalProjection c g y) V 0 hV hV0 hFs hInv
  refine ⟨c,hcs,hcz,r,hr,hrr,hcoord,J,hJ0,?_,hJ,?_⟩
  · simpa only [hVeq] using hJV
  · rw [hJ]
    change (c (g (y+0))).2=0
    rw [add_zero,hy,hcz]
    rfl

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The entire actual inverse source supplies invertible normal derivatives
at EVERY opposing source point in the chosen room, not only at its center. -/
theorem same_g_normal_derivative_surjective
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (g : ℂ → X) (y : ℂ)
    (J : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (hJ : ∀ u : ℂ,J u=sameGNormalProjection c g y u)
    (t : ℂ) (ht : t-y∈J.source) :
    Surjective (fderiv ℝ (fun z : ℂ=>(c (g z)).2) t) := by
  obtain ⟨L,hL⟩:=DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
    J (by simp) ht
  have hn : (show ℂ →L[ℝ] ℂ from mfderiv IPlane IPlane J (t-y))=
      fderiv ℝ J (t-y) := by rw [mfderiv_eq_fderiv];rfl
  have hLd : L.toContinuousLinearMap=fderiv ℝ J (t-y) := hL.trans hn
  have hJs : ContDiffAt ℝ ∞ J (t-y) :=
    (J.contMDiffOn.contMDiffAt (J.open_source.mem_nhds ht)).contDiffAt
  have hJd : HasFDerivAt J L.toContinuousLinearMap (t-y) := by
    rw [hLd]
    exact (hJs.differentiableAt (by simp)).hasFDerivAt
  have hFd : HasFDerivAt (sameGNormalProjection c g y) L.toContinuousLinearMap (t-y) := by
    rw [←funext hJ]
    exact hJd
  have hcomp:=hFd.comp t ((hasFDerivAt_id (𝕜:=ℝ) t).sub_const y)
  have hshift : HasFDerivAt (sameGNormalProjection c g y ∘ (fun z : ℂ=>z-y))
      L.toContinuousLinearMap t := by
    simpa only [ContinuousLinearMap.comp_id] using! hcomp
  have hfun : sameGNormalProjection c g y ∘ (fun z : ℂ=>z-y)=
      (fun z : ℂ=>(c (g z)).2) := by
    funext z
    change (c (g (y+(z-y)))).2=(c (g z)).2
    rw [show y+(z-y)=z by abel]
  rw [hfun] at hshift
  rw [hshift.fderiv]
  exact L.surjective

#print axioms same_g_projection_inverse
#print axioms same_g_normal_derivative_surjective
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualDoublePointNormalForm
open ActualComplexTwoOpenInverse CoreReembedding.WhitneyGeneralPosition ManifoldRelativeCompletion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap sourceDisk}

theorem same_g_coordinate_rectangle
    (G : CompatiblePlumbingData cap sourceDisk P) (x : ℂ)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞) (r : ℝ)
    (hcoord : sameGCoordinateFacts G x c r)
    (z v : ℂ) (hz : z-x∈ball (0:ℂ) r) (hv : v∈ball (0:ℂ) r) :
    (z,v)∈G.Omega ×ˢ ball (0:ℂ) G.rho ∧
    G.H (z,v)∈c.source ∧ c (G.H (z,v))=(z-x,v) ∧
    (z-x,v)∈c.target ∧ c.symm (z-x,v)=G.H (z,v) := by
  have hp : (z-x,v)∈ball (0:Ambient) r := by
    change max (dist (z-x) 0) (dist v 0)<r
    exact max_lt hz hv
  have hs:=hcoord (z-x,v) hp
  simpa only [show x+(z-x)=z by abel] using hs

theorem same_g_slice_smooth_on
    (G : CompatiblePlumbingData cap sourceDisk P) (v : ℂ)
    (hv : v∈ball (0:ℂ) G.rho) :
    ContMDiffOn IPlane JFour ∞ (fun z : ℂ=>G.H (z,v)) G.Omega := by
  have hgraph : ContMDiff IPlane (IPlane.prod IPlane) ∞ (fun z : ℂ=>(z,v)) :=
    contMDiff_id.prodMk contMDiff_const
  exact G.smooth.comp hgraph.contMDiffOn (fun _ hz=>⟨hz,hv⟩)

/-- Actual branch construction and full parameter/source exhaustion from the
already produced SAME coordinate chart and actual normal inverse. Caller source
and target rooms are retained. The additional inverse-source/rectangle bounds
are exactly those used to derive native transversality afterward. -/
theorem same_g_branch_from_inverse
    (g : ℂ → X) (hg : ContMDiff IPlane JFour ∞ g)
    (G : CompatiblePlumbingData cap sourceDisk P) (x y : ℂ)
    (hy : g y=cap x)
    (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (hcs : cap x∈c.source) (hcz : c (cap x)=0)
    (r : ℝ) (hr : 0<r) (_hrr : r<G.rho)
    (hcoord : sameGCoordinateFacts G x c r)
    (J : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞)
    (hJ0 : (0:ℂ)∈J.source)
    (hJsrc : J.source⊆(fun t : ℂ=>g (y+t)) ⁻¹' c.source)
    (hJ : ∀ t : ℂ,J t=sameGNormalProjection c g y t) (hJzero : J 0=0)
    (A0 B0 : Set ℂ) (hA0 : IsOpen A0) (hB0 : IsOpen B0)
    (hx0 : x∈A0) (hy0 : y∈B0)
    (N0 : Set X) (hN0 : IsOpen N0) (hqN0 : cap x∈N0)
    (caller : ℝ) (hcaller : 0<caller) :
    ∃ A B : Set ℂ,IsOpen A ∧ IsOpen B ∧ x∈A ∧ y∈B ∧
      A⊆A0∩G.Omega ∧ B⊆B0 ∧
      (∀ z∈A,z-x∈ball (0:ℂ) r) ∧
      (∀ t∈B,t-y∈J.source) ∧
      ∃ ε : ℝ,0<ε ∧ ε<min caller G.rho ∧ ε<r ∧
      ∃ a b : ℂ → ℂ,
        ContDiffOn ℝ ∞ a (ball (0:ℂ) ε) ∧
        ContDiffOn ℝ ∞ b (ball (0:ℂ) ε) ∧ a 0=x ∧ b 0=y ∧
        (∀ v∈ball (0:ℂ) ε,a v∈A ∧ b v∈B ∧ G.H (a v,v)=g (b v)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,G.H (z,v)∈N0) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,∀ t∈B,
          G.H (z,v)=g t ↔ z=a v ∧ t=b v) ∧
        (∀ v∈ball (0:ℂ) ε,∀ w∈ball (0:ℂ) ε,∀ z∈A,∀ t∈A,
          G.H (z,v)=G.H (t,w) → z=t ∧ v=w) := by
  have hxΩ : x∈G.Omega := by
    have hh:=hcoord 0 (mem_ball_self hr)
    have hhx:=hh.1.1
    change x+(0:ℂ)∈G.Omega at hhx
    simpa only [add_zero] using hhx
  have hct0 : (0:Ambient)∈c.target := hcz ▸ c.map_source hcs
  have hcInv0 : c.symm (0:Ambient)=cap x := by
    rw [←hcz]
    exact c.left_inv hcs
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' N0) :=
    c.symm.contMDiffOn.continuousOn.isOpen_inter_preimage c.open_target hN0
  have hW0 : (0:Ambient)∈c.target ∩ c.symm ⁻¹' N0 :=
    ⟨hct0,by rw [mem_preimage,hcInv0];exact hqN0⟩
  obtain ⟨rN,hrN,hballN⟩:=Metric.mem_nhds_iff.mp (hW.mem_nhds hW0)
  let rA:=min r rN/2
  have hrA : 0<rA := half_pos (lt_min hr hrN)
  have hrAr : rA<r := by dsimp [rA];have := min_le_left r rN;linarith
  have hrAN : rA<rN := by dsimp [rA];have := min_le_right r rN;linarith
  let A : Set ℂ:=A0 ∩ (G.Omega ∩ ball x rA)
  let B : Set ℂ:=B0 ∩ (fun t : ℂ=>t-y) ⁻¹' J.source
  have hA : IsOpen A := hA0.inter (G.open_Omega.inter isOpen_ball)
  have hB : IsOpen B := hB0.inter (J.open_source.preimage (continuous_id.sub continuous_const))
  have hxA : x∈A := ⟨hx0,hxΩ,mem_ball_self hrA⟩
  have hyB : y∈B := ⟨hy0,by simpa using hJ0⟩
  have hAnorm (z : ℂ) (hz : z∈A) : z-x∈ball (0:ℂ) rA := by
    simpa only [Metric.mem_ball,dist_eq_norm,sub_zero] using hz.2.2
  have hAr (z : ℂ) (hz : z∈A) : z-x∈ball (0:ℂ) r :=
    ball_subset_ball hrAr.le (hAnorm z hz)
  have hBt (t : ℂ) (ht : t∈B) : t-y∈J.source := ht.2
  have hJsym0 : J.symm (0:ℂ)=0 := by
    have hh:=J.left_inv hJ0
    change J.symm (J (0:ℂ))=0 at hh
    rw [hJzero] at hh
    exact hh
  let b : ℂ → ℂ:=fun v=>y+J.symm v
  let a : ℂ → ℂ:=fun v=>x+(c (g (b v))).1
  have hb0 : b 0=y := by
    change y+J.symm (0:ℂ)=y
    rw [hJsym0,add_zero]
  have ha0 : a 0=x := by simp [a,hb0,hy,hcz]
  have hJi : ContDiffOn ℝ ∞ J.symm J.target := J.symm.contMDiffOn.contDiffOn
  have hbS : ContDiffOn ℝ ∞ b J.target := contDiffOn_const.add hJi
  have hgy : ContMDiff IPlane JFour ∞ (fun u : ℂ=>g (y+u)) :=
    hg.comp (contDiff_const.add contDiff_id).contMDiff
  have hcg : ContDiffOn ℝ ∞ (fun u : ℂ=>c (g (y+u)))
      ((fun u : ℂ=>g (y+u)) ⁻¹' c.source) :=
    (c.contMDiffOn.comp hgy.contMDiffOn (fun _ hu=>hu)).contDiffOn
  have hcbS : ContDiffOn ℝ ∞ (fun v : ℂ=>c (g (b v))) J.target :=
    hcg.comp hJi (fun v hv=>hJsrc (J.map_target hv))
  have haS : ContDiffOn ℝ ∞ a J.target := contDiffOn_const.add hcbS.fst
  have hSA : IsOpen (J.target ∩ a ⁻¹' A) :=
    haS.continuousOn.isOpen_inter_preimage J.open_target hA
  have hSB : IsOpen (J.target ∩ b ⁻¹' B) :=
    hbS.continuousOn.isOpen_inter_preimage J.open_target hB
  have hJt0 : (0:ℂ)∈J.target := hJzero ▸ J.map_source hJ0
  have hS0 : (0:ℂ)∈(J.target ∩ a ⁻¹' A) ∩ (J.target ∩ b ⁻¹' B) :=
    ⟨⟨hJt0,by simpa only [mem_preimage,ha0] using hxA⟩,
      hJt0,by simpa only [mem_preimage,hb0] using hyB⟩
  obtain ⟨e0,he0,hballS⟩:=Metric.mem_nhds_iff.mp ((hSA.inter hSB).mem_nhds hS0)
  let bound:=min e0 (min caller (min G.rho rA))
  have hbound : 0<bound := lt_min he0 (lt_min hcaller (lt_min G.rho_pos hrA))
  let ε:=bound/2
  have hε : 0<ε := half_pos hbound
  have hεb : ε<bound := half_lt_self hbound
  have hε0 : ε<e0 := hεb.trans_le (min_le_left _ _)
  have hεcaller : ε<caller := hεb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hερho : ε<G.rho :=
    hεb.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεA : ε<rA :=
    hεb.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεr : ε<r := hεA.trans hrAr
  have hsmall (v : ℂ) (hv : v∈ball (0:ℂ) ε) :
      v∈J.target ∧ a v∈A ∧ b v∈B := by
    have hh:=hballS (ball_subset_ball hε0.le hv)
    exact ⟨hh.1.1,hh.1.2,hh.2.2⟩
  have hvR (v : ℂ) (hv : v∈ball (0:ℂ) ε) : v∈ball (0:ℂ) r :=
    ball_subset_ball hεr.le hv
  have hphys (v : ℂ) (hv : v∈ball (0:ℂ) ε) : G.H (a v,v)=g (b v) := by
    have hs:=hsmall v hv
    have hcG:=same_g_coordinate_rectangle G x c r hcoord (a v) v (hAr _ hs.2.1) (hvR v hv)
    have hgb : g (b v)∈c.source := hJsrc (J.map_target hs.1)
    have hnormal : (c (g (b v))).2=v := by
      change sameGNormalProjection c g y (J.symm v)=v
      rw [←hJ (J.symm v)]
      exact J.right_inv hs.1
    have hvalue : c (g (b v))=(a v-x,v) := by
      ext
      · change (c (g (b v))).1=x+(c (g (b v))).1-x
        abel
      · exact hnormal
    calc
      G.H (a v,v)=c.symm (c (G.H (a v,v))) := (c.left_inv hcG.2.1).symm
      _=c.symm (c (g (b v))) := congrArg c.symm (hcG.2.2.1.trans hvalue.symm)
      _=g (b v) := c.left_inv hgb
  refine ⟨A,B,hA,hB,hxA,hyB,(fun _ hz=>⟨hz.1,hz.2.1⟩),(fun _ ht=>ht.1),
    hAr,hBt,ε,hε,lt_min hεcaller hερho,hεr,a,b,
    haS.mono (fun v hv=>(hsmall v hv).1),hbS.mono (fun v hv=>(hsmall v hv).1),
    ha0,hb0,(fun v hv=>⟨(hsmall v hv).2.1,(hsmall v hv).2.2,hphys v hv⟩),?_,?_,?_⟩
  · intro v hv z hz
    have hzN : z-x∈ball (0:ℂ) rN := ball_subset_ball hrAN.le (hAnorm z hz)
    have hvN : v∈ball (0:ℂ) rN := ball_subset_ball (hεA.trans hrAN).le hv
    have hpN : (z-x,v)∈ball (0:Ambient) rN := by
      change max (dist (z-x) 0) (dist v 0)<rN
      exact max_lt hzN hvN
    have htarget:=hballN hpN
    have hcG:=same_g_coordinate_rectangle G x c r hcoord z v (hAr z hz) (hvR v hv)
    rw [←hcG.2.2.2.2]
    exact htarget.2
  · intro v hv z hz t ht
    constructor
    · intro heq
      have hcG:=same_g_coordinate_rectangle G x c r hcoord z v (hAr z hz) (hvR v hv)
      have hpair : (z-x,v)=c (g t) := hcG.2.2.1.symm.trans (congrArg c heq)
      have hnorm : J (t-y)=v := by
        rw [hJ]
        change (c (g (y+(t-y)))).2=v
        rw [show y+(t-y)=t by abel]
        exact (congrArg Prod.snd hpair).symm
      have hinv : J.symm v=t-y := by rw [←hnorm];exact J.left_inv (hBt t ht)
      have htval : t=b v := by
        change t=y+J.symm v
        rw [hinv]
        abel
      refine ⟨?_,htval⟩
      have hfst : z-x=(c (g t)).1 := congrArg Prod.fst hpair
      change z=x+(c (g (b v))).1
      rw [←htval,←hfst]
      abel
    · rintro ⟨rfl,rfl⟩
      exact hphys v hv
  · intro v hv w hw z hz t ht heq
    have hzG:=same_g_coordinate_rectangle G x c r hcoord z v (hAr z hz) (hvR v hv)
    have htG:=same_g_coordinate_rectangle G x c r hcoord t w (hAr t ht) (hvR w hw)
    have hp : (z-x,v)=(t-x,w) :=
      hzG.2.2.1.symm.trans ((congrArg c heq).trans htG.2.2.1)
    refine ⟨?_,congrArg Prod.snd hp⟩
    have hs : z-x=t-x := congrArg Prod.fst hp
    have hs':=congrArg (fun q : ℂ=>q+x) hs
    simpa only [sub_add_cancel] using hs'

#print axioms same_g_branch_from_inverse
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualDoublePointNormalForm
open ActualOriginalMixedTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The ORIGINAL local contract is supplied from the actual SAME-G chart,
the computed real-two inverse, actual caller rooms and the native chart bridge.
No successful branch or transverse perturbation is an original input. -/
theorem sameGMixedLocalBranchTarget_holds : sameGMixedLocalBranchTarget (X:=X) := by
  intro cap g hc hg P G x y hx hy hi D A0 B0 hA0 hB0 hx0 hy0 N0 hN0 hqN0 caller hcaller
  obtain ⟨c,hcs,hcz,r,hr,hrr,hcoord,J,hJ0,hJsrc,hJ,hJzero⟩:=
    same_g_projection_inverse g hg G x y hx hy hi D
  obtain ⟨A,B,hA,hB,hxA,hyB,hAsub,hBsub,hAr,hBt,ε,hε,hεbound,hεr,
    a,b,has,hbs,ha0,hb0,hbranch,hroom,hexhaust,hcross⟩:=
    same_g_branch_from_inverse g hg G x y hy c hcs hcz r hr hrr hcoord J
      hJ0 hJsrc hJ hJzero A0 B0 hA0 hB0 hx0 hy0 N0 hN0 hqN0 caller hcaller
  refine ⟨A,B,hA,hB,hxA,hyB,hAsub,hBsub,ε,hε,hεbound,a,b,has,hbs,
    ha0,hb0,hbranch,hroom,hexhaust,?_,hcross⟩
  intro v hv
  have hvρ : v∈ball (0:ℂ) G.rho :=
    ball_subset_ball (le_of_lt (lt_of_lt_of_le hεbound (min_le_right _ _))) hv
  have hvR : v∈ball (0:ℂ) r := ball_subset_ball hεr.le hv
  have hds : ContMDiffOn IPlane JFour ∞ (fun z : ℂ=>G.H (z,v)) A :=
    (same_g_slice_smooth_on G v hvρ).mono (fun _ hz=>(hAsub hz).2)
  have hdc : MapsTo (fun z : ℂ=>G.H (z,v)) A c.source :=
    fun z hz=>(same_g_coordinate_rectangle G x c r hcoord z v (hAr z hz) hvR).2.1
  have hgc : MapsTo g B c.source := by
    intro t ht
    have hh:=hJsrc (hBt t ht)
    change g (y+(t-y))∈c.source at hh
    simpa only [show y+(t-y)=t by abel] using hh
  have haxis : ∀ z∈A,c (G.H (z,v))=(z-x,v) :=
    fun z hz=>(same_g_coordinate_rectangle G x c r hcoord z v (hAr z hz) hvR).2.2.1
  have hnormal : ∀ t∈B,Surjective (fderiv ℝ (fun u : ℂ=>(c (g u)).2) t) :=
    fun t ht=>same_g_normal_derivative_surjective c g y J hJ t (hBt t ht)
  exact plane_mixed_surjective_of_native_chart (fun z : ℂ=>G.H (z,v)) g c A B hA hB
    hds hg.contMDiffOn hdc hgc x v haxis hnormal

theorem actual_same_g_mixed_local_branch : sameGMixedLocalBranchTarget (X:=X) :=
  sameGMixedLocalBranchTarget_holds

#print axioms sameGMixedLocalBranchTarget_holds
#print axioms actual_same_g_mixed_local_branch
end Poincare4D.ActualSameGMixedHitContinuation

namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualDoublePointNormalForm ActualOriginalMixedTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

theorem actual_same_g_mixed_local_branch_literal :
∀ (cap g : ℂ → X)
    (_hc : ContMDiff IPlane JFour ∞ cap) (_hg : ContMDiff IPlane JFour ∞ g)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (x y : ℂ) (_hx : x∈G.Omega) (_hy : g y=cap x)
    (_hi : JFour.IsInteriorPoint (cap x))
    (_D : DoublePointNormalForm cap g x y (cap x))
    (A0 B0 : Set ℂ) (_hA0 : IsOpen A0) (_hB0 : IsOpen B0)
    (_hx0 : x∈A0) (_hy0 : y∈B0)
    (N0 : Set X) (_hN0 : IsOpen N0) (_hqN0 : cap x∈N0)
    (caller : ℝ) (_hcaller : 0<caller),
    ∃ A B : Set ℂ,IsOpen A ∧ IsOpen B ∧ x∈A ∧ y∈B ∧
      A⊆A0∩G.Omega ∧ B⊆B0 ∧
      ∃ ε : ℝ,0<ε ∧ ε<min caller G.rho ∧
      ∃ a b : ℂ → ℂ,
        ContDiffOn ℝ ∞ a (ball (0:ℂ) ε) ∧
        ContDiffOn ℝ ∞ b (ball (0:ℂ) ε) ∧
        a 0=x ∧ b 0=y ∧
        (∀ v∈ball (0:ℂ) ε,a v∈A ∧ b v∈B ∧ G.H (a v,v)=g (b v)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,G.H (z,v)∈N0) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,∀ t∈B,
          G.H (z,v)=g t ↔ z=a v ∧ t=b v) ∧
        (∀ v∈ball (0:ℂ) ε,
          PlaneMixedSurjectiveOn (fun z=>G.H (z,v)) g (A ×ˢ B)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ w∈ball (0:ℂ) ε,∀ z∈A,∀ t∈A,
          G.H (z,v)=G.H (t,w) → z=t ∧ v=w) := actual_same_g_mixed_local_branch

#print axioms actual_same_g_mixed_local_branch_literal
end Poincare4D.ActualSameGMixedHitContinuation
