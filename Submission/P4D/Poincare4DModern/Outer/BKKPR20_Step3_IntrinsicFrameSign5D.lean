import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PartnerOrientation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The intrinsic oriented sign of a nonsingular annular framing is constant
over the whole sphere and closed normal disk. Hemisphere transitions are
handled by the existing *oriented* transverse-sign invariance, rather than
assuming that the piecewise coordinate choice is continuous at the equator. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold RealInnerProductSpace

private def frameSplitCLE : Euc4 ≃L[ℝ] Euc 2 × Euc 2 :=
  ({ toFun := euc4ToEuc2Prod
     invFun := euc2ProdToEuc4
     left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
     right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
     map_add' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
     map_smul' := fun _ _ => Prod.ext
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl)
       (PiLp.ext fun i => match i with | 0 => rfl | 1 => rfl) } :
    Euc4 ≃ₗ[ℝ] Euc 2 × Euc 2).toContinuousLinearEquiv

private lemma step3_frame_split_fderiv {f : Euc4→Euc4} (u v : Euc 2)
    (hf : DifferentiableAt ℝ f (euc2ProdToEuc4 (u,v))) :
    transverseDiffMap (rfl : 2+2=4)
      (fun a => f (euc2ProdToEuc4 (a,v))) (fun b => f (euc2ProdToEuc4 (u,b))) u v =
      fderiv ℝ f (euc2ProdToEuc4 (u,v)) := by
  let D := fderiv ℝ f (euc2ProdToEuc4 (u,v))
  have ha : HasFDerivAt (fun a : Euc 2=>euc2ProdToEuc4 (a,v))
      (inlEuc (rfl:2+2=4)) u := by
    refine (frameSplitCLE.symm.hasFDerivAt.comp u
      ((hasFDerivAt_id u).prodMk (hasFDerivAt_const v u))).congr_fderiv ?_
    ext z i;fin_cases i <;> rfl
  have hb : HasFDerivAt (fun b : Euc 2=>euc2ProdToEuc4 (u,b))
      (inrEuc (rfl:2+2=4)) v := by
    refine (frameSplitCLE.symm.hasFDerivAt.comp v
      ((hasFDerivAt_const u v).prodMk (hasFDerivAt_id v))).congr_fderiv ?_
    ext z i;fin_cases i <;> rfl
  unfold transverseDiffMap
  have hd₁ : fderiv ℝ (fun a=>f (euc2ProdToEuc4 (a,v))) u =
      D.comp (inlEuc (rfl:2+2=4)) := (hf.hasFDerivAt.comp u ha).fderiv
  have hd₂ : fderiv ℝ (fun b=>f (euc2ProdToEuc4 (u,b))) v =
      D.comp (inrEuc (rfl:2+2=4)) := (hf.hasFDerivAt.comp v hb).fderiv
  rw [hd₁,hd₂]
  apply ContinuousLinearMap.ext
  intro z
  change D (inlEuc (rfl:2+2=4) (projLeft (rfl:2+2=4) z)) +
    D (inrEuc (rfl:2+2=4) (projRight (rfl:2+2=4) z)) = D z
  rw [← map_add]
  congr 1
  let E := prodEucEquiv (rfl:2+2=4)
  change E ((E.symm z).1,0) + E (0,(E.symm z).2) = z
  rw [← map_add]
  simpa using E.apply_symm_apply z

section Intrinsic
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Chart-invariant determinant sign of a smooth map in dimension four.
Includes the zero value on singular points. -/
def step3MapFrameSign (orient : SmoothOrientation4D M) (F : Euc4→M) (z : Euc4) : ℤ :=
  let p := F z
  let e := chartAt Euc4 p
  let d := LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap
  orient.chartSign e p * (if 0<d then 1 else if d<0 then -1 else 0)

theorem step3MapFrameSign_eq_transverse
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) (u v : Euc 2) :
    step3MapFrameSign orient F (euc2ProdToEuc4 (u,v)) =
      manifoldTransverseSign4D orient (fun a => F (euc2ProdToEuc4 (a,v)))
        (fun b => F (euc2ProdToEuc4 (u,b))) u v := by
  let z := euc2ProdToEuc4 (u,v)
  let e := chartAt Euc4 (F z)
  have he := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℝ,Euc4)) (n:=∞) (F z)
  have hd : DifferentiableAt ℝ (e ∘ F) z := (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ _))).comp z hF.contMDiffAt)).differentiableAt (by simp)
  unfold step3MapFrameSign manifoldTransverseSign4D transverseSign
  dsimp only
  rw [show (↑e ∘ fun a : Euc 2 => F (euc2ProdToEuc4 (a,v))) =
      (fun a : Euc 2 => (e ∘ F) (euc2ProdToEuc4 (a,v))) from rfl,
    show (↑e ∘ fun b : Euc 2 => F (euc2ProdToEuc4 (u,b))) =
      (fun b : Euc 2 => (e ∘ F) (euc2ProdToEuc4 (u,b))) from rfl,
    step3_frame_split_fderiv u v hd]

/-- Any maximal-atlas chart may be used, with the identical intrinsic sign. -/
theorem step3MapFrameSign_eq_chart
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) (z : Euc4)
    {e : OpenPartialHomeomorph M Euc4}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ M) (hp : F z∈e.source) :
    step3MapFrameSign orient F z = orient.chartSign e (F z) *
      (if 0<LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap then 1
       else if LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap<0 then -1 else 0) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := frameSplitCLE.symm.surjective z
  let z := euc2ProdToEuc4 (u,v)
  change step3MapFrameSign orient F z=_
  rw [step3MapFrameSign_eq_transverse orient hF u v]
  let α : Euc 2→M := fun a=>F (euc2ProdToEuc4 (a,v))
  let β : Euc 2→M := fun b=>F (euc2ProdToEuc4 (u,b))
  have hα : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ α :=
    hF.comp (frameSplitCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hβ : ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ β :=
    hF.comp (frameSplitCLE.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  have hEq : α u=β v := rfl
  have hd : DifferentiableAt ℝ (e ∘ F) z := (contMDiffAt_iff_contDiffAt.mp
    (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt
      (e.open_source.mem_nhds hp)).comp z hF.contMDiffAt)).differentiableAt (by simp)
  rw [manifoldTransverseSign4D_eq_of_chart orient hα.contMDiffAt hβ.contMDiffAt hEq he hp]
  unfold transverseSign
  dsimp only [α,β]
  rw [show (↑e ∘ fun a : Euc 2 => F (euc2ProdToEuc4 (a,v))) =
      (fun a : Euc 2 => (e ∘ F) (euc2ProdToEuc4 (a,v))) from rfl,
    show (↑e ∘ fun b : Euc 2 => F (euc2ProdToEuc4 (u,b))) =
      (fun b : Euc 2 => (e ∘ F) (euc2ProdToEuc4 (u,b))) from rfl,
    step3_frame_split_fderiv u v hd]
  rfl

lemma step3MapFrameSign_ne_zero_iff
    (orient : SmoothOrientation4D M) (F : Euc4→M) (z : Euc4) :
    step3MapFrameSign orient F z ≠ 0 ↔ Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
  let e := chartAt Euc4 (F z)
  let d := LinearMap.det (fderiv ℝ (e ∘ F) z).toLinearMap
  have hc := orient.chartSign_eq_pm_one e
    (IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℝ,Euc4)) (n:=∞) (F z)) (F z) (mem_chart_source _ _)
  have hcl : orient.chartSign e (F z)≠0 := by rcases hc with h|h <;> simp [h]
  change orient.chartSign e (F z)*(if 0<d then 1 else if d<0 then -1 else 0)≠0 ↔ _
  have hiff : Function.Bijective (fderiv ℝ (e ∘ F) z) ↔ d≠0 := by
    unfold d
    rw [det_ne_zero_iff_injective]
    exact ⟨fun h=>h.1,fun h=>⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩⟩
  rw [hiff]
  rcases lt_trichotomy d 0 with hn|hz|hp
  · simp [hn,hn.ne,not_lt_of_ge hn.le,hcl]
  · simp [hz]
  · simp [hp,hp.ne',hcl]

theorem step3MapFrameSign_continuousAt
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F) {z : Euc4}
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) :
    ContinuousAt (step3MapFrameSign orient F) z := by
  let e := chartAt Euc4 (F z)
  have he := IsManifold.chart_mem_maximalAtlas (I:=𝓘(ℝ,Euc4)) (n:=∞) (F z)
  have hp : F z∈e.source := mem_chart_source _ _
  let U : Set Euc4 := F ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage hF.continuous
  have hz : z∈U := hp
  have heF : ContDiffOn ℝ ∞ (e ∘ F) U := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas he).comp hF.contMDiffOn (fun _ h=>h))
  let d : Euc4→ℝ := fun x=>LinearMap.det (fderiv ℝ (e ∘ F) x).toLinearMap
  have hd_cont : ContinuousAt d z := (ContinuousLinearMap.continuous_det.comp_continuousOn
    (heF.continuousOn_fderiv_of_isOpen hU (by simp))).continuousAt (hU.mem_nhds hz)
  have hd_ne : d z≠0 := (det_ne_zero_iff_injective _).mpr hreg.1
  have hcs : ∀ᶠ y in 𝓝 z, orient.chartSign e (F y)=orient.chartSign e (F z) :=
    hF.continuous.continuousAt.eventually (orient.chartSign_locallyConstant e he (F z) hp)
  have hsign : ∀ᶠ y in 𝓝 z, (if 0<d y then (1:ℤ) else if d y<0 then -1 else 0)=
      (if 0<d z then 1 else if d z<0 then -1 else 0) := by
    rcases lt_or_gt_of_ne hd_ne with hn|hpos
    · filter_upwards [hd_cont.eventually (Iio_mem_nhds hn)] with y hy
      simp [hy,hn,not_lt_of_ge hy.le,not_lt_of_ge hn.le]
    · filter_upwards [hd_cont.eventually (Ioi_mem_nhds hpos)] with y hy
      simp [hy,hpos]
  have hev : step3MapFrameSign orient F=ᶠ[𝓝 z] (fun _=>step3MapFrameSign orient F z) := by
    filter_upwards [hU.mem_nhds hz,hcs,hsign] with y hy hyc hys
    rw [step3MapFrameSign_eq_chart orient hF y he hy,step3MapFrameSign_eq_chart orient hF z he hp]
    exact congrArg₂ (·*·) hyc hys
  exact continuousAt_const.congr hev.symm

theorem step3MapFrameSign_const
    (orient : SmoothOrientation4D M) {F : Euc4→M}
    (hF : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F)
    {S : Set Euc4} (hS : IsPreconnected S)
    (hreg : ∀ z∈S, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {x y : Euc4} (hx : x∈S) (hy : y∈S) :
    step3MapFrameSign orient F x=step3MapFrameSign orient F y :=
  hS.constant (fun z hz=>(step3MapFrameSign_continuousAt orient hF (hreg z hz)).continuousWithinAt) hx hy

/-- Intrinsic sign computed from annular sphere frame using its selected positive
stereographic coordinates. -/
def step3AnnularFrameSign (orient : SmoothOrientation4D M) {K : Set M}
    (G : AnnularCInfFramedSphere M K) (w : SphereS2) (v : ClosedD2) : ℤ :=
  step3MapFrameSign orient (annularSphereLocalFramedMap4D G w)
    (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))

lemma step3AnnularFrameSign_eq_det
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (w : SphereS2) (v : ClosedD2)
    (hreg : Function.Bijective (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
      (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) :
    step3AnnularFrameSign orient G w v = orient.chartSign (chartAt Euc4 (G.framing (w,v))) (G.framing (w,v)) *
      (if 0<step3FrameDet G w v then 1 else -1) := by
  have hp : annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))=G.framing (w,v) := by
    dsimp only [annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord];exact G.extMap_eq w v
  have hd : step3FrameDet G w v≠0 := (det_ne_zero_iff_injective _).mpr hreg.1
  unfold step3AnnularFrameSign step3MapFrameSign
  dsimp only
  rw [hp]
  change _*(if 0<step3FrameDet G w v then 1 else if step3FrameDet G w v<0 then -1 else 0)=_
  rcases lt_or_gt_of_ne hd with hn|hpos
  · simp [hn,not_lt_of_ge hn.le]
  · simp [hpos]

private lemma step3AnnularFrameSign_zero_param
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    {b w : SphereS2} {u : Euc 2} (hu : sphereLocalParam4D b u=w.1) :
    step3MapFrameSign orient (annularSphereLocalFramedMap4D G b) (euc2ProdToEuc4 (u,0)) =
      step3AnnularFrameSign orient G w ⟨0,mem_closedBall_self zero_le_one⟩ := by
  rw [step3MapFrameSign_eq_transverse orient (contMDiff_annularSphereLocalFramedMap4D G b)]
  unfold step3AnnularFrameSign
  rw [step3MapFrameSign_eq_transverse orient (contMDiff_annularSphereLocalFramedMap4D G w)]
  let N : Euc 2→M := fun v=>G.extMap (w.1,v)
  have hA (a : SphereS2) : (fun x : Euc 2=>annularSphereLocalFramedMap4D G a (euc2ProdToEuc4 (x,0))) =
      annularSphereLocalCoreMap4D G a := by
    funext x
    dsimp only [annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4];rfl
  have hN (a : SphereS2) (t : Euc 2) (ht : sphereLocalParam4D a t=w.1) :
      (fun v : Euc 2=>annularSphereLocalFramedMap4D G a (euc2ProdToEuc4 (t,v)))=N := by
    funext v
    dsimp only [annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,ht]
  change manifoldTransverseSign4D orient
      (fun x : Euc 2=>annularSphereLocalFramedMap4D G b (euc2ProdToEuc4 (x,0)))
      (fun v : Euc 2=>annularSphereLocalFramedMap4D G b (euc2ProdToEuc4 (u,v))) u 0 =
    manifoldTransverseSign4D orient
      (fun x : Euc 2=>annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (x,0)))
      (fun v : Euc 2=>annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w,v)))
      (sphereLocalCoord4D w) 0
  rw [hA,hA,hN b u hu,hN w _ (sphereLocalParam4D_apply_coord w)]
  have hEqb : annularSphereLocalCoreMap4D G b u=N 0 := by
    change G.extMap (sphereLocalParam4D b u,0)=G.extMap (w.1,0);rw [hu]
  have hEqw : annularSphereLocalCoreMap4D G w (sphereLocalCoord4D w)=N 0 := by
    change G.extMap (sphereLocalParam4D w (sphereLocalCoord4D w),0)=G.extMap (w.1,0)
    rw [sphereLocalParam4D_apply_coord]
  rw [← manifoldTransverseSign4D_swap_s3b orient hEqb,← manifoldTransverseSign4D_swap_s3b orient hEqw]
  exact manifoldTransverseSign4D_annular_invariant_right orient G hu

/-- The full intrinsic orientation sign of any regular connected annular
framing is identical at every sphere and every closed normal disk parameter. -/
theorem step3AnnularFrameSign_const
    (orient : SmoothOrientation4D M) {K : Set M} (G : AnnularCInfFramedSphere M K)
    (hreg : ∀ (w : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (w,v)) ∘ annularSphereLocalFramedMap4D G w)
        (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))))
    (w w' : SphereS2) (v v' : ClosedD2) :
    step3AnnularFrameSign orient G w v=step3AnnularFrameSign orient G w' v' := by
  let z₀ : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hval (w : SphereS2) (v : ClosedD2) :
      annularSphereLocalFramedMap4D G w (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1))=G.framing (w,v) := by
    dsimp only [annularSphereLocalFramedMap4D,annularLocalFramedMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_apply_coord];exact G.extMap_eq w v
  have hnz (w : SphereS2) (v : ClosedD2) : step3AnnularFrameSign orient G w v≠0 := by
    unfold step3AnnularFrameSign
    apply (step3MapFrameSign_ne_zero_iff orient _ _).mpr
    rw [hval]
    exact hreg w v
  -- First keep the sphere parameter fixed and traverse the closed normal disk.
  have hnormal (x : SphereS2) (n : ClosedD2) :
      step3AnnularFrameSign orient G x n=step3AnnularFrameSign orient G x z₀ := by
    let f : Euc 2→Euc4 := fun n=>euc2ProdToEuc4 (sphereLocalCoord4D x,n)
    let S := f '' Metric.closedBall (0:Euc 2) 1
    have hS : IsPreconnected S := (convex_closedBall (0:Euc 2) 1).isPreconnected.image f
      (continuous_euc2ProdToEuc4.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hSreg (z : Euc4) (hz : z∈S) :
        Function.Bijective (fderiv ℝ (chartAt Euc4 (annularSphereLocalFramedMap4D G x z) ∘ annularSphereLocalFramedMap4D G x) z) := by
      obtain ⟨n,hn,rfl⟩ := hz
      let nv : ClosedD2 := ⟨n,hn⟩
      change Function.Bijective (fderiv ℝ (chartAt Euc4 (annularSphereLocalFramedMap4D G x (euc2ProdToEuc4 (sphereLocalCoord4D x,nv.1))) ∘ annularSphereLocalFramedMap4D G x) _)
      rw [hval]
      exact hreg x nv
    exact step3MapFrameSign_const orient (contMDiff_annularSphereLocalFramedMap4D G x)
      hS hSreg ⟨n.1,n.2,rfl⟩ ⟨z₀.1,z₀.2,rfl⟩
  -- At normal zero, every stereographic parameter plane is regular,
  -- by oriented hemisphere invariance, including the opposite hemisphere.
  have hsphere (x : SphereS2) (u u' : Euc 2) :
      step3MapFrameSign orient (annularSphereLocalFramedMap4D G x) (euc2ProdToEuc4 (u,0)) =
      step3MapFrameSign orient (annularSphereLocalFramedMap4D G x) (euc2ProdToEuc4 (u',0)) := by
    let f : Euc 2→Euc4 := fun a=>euc2ProdToEuc4 (a,0)
    let S := Set.range f
    have hS : IsPreconnected S := isPreconnected_range
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
    have hSreg (z : Euc4) (hz : z∈S) :
        Function.Bijective (fderiv ℝ (chartAt Euc4 (annularSphereLocalFramedMap4D G x z) ∘ annularSphereLocalFramedMap4D G x) z) := by
      obtain ⟨a,rfl⟩ := hz
      let y : SphereS2 := ⟨sphereLocalParam4D x a,sphereLocalParam4D_mem_sphere x a⟩
      apply (step3MapFrameSign_ne_zero_iff orient _ _).mp
      rw [step3AnnularFrameSign_zero_param orient G (show sphereLocalParam4D x a=y.1 from rfl)]
      exact hnz y z₀
    exact step3MapFrameSign_const orient (contMDiff_annularSphereLocalFramedMap4D G x)
      hS hSreg ⟨u,rfl⟩ ⟨u',rfl⟩
  -- Both positive hemisphere charts pass through the same equator point.
  let a : Euc 2 := WithLp.toLp 2 ![(1:ℝ),0]
  let y : SphereS2 := ⟨sphereLocalParam4D northPoleS2 a,sphereLocalParam4D_mem_sphere northPoleS2 a⟩
  have heq (x : SphereS2) : sphereLocalParam4D x a=y.1 := by
    by_cases hx : 0≤x.1 2 <;> ext i <;> fin_cases i <;>
      norm_num [sphereLocalParam4D,hx,y,a,northPoleS2,sphereS2HemispherePlus,sphereS2HemisphereMinusOriented,
        sphereS2HemisphereMinus,stereoDenom]
  have hall (x : SphereS2) :
      step3AnnularFrameSign orient G x z₀=step3AnnularFrameSign orient G y z₀ := by
    change step3MapFrameSign orient (annularSphereLocalFramedMap4D G x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x,0))=_
    rw [hsphere x (sphereLocalCoord4D x) a,step3AnnularFrameSign_zero_param orient G (heq x)]
  exact (hnormal w v).trans ((hall w).trans ((hall w').symm.trans (hnormal w' v').symm))

end Intrinsic

#print axioms step3MapFrameSign_eq_chart
#print axioms step3MapFrameSign_const
#print axioms step3AnnularFrameSign_const
end Poincare4DModern.Outer
