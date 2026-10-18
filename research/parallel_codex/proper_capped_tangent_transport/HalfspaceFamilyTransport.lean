import TangentFamilyField
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import DifferentialGeometry.Analysis.ODE.InvariantHyperplane
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.ProperCappedTangentTransport
open DifferentialGeometry.Analysis.ODE

def spacePart (p : State) : Space := (p.1,p.2.1)
def atTime (x : Space) (s : ℝ) : State := (x.1,(x.2,s))
def suspension (V : State→Space) (p : State) : State := ((V p).1,((V p).2,1))

private theorem smooth_suspension {V : State→Space} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (suspension V) := hV.fst.prodMk (hV.snd.prodMk contDiff_const)
private theorem suspension_support {V : State→Space} (hV : IsCompact (tsupport V)) :
    HasCompactSupport (fun p=>suspension V p-(0,((0:Horizontal),1))) := by
  apply hV.of_isClosed_subset (isClosed_tsupport _)
  apply closure_mono
  intro p hp
  by_contra hn
  exact hp (by simp [suspension,notMem_support.mp hn])

private theorem curve_derivative {v : State→State} {γ : ℝ→State}
    (hγ : IsMIntegralCurve (I:=𝓘(ℝ,State)) γ v) :
    IsIntegralCurve γ (fun _=>v) := by
  intro t
  have h : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t))) t :=
    hasMFDerivAt_iff_hasFDerivAt.mp (hγ t)
  simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] using h.hasDerivAt

private theorem suspension_time {V : State→Space} {γ : ℝ→State}
    (hγ : IsIntegralCurve γ (fun _=>suspension V)) (t : ℝ) :
    (γ t).2.2=(γ 0).2.2+t := by
  have hd (s : ℝ) : HasDerivAt (fun t=>(γ t).2.2) 1 s := (hγ s).snd.snd
  have he : ∀s,deriv (fun t=>(γ t).2.2-t) s=0 := by
    intro s
    have hh := ((hd s).sub (hasDerivAt_id s)).deriv
    convert hh using 1 <;> try norm_num
    apply congrArg (fun k : ℝ → ℝ => deriv k s)
    funext u
    rfl
  have hc := is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt.sub differentiableAt_id) he t 0
  dsimp at hc
  linarith

private theorem full_derivative (F : State→ℝ) (p : State) (v : Space) :
    fderiv ℝ F p (v.1,(v.2,1))=spaceD F p v+timeCoefficient F p := by
  have h : (v.1,(v.2,1))=spaceIncl v+(0,((0:Horizontal),1)) := by ext <;> simp [spaceIncl]
  rw [h,map_add]
  rfl

/-- Actual complete ambient flow produced from the original family. It fixes
the boundary hyperplane setwise, preserves both halfspaces, translates the
family parameter EXACTLY, and cancels dF on an open neighborhood of K. -/
theorem exists_halfspace_family_flow (F : State→ℝ) (hF : ContDiff ℝ ∞ F)
    (K O : Set State) (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O)
    (hhalf : ∀p∈K,0≤p.1)
    (hinterior : ∀p∈K,0<p.1 → spaceD F p≠0)
    (hboundary : ∀p∈K,p.1=0 → boundaryD F p≠0) :
    ∃(V : State→Space) (Φ : ℝ→State→State) (N : Set State),
      ContDiff ℝ ∞ V ∧ IsCompact (tsupport V) ∧ tsupport V⊆O ∧
      ContDiff ℝ ∞ (fun p : ℝ×State=>Φ p.1 p.2) ∧
      (∀p,Φ 0 p=p) ∧ (∀s t p,Φ (s+t) p=Φ t (Φ s p)) ∧
      (∀p,IsIntegralCurve (fun t=>Φ t p) (fun _=>suspension V)) ∧
      (∀p t,(Φ t p).2.2=p.2.2+t) ∧
      (∀p t,(Φ t p).1=0 ↔ p.1=0) ∧
      (∀p t,0≤(Φ t p).1 ↔ 0≤p.1) ∧
      IsOpen N ∧ K⊆N ∧ (tsupport (timeCoefficient F))ᶜ⊆N ∧
      (∀p∈N,fderiv ℝ F p (suspension V p)=0) := by
  obtain ⟨V,hV,hVc,hVO,hVt,hVzero,_,N,hN,hKN,hcancel⟩ :=
    exists_compact_tangent_correction F hF K O hK hO hKO hhalf hinterior hboundary
  let v : State→State := suspension V
  have hv : ContDiff ℝ ∞ v := smooth_suspension hV
  have hvmd : ContMDiff 𝓘(ℝ,State) (𝓘(ℝ,State).prod 𝓘(ℝ,State)) ∞
      (fun p : State=>(⟨p,v p⟩ : TangentBundle 𝓘(ℝ,State) State)) := by
    exact contMDiff_vectorSpace_iff_contDiff.mpr hv
  let hc := exists_globalIntegralCurve_of_hasCompactSupport_sub_const v
    (hv.of_le (by simp)) (0,((0:Horizontal),1)) (suspension_support hVc)
  let Φ : ℝ→State→State := fun t p=>curveAt v hc p t
  have hΦ : ContDiff ℝ ∞ (fun p : ℝ×State=>Φ p.1 p.2) :=
    by
    have hh := contMDiff_curveAt v hvmd hc
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hh
    exact hh.contDiff
  have hcurve (p : State) : IsIntegralCurve (fun t=>Φ t p) (fun _=>v) :=
    curve_derivative (curveAt_integralCurve v hc p)
  have hzero (p : State) : Φ 0 p=p := curveAt_zero v hc p
  have hinvSmooth : ContDiff ℝ 1 (fun p : ℝ×State=>v p.2) :=
    (hv.comp contDiff_snd).of_le (by simp)
  have htan : ∀(_t : ℝ) (y : Horizontal × ℝ),(v (0,y)).1=0 :=
    fun _ y=>hVt y.2 y.1
  let N' := N ∪ (tsupport (timeCoefficient F))ᶜ
  refine ⟨V,Φ,N',hV,hVc,hVO,hΦ,hzero,?_,hcurve,?_,?_,?_,
    hN.union (isClosed_tsupport _).isOpen_compl,fun _ hp=>Or.inl (hKN hp),
    fun _ hp=>Or.inr hp,?_⟩
  · intro s t p
    exact curveAt_add v (hvmd.of_le (by simp)) hc p s t
  · intro p t
    simpa [hzero p] using suspension_time (hcurve p) t
  · intro p t
    simpa only [hzero p] using (hcurve p).fst_eq_zero_iff_of_tangent hinvSmooth htan t 0
  · intro p t
    simpa only [hzero p] using (hcurve p).fst_nonneg_iff_of_tangent hinvSmooth htan t 0
  · intro p hp
    change fderiv ℝ F p ((V p).1,((V p).2,1))=0
    rw [full_derivative]
    rcases hp with hp|hp
    · exact hcancel p hp
    · have hz : timeCoefficient F p=0 := image_eq_zero_of_notMem_tsupport hp
      rw [hVzero p hz,hz,map_zero,add_zero]
end Poincare4D.ProperCappedTangentTransport
