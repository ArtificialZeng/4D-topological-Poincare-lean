import HalfspaceFamilyTransport
import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.ProperCappedTangentTransport
open DifferentialGeometry.Analysis.ODE

/-- The ENTIRE zero-level cylinder of the original family in the halfspace. -/
def zeroCylinder (F : State→ℝ) : Set State :=
  {p | 0≤p.1 ∧ F p=0 ∧ p.2.2∈Icc (0:ℝ) 1}

/-- Only the changing part of the zero cylinder must be compact. Constant
regions may have noncompact zero levels. -/
def activeZeroCylinder (F : State→ℝ) : Set State :=
  zeroCylinder F ∩ tsupport (timeCoefficient F)

private theorem scalar_zero_persistence (f : ℝ→ℝ) (hf : Differentiable ℝ f)
    (N : Set ℝ) (hN : IsOpen N)
    (hD : ∀t∈N,deriv f t=0)
    (hzero : ∀t∈Icc (0:ℝ) 1,f t=0→t∈N) :
    ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f s=0 ↔ f t=0 := by
  let Z : Set unitInterval := {t | f t=0}
  have hZ : IsClopen Z := by
    constructor
    · exact isClosed_eq (hf.continuous.comp continuous_subtype_val) continuous_const
    · have heq : Z = Subtype.val ⁻¹' (N ∩ f ⁻¹' {0}) := by
        ext t
        exact ⟨fun h=>⟨hzero t t.property h,h⟩,fun h=>h.2⟩
      rw [heq]
      exact (hN.isOpen_inter_preimage_of_deriv_eq_zero hf.differentiableOn
        (fun t ht=>hD t ht) {0}).preimage continuous_subtype_val
  intro s hs t ht
  constructor <;> intro hz
  · have hu := hZ.eq_univ ⟨⟨s,hs⟩,hz⟩
    exact (Set.eq_univ_iff_forall.mp hu) ⟨t,ht⟩
  · have hu := hZ.eq_univ ⟨⟨t,ht⟩,hz⟩
    exact (Set.eq_univ_iff_forall.mp hu) ⟨s,hs⟩

private theorem scalar_sign_persistence {f : ℝ→ℝ} (hf : Continuous f)
    (hz : ∀s∈Icc (0:ℝ) 1,∀t∈Icc (0:ℝ) 1,f s=0 ↔ f t=0) :
    f 0≤0 ↔ f 1≤0 := by
  have h01 : f 0=0 ↔ f 1=0 := hz 0 (by norm_num) 1 (by norm_num)
  by_cases h0 : f 0=0
  · rw [h0,h01.mp h0]
  have hn : ∀t∈Icc (0:ℝ) 1,f t≠0 := fun t ht h=>h0 ((hz 0 (by norm_num) t ht).mpr h)
  constructor
  · intro ha
    by_contra hb
    have ha' : f 0<0 := lt_of_le_of_ne ha h0
    have hb' : 0<f 1 := lt_of_not_ge hb
    have hm : (0:ℝ)∈uIcc (f 0) (f 1) := by
      simp only [mem_uIcc]
      exact Or.inl ⟨ha'.le,hb'.le⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=f) (a:=0) (b:=1) hf.continuousOn hm
    exact hn t (by simpa [uIcc] using ht) he
  · intro hb
    by_contra ha
    have hb' : f 1<0 := lt_of_le_of_ne hb (hn 1 (by norm_num))
    have ha' : 0<f 0 := lt_of_not_ge ha
    have hm : (0:ℝ)∈uIcc (f 1) (f 0) := by
      simp only [mem_uIcc]
      exact Or.inl ⟨hb'.le,ha'.le⟩
    obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (f:=f) (a:=1) (b:=0) hf.continuousOn hm
    exact hn t (by simpa [uIcc] using ht) he

private theorem flow_spatially_fixed {V : State→Space} (hV : ContDiff ℝ ∞ V)
    {Φ : ℝ→State→State} (hΦ0 : ∀p,Φ 0 p=p)
    (hc : ∀p,IsIntegralCurve (fun t=>Φ t p) (fun _=>suspension V))
    (x : Space) (hx : x∉spacePart '' tsupport V) (s t : ℝ) :
    spacePart (Φ t (atTime x s))=x := by
  let γ : ℝ→State := fun u=>atTime x (s+u)
  have hz (u : ℝ) : V (γ u)=0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    exact hx ⟨γ u,h,rfl⟩
  have hγ (u : ℝ) : HasDerivAt γ (suspension V (γ u)) u := by
    have hd := (hasDerivAt_const u x.1).prodMk
      ((hasDerivAt_const u x.2).prodMk ((hasDerivAt_const u s).add (hasDerivAt_id u)))
    rw [suspension,hz]
    simpa only [γ,atTime,Pi.add_apply,id_eq,Prod.fst_zero,Prod.snd_zero,zero_add] using hd
  have hs : ContDiff ℝ 1 (suspension V) :=
    (hV.fst.prodMk (hV.snd.prodMk contDiff_const)).of_le (by simp)
  have hsm : ContMDiff 𝓘(ℝ,State) (𝓘(ℝ,State).prod 𝓘(ℝ,State)) 1
      (fun p : State=>(⟨p,suspension V p⟩ : TangentBundle 𝓘(ℝ,State) State)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr hs
  have hfirst : IsMIntegralCurve (I:=𝓘(ℝ,State))
      (fun u=>Φ u (atTime x s)) (suspension V) :=
    fun u=>(hc (atTime x s) u).hasFDerivAt.hasMFDerivAt
  have hsecond : IsMIntegralCurve (I:=𝓘(ℝ,State)) γ (suspension V) :=
    fun u=>(hγ u).hasFDerivAt.hasMFDerivAt
  have he := integralCurve_eq_of_agree_zero (suspension V) hsm hfirst hsecond
    (by simp only [hΦ0,γ,add_zero])
  exact congrArg spacePart (congrFun he t)

/-- A true transport of BOTH entire original halfspace sublevel sets. No vector
field, flow, or transport certificate is assumed. Compactness and regularity
refer to the changing part of the original zero-level cylinder, including
its boundary. The two transported sets are the ENTIRE original sublevels. -/
theorem exists_halfspace_level_transport (F : State→ℝ) (hF : ContDiff ℝ ∞ F)
    (hK : IsCompact (activeZeroCylinder F)) (O : Set State) (hO : IsOpen O)
    (hKO : activeZeroCylinder F⊆O)
    (hinterior : ∀p∈activeZeroCylinder F,0<p.1→spaceD F p≠0)
    (hboundary : ∀p∈activeZeroCylinder F,p.1=0→boundaryD F p≠0) :
    ∃H : Space≃ₜSpace,
      ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H.symm ∧
      (∀x,0≤(H x).1 ↔ 0≤x.1) ∧ (∀x,(H x).1=0 ↔ x.1=0) ∧
      (∀x,0≤x.1→(F (atTime (H x) 1)=0 ↔ F (atTime x 0)=0)) ∧
      (∀x,0≤x.1→(F (atTime (H x) 1)≤0 ↔ F (atTime x 0)≤0)) ∧
      ∃C : Set Space, IsCompact C ∧ C⊆spacePart '' O ∧
        (∀x∉C,H x=x ∧ H.symm x=x) ∧
        tsupport (fun x=>H x-x)⊆C ∧ tsupport (fun x=>H.symm x-x)⊆C := by
  obtain ⟨V,Φ,N,hV,hVc,hVO,hΦ,hΦ0,hadd,hcurve,htime,hplane,hhalf,hN,hKN,hstationary,hcancel⟩ :=
    exists_halfspace_family_flow F hF (activeZeroCylinder F) O hK hO hKO
      (fun p hp=>hp.1.1) hinterior hboundary
  let A : Space→State := fun x=>Φ 1 (atTime x 0)
  let B : Space→State := fun x=>Φ (-1) (atTime x 1)
  have hA : ContDiff ℝ ∞ A := hΦ.comp (contDiff_const.prodMk
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hB : ContDiff ℝ ∞ B := hΦ.comp (contDiff_const.prodMk
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hAt (x : Space) : atTime (spacePart (A x)) 1=A x := by
    have ht := htime (atTime x 0) 1
    dsimp [atTime] at ht
    ext <;> simp_all [atTime,spacePart,A]
  have hBt (x : Space) : atTime (spacePart (B x)) 0=B x := by
    have ht := htime (atTime x 1) (-1)
    dsimp [atTime] at ht
    ext <;> simp_all [atTime,spacePart,B]
  let H : Space≃ₜSpace :=
    { toFun:=fun x=>spacePart (A x)
      invFun:=fun x=>spacePart (B x)
      left_inv:=by
        intro x
        change spacePart (Φ (-1) (atTime (spacePart (A x)) 1))=x
        rw [hAt,←hadd]
        simp [hΦ0,spacePart,atTime]
      right_inv:=by
        intro x
        change spacePart (Φ 1 (atTime (spacePart (B x)) 0))=x
        rw [hBt,←hadd]
        simp [hΦ0,spacePart,atTime]
      continuous_toFun:=(hA.fst.prodMk hA.snd.fst).continuous
      continuous_invFun:=(hB.fst.prodMk hB.snd.fst).continuous }
  have hvalue (x : Space) (hx : 0≤x.1) :
      (F (atTime (H x) 1)=0 ↔ F (atTime x 0)=0) ∧
      (F (atTime (H x) 1)≤0 ↔ F (atTime x 0)≤0) := by
    let γ : ℝ→State := fun t=>Φ t (atTime x 0)
    let f : ℝ→ℝ := fun t=>F (γ t)
    have hγ : ContDiff ℝ ∞ γ := hΦ.comp (contDiff_id.prodMk contDiff_const)
    have hf : Differentiable ℝ f := (hF.comp hγ).differentiable (by simp)
    have hγd (t : ℝ) : HasDerivAt γ (suspension V (γ t)) t := hcurve (atTime x 0) t
    have hD (t : ℝ) (ht : t∈γ ⁻¹' N) : deriv f t=0 := by
      exact ((hF.differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγd t)).deriv.trans (hcancel _ ht)
    have hzero (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (hz : f t=0) : t∈γ ⁻¹' N := by
      by_cases ha : γ t∈tsupport (timeCoefficient F)
      · apply hKN
        refine ⟨⟨(hhalf (atTime x 0) t).mpr hx,hz,?_⟩,ha⟩
        change (Φ t (atTime x 0)).2.2∈Icc (0:ℝ) 1
        rw [htime]
        simpa [atTime] using ht
      · exact hstationary ha
    have hp := scalar_zero_persistence f hf (γ ⁻¹' N) (hN.preimage hγ.continuous) hD hzero
    have he0 : f 0=F (atTime x 0) := by simp [f,γ,hΦ0]
    have he1 : f 1=F (atTime (H x) 1) := by
      change F (A x)=F (atTime (spacePart (A x)) 1)
      rw [hAt]
    exact ⟨he1 ▸ he0 ▸ (hp 0 (by norm_num) 1 (by norm_num)).symm,
      he1 ▸ he0 ▸ (scalar_sign_persistence hf.continuous hp).symm⟩
  let C : Set Space := spacePart '' tsupport V
  have hC : IsCompact C := hVc.image (continuous_fst.prodMk continuous_snd.fst)
  have hfixed (x : Space) (hx : x∉C) : H x=x ∧ H.symm x=x :=
    ⟨flow_spatially_fixed hV hΦ0 hcurve x hx 0 1,
     flow_spatially_fixed hV hΦ0 hcurve x hx 1 (-1)⟩
  have hsupp (e : Space→Space) (he : ∀x∉C,e x=x) : tsupport (fun x=>e x-x)⊆C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hn
    exact hx (sub_eq_zero.mpr (he x hn))
  exact ⟨H,hA.fst.prodMk hA.snd.fst,hB.fst.prodMk hB.snd.fst,
    fun x=>hhalf (atTime x 0) 1,fun x=>hplane (atTime x 0) 1,
    fun x hx=>(hvalue x hx).1,fun x hx=>(hvalue x hx).2,
    C,hC,Set.image_mono hVO,hfixed,
    hsupp H (fun x hx=>(hfixed x hx).1),hsupp H.symm (fun x hx=>(hfixed x hx).2)⟩
end Poincare4D.ProperCappedTangentTransport
