import WholeManifoldArc
import DifferentialGeometry.Geometry.Exponential.FiniteMetric.DerivativeAtZero

/-! The actual exponential-map germ along a compact arc in a possibly
noncompact ambient manifold. Only the open local flow domain is used; no
complete metric or complete geodesic flow is assumed. The old frozen compact
construction is imported only for its already proved frame and linear lemmas. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Bundle Manifold Set Filter Function Metric Topology
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization
open DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def localArcExponential (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (V : Fin 3 → ∀ t,TangentSpace I (γ t)) (p : ArcParameters) : M :=
  g.expMap (arcTangentLift γ V p)

@[simp] theorem localArcExponential_axis (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (V : Fin 3 → ∀ t,TangentSpace I (γ t)) (t : ℝ) :
    localArcExponential g γ V (t,0)=γ t := by
  change g.expMap (⟨γ t,∑ i,(0 : Fin 3 → ℝ) i • V i t⟩ : TangentBundle I M)=γ t
  simp only [Pi.zero_apply,zero_smul,Finset.sum_const_zero]
  exact g.expMap_zero (r:=(⊤:ℕ∞)) (by simp) (γ t)

theorem contMDiffAt_localArcExponential_axis (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t,TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i,ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t∈J) :
    ContMDiffAt ArcModel I ∞ (localArcExponential g γ V) (t,0) := by
  have hL := (contMDiffOn_arcTangentLift hγ V hJ hV (t,0) ⟨ht,mem_univ _⟩).contMDiffAt
    ((hJ.prod isOpen_univ).mem_nhds ⟨ht,mem_univ _⟩)
  have hz : arcTangentLift γ V (t,0)∈g.expDomain := by
    change (⟨γ t,∑ i,(0 : Fin 3 → ℝ) i • V i t⟩ : TangentBundle I M)∈g.expDomain
    simpa only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] using g.zero_mem_expDomain (γ t)
  exact ((g.contMDiffOn_expMap (r:=(⊤:ℕ∞)) (by simp)).contMDiffAt
    ((g.isOpen_expDomain (r:=(⊤:ℕ∞)) (by simp)).mem_nhds hz)).comp (t,0) hL

theorem mfderiv_localArcExponential_axis (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t,TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i,ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t∈J) (v : ArcParameters) :
    mfderiv ArcModel I (localArcExponential g γ V) (t,0) v =
      v.1 • arcVelocity (I:=I) γ t+∑ i,v.2 i • V i t := by
  have hf := (contMDiffAt_localArcExponential_axis g hγ V hJ hV t ht).mdifferentiableAt (by simp)
  rw [mfderiv_prod_eq_add_apply hf]
  dsimp only [Prod.fst,Prod.snd]
  have hbase : (fun z : ℝ => localArcExponential g γ V (z,0))=γ :=
    funext (localArcExponential_axis g γ V)
  erw [hbase]
  have hreal : mfderiv 𝓘(ℝ,ℝ) I γ t v.1=v.1 • arcVelocity (I:=I) γ t := by
    have hh := (mfderiv 𝓘(ℝ,ℝ) I γ t).map_smul v.1 (show TangentSpace 𝓘(ℝ,ℝ) t from (1:ℝ))
    change mfderiv 𝓘(ℝ,ℝ) I γ t (v.1*(1:ℝ))=v.1 • arcVelocity (I:=I) γ t at hh
    simpa only [mul_one] using hh
  erw [hreal]
  congr 1
  let K := normalLinear γ V t
  let e : E → M := fun a => g.expMap (⟨γ t,a⟩ : TangentBundle I M)
  have hn : (fun z : Fin 3 → ℝ => localArcExponential g γ V (t,z))=e ∘ K := by
    funext z
    rw [Function.comp_apply,normalLinear_apply]
    rfl
  have hKs : ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E) ∞ K := K.contDiff.contMDiff
  have hKd : MDifferentiableAt 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,E) K 0 :=
    hKs.mdifferentiable (by simp) 0
  have he := g.hasMFDerivAt_expMap_zero (r:=(⊤:ℕ∞)) (by simp) (γ t)
  have hed : MDifferentiableAt 𝓘(ℝ,E) I e (K 0) := by
    rw [map_zero]
    exact he.mdifferentiableAt
  rw [hn,mfderiv_comp (I':=𝓘(ℝ,E)) _ hed hKd,map_zero]
  rw [he.mfderiv,mfderiv_eq_fderiv,K.fderiv]
  exact normalLinear_apply γ V t v.2

 theorem isLocalDiffeomorphAt_localArcExponential_axis
    (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (V : Fin 3 → ∀ t, TangentSpace I (γ t)) {J : Set ℝ} (hJ : IsOpen J)
    (hV : ∀ i, ContMDiffOn 𝓘(ℝ,ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (V i t) : TangentBundle I M)) J)
    (t : ℝ) (ht : t ∈ J)
    (hLI : LinearIndependent ℝ (Fin.cons (arcVelocity (I := I) γ t) (fun i => V i t))) :
    IsLocalDiffeomorphAt ArcModel I ∞ (localArcExponential g γ V) (t,0) := by
  let D : ArcParameters →L[ℝ] E := mfderiv ArcModel I (localArcExponential g γ V) (t,0)
  have hzero (p : ArcParameters) (hp : D p = 0) : p = 0 := by
    have hd := mfderiv_localArcExponential_axis g hγ V hJ hV t ht p
    have hc : ∑ i : Fin 4, (Fin.cons p.1 p.2 : Fin 4 → ℝ) i •
        (Fin.cons (arcVelocity (I := I) γ t) (fun j => V j t) :
          Fin 4 → TangentSpace I (γ t)) i = 0 := by
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      exact hd.symm.trans hp
    have hcoeff : (Fin.cons p.1 p.2 : Fin 4 → ℝ) = 0 :=
      hLI.fintypeLinearCombination_injective (by
        simpa only [Fintype.linearCombination_apply,Pi.zero_apply,zero_smul,Finset.sum_const_zero] using hc)
    apply Prod.ext
    · exact congrFun hcoeff 0
    · funext i
      exact congrFun hcoeff i.succ
  have hDi : Function.Injective D := by
    intro p q hpq
    exact sub_eq_zero.mp (hzero (p-q) (by rw [map_sub,hpq,sub_self]))
  have hDs : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [ArcParameters,Module.finrank_prod,hdim])).mp hDi
  let C : ArcParameters ≃L[ℝ] E :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hDi,hDs⟩).toContinuousLinearEquiv
  let U := (J ×ˢ (univ : Set (Fin 3 → ℝ))) ∩ arcTangentLift γ V ⁻¹' g.expDomain
  have hL := contMDiffOn_arcTangentLift hγ V hJ hV
  have hU : IsOpen U := hL.continuousOn.isOpen_inter_preimage
    (hJ.prod isOpen_univ) (g.isOpen_expDomain (r:=(⊤:ℕ∞)) (by simp))
  have hpU : (t,0)∈U := by
    refine ⟨⟨ht,mem_univ _⟩,?_⟩
    change (⟨γ t,∑ i,(0 : Fin 3 → ℝ) i • V i t⟩ : TangentBundle I M)∈g.expDomain
    simpa only [Pi.zero_apply,zero_smul,Finset.sum_const_zero] using g.zero_mem_expDomain (γ t)
  have hUs : ContMDiffOn ArcModel I ∞ (localArcExponential g γ V) U :=
    (g.contMDiffOn_expMap (r:=(⊤:ℕ∞)) (by simp)).comp (hL.mono inter_subset_left) (fun _ hp => hp.2)
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    hU hpU hUs ⟨C,rfl⟩

/-- The entire compact arc lies in one actual ambient chart, together with
a uniform closed three-dimensional normal box. No chart or frame is input. -/
theorem exists_whole_local_manifold_arc_chart
    (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t ∈ Icc (0:ℝ) 1, Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ D : PartialDiffeomorph ArcModel I ArcParameters M ∞,
      ∃ δ : ℝ, 0 < δ ∧
      (∀ t : ℝ, D (t,0) = γ t) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ a : Fin 3 → ℝ, ‖a‖ ≤ δ → (t,a) ∈ D.source) := by
  obtain ⟨ε,hε,V,hV,hLI⟩ := exists_manifold_arc_normal_frame hdim g γ hγ hreg
  let F := localArcExponential g γ V
  let axis : ℝ → ArcParameters := fun t => (t,0)
  let K : Set ArcParameters := axis '' Icc (0:ℝ) 1
  have haxis : Continuous axis := continuous_id.prodMk continuous_const
  have hK : IsCompact K := isCompact_Icc.image haxis
  have hne : K.Nonempty := ⟨(0,0),0,by norm_num,rfl⟩
  have hcc : Icc (0:ℝ) 1 ⊆ Ioo (-ε) (1+ε) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hlocal : IsLocalDiffeomorphOn ArcModel I ∞ F K := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact isLocalDiffeomorphAt_localArcExponential_axis hdim g hγ V isOpen_Ioo hV t (hcc ht) (hLI t ht)
  have hKi : InjOn F K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    have heq : γ t = γ s := by simpa only [F,axis,localArcExponential_axis] using he
    exact congrArg axis (hinj ht hs heq)
  obtain ⟨D,hKD,hD⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hlocal hK hne hKi
  obtain ⟨δ,hδ,hbox⟩ := hK.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,δ,hδ,?_,?_⟩
  · intro t
    rw [hD]
    exact localArcExponential_axis g γ V t
  · intro t ht a ha
    apply hbox
    apply mem_cthickening_of_dist_le (t,a) (axis t) δ K ⟨t,ht,rfl⟩
    simpa [axis,dist_eq_norm,Prod.norm_def] using ha


end Poincare4D.ManifoldArcRealization
