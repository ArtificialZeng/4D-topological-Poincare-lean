import WholeMatchedArc

/-! Genuine source normalization of a regular embedded arc ending
transversely on a parametrized boundary arc. The complete boundary parameter
is retained up to one explicitly constructed nonzero real scaling. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold

def sourceEndpoint (α γ : ℝ → Plane) (c : ℝ) (z : Plane) : Plane :=
  α z.re+γ (c*z.im)-γ 0

def sourceEndpointDerivative (α : ℝ → Plane) (n : Plane) (t : ℝ) : Plane →L[ℝ] Plane :=
  Complex.reCLM.smulRight (deriv α t)+Complex.imCLM.smulRight n

theorem contDiff_sourceEndpoint {α γ : ℝ → Plane}
    (hα : ContDiff ℝ ∞ α) (hγ : ContDiff ℝ ∞ γ) (c : ℝ) :
    ContDiff ℝ ∞ (sourceEndpoint α γ c) :=
  ((hα.comp Complex.reCLM.contDiff).add
    (hγ.comp (contDiff_const.mul Complex.imCLM.contDiff))).sub contDiff_const

theorem sourceEndpoint_axis (α γ : ℝ → Plane) (c t : ℝ) :
    sourceEndpoint α γ c (t : Plane)=α t := by simp [sourceEndpoint]

theorem hasFDerivAt_sourceEndpoint {α γ : ℝ → Plane}
    (hα : ContDiff ℝ ∞ α) (hγ : ContDiff ℝ ∞ γ) (c t : ℝ) :
    HasFDerivAt (sourceEndpoint α γ c)
      (sourceEndpointDerivative α (c • deriv γ 0) t) (t : Plane) := by
  have hr := Complex.reCLM.hasFDerivAt (x := (t : Plane))
  have hi := Complex.imCLM.hasFDerivAt (x := (t : Plane))
  have hαt := ((hα.differentiable (by simp) t).hasFDerivAt.comp (t : Plane) hr)
  have hγ0 : HasFDerivAt γ (fderiv ℝ γ 0) (c*Complex.im (t : Plane)) := by
    simpa using (hγ.differentiable (by simp) 0).hasFDerivAt
  convert (hαt.add (hγ0.comp (t : Plane) (hi.const_mul c))).sub_const (γ 0) using 1
  · rfl
  · ext z
    simp [sourceEndpointDerivative]
    apply Complex.ext <;> simp <;> ring

private theorem source_window {α γ : ℝ → Plane}
    (hα : ContDiff ℝ ∞ α) (_hγ : ContDiff ℝ ∞ γ) (c : ℝ)
    (hend : ∀ θ : ℝ,Function.Injective
      ((1-θ) • stripDerivative α 1+θ • sourceEndpointDerivative α (c • deriv γ 0) 1)) :
    ∃ ε : ℝ,0<ε ∧ ∀ θ ∈ Icc (0 : ℝ) 1,∀ t : ℝ,|t-1|≤ε →
      Function.Injective ((1-θ) • stripDerivative α t+
        θ • sourceEndpointDerivative α (c • deriv γ 0) t) := by
  let A : ℝ × ℝ → Plane →L[ℝ] Plane := fun p =>
    (1-p.1) • stripDerivative α p.2+p.1 • sourceEndpointDerivative α (c • deriv γ 0) p.2
  have hS : Continuous (stripDerivative α) := by
    let C : Plane →L[ℝ] (Plane →L[ℝ] Plane) := ContinuousLinearMap.mul ℝ Plane
    change Continuous (fun t => C (deriv α t))
    exact C.continuous.comp ((contDiff_infty_iff_deriv.mp hα).2.continuous)
  have hE : Continuous (sourceEndpointDerivative α (c • deriv γ 0)) := by
    exact ((ContinuousLinearMap.smulRightL ℝ Plane Plane Complex.reCLM).continuous.comp
      ((contDiff_infty_iff_deriv.mp hα).2.continuous)).add continuous_const
  have hA : Continuous A :=
    ((continuous_const.sub continuous_fst).smul (hS.comp continuous_snd)).add
      (continuous_fst.smul (hE.comp continuous_snd))
  let O : Set (ℝ × ℝ) := {p | Function.Injective (A p)}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_injective.preimage hA
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ {1}
  have hK : IsCompact K := isCompact_Icc.prod isCompact_singleton
  have hKO : K⊆O := by
    rintro ⟨θ,t⟩ ⟨hθ,ht⟩
    have ht' : t=1 := ht
    subst t
    exact hend θ
  obtain ⟨ε,hε,hs⟩ := hK.exists_cthickening_subset_open hO hKO
  refine ⟨ε,hε,?_⟩
  intro θ hθ t ht
  change (θ,t)∈O
  apply hs
  apply mem_cthickening_of_dist_le (θ,t) (θ,1) ε K ⟨hθ,rfl⟩
  simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hε.le] using ht

/-- The nonzero boundary scale is derived from the two actual endpoint
velocities. It is not an orientation/framing supplied as a structure field. -/
theorem exists_source_boundary_normalization {α γ : ℝ → Plane}
    (hα : ContDiff ℝ ∞ α) (hγ : ContDiff ℝ ∞ γ)
    (hαinj : InjOn α (Icc (0 : ℝ) 1))
    (hαreg : ∀ t ∈ Icc (0 : ℝ) 1,deriv α t≠0)
    (hend : γ 0=α 1)
    (htrans : LinearIndependent ℝ (![deriv α 1,deriv γ 0] : Fin 2 → Plane)) :
    ∃ c : ℝ,c≠0 ∧
      ∃ σ : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞,
      ∃ ε : ℝ,0<ε ∧ ContDiff ℝ ∞ (σ : Plane → Plane) ∧
      (∀ t : ℝ,σ (t : Plane)=α t) ∧
      (∀ u : ℝ,σ (1+(u : Plane)*Complex.I)=γ (c*u)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,∀ u : ℝ,|u|≤ε → (⟨t,u⟩ : Plane)∈σ.source) := by
  let d := deriv α 1
  have hd : d≠0 := hαreg 1 (by norm_num)
  let E := complexScale d hd
  let Q := Complex.imCLM.comp E.symm.toContinuousLinearMap
  let g := deriv γ 0
  let q := Q g
  have hq : q≠0 := by
    intro hq0
    let a := (E.symm g).re
    have hz : E.symm g=(a : Plane) := Complex.ext rfl hq0
    have hg : g=a • d := by
      have he := E.apply_symm_apply g
      rw [hz,complexScale_apply] at he
      simpa [Complex.real_smul,mul_comm] using he.symm
    have hs : (-a) • d+(1 : ℝ) • g=0 := by rw [hg]; module
    exact one_ne_zero (LinearIndependent.pair_iff.mp htrans (-a) 1 hs).2
  let c := q⁻¹
  have hc : c≠0 := inv_ne_zero hq
  let n := c • g
  have hQn : Q n=1 := by
    change Q (c • g)=1
    rw [map_smul]
    exact inv_mul_cancel₀ hq
  have hQE (z : Plane) : Q (E z)=z.im := by simp [Q]
  have hdE : E 1=d := by simp [E,complexScale_apply]
  have hblend (θ : ℝ) : Function.Injective
      ((1-θ) • stripDerivative α 1+θ • sourceEndpointDerivative α n 1) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have hEstrip : stripDerivative α 1 z=E z := rfl
    have hQd : Q d=0 := by rw [← hdE,hQE]; simp
    have hread : ((1-θ) • stripDerivative α 1+θ • sourceEndpointDerivative α n 1) z=
        (1-θ) • E z+θ • (z.re • d+z.im • n) := rfl
    have him : z.im=0 := by
      have hh := congrArg Q hz
      rw [hread,map_add,map_smul,map_smul,map_add,map_smul,map_smul,hQE,hQd,hQn] at hh
      simp only [map_zero,smul_eq_mul,mul_zero,mul_one,zero_add] at hh
      nlinarith
    have hzreal : z=(z.re : Plane) := Complex.ext rfl him
    have hEz : E z=z.re • d := by rw [hzreal,complexScale_apply]; simp [Complex.real_smul,mul_comm]
    have hre : z.re=0 := by
      rw [hread,hEz,him,zero_smul,add_zero] at hz
      have he : z.re • d=0 := by simpa only [← add_smul,sub_add_cancel,one_smul] using hz
      exact (smul_eq_zero.mp he).resolve_right hd
    exact Complex.ext hre him
  obtain ⟨ε,hε,hwindow⟩ := source_window hα hγ c hblend
  let r := min ε (1/4)/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrε : r≤ε := by
    exact (half_le_self (le_of_lt (lt_min hε (by norm_num)))).trans (min_le_left _ _)
  let ρ : ContDiffBump (1 : ℝ) := ⟨r/2,r,by positivity,by linarith⟩
  let S₀ := strip α
  let S₁ := sourceEndpoint α γ c
  let S : Plane → Plane := fun z => (1-ρ z.re) • S₀ z+ρ z.re • S₁ z
  have hS : ContDiff ℝ ∞ S :=
    ((contDiff_const.sub (ρ.contDiff.comp Complex.reCLM.contDiff)).smul (contDiff_strip hα)).add
      ((ρ.contDiff.comp Complex.reCLM.contDiff).smul (contDiff_sourceEndpoint hα hγ c))
  have hSa (t : ℝ) : S (t : Plane)=α t := by
    simp only [S,S₀,S₁,strip_axis,sourceEndpoint_axis]
    module
  have hSd (t : ℝ) : HasFDerivAt S
      ((1-ρ t) • stripDerivative α t+ρ t • sourceEndpointDerivative α n t) (t : Plane) := by
    have hρm : ContDiff ℝ ∞ (fun z : Plane => ρ z.re) := ρ.contDiff.comp Complex.reCLM.contDiff
    have hb := (hρm.differentiable (by simp) (t : Plane)).hasFDerivAt
    convert ((hb.const_sub 1).smul (hasFDerivAt_strip_axis hα t)).add
      (hb.smul (hasFDerivAt_sourceEndpoint hα hγ c t)) using 1
    ext z
    simp [strip_axis,sourceEndpoint_axis,n,g]
    module
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) ∞ S
      (Complex.ofReal '' Icc (0 : ℝ) 1) := by
    rintro ⟨z,⟨t,ht,rfl⟩⟩
    let A := (1-ρ t) • stripDerivative α t+ρ t • sourceEndpointDerivative α n t
    have hA : Function.Injective A := by
      by_cases hρ : ρ t=0
      · simpa [A,hρ] using stripDerivative_injective (hαreg t ht)
      · apply hwindow (ρ t) ⟨ρ.nonneg,ρ.le_one⟩ t
        have hh : |t-1|<r := by simpa [ρ,mem_ball,Real.dist_eq] using (ρ.support_eq ▸ hρ : t∈ball 1 ρ.rOut)
        exact hh.le.trans hrε
    let Ae := (LinearEquiv.ofInjectiveEndo A.toLinearMap hA).toContinuousLinearEquiv
    exact DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv
      S hS.contMDiff.contMDiffOn isOpen_univ (t : Plane) (mem_univ _) Ae (hSd t).hasMFDerivAt
  let K : Set Plane := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hne : K.Nonempty := ⟨0,0,by norm_num,rfl⟩
  have hinj : InjOn S K := by
    rintro p ⟨t,ht,rfl⟩ q ⟨s,hs,rfl⟩ he
    rw [hSa,hSa] at he
    exact congrArg Complex.ofReal (hαinj ht hs he)
  obtain ⟨σ,hKσ,hσ⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact hloc hK hne hinj
  obtain ⟨δ,hδ,hδsub⟩ := hK.exists_cthickening_subset_open σ.open_source hKσ
  refine ⟨c,hc,σ,δ,hδ,?_,?_,?_,?_⟩
  · simpa only [hσ] using hS
  · intro t; rw [hσ,hSa]
  · intro u
    rw [hσ]
    have hρ : ρ 1=1 := ρ.one_of_mem_closedBall (by simp [ρ,mem_closedBall]; positivity)
    simp [S,S₁,sourceEndpoint,hρ,hend]
  · intro t ht u hu
    apply hδsub
    apply mem_cthickening_of_dist_le (⟨t,u⟩ : Plane) (t : Plane) δ K ⟨t,ht,rfl⟩
    have hh : (⟨t,u⟩ : Plane)-(t : Plane)=(u : Plane)*Complex.I := by apply Complex.ext <;> simp
    simpa [dist_eq_norm,hh,norm_mul,Complex.norm_real,Complex.norm_I,Real.norm_eq_abs] using hu

end Poincare4D.CleanArcRealization
