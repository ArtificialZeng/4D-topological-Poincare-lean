import VariableRateProfile

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateRetiming
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets VariableRateTargets VariableRateSpeedTargets VariableRateProfile VariableRateClock VariableRateMain VariableRateArc InteriorCorridorField
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- Literal chain rule in the original native tangent spaces. -/
theorem retimed_velocity {gamma0 : ℝ→CappedCylinder (U:Set P)}
    (hs : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ gamma0)
    {v tau lam : ℝ→ℝ} {a : ℝ} (C : IntegralClock v a tau lam) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)=
      v (lam t) • mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t) (1:ℝ) := by
  let L : ℝ→L[ℝ](Euclidean4×EuclideanSpace ℝ (Fin 1)) :=
    mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t)
  have hl := (hasDerivAt_iff_hasFDerivAt.mp (C.derivative t)).hasMFDerivAt
  have hlv : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) lam t (1:ℝ)=v (lam t) := by
    have H := congrArg (fun f=>f (1:ℝ)) hl.mfderiv
    have hr : (ContinuousLinearMap.toSpanSingleton ℝ (v (lam t))) (1:ℝ)=v (lam t) := by
      change (1:ℝ) • v (lam t)=v (lam t)
      exact one_smul ℝ _
    exact H.trans hr
  have hh := congrArg (fun f=>f (1:ℝ)) (mfderiv_comp t
    (hs.mdifferentiable (by simp) _) (C.smoothLam.contMDiff.mdifferentiable (by simp) t))
  calc
    _=L (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) lam t (1:ℝ)) := hh
    _=L (v (lam t)) := congrArg L hlv
    _=v (lam t) • L (1:ℝ) := by
      convert L.map_smul (v (lam t)) (1:ℝ) using 1 <;> first | rfl | simp only [smul_eq_mul,mul_one]

theorem actualRateMatchedProtectedTarget_holds :
    actualRateMatchedProtectedTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ l h a b c delta0 R B alpha x0 x1 D X0 X1 H0 H1 hp
  obtain ⟨S⟩ := exists_speed_profile D₀ B.dynamics D hp
  obtain ⟨tau,lam,C⟩ := exists_integral_clock S.speed a S.smooth S.positive S.compact
  let T := tau b
  let gamma0 := connectorCurve B.dynamics a b c alpha
  let gamma := gamma0 ∘ lam
  let O := bandRoom g l h
  have haC : a∈Icc a b := ⟨le_rfl,D.arc.ordered.le⟩
  have hbC : b∈Icc a b := ⟨D.arc.ordered.le,le_rfl⟩
  have haBand : a∈Ioo l h := by
    have H := (D.arc.inside a (MonotoneConnectorArc.central_subset_enlarged D.arc haC)).1
    change g (gamma0 a)∈Ioo l h at H
    rwa [D.arc.height a (MonotoneConnectorArc.central_subset_enlarged D.arc haC)] at H
  have hbBand : b∈Ioo l h := by
    have H := (D.arc.inside b (MonotoneConnectorArc.central_subset_enlarged D.arc hbC)).1
    change g (gamma0 b)∈Ioo l h at H
    rwa [D.arc.height b (MonotoneConnectorArc.central_subset_enlarged D.arc hbC)] at H
  have hT : 0<T := by have H := C.strictTau D.arc.ordered;rw [C.initialTau] at H;exact H
  have hlaT : lam T=b := C.left b
  have hlower : tau l<0 := by simpa only [C.initialTau] using C.strictTau haBand.1
  have hupper : T<tau h := C.strictTau hbBand.2
  let delta := min (0-tau l) (tau h-T)/2
  have hdelta : 0<delta := half_pos (lt_min (sub_pos.mpr hlower) (sub_pos.mpr hupper))
  have hdL : delta≤(0-tau l)/2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hdR : delta≤(tau h-T)/2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have htime : ∀t∈Ioo (0-delta) (T+delta),lam t∈Ioo l h := by
    intro t ht
    constructor
    · have H := C.strictLam (show tau l<t by linarith [ht.1])
      rwa [C.left] at H
    · have H := C.strictLam (show t<tau h by linarith [ht.2])
      rwa [C.left] at H
  have hcentral : ∀t∈Icc 0 T,lam t∈Icc a b := by
    intro t ht
    constructor
    · have H := C.strictLam.monotone ht.1
      rwa [C.initialLam] at H
    · have H := C.strictLam.monotone ht.2
      rwa [hlaT] at H
  have hs : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ gamma := D.smooth.comp C.smoothLam.contMDiff
  have hvel := retimed_velocity D.smooth C
  have hArc : PositiveArc g O 0 T delta gamma := {
    ordered := hT
    margin := hdelta
    smooth := hs.contMDiffOn
    inside := fun t ht=>D.inside _ (htime t ht)
    positive := by
      intro t ht
      change LT.lt (α:=ℝ) 0 (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma0 (lam t))
        (mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)))
      rw [hvel t,map_smul,D.unit _ (htime t ht)]
      simpa only [smul_eq_mul,mul_one] using S.positive (lam t) }
  let U0 := H0∩O∩g ⁻¹' S.E0
  let U1 := H1∩O∩g ⁻¹' S.E1
  have ho : IsOpen O := LevelPathArc.room_open D₀
  have ho0 : IsOpen U0 := (hp.open0.inter ho).inter (S.open0.preimage D₀.smooth.continuous)
  have ho1 : IsOpen U1 := (hp.open1.inter ho).inter (S.open1.preimage D₀.smooth.continuous)
  have hh : ∀t∈Icc 0 T,g (gamma t)=lam t := by
    intro t ht
    exact D.arc.height _ (MonotoneConnectorArc.central_subset_enlarged D.arc (hcentral t ht))
  have ha0 : gamma 0∈U0 := by
    refine ⟨⟨?_,hArc.inside 0 (central_in_open hArc ⟨le_rfl,hT.le⟩)⟩,?_⟩
    · change gamma0 (lam 0)∈H0
      rw [C.initialLam]
      exact (S.room0 a S.contains0).1
    · change g (gamma 0)∈S.E0
      rw [hh 0 ⟨le_rfl,hT.le⟩,C.initialLam]
      exact S.contains0
  have hb1 : gamma T∈U1 := by
    refine ⟨⟨?_,hArc.inside T (central_in_open hArc ⟨hT.le,le_rfl⟩)⟩,?_⟩
    · change gamma0 (lam T)∈H1
      rw [hlaT]
      exact (S.room1 b S.contains1).1
    · change g (gamma T)∈S.E1
      rw [hh T ⟨hT.le,le_rfl⟩,hlaT]
      exact S.contains1
  obtain ⟨eta,heta,hsmall,hK0,hK1⟩ := LevelPathPlacement.choose_endpoint_width hs.continuous
    (by linarith : (0:ℝ)<T/4) ho0 ho1 ha0 hb1
  have hG : OriginalEndpointGerms g O 0 T eta gamma X0 X1 U0 U1 := {
    smooth0 := hp.smooth0
    smooth1 := hp.smooth1
    open0 := ho0
    open1 := ho1
    subset0 := fun x hx=>hx.1.2
    subset1 := fun x hx=>hx.1.2
    disjoint := hp.disjoint.mono (fun x hx=>hx.1.1) (fun x hx=>hx.1.1)
    positive := heta
    short := by linarith
    contains0 := hK0
    contains1 := hK1
    negative0 := by
      intro x hx
      have H := hp.positive0 x hx.1.1
      exact neg_pos.mp H
    negative1 := by
      intro x hx
      have H := hp.positive1 x hx.1.1
      exact neg_pos.mp H
    agrees0 := by
      intro t ht hx
      have he : lam t∈S.E0 := by
        have H : g (gamma t)∈S.E0 := hx.2
        rwa [hh t ht] at H
      change X0 (gamma0 (lam t))= -mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)
      have hX : X0 (gamma0 (lam t))=modelSpeed g X0 (gamma0 (lam t)) • B.dynamics.field (gamma0 (lam t)) :=
        hp.agrees0 (gamma0 (lam t)) hx.1.1
      have hv : mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)=
          S.speed (lam t) • mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t) (1:ℝ) := hvel t
      have hm : S.speed (lam t)=modelSpeed g X0 (gamma0 (lam t)) := S.matches0 _ he
      have hD : mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t) (1:ℝ)= -B.dynamics.field (gamma0 (lam t)) :=
        D.velocity0 _ (S.room0 _ he).2
      rw [hX,hv,hm,hD]
      simp only [smul_neg,neg_neg]
    agrees1 := by
      intro t ht hx
      have he : lam t∈S.E1 := by
        have H : g (gamma t)∈S.E1 := hx.2
        rwa [hh t ht] at H
      change X1 (gamma0 (lam t))= -mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)
      have hX : X1 (gamma0 (lam t))=modelSpeed g X1 (gamma0 (lam t)) • B.dynamics.field (gamma0 (lam t)) :=
        hp.agrees1 (gamma0 (lam t)) hx.1.1
      have hv : mfderiv 𝓘(ℝ,ℝ) nativeModel (gamma0 ∘ lam) t (1:ℝ)=
          S.speed (lam t) • mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t) (1:ℝ) := hvel t
      have hm : S.speed (lam t)=modelSpeed g X1 (gamma0 (lam t)) := S.matches1 _ he
      have hD : mfderiv 𝓘(ℝ,ℝ) nativeModel gamma0 (lam t) (1:ℝ)= -B.dynamics.field (gamma0 (lam t)) :=
        D.velocity1 _ (S.room1 _ he).2
      rw [hX,hv,hm,hD]
      simp only [smul_neg,neg_neg] }
  obtain ⟨A,F,H⟩ := actualVariableRateProtectedTarget_holds D₀ O ho (fun x hx=>hx.2)
    (LevelPathArc.room_regular R) 0 T delta gamma hArc X0 X1 U0 U1 eta hG
  exact ⟨S,tau,lam,T,delta,eta,U0,U1,C,rfl,hT,hlaT,hArc,
    (fun x hx=>hx.1.1),(fun x hx=>hx.1.1),hG,A,F,H⟩

#print axioms actualRateMatchedProtectedTarget_holds
end Poincare4D.VariableRateRetiming
