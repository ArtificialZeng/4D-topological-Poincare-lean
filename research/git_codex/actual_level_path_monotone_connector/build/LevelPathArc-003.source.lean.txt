import LevelPathTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.LevelPathArc
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap MonotoneConnectorTargets ProtectedConnectorTargets
open RegularLevelSmoothTransport LevelPathTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}

variable {l h a b c : ℝ} (B : SmoothRegularFlow U g l h)

theorem step_smooth (a b : ℝ) : ContDiff ℝ ∞ (connectorStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem step_range (a b t : ℝ) : connectorStep a b t∈Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem step_zero (hab : a<b) {t : ℝ} (ht : t<a+plateauWidth a b) :
    connectorStep a b t=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

theorem step_one (hab : a<b) {t : ℝ} (ht : t>b-plateauWidth a b) :
    connectorStep a b t=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by linarith : (0:ℝ)<(b-a)/2)).mpr
  dsimp [plateauWidth] at ht ⊢
  linarith

theorem curve_smooth {alpha : ℝ→CappedCylinder (U:Set P)}
    (hs : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ alpha) :
    ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ (connectorCurve B a b c alpha) := by
  have hp : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,ℝ).prod nativeModel) ∞
      (fun t : ℝ=>(c-t,alpha (connectorStep a b t))) :=
    (contMDiff_const.sub contMDiff_id).prodMk (hs.comp (step_smooth a b).contMDiff)
  exact B.smooth.comp hp

theorem curve_height {alpha : ℝ→CappedCylinder (U:Set P)}
    (hc : c∈Icc l h) (hlevel : ∀u∈Icc (0:ℝ) 1,g (alpha u)=c)
    {t : ℝ} (ht : t∈Icc l h) : g (connectorCurve B a b c alpha t)=t := by
  have he := hlevel _ (step_range a b t)
  have H := B.value (alpha (connectorStep a b t)) (c-t) (by rwa [he])
    (by rw [he];simpa using ht)
  rw [he] at H
  simpa only [connectorCurve,sub_sub_cancel] using H

theorem flow_interior (x : CappedCylinder (U:Set P))
    (hx : nativeModel.IsInteriorPoint x) (s : ℝ) :
    nativeModel.IsInteriorPoint (B.flow x s) := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
  intro hf
  have he : B.flow x s∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
    rw [← CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
    exact hf
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mp hx
  change x∈nativeModel.boundary _
  rw [CappedBoundary.boundary_eq_ends (E:=Euclidean4) U]
  exact he.elim (fun hb=>Or.inl ((B.ends x s).1.mp hb))
    (fun ht=>Or.inr ((B.ends x s).2.mp ht))

theorem room_open (D₀ : OriginalMorseData U g f₀ f₁) :
    IsOpen (bandRoom g l h) :=
  (isOpen_Ioo.preimage D₀.smooth.continuous).inter (nativeModel.isOpen_interior (n:=∞) (by simp))

theorem room_regular (R : RegularBand U g l h) :
    ∀x∈bandRoom g l h,¬IsCriticalPointAt nativeModel g x :=
  fun x hx=>R.native x ⟨hx.1.1.le,hx.1.2.le⟩

theorem curve_inside {alpha : ℝ→CappedCylinder (U:Set P)}
    (hc : c∈Icc l h) {x0 x1 : CappedCylinder (U:Set P)}
    (hp : LevelPath g c alpha x0 x1) {t : ℝ} (ht : t∈Ioo l h) :
    connectorCurve B a b c alpha t∈bandRoom g l h := by
  refine ⟨?_,flow_interior B _ (hp.interior _ (step_range a b t)) _⟩
  change g (connectorCurve B a b c alpha t)∈Ioo l h
  rwa [curve_height B hc hp.level ⟨ht.1.le,ht.2.le⟩]

/-- The actual time reversal of the original complete band flow. -/
theorem reversed_integral (x : CappedCylinder (U:Set P)) (c : ℝ) :
    IsMIntegralCurve (I:=nativeModel) (fun t=>B.flow x (c-t)) (fun y=>-B.field y) := by
  have he : (fun t=>B.flow x (c-t))=((B.flow x ∘ (· * (-1:ℝ))) ∘ (· + (-c))) := by
    funext t
    simp only [Function.comp_apply]
    congr 1
    ring
  rw [he]
  have hm : IsMIntegralCurve (I:=nativeModel) (B.flow x ∘ (· * (-1:ℝ)))
      (fun y=>(-1:ℝ) • B.field y) := IsMIntegralCurve.comp_mul (B.integral x) (-1)
  have ha : IsMIntegralCurve (I:=nativeModel) ((B.flow x ∘ (· * (-1:ℝ))) ∘ (· + (-c)))
      (fun y=>(-1:ℝ) • B.field y) := IsMIntegralCurve.comp_add hm (-c)
  have hv : (fun y=>(-1:ℝ) • B.field y)=(fun y=>-B.field y) := by
    funext y
    exact neg_one_smul ℝ (B.field y)
  rw [hv] at ha
  exact ha

theorem plateau_velocity {alpha : ℝ→CappedCylinder (U:Set P)}
    {x : CappedCylinder (U:Set P)} {t : ℝ}
    (he : connectorCurve B a b c alpha =ᶠ[𝓝 t] (fun s=>B.flow x (c-s))) :
    mfderiv 𝓘(ℝ,ℝ) nativeModel (connectorCurve B a b c alpha) t (1:ℝ)=
      -B.field (connectorCurve B a b c alpha t) := by
  have hd := (reversed_integral B x c t).congr_of_eventuallyEq_abuse he
  have hv := congrArg (fun L=>L (1:ℝ)) hd.mfderiv
  have hx : connectorCurve B a b c alpha t=B.flow x (c-t) := he.eq_of_nhds
  have hr : ((1:ℝ→L[ℝ]ℝ).smulRight (-B.field (B.flow x (c-t)))) (1:ℝ)=
      -B.field (B.flow x (c-t)) := by
    change (1:ℝ) • (-B.field (B.flow x (c-t)))= _
    exact one_smul ℝ _
  have hv' := hv.trans hr
  calc
    _= -B.field (B.flow x (c-t)) := hv'
    _= -B.field (connectorCurve B a b c alpha t) := by rw [hx]

/-- The height law is differentiated on an actual OPEN band interval. -/
theorem unit_of_height (D₀ : OriginalMorseData U g f₀ f₁)
    {gamma : ℝ→CappedCylinder (U:Set P)}
    (hs : ContMDiff 𝓘(ℝ,ℝ) nativeModel ∞ gamma)
    (hh : ∀t∈Ioo l h,g (gamma t)=t) {t : ℝ} (ht : t∈Ioo l h) :
    (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) : ℝ)=1 := by
  have he : (fun s=>g (gamma s))=ᶠ[𝓝 t] id := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hh s hs
  have hd : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s=>g (gamma s)) t=ContinuousLinearMap.id ℝ ℝ := by
    rw [he.mfderiv_eq]
    exact mfderiv_id
  have hp := congrArg (fun L=>L (1:ℝ))
    (mfderiv_comp t (D₀.smooth.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) t))
  simp only [Function.comp_def] at hp
  rw [hd] at hp
  exact hp.symm

theorem rank_of_unit {gamma : ℝ→CappedCylinder (U:Set P)} {t : ℝ}
    (hu : (mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
      (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ)) : ℝ)=1) :
    Function.Injective (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t) := by
  let L : ℝ→L[ℝ](Euclidean4×EuclideanSpace ℝ (Fin 1)) :=
    mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t
  let M : (Euclidean4×EuclideanSpace ℝ (Fin 1))→L[ℝ]ℝ :=
    mfderiv nativeModel 𝓘(ℝ,ℝ) g (gamma t)
  change Function.Injective L
  change M (L 1)=1 at hu
  intro r s he
  have hp := congrArg M he
  have hr : L r=r • L 1 := by
    simpa only [smul_eq_mul,mul_one] using L.map_smul r (1:ℝ)
  have hs : L s=s • L 1 := by
    simpa only [smul_eq_mul,mul_one] using L.map_smul s (1:ℝ)
  rw [hr,hs,map_smul,map_smul,hu] at hp
  simpa using hp

end Poincare4D.LevelPathArc
