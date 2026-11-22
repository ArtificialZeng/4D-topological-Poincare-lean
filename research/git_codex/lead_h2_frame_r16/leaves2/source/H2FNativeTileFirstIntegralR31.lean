import H2FNativeTileBarrierR31
import H2FNativeTileVelocityR31
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {S : MorseState D} {p : Crit S}

local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

private theorem polynomial_smooth {n k : ℕ} (hk : k ≤ n) :
    ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) ∞ (nativeProductRadiusSqR31 hk) := by
  let N := ModelField.negPartL hk
  let P := ModelField.posPartL hk
  have dn : ContDiff ℝ ∞ (fun x => N x) := N.contDiff
  have dp : ContDiff ℝ ∞ (fun x => P x) := P.contDiff
  have dn2 : ContDiff ℝ ∞ (fun x : Fin n → ℝ => ‖N x‖^2) := ContDiff.norm_sq ℝ dn
  have dp2 : ContDiff ℝ ∞ (fun x : Fin n → ℝ => ‖P x‖^2) := ContDiff.norm_sq ℝ dp
  have hd : ContDiff ℝ ∞ (nativeProductRadiusSqR31 hk) := by
    unfold nativeProductRadiusSqR31
    simpa [N,P,ModelField.negPartL_apply,ModelField.posPartL_apply] using dn2.mul dp2
  exact hd.contMDiff

/-- The original native ascent curves preserve the proposed seam radius
locally on the actual normal-chart domain, including endpoint germs
relative to the closed collar interval. -/
theorem native_collar_radius_locally_constant_R31 (J : NativeCutR2 S p)
    (x : J.productCollar.base) (t : unitInterval)
    (ht : J.productCollar.collar (t,x) ∈ nativeTileRoomR31 p) :
    ∀ᶠ s in 𝓝 t, nativeCutProductR31 S p (J.productCollar.collar (s,x)) =
      nativeCutProductR31 S p (J.productCollar.collar (t,x)) := by
  obtain ⟨γ,hγ,hparam,hvel⟩ := J.productCollar.ascent x
  let c := S.chart p.val p.property.1 p.property.2
  let G := nativeTileRoomR31 p
  have hGt : γ t.val ∈ G := hparam t ▸ ht
  have hγG : IsOpen (γ ⁻¹' G) := (nativeTileRoom_open_R31 p).preimage hγ.continuous
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hγG t.val hGt
  let I := Icc (0 : ℝ) 1 ∩ ball t.val ε
  let F := nativeTileInvariantR31 p
  let f := F ∘ γ
  have hI : Convex ℝ I := (convex_Icc _ _).inter (convex_ball _ _)
  have htI : t.val ∈ I := ⟨t.property,mem_ball_self hε⟩
  have reg (s : ℝ) (hs : s ∈ I) : ContMDiffAt fiveModel 𝓘(ℝ,ℝ) ∞ F (γ s) := by
    have hGs : γ s ∈ G := hball hs.2
    obtain ⟨y,hy,he⟩ := hGs
    have hy' : y ∈ ball (0 : Fin 5 → ℝ) c.R' :=
      mem_ball_of_morseNorm_lt ((show morseNorm 5 y < c.r₀ from hy).trans
        (by linarith [c.hr₀,c.hr₀R,c.hRR']))
    have hγs : γ s ∈ c.χ '' ball 0 c.R' := ⟨y,hy',he⟩
    exact (polynomial_smooth c.hk).contMDiffAt.comp (γ s)
      (c.hχsymm.contMDiffAt (c.isOpen_image_ball.mem_nhds hγs))
  have diff (s : ℝ) (hs : s ∈ I) : DifferentiableAt ℝ f s :=
    (contMDiffAt_iff_contDiffAt.mp ((reg s hs).comp s hγ.contMDiffAt)).differentiableAt (by simp)
  have zero (s : ℝ) (hs : s ∈ I) : fderiv ℝ f s = 0 := by
    let sI : unitInterval := ⟨s,hs.1⟩
    obtain ⟨speed,_,hSpeed⟩ := hvel sI
    have zero1 : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) f s 1 = 0 := by
      rw [mfderiv_comp_apply s ((reg s hs).mdifferentiableAt (by simp))
        (hγ.contMDiffAt.mdifferentiableAt (by simp))]
      change (mfderiv fiveModel 𝓘(ℝ,ℝ) F (γ s))
        ((mfderiv 𝓘(ℝ,ℝ) fiveModel γ sI.val) 1) = _
      rw [hSpeed]
      have hGs : γ s ∈ G := hball hs.2
      obtain ⟨y,hy,he⟩ := hGs
      have hy' : morseNorm 5 y < c.r₀ := hy
      have hySrc : y ∈ c.χ.source := c.hsrc _ (by linarith [c.hr₀,c.hr₀R])
      rw [← he]
      exact nativeTileInvariant_derivative_R31 p y (-speed) hySrc ((morseNorm_piNorm_le _).trans_lt hy')
    rw [mfderiv_eq_fderiv] at zero1
    have h1 : fderiv ℝ f s 1 = 0 := zero1
    exact ContinuousLinearMap.ext_ring h1
  have eqF (s : ℝ) (hs : s ∈ I) : f s = f t.val := by
    have H := hI.norm_image_sub_le_of_norm_fderiv_le' (φ := (0 : ℝ →L[ℝ] ℝ)) (C := 0)
      diff (fun s hs => by rw [zero s hs]; simp) htI hs
    simpa [norm_le_zero_iff,sub_eq_zero] using H
  have eqCoord (s : unitInterval) : f s.val =
      (nativeCutProductR31 S p (J.productCollar.collar (s,x)))^2 := by
    change F (γ s.val) = _
    rw [hparam]
    simp [F,nativeTileInvariantR31,nativeProductRadiusSqR31,nativeCutProductR31,mul_pow]
  have hNear : ∀ᶠ s in 𝓝 t, s.val ∈ ball t.val ε :=
    continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hε)
  filter_upwards [hNear] with s hs
  have e := eqF s.val ⟨s.property,hs⟩
  rw [eqCoord,eqCoord] at e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h
  · exact h
  · have h0 (q : unitInterval) : 0 ≤ nativeCutProductR31 S p (J.productCollar.collar (q,x)) :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith [h0 s,h0 t]

/-- The exact geometric checks left on the global collar and the chosen
small tile. The actual native field discharges radius invariance. -/
structure NativeCutBarrierPlacementR31 (J : NativeCutR2 S p) (r : ℝ) : Prop where
  tile_small : range J.cell ⊆ nativeTileRoomR31 p
  inner_cover : ∀ t x, J.productCollar.collar (t,x) ∈ nativeTileRoomR31 p →
    nativeCutProductR31 S p (J.productCollar.collar (t,x)) ≤ r →
      J.productCollar.collar (t,x) ∈ range J.cell
  base_outside : ∀ x : J.productCollar.base, x.val ∈ nativeTileRoomR31 p →
    r ≤ nativeCutProductR31 S p x.val

theorem nativeCutOnlyFoot_of_placed_tile_R31 (J : NativeCutR2 S p) {r : ℝ}
    (ht : NativeCutTileGeometryR31 J r) (hP : NativeCutBarrierPlacementR31 J r) : NativeCutOnlyFootR3 J := by
  apply nativeCutOnlyFoot_of_barrier_R31 J ht hP.tile_small _ hP.inner_cover
    (fun t x => native_collar_radius_locally_constant_R31 J x t) hP.base_outside
  let c := S.chart p.val p.property.1 p.property.2
  have sub : nativeTileRoomR31 p ⊆ c.χ '' ball 0 c.R' := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨y,mem_ball_of_morseNorm_lt ((show morseNorm 5 y < c.r₀ from hy).trans
      (by linarith [c.hr₀,c.hr₀R,c.hRR'])),rfl⟩
  have hc := (c.hχsymm.mono sub).continuousOn
  have neg : Continuous (fun y : Fin 5 → ℝ => ‖negPart c.hk y‖) := by
    have h := (ModelField.negPartL c.hk).continuous.norm
    simpa only [ModelField.negPartL_apply] using h
  have pos : Continuous (fun y : Fin 5 → ℝ => ‖posPart c.hk y‖) := by
    have h := (ModelField.posPartL c.hk).continuous.norm
    simpa only [ModelField.posPartL_apply] using h
  exact (neg.mul pos).comp_continuousOn hc

end Poincare4D.H2F
