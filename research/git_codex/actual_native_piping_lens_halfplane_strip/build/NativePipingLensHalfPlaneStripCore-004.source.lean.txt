import NativePipingLensHalfPlaneStripLiteral
import NativeWhitneyPipingSourceArcCore
import SourceDiskHalfPlaneChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingLensHalfPlaneStrip
open WholeWhitneyCollar (upper lens)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight piping_upper_height_derivative)
open Poincare4D.CleanArcRealization
  (exists_source_boundary_normalization exists_horizontal_side_window pairRestriction)

/-- The exact original upper-edge parametrization around the selected exit. -/
private def exitCurve (t₀ u : ℝ) : ℂ :=
  planeCoordinates.symm (upper (t₀ + u))

private theorem exitCurve_smooth (t₀ : ℝ) : ContDiff ℝ ∞ (exitCurve t₀) := by
  change ContDiff ℝ ∞ (fun u : ℝ =>
    planeCoordinates.symm (t₀ + u, (t₀ + u) * (1 - (t₀ + u))))
  exact planeCoordinates.symm.contDiff.comp (by fun_prop)

private theorem exitCurve_derivative (t₀ : ℝ) :
    HasDerivAt (exitCurve t₀) (planeCoordinates.symm (1, 1 - 2 * t₀)) 0 := by
  have h : HasDerivAt (fun u : ℝ => t₀ + u) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add t₀
  have hp := h.mul ((hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).sub h)
  have hpair := h.hasFDerivAt.prodMk hp.hasFDerivAt
  have hcomp := (planeCoordinates.symm.hasFDerivAt.comp 0 hpair).hasDerivAt
  convert hcomp using 1
  · funext u
    rfl
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.toSpanSingleton_apply_one, Pi.sub_apply]
    have hValue : ((1 : ℝ), 1 - 2 * t₀) =
        ((1 : ℝ), 1 * (1 - (t₀ + 0)) + (t₀ + 0) * (0 - 1)) :=
      Prod.ext rfl (by change 1 - 2 * t₀ = _; ring)
    exact congrArg (fun z : ℝ × ℝ => planeCoordinates.symm z) hValue

private theorem exitCurve_independent {γ : ℝ → ℂ} {t₀ : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hEnd : γ 1 = planeCoordinates.symm (upper t₀))
    (hpos : 0 < deriv (pipingUpperHeight ∘ γ) 1) :
    LinearIndependent ℝ (![deriv γ 1, deriv (exitCurve t₀) 0] : Fin 2 → ℂ) := by
  have hγd : HasDerivAt γ (deriv γ 1) 1 :=
    ((hγ.differentiable (by simp)) 1).hasDerivAt
  have hheight := (piping_upper_height_derivative hγd hEnd).deriv
  rw [hheight] at hpos
  rw [(exitCurve_derivative t₀).deriv]
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have hxy := congrArg (fun v : ℂ => planeCoordinates v) h
  simp only [map_add, map_smul, map_zero, planeCoordinates.apply_symm_apply] at hxy
  have hx := congrArg Prod.fst hxy
  have hy := congrArg Prod.snd hxy
  change a * (planeCoordinates (deriv γ 1)).1 + b * 1 = 0 at hx
  change a * (planeCoordinates (deriv γ 1)).2 + b * (1 - 2*t₀) = 0 at hy
  have hz : a * ((planeCoordinates (deriv γ 1)).2 -
      (1-2*t₀)*(planeCoordinates (deriv γ 1)).1) = 0 := by
    calc
      _ = (a * (planeCoordinates (deriv γ 1)).2 + b * (1-2*t₀)) -
          (1-2*t₀)*(a * (planeCoordinates (deriv γ 1)).1 + b*1) := by ring
      _ = 0 := by rw [hy, hx]; ring
  have ha : a = 0 := (mul_eq_zero.mp hz).resolve_right hpos.ne'
  exact ⟨ha, by simpa [ha] using hx⟩

private theorem pipingUpperHeight_smooth : ContDiff ℝ ∞ pipingUpperHeight := by
  have hX := contDiff_fst.comp planeCoordinates.contDiff (n := ∞)
  have hY := contDiff_snd.comp planeCoordinates.contDiff (n := ∞)
  exact hY.sub (hX.mul (contDiff_const.sub hX))

/-- A single open strip on the entire arc uses the actual sign of the
upper height near the exit and the actual lens interior at every other point. -/
private theorem original_lens_side_window {γ : ℝ → ℂ} {t₀ c : ℝ}
    {σ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hEnd : γ 1 = planeCoordinates.symm (upper t₀))
    (hγ : ContDiff ℝ ∞ γ)
    (hInside : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∈ interior complexLens)
    (hpos : 0 < deriv (pipingUpperHeight ∘ γ) 1)
    (hσ : ContDiff ℝ ∞ (σ : ℂ → ℂ)) (hAxis : ∀ t : ℝ, σ (t : ℂ) = γ t)
    (hBoundary : ∀ u : ℝ, σ (1 + (u : ℂ)*Complex.I) = exitCurve t₀ (c*u))
    (hAxisSource : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source) :
    ∃ V : Set ℂ, IsOpen V ∧ V ⊆ σ.source ∧ Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V ∧
      ∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1 := by
  let H : ℂ → ℝ := fun z => 1 + pipingUpperHeight (σ z)
  have hH : ContDiff ℝ ∞ H := contDiff_const.add (pipingUpperHeight_smooth.comp hσ)
  have hHBoundary (u : ℝ) : H (1 + (u : ℂ)*Complex.I) = 1 := by
    change 1 + pipingUpperHeight (σ (1 + (u : ℂ)*Complex.I)) = 1
    rw [hBoundary]
    simp [pipingUpperHeight, exitCurve, upper]
  let realAxis : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℂ)
  have hLine : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 1 := by
    have hRealAxis : (realAxis : ℝ → ℂ) = fun t : ℝ => (t : ℂ) := by
      funext t
      change t • (1 : ℂ) = (t : ℂ)
      rw [Complex.real_smul, mul_one]
    have hOne : realAxis 1 = (1 : ℂ) := by simpa using congrFun hRealAxis 1
    have hDeriv := (realAxis.hasFDerivAt (x := (1 : ℝ))).hasDerivAt
    change HasDerivAt (realAxis : ℝ → ℂ) (realAxis 1) 1 at hDeriv
    rwa [hOne, hRealAxis] at hDeriv
  have hAlong := ((hH.differentiable (by simp)) 1).hasFDerivAt.comp_hasDerivAt 1 hLine
  have hSame : H ∘ (fun t : ℝ => (t : ℂ)) = fun t => 1 + pipingUpperHeight (γ t) := by
    funext t
    change 1 + pipingUpperHeight (σ (t : ℂ)) = 1 + pipingUpperHeight (γ t)
    rw [hAxis]
  rw [hSame] at hAlong
  have hActual := ((pipingUpperHeight_smooth.comp hγ).differentiable (by simp) 1).hasDerivAt
  have hDerivative : fderiv ℝ H 1 1 = deriv (pipingUpperHeight ∘ γ) 1 :=
    hAlong.deriv.symm.trans (hActual.const_add 1).deriv
  obtain ⟨ε,hε,hSide⟩ := exists_horizontal_side_window hH hHBoundary (hDerivative ▸ hpos)
  let X : ℂ → ℝ := fun z => (planeCoordinates (σ z)).1
  let Y : ℂ → ℝ := fun z => (planeCoordinates (σ z)).2
  have hX : Continuous X := continuous_fst.comp (planeCoordinates.continuous.comp hσ.continuous)
  have hY : Continuous Y := continuous_snd.comp (planeCoordinates.continuous.comp hσ.continuous)
  let U : Set ℂ := {z | 0 < X z} ∩ {z | X z < 1} ∩ {z | 0 < Y z}
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const hX).inter (isOpen_lt hX continuous_const)).inter
      (isOpen_lt continuous_const hY)
  have hOne : (1 : ℂ) ∈ U := by
    have hCoord : planeCoordinates (σ 1) = upper t₀ := by
      simpa [hEnd] using congrArg (fun z : ℂ => planeCoordinates z) (hAxis 1)
    change (0 < (planeCoordinates (σ 1)).1 ∧ (planeCoordinates (σ 1)).1 < 1) ∧
      0 < (planeCoordinates (σ 1)).2
    rw [hCoord]
    exact ⟨ht₀, mul_pos ht₀.1 (sub_pos.mpr ht₀.2)⟩
  let V₀ := (σ.source ∩ σ ⁻¹' interior complexLens) ∩ {z : ℂ | z.re < 1}
  let V₁ := (σ.source ∩ U) ∩ ball (1 : ℂ) ε
  let V := V₀ ∪ V₁
  have hV₀ : IsOpen V₀ :=
    (σ.open_source.inter (isOpen_interior.preimage hσ.continuous)).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hV₁ : IsOpen V₁ := (σ.open_source.inter hU).inter isOpen_ball
  have hVσ : V ⊆ σ.source := by
    rintro z (hz | hz)
    · exact hz.1.1
    · exact hz.1.1
  refine ⟨V,hV₀.union hV₁,hVσ,?_,?_⟩
  · rintro z ⟨t,ht,rfl⟩
    have htσ : (t : ℂ) ∈ σ.source := hAxisSource ⟨t,ht,rfl⟩
    rcases lt_or_eq_of_le ht.2 with hlt | he
    · left
      refine ⟨⟨htσ, ?_⟩, by simpa using hlt⟩
      change σ (t : ℂ) ∈ interior complexLens
      rw [hAxis]
      exact hInside t ⟨ht.1,hlt⟩
    · subst t
      right
      simpa using (show (1 : ℂ) ∈ V₁ from
        ⟨⟨by simpa using htσ,hOne⟩,mem_ball_self hε⟩)
  · intro z hz
    rcases hz with hz | hz
    · exact iff_of_true (interior_subset hz.1.2) hz.2.le
    · have hzU : z ∈ U := hz.1.2
      have hzε : ‖z - 1‖ < ε := by simpa [mem_ball, dist_eq_norm] using hz.2
      have hs : σ z ∈ complexLens ↔ H z ≤ 1 := by
        change ((X z ∈ Icc (0 : ℝ) 1) ∧ Y z ∈ Icc 0 (X z * (1 - X z))) ↔
          1 + (Y z - X z * (1 - X z)) ≤ 1
        exact ⟨fun hp => by linarith [hp.2.2],
          fun hp => ⟨⟨hzU.1.1.le,hzU.1.2.le⟩,⟨hzU.2.le,by linarith⟩⟩⟩
      exact hs.trans (hSide z hzε)

/-- The forward and inverse functions of the restricted chart use the same
normalization on its actual source and target. -/
private theorem restricted_lens_chart
    (σ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℂ ℂ ∞)
    {V : Set ℂ} (hV : IsOpen V) (hVσ : V ⊆ σ.source)
    (hAxisV : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ V)
    (hSide : ∀ z ∈ V, σ z ∈ complexLens ↔ z.re ≤ 1)
    {γ : ℝ → ℂ} (hAxis : ∀ t : ℝ, σ (t : ℂ) = γ t) :
    ∃ d : OpenPartialHomeomorph complexLens {z : ℂ // z.re ≤ 1},
      d.source = Subtype.val ⁻¹' (σ '' V) ∧ d.target = Subtype.val ⁻¹' V ∧
      (∀ x ∈ d.source, (d x).val = σ.symm x.val ∧ σ (d x).val = x.val) ∧
      (∀ z ∈ d.target, (d.symm z).val = σ z.val ∧ σ.symm (d.symm z).val = z.val) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ (x : complexLens) (z : {z : ℂ // z.re ≤ 1}),
          x.val = γ t ∧ z.val = (t : ℂ) ∧ x ∈ d.source ∧ z ∈ d.target ∧
          d x = z ∧ d.symm z = x := by
  let e := σ.toOpenPartialHomeomorph.restrOpen V hV
  have heSource : e.source = V := inter_eq_right.mpr hVσ
  have heTarget : e.target = σ '' V := by
    rw [← e.image_source_eq_target, heSource]
    rfl
  let A : Set ℂ := {z | z.re ≤ 1}
  let _ : Nonempty ↥A := ⟨⟨0,by norm_num [A]⟩⟩
  let _ : Nonempty complexLens := ⟨⟨σ 0,(hSide 0
    (hAxisV ⟨0,by norm_num,by simp⟩)).mpr (by norm_num)⟩⟩
  have heSide (z : ℂ) (hz : z ∈ e.source) : z ∈ A ↔ e z ∈ complexLens :=
    (hSide z (heSource ▸ hz)).symm
  let b := pairRestriction e A complexLens heSide
  let d := b.symm
  have hdSource : d.source = Subtype.val ⁻¹' (σ '' V) := by
    change Subtype.val ⁻¹' e.target = _
    rw [heTarget]
  have hdTarget : d.target = Subtype.val ⁻¹' V := by
    change Subtype.val ⁻¹' e.source = _
    rw [heSource]
  have hdForward (x : complexLens) (hx : x ∈ d.source) :
      (d x).val = σ.symm x.val := by
    change (b.invFun x).val = _
    dsimp only [b, pairRestriction]
    rw [dite_eq_left (show x.val ∈ e.target from hx)]
    rfl
  have hdInverse (z : A) (hz : z ∈ d.target) :
      (d.symm z).val = σ z.val := by
    change (b.toFun z).val = _
    dsimp only [b, pairRestriction]
    rw [dite_eq_left (show z.val ∈ e.source from hz)]
    rfl
  refine ⟨d,hdSource,hdTarget,?_,?_,?_⟩
  · intro x hx
    refine ⟨hdForward x hx, ?_⟩
    have hxt : x.val ∈ σ.target := by
      rw [hdSource] at hx
      obtain ⟨z,hz,he⟩ := hx
      exact he ▸ σ.map_source (hVσ hz)
    rw [hdForward x hx]
    exact σ.toPartialEquiv.right_inv hxt
  · intro z hz
    refine ⟨hdInverse z hz, ?_⟩
    have hzσ : z.val ∈ σ.source := hVσ (by simpa [hdTarget] using hz)
    rw [hdInverse z hz]
    exact σ.toPartialEquiv.left_inv hzσ
  · intro t ht
    have htV : (t : ℂ) ∈ V := hAxisV ⟨t,ht,rfl⟩
    let z : A := ⟨(t : ℂ),by simpa [A] using ht.2⟩
    have hγt : γ t ∈ complexLens := by
      rw [← hAxis t]
      exact (hSide _ htV).mpr z.property
    let x : complexLens := ⟨γ t,hγt⟩
    have hx : x ∈ d.source := by
      rw [hdSource]
      exact ⟨(t : ℂ),htV,hAxis t⟩
    have hz : z ∈ d.target := by rw [hdTarget]; exact htV
    have hdx : d x = z := by
      apply Subtype.ext
      rw [hdForward x hx]
      change σ.symm (γ t) = (t : ℂ)
      rw [← hAxis t]
      exact σ.toPartialEquiv.left_inv (hVσ htV)
    exact ⟨x,z,rfl,rfl,hx,hz,hdx,hdx ▸ d.left_inv hx⟩

theorem nativePipingLensHalfPlaneStripTarget_holds : nativePipingLensHalfPlaneStripTarget := by
  intro γ t₀ ht₀ hEnd hInj hSmooth hRegular hInside hOutward
  have hUpperEnd : exitCurve t₀ 0 = γ 1 := by
    simpa [exitCurve] using hEnd.symm
  obtain ⟨c,hc,σ,ε,hε,hσ,hAxis,hBoundary,hStrip⟩ :=
    exists_source_boundary_normalization hSmooth (exitCurve_smooth t₀) hInj hRegular
      hUpperEnd (exitCurve_independent hSmooth hEnd hOutward)
  have hAxisSource : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ σ.source := by
    rintro z ⟨t,ht,rfl⟩
    have hCoordinate : (⟨t,0⟩ : ℂ) = (t : ℂ) := by apply Complex.ext <;> simp
    rw [← hCoordinate]
    exact hStrip t ht 0 (by simpa using hε.le)
  obtain ⟨V,hV,hVσ,hVA,hSide⟩ :=
    original_lens_side_window ht₀ hEnd hSmooth hInside hOutward hσ hAxis hBoundary hAxisSource
  obtain ⟨d,hds,hdt,hdf,hdi,hda⟩ := restricted_lens_chart σ hV hVσ hVA hSide hAxis
  exact ⟨c,σ,V,d,hc,hσ,hV,hVσ,hVA,hAxis,Filter.Eventually.of_forall hBoundary,hSide,hds,hdt,hdf,hdi,hda⟩

end Poincare4D.ActualNativePipingLensHalfPlaneStrip
#print axioms Poincare4D.ActualNativePipingLensHalfPlaneStrip.nativePipingLensHalfPlaneStripTarget_holds
