import PCTSSmoothCharts

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open GlobalSelfPlumbing (Ambient normalRadius)

/-- Differential invertibility from a smooth local left inverse in equal dimension. -/
theorem invertible_of_local_left {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    {f : E → F} {g : F → E} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (hl : g ∘ f =ᶠ[𝓝 x] id) : (fderiv ℝ f x).IsInvertible := by
  let A := fderiv ℝ f x
  let B := fderiv ℝ g (f x)
  have hh : HasFDerivAt (g ∘ f) (B.comp A) x :=
    (hg.differentiableAt (by simp)).hasFDerivAt.comp x ((hf.differentiableAt (by simp)).hasFDerivAt)
  have hBA : B.comp A = ContinuousLinearMap.id ℝ E :=
    (hh.congr_of_eventuallyEq hl.symm).unique (hasFDerivAt_id x)
  have hinj : Function.Injective A := by
    intro u v h
    have he := congrArg B h
    change (B.comp A) u = (B.comp A) v at he
    simpa only [hBA,ContinuousLinearMap.id_apply] using he
  let e := (LinearMap.linearEquivOfInjective (A : E →ₗ[ℝ] F) hinj hdim).toContinuousLinearEquiv
  exact ⟨e,ContinuousLinearMap.ext fun _ => rfl⟩

def radialRead (c₁ c₂ : ℝ) (y : Ambient) : ℝ × ℝ × ℝ × ℝ :=
  let p := polarCoords c₁ c₂ y
  let r := collarRadialInv p.1 p.2.1
  (r.2,r.1,p.2.2.1,p.2.2.2)

theorem radialRead_left (c₁ c₂ : ℝ) (c : ℝ × ℝ × ℝ × ℝ)
    (h₁ : 0 < collarRadius1 c.1 c.2.1) (h₂ : 0 < collarRadius2 c.1 c.2.1)
    (ha : |c.2.2.1-c₁| < Real.pi) (hb : |c.2.2.2-c₂| < Real.pi) :
    radialRead c₁ c₂ (radialPolar c) = c := by
  have hn₁ : ‖(radialPolar c).1‖ = collarRadius1 c.1 c.2.1 := by
    simp [radialPolar,norm_smul,abs_of_pos h₁,norm_expI]
  have hn₂ : ‖(radialPolar c).2‖ = collarRadius2 c.1 c.2.1 := by
    simp [radialPolar,norm_smul,abs_of_pos h₂,norm_expI]
  have ha' : argAt c₁ (radialPolar c).1 = c.2.2.1 := argAt_polar h₁ ha
  have hb' : argAt c₂ (radialPolar c).2 = c.2.2.2 := argAt_polar h₂ hb
  simp only [radialRead,polarCoords,hn₁,hn₂,ha',hb',collarRadialInv_radius]

theorem radialRead_smooth {c₁ c₂ : ℝ} {y : Ambient}
    (hy : y ∈ phaseDom c₁ c₂) (hr : radRadicand (polarCoords c₁ c₂ y) ≠ 0) :
    ContDiffAt ℝ ∞ (radialRead c₁ c₂) y := by
  have hp := cda_polarCoords hy
  have hρ₁ := hp.fst
  have hρ₂ := hp.snd.fst
  have hσ := hρ₁.sub hρ₂
  have hm := (hρ₁.add hρ₂).sub (contDiffAt_const (c := 2*normalRadius))
  have hD : ContDiffAt ℝ ∞ (fun y =>
      (-2*(‖y.1‖+‖y.2‖-2*normalRadius)+
        Real.sqrt ((‖y.1‖+‖y.2‖-2*normalRadius)^2+3*(‖y.1‖-‖y.2‖)^2))/3) y :=
    ((contDiffAt_const.mul hm).add
      (((hm.pow 2).add (contDiffAt_const.mul (hσ.pow 2))).sqrt hr)).div_const 3
  exact hD.prodMk (hσ.prodMk (hp.snd.snd.fst.prodMk hp.snd.snd.snd))

/-- The true-depth polar realization is a local diffeomorphism wherever D>0
and both actual radii are positive. No fixed angular-window hypothesis. -/
theorem radialPolar_invertible (c : ℝ × ℝ × ℝ × ℝ)
    (hD : 0 < c.1) (h₁ : 0 < collarRadius1 c.1 c.2.1)
    (h₂ : 0 < collarRadius2 c.1 c.2.1) : (fderiv ℝ radialPolar c).IsInvertible := by
  let c₁ := c.2.2.1
  let c₂ := c.2.2.2
  have hp : radialPolar c ∈ phaseDom c₁ c₂ :=
    ⟨polar_slit h₁ (by simp [c₁,Real.pi_pos]),polar_slit h₂ (by simp [c₂,Real.pi_pos])⟩
  have hn₁ : ‖(radialPolar c).1‖ = collarRadius1 c.1 c.2.1 := by
    simp [radialPolar,norm_smul,abs_of_pos h₁,norm_expI]
  have hn₂ : ‖(radialPolar c).2‖ = collarRadius2 c.1 c.2.1 := by
    simp [radialPolar,norm_smul,abs_of_pos h₂,norm_expI]
  have hr : radRadicand (polarCoords c₁ c₂ (radialPolar c)) ≠ 0 := by
    unfold radRadicand polarCoords
    rw [hn₁,hn₂]
    exact (collar_radicand c.2.1 c.1 hD).ne'
  apply invertible_of_local_left (by simp [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex])
    (radialPolar_contDiffAt c hD.ne') (radialRead_smooth hp hr)
  have hc₁ : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => collarRadius1 x.1 x.2.1) := by
    unfold collarRadius1; fun_prop
  have hc₂ : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => collarRadius2 x.1 x.2.1) := by
    unfold collarRadius2; fun_prop
  have ha : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => |x.2.2.1-c₁|) := by fun_prop
  have hb : Continuous (fun x : ℝ × ℝ × ℝ × ℝ => |x.2.2.2-c₂|) := by fun_prop
  filter_upwards [(isOpen_lt continuous_const hc₁).mem_nhds h₁,
    (isOpen_lt continuous_const hc₂).mem_nhds h₂,
    (isOpen_lt ha continuous_const).mem_nhds (show |c.2.2.1-c₁| < Real.pi by simp [c₁,Real.pi_pos]),
    (isOpen_lt hb continuous_const).mem_nhds (show |c.2.2.2-c₂| < Real.pi by simp [c₂,Real.pi_pos])] with x hx₁ hx₂ hxa hxb
  exact radialRead_left c₁ c₂ x hx₁ hx₂ hxa hxb

end PCTS
end Poincare4D.ParentCollarLead
