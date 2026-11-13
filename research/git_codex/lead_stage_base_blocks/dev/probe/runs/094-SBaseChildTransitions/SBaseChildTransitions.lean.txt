import SBaseBlockChartsFamily

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped Manifold ContDiff
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius)
open FiniteKinkPorts (outerRadius)
open InteriorHalfSpace (E4)
open SmoothStageLead (argNear)
open ThreeStageSmoothAtlas (expI)

/-- Unwrapped normal angle of the frozen child coordinate. -/
def childAngle (tw : ℤ) (y : E4) : ℝ := 2*Real.pi*(tw:ℝ)*y 1+y 3

theorem childF_coordinates (n : ℕ) (tw : ℤ) (δ : ℝ) (y : E4) :
    childF n tw δ y = ((outerRadius n-y 2) • expI (2*Real.pi*y 1),
      ((normalRadius/δ)*(δ-y 0)) • expI (childAngle tw y)) := by
  apply Prod.ext
  · rfl
  · change ThreeStageSmoothAtlas.eArg (y 1)^tw *
      ((normalRadius/δ) • ((δ-y 0) • expI (y 3))) = _
    rw [ThreeStageSmoothAtlas.eArg_zpow,smul_smul,mul_smul_comm]
    congr 1
    unfold expI
    rw [ThreeStageSmoothAtlas.circleExp_mul]
    congr 2
    unfold childAngle
    ring

/-- Height and base coordinates of the child-to-normal transition. -/
theorem child_normal_coordinates (n : ℕ) (tw : ℤ) (δ γ : ℝ) (hδ : 0<δ) (y : E4) (hy : y 0<δ) :
    normalG γ (childF n tw δ y) =
      !₂[(normalRadius/δ)*y 0, ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).re,
        ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).im,
        argNear γ (((normalRadius/δ)*(δ-y 0)) • expI (childAngle tw y))-γ] := by
  have hr : 0<(normalRadius/δ)*(δ-y 0) := mul_pos (div_pos (by norm_num [normalRadius]) hδ) (sub_pos.mpr hy)
  rw [childF_coordinates]
  ext i
  fin_cases i
  · change normalRadius-‖((normalRadius/δ)*(δ-y 0)) • expI (childAngle tw y)‖ = (normalRadius/δ)*y 0
    rw [norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one,Real.norm_of_nonneg hr.le]
    field_simp
    ring
  · rfl
  · rfl
  · rfl

/-- The integer branch is fixed on a neighborhood, with an explicit transition. -/
theorem child_normal_local_branch (n : ℕ) (tw : ℤ) (δ γ : ℝ) (hδ : 0<δ) (u : E4) (hu : u 0<δ)
    (ha : |argNear γ (childF n tw δ u).2-γ|<Real.pi) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 u,
      normalG γ (childF n tw δ y) =
        !₂[(normalRadius/δ)*y 0, ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).re,
          ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).im,
          childAngle tw y-(k:ℝ)*(2*Real.pi)-γ] := by
  let ρ : ℝ := (normalRadius/δ)*(δ-u 0)
  have hρ : 0<ρ := mul_pos (div_pos (by norm_num [normalRadius]) hδ) (sub_pos.mpr hu)
  have hz : (childF n tw δ u).2=ρ • expI (childAngle tw u) := congrArg Prod.snd (childF_coordinates n tw δ u)
  have hn : ‖(childF n tw δ u).2‖=ρ := by
    rw [hz,norm_smul,ThreeStageSmoothAtlas.norm_expI,mul_one,Real.norm_of_nonneg hρ.le]
  have he : Circle.exp (childAngle tw u)=Circle.exp (argNear γ (childF n tw δ u).2) := by
    apply Subtype.ext
    apply mul_left_cancel₀ (show (ρ:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (ne_of_gt hρ))
    have hh := ThreeStageSmoothAtlas.norm_smul_argAt γ (childF n tw δ u).2
    rw [hn,hz] at hh
    rw [hz]
    simpa only [Complex.real_smul,expI,SmoothStageLead.argNear,ThreeStageSmoothAtlas.argAt] using hh.symm
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp he
  have hk' : |childAngle tw u-(k:ℝ)*(2*Real.pi)-γ|<Real.pi := by rw [hk]; simpa using ha
  have hc : Continuous (fun y : E4 => |childAngle tw y-(k:ℝ)*(2*Real.pi)-γ|) := by unfold childAngle; fun_prop
  have hv : ∀ᶠ y in 𝓝 u, |childAngle tw y-(k:ℝ)*(2*Real.pi)-γ|<Real.pi :=
    (isOpen_lt hc continuous_const).mem_nhds hk'
  have h0 : ∀ᶠ y in 𝓝 u,y 0<δ := (isOpen_lt (by fun_prop) continuous_const).mem_nhds hu
  refine ⟨k,?_⟩
  filter_upwards [hv,h0] with y hy hy0
  rw [child_normal_coordinates n tw δ γ hδ y hy0]
  have he' : expI (childAngle tw y-(k:ℝ)*(2*Real.pi))=expI (childAngle tw y) := by
    apply congrArg (fun z : Circle => (z:ℂ))
    apply Circle.exp_eq_exp.mpr
    refine ⟨-k,?_⟩
    push_cast
    ring
  have hr : 0<(normalRadius/δ)*(δ-y 0) := mul_pos (div_pos (by norm_num [normalRadius]) hδ) (sub_pos.mpr hy0)
  have harg : argNear γ (((normalRadius/δ)*(δ-y 0)) • expI (childAngle tw y)) =
      childAngle tw y-(k:ℝ)*(2*Real.pi) := by
    rw [← he']
    exact ThreeStageSmoothAtlas.argAt_polar hr hy
  rw [harg]

/-- Exact transition with any normal chart satisfying the frozen formula. -/
theorem child_normal_chart_transition {n : ℕ} (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0<δ) (hε0 : 0<ε) (hε : ε<1/16) (τ θ : ℝ)
    (c : ℂ) (γ η : ℝ) (hη : η<normalRadius) (e : Chart sign) (he : NormalChart sign c γ η e)
    (y : E4) (hy : y ∈ (𝓡∂ 4).symm ⁻¹' ((childChart sign hδ hε0 hε τ θ).symm ≫ₕ e).source ∩ range (𝓡∂ 4)) :
    ((𝓡∂ 4) ∘ ((childChart sign hδ hε0 hε τ θ).symm ≫ₕ e) ∘ (𝓡∂ 4).symm) y =
      normalG γ (childF n (FiniteCorrectedOuterMark.correction sign) δ y) :=
  outside_transition_formula sign _ _ _ _ (childOutsideCoordinates sign hδ hε0 hε τ θ).inverse
    (normalOutsideCoordinates sign c γ η hη e he.1 he.2.1).forward y hy

/-- A fixed integer branch gives the actual chart transition on each overlap neighborhood. -/
theorem child_normal_chart_local_branch {n : ℕ} (sign : Fin n → Bool) {δ ε : ℝ}
    (hδ : 0<δ) (hε0 : 0<ε) (hε : ε<1/16) (τ θ : ℝ)
    (c : ℂ) (γ η : ℝ) (hη : η<normalRadius) (e : Chart sign) (he : NormalChart sign c γ η e)
    (u : E4) (hu : u ∈ (𝓡∂ 4).symm ⁻¹' ((childChart sign hδ hε0 hε τ θ).symm ≫ₕ e).source ∩ range (𝓡∂ 4)) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 u,
      y ∈ (𝓡∂ 4).symm ⁻¹' ((childChart sign hδ hε0 hε τ θ).symm ≫ₕ e).source ∩ range (𝓡∂ 4) →
      ((𝓡∂ 4) ∘ ((childChart sign hδ hε0 hε τ θ).symm ≫ₕ e) ∘ (𝓡∂ 4).symm) y =
        !₂[(normalRadius/δ)*y 0, ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).re,
          ((outerRadius n-y 2) • expI (2*Real.pi*y 1)).im,
          childAngle (FiniteCorrectedOuterMark.correction sign) y-(k:ℝ)*(2*Real.pi)-γ] := by
  have hu' := hu.1
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hu'
  have huv : ((𝓡∂ 4).symm u).val=u := (𝓡∂ 4).right_inv hu.2
  have hu0 : u 0<δ := by
    have hh := hu'.1
    rw [childChart_target] at hh
    simpa only [huv] using hh.1
  have harg : |argNear γ (childF n (FiniteCorrectedOuterMark.correction sign) δ u).2-γ|<Real.pi := by
    have hh := e.map_source hu'.2
    rw [he.1] at hh
    have hf := child_normal_chart_transition sign hδ hε0 hε τ θ c γ η hη e he u hu
    change (e ((childChart sign hδ hε0 hε τ θ).symm ((𝓡∂ 4).symm u))).val = _ at hf
    change |(normalG γ (childF n (FiniteCorrectedOuterMark.correction sign) δ u)) 3|<Real.pi
    rw [← hf]
    exact hh.2.2.2
  obtain ⟨k,hk⟩ := child_normal_local_branch n (FiniteCorrectedOuterMark.correction sign) δ γ hδ u hu0 harg
  refine ⟨k,?_⟩
  filter_upwards [hk] with y hy hdom
  rw [child_normal_chart_transition sign hδ hε0 hε τ θ c γ η hη e he y hdom]
  exact hy

end Poincare4D.SBase
