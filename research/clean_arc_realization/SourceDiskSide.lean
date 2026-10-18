import SourceBoundaryNormalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The actual disk-side inequality for the constructed source
normalization. Matching the boundary curve alone is insufficient: the
outward derivative is used and the whole local side is proved. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.CleanArcRealization
open Set Metric Topology Function Filter
open scoped ContDiff Manifold

private def horizontal (u x : ℝ) : Plane := (x : Plane)+(u : Plane)*Complex.I

private theorem horizontal_hasDeriv (u x : ℝ) :
    HasDerivAt (horizontal u) 1 x := by
  exact (Complex.ofRealCLM.hasFDerivAt.hasDerivAt).add_const _

/-- Positive actual outward derivative and the literal boundary values give
both sides of the source-disk inequality on a genuine open neighborhood. -/
theorem exists_horizontal_side_window {g : Plane → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hb : ∀ u : ℝ,g (1+(u : Plane)*Complex.I)=1)
    (hpos : 0<fderiv ℝ g 1 1) :
    ∃ ε : ℝ,0<ε ∧ ∀ z : Plane,‖z-1‖<ε → (g z≤1 ↔ z.re≤1) := by
  let A : Plane → ℝ := fun z => fderiv ℝ g z 1
  have hA : Continuous A :=
    (hg.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hA).mem_nhds hpos)
  let ε := δ/4
  have hε : 0<ε := by dsimp [ε]; positivity
  refine ⟨ε,hε,?_⟩
  intro z hz
  have hy : |z.im|<ε := by
    have h := (Complex.abs_im_le_norm (z-1)).trans_lt hz
    simpa using h
  have hx : |z.re-1|<ε := by
    have h := (Complex.abs_re_le_norm (z-1)).trans_lt hz
    simpa using h
  let J := Icc (1-ε) (1+ε)
  have hzJ : z.re∈J := by constructor <;> linarith [(abs_lt.mp hx).1,(abs_lt.mp hx).2]
  have h1J : (1 : ℝ)∈J := ⟨by linarith,by linarith⟩
  have hmono : StrictMonoOn (fun x : ℝ => g (horizontal z.im x)) J := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hg.continuous.comp (Complex.continuous_ofReal.add continuous_const)).continuousOn
    intro x hxJ
    have hxI : x∈J := interior_subset hxJ
    have hp : horizontal z.im x∈ball 1 δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      have hnorm := Complex.norm_le_abs_re_add_abs_im (horizontal z.im x-1)
      have hxr : |x-1|≤ε := abs_le.mpr ⟨by linarith [hxI.1],by linarith [hxI.2]⟩
      have hnorm' : ‖horizontal z.im x-1‖≤|x-1|+|z.im| := by
        simpa [horizontal] using hnorm
      dsimp [ε] at hxr hy
      linarith
    have hd := (hg.differentiable (by simp) (horizontal z.im x)).hasFDerivAt.comp_hasDerivAt
      x (horizontal_hasDeriv z.im x)
    change 0<deriv (g ∘ horizontal z.im) x
    exact hd.deriv.symm ▸ hδsub hp
  have he : horizontal z.im z.re=z := by apply Complex.ext <;> simp [horizontal]
  have hb' : g (horizontal z.im 1)=1 := by simpa [horizontal] using hb z.im
  simpa only [he,hb'] using hmono.le_iff_le hzJ h1J

/-- Whole source normalization has the correct actual closed-unit-disk
side near the boundary endpoint. The derivative in the hypothesis is the
actual derivative of the squared norm, not an asserted side condition. -/
theorem exists_normalized_disk_side_window
    (σ : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hσ : ContDiff ℝ ∞ (σ : Plane → Plane))
    (hb : ∀ u : ℝ,‖σ (1+(u : Plane)*Complex.I)‖=1)
    (hpos : 0<fderiv ℝ (fun z : Plane => Complex.normSq (σ z)) 1 1) :
    ∃ ε : ℝ,0<ε ∧ ∀ z : Plane,‖z-1‖<ε → (‖σ z‖≤1 ↔ z.re≤1) := by
  have hg : ContDiff ℝ ∞ (fun z : Plane => Complex.normSq (σ z)) := by
    change ContDiff ℝ ∞ (fun z : Plane => (σ z).re*(σ z).re+(σ z).im*(σ z).im)
    exact ((Complex.reCLM.contDiff.comp hσ).mul (Complex.reCLM.contDiff.comp hσ)).add
      ((Complex.imCLM.contDiff.comp hσ).mul (Complex.imCLM.contDiff.comp hσ))
  obtain ⟨ε,hε,he⟩ := exists_horizontal_side_window hg
    (fun u => by rw [Complex.normSq_eq_norm_sq,hb u]; norm_num) hpos
  refine ⟨ε,hε,fun z hz => ?_⟩
  rw [← he z hz,Complex.normSq_eq_norm_sq]
  constructor
  · intro hn; nlinarith [norm_nonneg (σ z)]
  · intro hn; nlinarith [norm_nonneg (σ z)]

/-- A regular one-sided approach to a boundary value determines the sign
of its actual nonzero derivative; no inward/outward side assertion is given. -/
theorem derivative_pos_of_inside_left {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hinside : ∀ t∈Ico (0 : ℝ) 1,g t<g 1)
    (htrans : deriv g 1≠0) : 0<deriv g 1 := by
  by_contra hn
  have hneg : deriv g 1<0 := lt_of_le_of_ne (le_of_not_gt hn) htrans
  have hd : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hd continuous_const).mem_nhds hneg)
  let ε := min δ 1/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεδ : ε<δ := (half_lt_self (lt_min hδ (by norm_num))).trans_le (min_le_left _ _)
  have hε1 : ε≤1/2 := by dsimp [ε]; exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hmono : StrictAntiOn g (Icc (1-ε) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hg.continuous.continuousOn
    intro x hx
    have hh : x∈Icc (1-ε) 1 := interior_subset hx
    apply hδsub
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith [hh.2])]
    linarith [hh.1]
  have hless := hmono ⟨by rfl,by linarith⟩ ⟨by linarith,by rfl⟩ (by linarith : 1-ε<1)
  have hin := hinside (1-ε) ⟨by linarith,by linarith⟩
  exact (lt_asymm hless hin)

/-- Actual source-side predicate on one open neighborhood of the *whole*
central arc. Near the exit it follows from the derivative theorem; away
from the exit it follows from the actual original arc being inside the disk. -/
theorem exists_whole_normalized_disk_side
    (σ : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞)
    (hσ : ContDiff ℝ ∞ (σ : Plane → Plane))
    (α : ℝ → Plane) (hα : ContDiff ℝ ∞ α)
    (haxis : ∀ t : ℝ,σ (t : Plane)=α t)
    (hsource : ∀ t∈Icc (0 : ℝ) 1,(t : Plane)∈σ.source)
    (hinside : ∀ t∈Ico (0 : ℝ) 1,‖α t‖<1)
    (hb : ∀ u : ℝ,‖σ (1+(u : Plane)*Complex.I)‖=1)
    (htrans : deriv (fun t : ℝ => Complex.normSq (α t)) 1≠0) :
    ∃ V : Set Plane,IsOpen V ∧ V⊆σ.source ∧
      (∀ t∈Icc (0 : ℝ) 1,(t : Plane)∈V) ∧
      (∀ z∈V,‖σ z‖≤1 ↔ z.re≤1) := by
  have hq : ContDiff ℝ ∞ (fun t : ℝ => Complex.normSq (α t)) := by
    change ContDiff ℝ ∞ (fun t : ℝ => (α t).re*(α t).re+(α t).im*(α t).im)
    exact ((Complex.reCLM.contDiff.comp hα).mul (Complex.reCLM.contDiff.comp hα)).add
      ((Complex.imCLM.contDiff.comp hα).mul (Complex.imCLM.contDiff.comp hα))
  have hqinside : ∀ t∈Ico (0 : ℝ) 1,Complex.normSq (α t)<Complex.normSq (α 1) := by
    intro t ht
    have h1 : ‖α 1‖=1 := (congrArg norm (haxis 1)).symm.trans (by simpa using hb 0)
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,h1]
    nlinarith [norm_nonneg (α t),hinside t ht]
  have hposα := derivative_pos_of_inside_left hq hqinside htrans
  have hg : ContDiff ℝ ∞ (fun z : Plane => Complex.normSq (σ z)) := by
    change ContDiff ℝ ∞ (fun z : Plane => (σ z).re*(σ z).re+(σ z).im*(σ z).im)
    exact ((Complex.reCLM.contDiff.comp hσ).mul (Complex.reCLM.contDiff.comp hσ)).add
      ((Complex.imCLM.contDiff.comp hσ).mul (Complex.imCLM.contDiff.comp hσ))
  have hder : fderiv ℝ (fun z : Plane => Complex.normSq (σ z)) 1 1=
      deriv (fun t : ℝ => Complex.normSq (α t)) 1 := by
    have hd := (hg.differentiable (by simp) (1 : Plane)).hasFDerivAt.comp_hasDerivAt
      1 (Complex.ofRealCLM.hasFDerivAt.hasDerivAt)
    change HasDerivAt (fun t : ℝ => Complex.normSq (σ (t : Plane)))
      (fderiv ℝ (fun z : Plane => Complex.normSq (σ z)) 1 1) 1 at hd
    have he : (fun t : ℝ => Complex.normSq (σ (t : Plane)))=(fun t : ℝ => Complex.normSq (α t)) :=
      funext (fun t => congrArg Complex.normSq (haxis t))
    rw [he] at hd
    exact hd.deriv.symm
  obtain ⟨ε,hε,hside⟩ := exists_normalized_disk_side_window σ hσ hb (hder ▸ hposα)
  let V : Set Plane := σ.source∩((σ ⁻¹' ball 0 1 ∩ {z : Plane | z.re<1})∪ball 1 ε)
  have hV : IsOpen V := σ.open_source.inter
    (((isOpen_ball.preimage hσ.continuous).inter (isOpen_lt Complex.continuous_re continuous_const)).union isOpen_ball)
  refine ⟨V,hV,inter_subset_left,?_,?_⟩
  · intro t ht
    refine ⟨hsource t ht,?_⟩
    by_cases he : t=1
    · subst t
      exact Or.inr (by simpa using hε)
    · left
      have ht' : t∈Ico (0 : ℝ) 1 := ⟨ht.1,lt_of_le_of_ne ht.2 he⟩
      exact ⟨by simpa [Metric.mem_ball,haxis] using hinside t ht',by simpa using ht'.2⟩
  · intro z hz
    rcases hz.2 with hleft|hright
    · have hnorm : ‖σ z‖<1 := by simpa [Metric.mem_ball] using hleft.1
      exact ⟨fun _ => hleft.2.le,fun _ => hnorm.le⟩
    · exact hside z (by simpa [Metric.mem_ball,dist_eq_norm] using hright)

end Poincare4D.CleanArcRealization
