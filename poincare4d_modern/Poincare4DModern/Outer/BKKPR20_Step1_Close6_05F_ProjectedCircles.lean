-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_ProjectedCircles.lean (sha256 e971a39d32c554de168c9e494aab9481faf5c4b2cab0ab45999e18881ba74240), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_OuterTransits
import Batteries.Tactic.OpenPrivate

/-! Exact projected attaching circles of the simultaneous birth edit.
The same angular parameter is used at every height in the outer transit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5
open private hasDerivAt_mkEuc5' from Poincare4DModern.Outer.BKKPR20_Step1_Close6_02A_BirthAdapted5D

private theorem w2_swarm_projected_level_curve
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (e : OpenPartialHomeomorph M Euc5)
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M)
    (z : ℝ → Euc5) (hz : ContDiff ℝ ∞ z)
    (hzt : ∀ θ, z θ ∈ e.target)
    (hzi : Set.InjOn z (Set.Ico 0 (2*Real.pi)))
    (hzd : ∀ θ, deriv z θ ≠ 0)
    (s : ℝ) (hs : s ∈ Set.Ioo l u)
    (hFz : ∀ θ, F (e.symm (z θ)) = s) :
    let _ := regularLevelChartedSpace hF hreg
    let g := fun θ => S.π_M4 (e.symm (z θ))
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ g ∧
    Set.InjOn g (Set.Ico 0 (2*Real.pi)) ∧
    (∀ θ d, d ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c} →
      g θ ∈ d.source → deriv (d ∘ g) θ ≠ 0) := by
  intro inst g
  let _ : IsManifold (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c} := (regular_level_is_smooth_4manifold hF hreg).1
  let α := fun θ => e.symm (z θ)
  have hαsm : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc5)) ∞ α :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp_contMDiff hz.contMDiff hzt)
  have hsm : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ g :=
    S.hπ_sm.comp_contMDiff hαsm (fun θ => by
      change l < F (α θ) ∧ F (α θ) < u
      rw [hFz θ]; exact hs)
  have hinv : ∀ θ, S.Ψ (g θ,s) = α θ := fun θ => by
    have hh := S.hUcol_inv (α θ) (by rw [hFz θ]; exact hs.1) (by rw [hFz θ]; exact hs.2)
    rwa [hFz θ] at hh
  refine ⟨hsm,?_,?_⟩
  · intro θ₁ h₁ θ₂ h₂ hEq
    apply hzi h₁ h₂
    have heq := congrArg (fun y => e (S.Ψ (y,s))) hEq
    change e (S.Ψ (g θ₁,s)) = e (S.Ψ (g θ₂,s)) at heq
    rw [hinv θ₁, hinv θ₂] at heq
    change e (e.symm (z θ₁)) = e (e.symm (z θ₂)) at heq
    rwa [e.right_inv (hzt θ₁),e.right_inv (hzt θ₂)] at heq
  · intro θ d hd hds hzero
    let G : Euc4 → Euc5 := fun y => e (S.Ψ (d.symm y,s))
    have htgt := d.map_source hds
    have hΨsm : ContMDiffAt (𝓘(ℝ,Euc4).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc5)) ∞ S.Ψ (d.symm (d (g θ)),s) := by
      apply S.hΨ_sm.contMDiffAt
      exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨Set.mem_univ _,hs⟩
    have hdsm := (contMDiffOn_symm_of_mem_maximalAtlas hd).contMDiffAt (d.open_target.mem_nhds htgt)
    have hpair : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4).prod 𝓘(ℝ,ℝ)) ∞
        (fun y : Euc4 => (d.symm y,s)) (d (g θ)) :=
      hdsm.prodMk contMDiffAt_const
    have hΨcomp := hΨsm.comp (d (g θ)) hpair
    have hecomp : S.Ψ (d.symm (d (g θ)),s) ∈ e.source := by
      rw [d.left_inv hds,hinv θ]
      exact e.map_target (hzt θ)
    have hGsm : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc5)) ∞ G (d (g θ)) := by
      have h1 : ContMDiffAt (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc5)) ∞ e (S.Ψ (d.symm (d (g θ)),s)) :=
        (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hecomp)
      exact h1.comp (d (g θ)) hΨcomp
    have hGd := hGsm.contDiffAt.differentiableAt (by simp) |>.hasFDerivAt
    have hdsmooth := ((contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt (d.open_source.mem_nhds hds)).comp θ (hsm θ)
    have hdd : HasDerivAt (d ∘ g) 0 θ := by
      rw [← hzero]
      exact hdsmooth.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
    have hcomp := hGd.comp_hasDerivAt θ hdd
    rw [map_zero] at hcomp
    have heq : z =ᶠ[𝓝 θ] (G ∘ (d ∘ g)) := by
      filter_upwards [hsm.continuous.continuousAt.eventually (d.open_source.mem_nhds hds)] with t ht
      change z t = e (S.Ψ (d.symm (d (g t)),s))
      rw [d.left_inv ht,hinv t]
      exact (e.right_inv (hzt t)).symm
    exact hzd θ ((hcomp.congr_of_eventuallyEq heq).deriv)

/-- Both local birth circles induce smooth embedded, regularly parametrized
circles at the common middle level, with a certified transit to an
unchanged point of the field. -/
theorem w2_swarm_birth_projected_outer_circle_5d
    {M ι : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X : SmoothVectorField 5 M}
    (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (hWpw : Pairwise (Disjoint on W))
    (hWstrip : ∀ i x, x ∈ W i → F x ∈ Set.Ioo l u)
    (i : ι) (top : Bool) :
    let _ := regularLevelChartedSpace hF hreg
    let r := if top then B.r_top i else B.r_bot i
    let h := Real.sqrt (B.R i ^ 2 - r ^ 2)
    let z := fun θ t => if top then mkEuc5 0 0 t (r*Real.cos θ) (r*Real.sin θ)
      else mkEuc5 (r*Real.cos θ) (r*Real.sin θ) t 0 0
    let k := B.ρ i ^ 2 + 7*B.δ i
    let τ := if top then h else -h
    let σ := if top then k else -k
    let g := fun θ => S.π_M4 ((B.e_box i).symm (z θ τ))
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ g ∧
    Function.Periodic g (2*Real.pi) ∧
    Set.InjOn g (Set.Ico 0 (2*Real.pi)) ∧
    (∀ θ d, d ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c} →
      g θ ∈ d.source → deriv (d ∘ g) θ ≠ 0) ∧
    (∀ θ, g θ = S.π_M4 ((B.e_box i).symm (z θ σ))) ∧
    (∀ θ, S.Ψ (g θ,F (p₀ i)+τ) = (B.e_box i).symm (z θ τ) ∧
      S.Ψ (g θ,F (p₀ i)+σ) = (B.e_box i).symm (z θ σ)) ∧
    (∀ θ j, (B.e_box i).symm (z θ τ) ∉ B.K_box j) := by
  intro inst r h z k τ σ g
  obtain ⟨hr,hk,hkh,hball,hcurv,hmem,hout⟩ := w2_swarm_birth_circular_outer_transits_5d B hWpw i top
  let a := if top then k else -h
  let b := if top then h else -k
  have hab : a ≤ b := by
    cases top
    · exact neg_le_neg hkh.le
    · exact hkh.le
  have hτ : τ ∈ Set.Icc a b := by
    cases top
    · exact ⟨le_rfl,hab⟩
    · exact ⟨hab,le_rfl⟩
  have hσ : σ ∈ Set.Icc a b := by
    cases top
    · exact ⟨hab,le_rfl⟩
    · exact ⟨le_rfl,hab⟩
  have hzt : ∀ θ, z θ τ ∈ (B.e_box i).target := fun θ => B.hcb_R i (hball θ τ hτ)
  have hFt : ∀ θ, F ((B.e_box i).symm (z θ τ)) = F (p₀ i)+τ := fun θ => (hmem θ τ hτ).2.1
  have hs : F (p₀ i)+τ ∈ Set.Ioo l u := by
    rw [← hFt 0]
    exact hWstrip i _ (hmem 0 τ hτ).1
  have hzsm : ContDiff ℝ ∞ (fun θ => z θ τ) := by
    cases top
    · exact contDiff_mkEuc5 (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul Real.contDiff_sin)
        contDiff_const contDiff_const contDiff_const
    · exact contDiff_mkEuc5 contDiff_const contDiff_const contDiff_const
        (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul Real.contDiff_sin)
  have hzi : Set.InjOn (fun θ => z θ τ) (Set.Ico 0 (2*Real.pi)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have hcs : Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂ := by
      cases top
      · have hc := congrArg (fun y : Euc5 => y 0) heq
        have hs := congrArg (fun y : Euc5 => y 1) heq
        change r*Real.cos θ₁ = r*Real.cos θ₂ at hc
        change r*Real.sin θ₁ = r*Real.sin θ₂ at hs
        exact ⟨mul_left_cancel₀ hr.ne' hc,mul_left_cancel₀ hr.ne' hs⟩
      · have hc := congrArg (fun y : Euc5 => y 3) heq
        have hs := congrArg (fun y : Euc5 => y 4) heq
        change r*Real.cos θ₁ = r*Real.cos θ₂ at hc
        change r*Real.sin θ₁ = r*Real.sin θ₂ at hs
        exact ⟨mul_left_cancel₀ hr.ne' hc,mul_left_cancel₀ hr.ne' hs⟩
    obtain ⟨m,hm⟩ := exists_int_two_pi_of_cos_sin_eq hcs.1 hcs.2
    have hm0 : m = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hmneg | hmpos
      · have hmle : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        nlinarith [Real.pi_pos,h₁.1,h₁.2,h₂.1,h₂.2,
          mul_le_mul_of_nonneg_right hmle (show 0 ≤ 2*Real.pi by positivity)]
      · have hmge : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith [Real.pi_pos,h₁.1,h₁.2,h₂.1,h₂.2,
          mul_le_mul_of_nonneg_right hmge (show 0 ≤ 2*Real.pi by positivity)]
    simpa [hm0] using hm
  have hzd : ∀ θ, deriv (fun t => z t τ) θ ≠ 0 := by
    intro θ hzero
    have hd : HasDerivAt (fun t => z t τ)
        (if top then mkEuc5 0 0 0 (r*(-Real.sin θ)) (r*Real.cos θ)
          else mkEuc5 (r*(-Real.sin θ)) (r*Real.cos θ) 0 0 0) θ := by
      cases top
      · exact hasDerivAt_mkEuc5' ((Real.hasDerivAt_cos θ).const_mul r)
          ((Real.hasDerivAt_sin θ).const_mul r) (hasDerivAt_const θ _) (hasDerivAt_const θ _) (hasDerivAt_const θ _)
      · exact hasDerivAt_mkEuc5' (hasDerivAt_const θ _) (hasDerivAt_const θ _) (hasDerivAt_const θ _)
          ((Real.hasDerivAt_cos θ).const_mul r) ((Real.hasDerivAt_sin θ).const_mul r)
    rw [hd.deriv] at hzero
    have hnorm : ‖(if top then mkEuc5 0 0 0 (r*(-Real.sin θ)) (r*Real.cos θ)
          else mkEuc5 (r*(-Real.sin θ)) (r*Real.cos θ) 0 0 0)‖^2 = r^2 := by
      rw [norm_sq_euc5]
      cases top <;> simp
      all_goals nlinarith [congrArg (fun v : ℝ => r^2*v) (Real.sin_sq_add_cos_sq θ)]
    rw [hzero,norm_zero] at hnorm
    nlinarith [sq_pos_of_pos hr]
  obtain ⟨hsm,hinj,himm⟩ := w2_swarm_projected_level_curve S (B.e_box i) (B.he_ma i)
    (fun θ => z θ τ) hzsm hzt hzi hzd _ hs hFt
  have heq : ∀ θ, g θ = S.π_M4 ((B.e_box i).symm (z θ σ)) := by
    intro θ
    have ha := hWstrip i _ (hmem θ a ⟨le_rfl,hab⟩).1
    have hb := hWstrip i _ (hmem θ b ⟨hab,le_rfl⟩).1
    have h := w2_swarm_strip_collinear_projection hnn S hband hab (hcurv θ).1 ha.1 hb.2
    cases top
    · exact h
    · exact h.symm
  refine ⟨hsm,?_,hinj,himm,heq,?_,hout⟩
  · intro θ
    dsimp [g,z]
    cases top <;> simp
  · intro θ
    have hτW := hWstrip i _ (hmem θ τ hτ).1
    have hσW := hWstrip i _ (hmem θ σ hσ).1
    refine ⟨?_,?_⟩
    · rw [← hFt θ]
      exact S.hUcol_inv _ hτW.1 hτW.2
    · rw [heq θ, ← (hmem θ σ hσ).2.1]
      exact S.hUcol_inv _ hσW.1 hσW.2

#print axioms w2_swarm_birth_projected_outer_circle_5d
end Poincare4DModern.Outer.Close6
