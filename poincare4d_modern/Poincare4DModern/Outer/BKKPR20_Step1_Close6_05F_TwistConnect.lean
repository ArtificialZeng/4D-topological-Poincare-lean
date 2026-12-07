-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_TwistConnect.lean (sha256 db75423579ad38ea5509e1b6d8cad74aa2bab169b1eed208c311879ffba982a8), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_BeltBirths

/-! Transfer the exact original strip to a regular height window of the
born field and realize the scheduled parameter-preserving twists there. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- If a height band is unchanged by the births (or any other compact
edits), the original smooth strip product gives the exact normalized
field equations in the band for the edited pair. -/
theorem w2_swarm_transfer_regular_strip_5d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F g : M → ℝ}
    {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    {X Y : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {lo hi : ℝ} (hlo : l ≤ lo) (hhi : hi ≤ u)
    (hagree : ∀ x, F x ∈ Set.Ioo lo hi ∨ g x ∈ Set.Ioo lo hi →
      g x = F x ∧ Y.toFun x = X.toFun x) :
    let _ := regularLevelChartedSpace hF hreg
    ContMDiffOn (𝓘(ℝ,Euc4).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc5)) ∞ S.Ψ (Set.univ ×ˢ Set.Ioo lo hi) ∧
    ContMDiffOn (𝓘(ℝ,Euc5)) (𝓘(ℝ,Euc4)) ∞ S.π_M4 (g ⁻¹' Set.Ioo lo hi) ∧
    (∀ y s, s ∈ Set.Ioo lo hi → S.π_M4 (S.Ψ (y,s)) = y ∧ g (S.Ψ (y,s)) = s) ∧
    (∀ x, g x ∈ Set.Ioo lo hi → S.Ψ (S.π_M4 x,g x) = x) ∧
    (∀ x, g x ∈ Set.Ioo lo hi → 0 < Y.lieDeriv g x) ∧
    (∀ y s, s ∈ Set.Ioo lo hi →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc5)) ∞ M, S.Ψ (y,s) ∈ e.source →
      HasDerivAt (fun τ => e (S.Ψ (y,τ)))
        ((Y.lieDeriv g (S.Ψ (y,s)))⁻¹ • chartVec e Y.toFun (e (S.Ψ (y,s)))) s) := by
  intro inst
  let _ := (regular_level_is_smooth_4manifold hF hreg).1
  have hsub : Set.Ioo lo hi ⊆ Set.Ioo l u := Set.Ioo_subset_Ioo hlo hhi
  have hlie : ∀ x, F x ∈ Set.Ioo lo hi → Y.lieDeriv g x = X.lieDeriv F x := by
    intro x hx
    have hev : g =ᶠ[𝓝 x] F := Filter.eventually_of_mem
      ((isOpen_Ioo.preimage hF.continuous).mem_nhds hx) (fun z hz => (hagree z (Or.inl hz)).1)
    unfold SmoothVectorField.lieDeriv
    rw [(hagree x (Or.inl hx)).2, mfderivReal_congr_of_eventuallyEq hev]
  refine ⟨S.hΨ_sm.mono (fun _ hx => ⟨hx.1,hsub hx.2⟩),
    S.hπ_sm.mono (fun x hx => ?_),?_,?_,?_,?_⟩
  · have h := (hagree x (Or.inr hx)).1
    have hx' : F x ∈ Set.Ioo lo hi := by rwa [← h]
    exact hsub hx'
  · intro y s hs
    have h := S.hΨ_inv y s (hsub hs)
    exact ⟨h.1, ((hagree _ (Or.inl (by rw [h.2]; exact hs))).1).trans h.2⟩
  · intro x hx
    have he := (hagree x (Or.inr hx)).1
    have hx' : F x ∈ Set.Ioo l u := hsub (by rwa [← he])
    rw [he]
    exact S.hUcol_inv x hx'.1 hx'.2
  · intro x hx
    have he := (hagree x (Or.inr hx)).1
    have hx' : F x ∈ Set.Ioo lo hi := by rwa [← he]
    rw [hlie x hx']
    exact hband x (hsub hx').1 (hsub hx').2
  · intro y s hs e he hes
    have h := S.hΨ_inv y s (hsub hs)
    have hx : F (S.Ψ (y,s)) ∈ Set.Ioo lo hi := by rw [h.2]; exact hs
    rw [hlie _ hx]
    have hcv : chartVec e Y.toFun (e (S.Ψ (y,s))) = chartVec e X.toFun (e (S.Ψ (y,s))) := by
      unfold chartVec
      rw [e.left_inv hes,(hagree _ (Or.inl hx)).2]
    rw [hcv]
    exact S.hΨ_flow y s (hsub hs) e he hes

/-- A born field has the required unchanged regular bands whenever both
the original and edited support heights are disjoint from the band. -/
theorem w2_swarm_birth_agreement_off_height_windows_5d
    {M ι : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F : M → ℝ} {X : SmoothVectorField 5 M}
    {p₀ : ι → M} {W : ι → Set M} {η : ι → ℝ}
    (B : W2SwarmTransitBirthData5D F X p₀ W η)
    (J : Set ℝ)
    (hK : ∀ i x, x ∈ B.K_box i → F x ∉ J ∧ B.F_born x ∉ J) :
    ∀ x, F x ∈ J ∨ B.F_born x ∈ J →
      B.F_born x = F x ∧ B.X_born.toFun x = X.toFun x := by
  intro x hx
  have hout : ∀ i, x ∉ B.K_box i := fun i hi =>
    hx.elim (hK i x hi).1 (hK i x hi).2
  exact ⟨B.hF_out x hout,B.hX_out x hout⟩

/-- A constant phase change preserves smoothness, the injective periodic
parameter, and immersion. The angular shift by pi/2 is used to match
the exact cross-vector convention of the cancellation engine. -/
theorem w2_swarm_rephase_circle_4d
    {N : Type} [MetricSpace N] [ChartedSpace Euc4 N] [IsManifold (𝓘(ℝ,Euc4)) ∞ N]
    (γ : ℝ → N)
    (hsm : ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ γ)
    (hper : Function.Periodic γ (2*Real.pi))
    (hinj : Set.InjOn γ (Set.Ico 0 (2*Real.pi)))
    (himm : ∀ θ d, d ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ N →
      γ θ ∈ d.source → deriv (d ∘ γ) θ ≠ 0)
    (s : ℝ) :
    let g := fun θ => γ (θ+s)
    ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ g ∧
    Function.Periodic g (2*Real.pi) ∧
    Set.InjOn g (Set.Ico 0 (2*Real.pi)) ∧
    (∀ θ d, d ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ N →
      g θ ∈ d.source → deriv (d ∘ g) θ ≠ 0) := by
  intro g
  have hP : 0 < 2*Real.pi := by positivity
  refine ⟨hsm.comp (contMDiff_id.add contMDiff_const), ?_, ?_, ?_⟩
  · intro θ
    dsimp [g]
    rw [show θ + 2*Real.pi+s = (θ+s)+2*Real.pi by ring, hper]
  · intro θ₁ h₁ θ₂ h₂ he
    let x := toIcoMod hP 0 (θ₁+s)
    let y := toIcoMod hP 0 (θ₂+s)
    have hx := toIcoMod_mem_Ico' hP (θ₁+s)
    have hy := toIcoMod_mem_Ico' hP (θ₂+s)
    obtain ⟨m,hm⟩ := ((toIcoMod_eq_iff hP).mp (show toIcoMod hP 0 (θ₁+s) = x from rfl)).2
    obtain ⟨n,hn⟩ := ((toIcoMod_eq_iff hP).mp (show toIcoMod hP 0 (θ₂+s) = y from rfl)).2
    have hγx : γ (θ₁+s) = γ x := by rw [hm]; exact hper.zsmul m x
    have hγy : γ (θ₂+s) = γ y := by rw [hn]; exact hper.zsmul n y
    have hxy : x = y := hinj hx hy (hγx.symm.trans (he.trans hγy))
    rw [hxy,zsmul_eq_mul] at hm
    rw [zsmul_eq_mul] at hn
    have hmn : m = n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((m:ℝ)+1) ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
        nlinarith [h₁.1,h₁.2,h₂.1,h₂.2,mul_le_mul_of_nonneg_right hle hP.le]
      · have hle : ((n:ℝ)+1) ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
        nlinarith [h₁.1,h₁.2,h₂.1,h₂.2,mul_le_mul_of_nonneg_right hle hP.le]
    rw [hmn] at hm
    linarith
  · intro θ d hd hds
    have hcd : ContMDiffAt 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (d ∘ γ) (θ+s) :=
      ((contMDiffOn_of_mem_maximalAtlas hd).contMDiffAt (d.open_source.mem_nhds
        (show γ (θ+s) ∈ d.source from hds))).comp (θ+s) (hsm (θ+s))
    have hder := hcd.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
    have hshift : HasDerivAt (fun t : ℝ => t+s) 1 θ := (hasDerivAt_id θ).add_const s
    have h := hder.scomp θ hshift
    rw [one_smul] at h
    have hEq : deriv (d ∘ g) θ = deriv (d ∘ γ) (θ+s) := h.deriv
    rw [hEq]
    exact himm _ d hd hds

#print axioms w2_swarm_transfer_regular_strip_5d
#print axioms w2_swarm_birth_agreement_off_height_windows_5d
#print axioms w2_swarm_rephase_circle_4d
end Poincare4DModern.Outer.Close6
