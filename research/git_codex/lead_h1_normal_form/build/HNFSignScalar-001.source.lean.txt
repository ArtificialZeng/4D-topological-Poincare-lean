import HNFSignAnnulus
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The annular radial estimate and compact inner-core negativity give exact local sign control. -/
theorem HNFsign_scalar {Z : Set F} (hZ : (0 : F) ∈ Z) {f : E × F → ℝ} (c : ℝ)
    (hf : ContDiffOn ℝ ∞ f (HNFsignRegion (E := E) Z))
    (hu : UniqueDiffOn ℝ (HNFsignRegion (E := E) Z))
    (ht : ∀ θ : E, ‖θ‖ = 1 →
      0 < fderivWithin ℝ f (HNFsignRegion (E := E) Z) (θ,0) (θ,0))
    (hz : ∀ θ : E, ‖θ‖ = 1 → ∀ z ∈ Z, ‖z‖ ≤ 40 → f (θ,z) = c)
    (hn : ∀ x : E, ‖x‖ < 1 → f (x,0) < c) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ b : ℝ, 0 < b ∧
      ∀ x : E, ∀ z ∈ Z, ‖x‖ < 1+a → ‖z‖ < b →
      (c ≤ f (x,z) ↔ 1 ≤ ‖x‖ ^ 2) := by
  obtain ⟨a,ha,ha1,b₀,hb₀,hb₀40,hmono⟩ := HNFsign_annulus hZ hf hu ht
  let D : Set (E × F) := HNFsignRegion (E := E) Z
  let K : Set (E × F) := closedBall (0 : E) (1-a) ×ˢ ({0} : Set F)
  have hK : IsCompact K := (isCompact_closedBall 0 (1-a)).prod isCompact_singleton
  have hKD : K ⊆ D := by
    rintro ⟨x,z⟩ ⟨hx,hz0⟩
    have hx' : ‖x‖ ≤ 1-a := by simpa using hx
    have hzz : z = 0 := by simpa using hz0
    subst z
    exact ⟨by linarith,hZ,by simp⟩
  have hKn : MapsTo f K (Iio c) := by
    rintro ⟨x,z⟩ ⟨hx,hz0⟩
    have hx' : ‖x‖ ≤ 1-a := by simpa using hx
    have hzz : z = 0 := by simpa using hz0
    subst z
    exact hn x (by linarith)
  obtain ⟨ε,hε,hinner⟩ := HNFcompact_tube hK hKD hf.continuousOn isOpen_Iio hKn
  let b : ℝ := min b₀ (ε/2)
  have hb : 0 < b := lt_min hb₀ (by positivity)
  refine ⟨a,ha,ha1,b,hb,?_⟩
  intro x z hzZ hx hzb
  have hzb₀ : ‖z‖ < b₀ := lt_of_lt_of_le hzb (min_le_left _ _)
  have hzε : ‖z‖ < ε := lt_of_lt_of_le hzb
    (le_trans (min_le_right _ _) (by linarith))
  have hnz : ‖z‖ < 40 := lt_trans hzb₀ hb₀40
  have hw : (x,z) ∈ D := ⟨by linarith,hzZ,hnz.le⟩
  by_cases hxi : ‖x‖ ≤ 1-a
  · have hneg : f (x,z) < c := hinner _ hw (x,0)
      ⟨by simpa using hxi,by simp⟩ (by simpa [Prod.dist_eq] using hzε)
    constructor
    · intro hc
      linarith
    · intro hs
      have hx1 : ‖x‖ < 1 := by linarith
      have hh : ‖x‖ ^ 2 < 1 := by nlinarith [sq_nonneg (1-‖x‖), norm_nonneg x]
      linarith
  · have hxr : 0 < ‖x‖ := by linarith
    let θ : E := ‖x‖⁻¹ • x
    have hθ : ‖θ‖ = 1 := by
      simp [θ,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hxr,hxr.ne']
    have hrepr : ‖x‖ • θ = x := by simp [θ,smul_smul,hxr.ne']
    have hm := hmono θ hθ z hzZ hzb₀
    have h1 : (1 : ℝ) ∈ Icc (1-a) (1+a) := ⟨by linarith,by linarith⟩
    have hr : ‖x‖ ∈ Icc (1-a) (1+a) := ⟨by linarith,hx.le⟩
    have hcmp : c ≤ f (x,z) ↔ 1 ≤ ‖x‖ := by
      have hh := hm.le_iff_le h1 hr
      simpa only [one_smul,hrepr,hz θ hθ z hzZ hnz.le] using hh
    exact hcmp.trans (by constructor <;> intro h <;> nlinarith [norm_nonneg x, sq_nonneg (1-‖x‖)])
end Poincare4D.H1.Handle
