import B7ExteriorShellSlide
import Mathlib.Analysis.Normed.Module.Connected

/-! Path connectedness of the actual shell and its positive-depth part. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open SmoothStageLead SeamCompression B7BBranch

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1)

include hh hhε hp hl in
private theorem shell_at_depths_pathConnected (Z : Set ℝ) (hZ : Z ⊆ Ico 0 h) (hpath : IsPathConnected Z) :
    IsPathConnected (C.Γ '' (shellCoords s.delta h lam ∩ {q | q.1.im ∈ Z})) := by
  let A := ((univ : Set ℝ) ×ˢ Z) ×ˢ (sphere (0 : ℂ) 1 ×ˢ Ioc (0 : ℝ) 1)
  let f : ((ℝ × ℝ) × (ℂ × ℝ)) → ℂ × ℂ := fun p =>
    (⟨p.1.1,p.1.2⟩, shellRadius s.delta h lam p.1.2 p.2.2 • p.2.1)
  have hSphere : IsPathConnected (sphere (0 : ℂ) 1) := by
    apply isPathConnected_sphere _ _ zero_le_one
    rw [Complex.rank_real_complex]
    norm_num
  have hFrac : IsPathConnected (Ioc (0 : ℝ) 1) := (convex_Ioc _ _).isPathConnected ⟨1,by simp⟩
  have hA : IsPathConnected A := (isPathConnected_univ.prod hpath).prod (hSphere.prod hFrac)
  have ht : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℝ) => p.1.2) := continuous_snd.comp continuous_fst
  have hτ : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℝ) => p.2.2) := continuous_snd.comp continuous_snd
  have hb : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℝ) => scale h lam p.1.2 * s.delta) :=
    ((continuous_scale h lam).comp ht).mul_const _
  have hr : Continuous (fun p : (ℝ × ℝ) × (ℂ × ℝ) => shellRadius s.delta h lam p.1.2 p.2.2) :=
    hb.add (hτ.mul (continuous_const.sub hb))
  have hf : Continuous f := (Complex.equivRealProdCLM.symm.continuous.comp continuous_fst).prodMk
    (hr.smul (continuous_fst.comp continuous_snd))
  have he : f '' A = shellCoords s.delta h lam ∩ {q | q.1.im ∈ Z} := by
    ext q
    constructor
    · rintro ⟨p,hp',rfl⟩
      obtain ⟨h₀,ht'⟩ := hZ hp'.1.2
      obtain ⟨hτ₀,hτ₁⟩ := hp'.2.2
      have hb' : 0 < scale h lam p.1.2 * s.delta :=
        mul_pos (scale_bounds hh hp hl h₀ ht'.le).1 (delta_pos C)
      have hR := shellRadius_bounds (delta_pos C) hh hl ht' hτ₀ hτ₁
      have hs : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hp'.2.1
      have hn : ‖(f p).2‖ = shellRadius s.delta h lam p.1.2 p.2.2 := by
        change ‖shellRadius s.delta h lam p.1.2 p.2.2 • p.2.1‖ = _
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hb'.trans hR.1),hs,mul_one]
      refine ⟨⟨h₀,ht',?_,?_⟩,hp'.1.2⟩
      · rw [hn]; exact hR.1
      · rw [hn]; exact hR.2
    · rintro ⟨hq,hz⟩
      have hn : 0 < ‖q.2‖ := (inner_pos (delta_pos C) hh hp hl
        (shellCoords_subset_strip s.delta h lam hq)).trans hq.2.2.1
      let u := (‖q.2‖⁻¹ : ℝ) • q.2
      have hu : u ∈ sphere (0 : ℂ) 1 := by
        apply mem_sphere_zero_iff_norm.mpr
        change ‖(‖q.2‖⁻¹ : ℝ) • q.2‖ = 1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
      let τ := normalizedRadius s.delta h lam q
      refine ⟨((q.1.re,q.1.im),(u,τ)),⟨⟨mem_univ _,hz⟩,hu,normalizedRadius_bounds (delta_pos C) hh hl hq⟩,?_⟩
      have hr' : shellRadius s.delta h lam q.1.im τ = ‖q.2‖ := by
        unfold τ normalizedRadius shellRadius inner
        rw [div_mul_cancel₀ _ (width_pos (delta_pos C) hh hl hq.2.1).ne']
        ring
      refine Prod.ext (Complex.ext rfl rfl) ?_
      change shellRadius s.delta h lam q.1.im τ • u = q.2
      rw [hr']
      change ‖q.2‖ • ((‖q.2‖⁻¹ : ℝ) • q.2) = q.2
      rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  rw [← he]
  exact (hA.image hf).image' ((continuousOn_gamma C).mono (by
    rw [he]
    exact fun _ hq => strip_subset_seamModel C hhε (shellCoords_subset_strip s.delta h lam hq.1)))

include hh hhε hp hl in
theorem shell_pathConnected : IsPathConnected (shell C h lam) := by
  have hZ : IsPathConnected (Ico (0 : ℝ) h) := (convex_Ico _ _).isPathConnected ⟨0,le_rfl,hh⟩
  have he : shellCoords s.delta h lam ∩ {q | q.1.im ∈ Ico (0 : ℝ) h} = shellCoords s.delta h lam :=
    inter_eq_left.mpr fun _ hq => ⟨hq.1,hq.2.1⟩
  have hp' := shell_at_depths_pathConnected C hh hhε hp hl _ subset_rfl hZ
  rwa [he] at hp'

include hh hhε hp hl in
theorem positiveShell_pathConnected : IsPathConnected (positiveShell C h lam) := by
  have hZ : IsPathConnected (Ioo (0 : ℝ) h) := (convex_Ioo _ _).isPathConnected ⟨h/2,by constructor <;> linarith⟩
  have he : shellCoords s.delta h lam ∩ {q | q.1.im ∈ Ioo (0 : ℝ) h} =
      shellCoords s.delta h lam ∩ {q | 0 < q.1.im} := by
    ext q
    exact ⟨fun hq => ⟨hq.1,hq.2.1⟩, fun hq => ⟨hq.1,hq.2,hq.1.2.1⟩⟩
  have hp' := shell_at_depths_pathConnected C hh hhε hp hl _ (fun _ hz => ⟨hz.1.le,hz.2⟩) hZ
  rwa [he] at hp'

end Poincare4D.B7Exterior
