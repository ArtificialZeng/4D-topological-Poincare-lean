import ActualBoundaryPsiIsoLift

/-!
# E2.9f: the concentrated twist in torus coordinates, `ext (A τ_a A⁻¹) = W ∘ twTor eHom ∘ W⁻¹`

Same task (CL-ACTUAL-BOUNDARY-PSI). Fix the actual Hopf region `hRegion s`.

* `ahat`: the twist angle `e^{i aTw (σ(Y))}` as a function of the torus height. It is `1` off the twist band.
* **`twTor e`**: for a circle chart `e : ℝ/ℤ ≃ₜ Circle`, the torus map `(u, v) ↦ (e⁻¹ (â v · e u), v)`. It is a
  homeomorphism and the identity on the rows outside the twist band.
* **`twistBy_chart`**: on the full-chart region, `twistBy aTw ∘ AfullHomeo = AfullHomeo ∘ twTor eHom`.
  * On the twist band this is the product form of `chart_band'`.
  * Off the band both sides are the identity. A band Hopf point lies only over band rows, by injectivity of
    `AfullHomeo` and surjectivity of `eHom`.
* **`twSurf_one_eq`**: `ext (A τ_a A⁻¹) = W ∘ twTor eHom ∘ W⁻¹` on the whole torus.

Not claimed: the isotopy `twTor eHom ≃` the standard horizontal twist, the torus chain, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal
open TorusCore (π Tor torSurf TorIso)

variable (s : Bool)

/-! ### The twist angle as a function of the torus height -/

/-- The twist angle at the torus height `Y`. -/
def ahatR (Y : ℝ) : Circle := Circle.exp (aTw s (sigY s Y : ℝ))

theorem continuous_ahatR : Continuous (ahatR s) :=
  Circle.exp.continuous.comp ((continuous_aTw s).comp (continuous_subtype_val.comp (continuous_sigY s)))

theorem aTw_trivial {σ : ℝ} (h : σ ≤ sig1 s ∨ sig2 s ≤ σ) : Circle.exp (aTw s σ) = 1 := by
  rcases h with h | h
  · unfold aTw; rw [aW_of_le s h, mul_one, exp_two_pi_epsilon]
  · unfold aTw; rw [aW_of_ge s h, mul_zero, Circle.exp_zero]

theorem sigY_le {Y : ℝ} (h : Yhi s ≤ Y) : ((sigY s Y : Icc (-gap) gap) : ℝ) ≤ sig1 s := by
  show max (-gap) (min gap (sigA s (2 * Y))) ≤ sig1 s
  have h1 : sigA s (2 * Y) ≤ sig1 s := by
    rw [← sigA_two_ellH s (sig1 s)]; exact (sigA_strictAnti s).antitone (by unfold Yhi at h; linarith)
  have := rho_lt_sig1 s; have := rho_pos s; have := gap_pos
  exact max_le (by linarith) ((min_le_right _ _).trans h1)

theorem sigY_ge {Y : ℝ} (h0 : 0 ≤ Y) (h : Y ≤ Ylo s) : sig2 s ≤ ((sigY s Y : Icc (-gap) gap) : ℝ) := by
  have h1 : sig2 s ≤ sigA s (2 * Y) := by
    rw [← sigA_two_ellH s (sig2 s)]; exact (sigA_strictAnti s).antitone (by unfold Ylo at h; linarith)
  have h2 : sigA s (2 * Y) ≤ gap := by
    rw [← sigA_two_ellH s gap]
    have : ellH s gap = 0 := by unfold ellH; cases s <;> simp [gap_pos.ne']
    rw [this, mul_zero]; exact (sigA_strictAnti s).antitone (by linarith)
  have := sig2_lt_half_gap s; have := gap_pos; have := rho_lt_sig1 s; have := sig1_lt_sig2 s; have := rho_pos s
  rw [sigY_val s ⟨by linarith, h2⟩]; exact h1

theorem ahatR_off {Y : ℝ} (h0 : 0 ≤ Y) (h : Y ≤ Ylo s ∨ Yhi s ≤ Y) : ahatR s Y = 1 := by
  unfold ahatR
  rcases h with h | h
  · exact aTw_trivial s (Or.inr (sigY_ge s h0 h))
  · exact aTw_trivial s (Or.inl (sigY_le s h))

theorem ahatR_band {Y : ℝ} (h1 : Ylo s ≤ Y) (h2 : Y ≤ Yhi s) :
    ahatR s Y = Circle.exp (aTw s (sigA s (2 * Y))) := by
  unfold ahatR; rw [sigY_val s (band_sigma_mem s h1 h2)]

theorem Yhi_lt_one : Yhi s < 1 := by linarith [Yhi_lt_level s, level_le_half s]

/-- The twist angle on the circle `ℝ/ℤ`. -/
def ahat : AddCircle (1 : ℝ) → Circle := AddCircle.liftIco 1 0 (ahatR s)

theorem ahat_coe {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y < 1) : ahat s (Y : AddCircle (1 : ℝ)) = ahatR s Y := by
  unfold ahat; rw [AddCircle.liftIco_coe_apply ⟨h0, by linarith⟩]

theorem continuous_ahat : Continuous (ahat s) := by
  unfold ahat
  apply AddCircle.liftIco_continuous
  · rw [zero_add, ahatR_off s le_rfl (Or.inl (Ylo_pos s).le),
      ahatR_off s zero_le_one (Or.inr (by linarith [Yhi_lt_one s]))]
  · exact (continuous_ahatR s).continuousOn

/-! ### The circle-chart twist of the torus -/

/-- **The circle-chart twist** `(u, v) ↦ (e⁻¹ (â v · e u), v)`. -/
def twTor (e : AddCircle (1 : ℝ) ≃ₜ Circle) : Tor ≃ₜ Tor where
  toFun p := (e.symm (ahat s p.2 * e p.1), p.2)
  invFun p := (e.symm ((ahat s p.2)⁻¹ * e p.1), p.2)
  left_inv p := by
    simp only [Homeomorph.apply_symm_apply, ← mul_assoc, inv_mul_cancel, one_mul, Homeomorph.symm_apply_apply]
  right_inv p := by
    simp only [Homeomorph.apply_symm_apply, ← mul_assoc, mul_inv_cancel, one_mul, Homeomorph.symm_apply_apply]
  continuous_toFun := (e.symm.continuous.comp (((continuous_ahat s).comp continuous_snd).mul
    (e.continuous.comp continuous_fst))).prodMk continuous_snd
  continuous_invFun := (e.symm.continuous.comp (((continuous_ahat s).comp continuous_snd).inv.mul
    (e.continuous.comp continuous_fst))).prodMk continuous_snd

theorem twTor_apply (e : AddCircle (1 : ℝ) ≃ₜ Circle) (p : Tor) : twTor s e p = (e.symm (ahat s p.2 * e p.1), p.2) := rfl

theorem twTor_off (e : AddCircle (1 : ℝ) ≃ₜ Circle) {u : AddCircle (1 : ℝ)} {Y : ℝ} (h0 : 0 ≤ Y) (h1 : Y < 1)
    (h : Y ≤ Ylo s ∨ Yhi s ≤ Y) : twTor s e (u, (Y : AddCircle (1 : ℝ))) = (u, (Y : AddCircle (1 : ℝ))) := by
  rw [twTor_apply]
  simp only
  rw [ahat_coe s h0 h1, ahatR_off s h0 h, one_mul, Homeomorph.symm_apply_apply]


/-! ### The twist in the full chart -/

theorem mem_Kfull_row {X Y : ℝ} (hX1 : -1 / 4 ≤ X) (hX2 : X ≤ 3 / 4) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1 / 2) :
    (⟨X, Y⟩ : ℂ) ∈ Kfull := by
  by_cases hX : X ≤ 1 / 4
  · exact Or.inl (Or.inl (show (⟨X, Y⟩ : ℂ) ∈ Hrect from ⟨hX1, hX, hY0, hY1⟩))
  · exact Or.inr ⟨(not_le.mp hX).le, hX2, hY0, by linarith⟩

theorem exists_coe_Ico (u : AddCircle (1 : ℝ)) (a : ℝ) :
    ∃ X : ℝ, a ≤ X ∧ X < a + 1 ∧ (X : AddCircle (1 : ℝ)) = u := by
  obtain ⟨X0, rfl⟩ := QuotientAddGroup.mk_surjective u
  obtain ⟨z', hz', h1, h2, -, -⟩ := exists_rep ⟨X0, 0⟩ a 0
  exact ⟨z'.re, h1, h2, congrArg Prod.fst hz'⟩

theorem Yhi_lt_half : Yhi s < 1 / 2 := by linarith [Yhi_lt_level s, level_le_half s]

theorem mem_Kfull_of_row (u : AddCircle (1 : ℝ)) {Y : ℝ} (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1 / 2) :
    (u, (Y : AddCircle (1 : ℝ))) ∈ π '' Kfull := by
  obtain ⟨X, h1, h2, rfl⟩ := exists_coe_Ico u (-1 / 4)
  exact ⟨⟨X, Y⟩, mem_Kfull_row (by linarith) (by linarith) hY0 hY1, rfl⟩

theorem twTor_mem (e : AddCircle (1 : ℝ) ≃ₜ Circle) {x : Tor} (hx : x ∈ π '' Kfull) : twTor s e x ∈ π '' Kfull := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨w, hwe, -, -, h3, h4⟩ := exists_rep z (-1 / 4) 0
  rw [← hwe]
  by_cases hb : Ylo s ≤ w.im ∧ w.im ≤ Yhi s
  · rw [TorusCore.π_apply, twTor_apply]
    exact mem_Kfull_of_row _ h3 (by linarith [hb.2, Yhi_lt_half s])
  · have hoff : w.im ≤ Ylo s ∨ Yhi s ≤ w.im := by
      by_contra hc
      rw [not_or] at hc
      exact hb ⟨(not_le.mp hc.1).le, (not_le.mp hc.2).le⟩
    rw [TorusCore.π_apply, twTor_off s e h3 (by linarith) hoff, ← TorusCore.π_apply, hwe]
    exact ⟨z, hz, rfl⟩


/-- **The concentrated page twist in the full chart is the circle-chart twist**:
`twistBy aTw ∘ AfullHomeo = AfullHomeo ∘ twTor eHom`. -/
theorem twistBy_chart (x : π '' Kfull) :
    twistBy s (aTw s) (AfullHomeo s (hRegion s) x) =
      AfullHomeo s (hRegion s) ⟨twTor s (eHom s) x, twTor_mem s (eHom s) x.2⟩ := by
  obtain ⟨_, z, hz, rfl⟩ := x
  obtain ⟨w, hwe, h1, h2', h3, h4'⟩ := exists_rep z (-1 / 4) 0
  have h2 : w.re < 3 / 4 := by linarith
  have h4 : w.im < 1 := by linarith
  by_cases hb : Ylo s ≤ w.im ∧ w.im ≤ Yhi s
  · -- on the twist band both sides are computed by the product form of the chart
    have hY := Yhi_lt_half s
    have hw : (⟨w.re, w.im⟩ : ℂ) ∈ Kfull := mem_Kfull_row h1 (by linarith) h3 (by linarith [hb.2])
    have hzw' : (⟨π z, z, hz, rfl⟩ : π '' Kfull) = ⟨π ⟨w.re, w.im⟩, ⟨w.re, w.im⟩, hw, rfl⟩ :=
      Subtype.ext hwe.symm
    rw [hzw', chart_band' s h1 h2 hb.1 hb.2 hw, twistBy_annulus]
    obtain ⟨X', hX1, hX2, hX'⟩ := exists_coe_Ico ((eHom s).symm
      (Circle.exp (aTw s (sigA s (2 * w.im))) * eHom s (w.re : AddCircle (1 : ℝ)))) (-1 / 4)
    have hw' : (⟨X', w.im⟩ : ℂ) ∈ Kfull := mem_Kfull_row hX1 (by linarith) h3 (by linarith [hb.2])
    have ht : twTor s (eHom s) (π ⟨w.re, w.im⟩) = π ⟨X', w.im⟩ := by
      rw [TorusCore.π_apply, twTor_apply]
      simp only
      rw [ahat_coe s h3 h4, ahatR_band s hb.1 hb.2, ← hX']
      rfl
    have hsub : (⟨twTor s (eHom s) (π ⟨w.re, w.im⟩), twTor_mem s (eHom s) ⟨⟨w.re, w.im⟩, hw, rfl⟩⟩ : π '' Kfull) =
        ⟨π ⟨X', w.im⟩, ⟨X', w.im⟩, hw', rfl⟩ := Subtype.ext ht
    rw [hsub, chart_band' s hX1 (by linarith) hb.1 hb.2 hw', hX', Homeomorph.apply_symm_apply]
    rfl
  · -- off the band the twist is trivial on both sides
    have hoff : w.im < Ylo s ∨ Yhi s < w.im := by
      by_contra hc
      rw [not_or] at hc
      exact hb ⟨not_lt.mp hc.1, not_lt.mp hc.2⟩
    have ht : twTor s (eHom s) (π z) = π z := by
      rw [← hwe, TorusCore.π_apply, twTor_off s (eHom s) h3 h4 (hoff.imp le_of_lt le_of_lt)]
    have hsub : (⟨twTor s (eHom s) (π z), twTor_mem s (eHom s) ⟨z, hz, rfl⟩⟩ : π '' Kfull) =
        ⟨π z, z, hz, rfl⟩ := Subtype.ext ht
    rw [hsub]
    by_cases hr : AfullHomeo s (hRegion s) ⟨π z, z, hz, rfl⟩ ∈ range (annulusPage s)
    · obtain ⟨a, ha⟩ := hr
      rw [← ha, twistBy_annulus]
      congr 1
      refine Prod.ext rfl ?_
      show Circle.exp (aTw s a.1) * a.2 = a.2
      by_cases hσ : (a.1 : ℝ) ≤ sig1 s ∨ sig2 s ≤ (a.1 : ℝ)
      · rw [aTw_trivial s hσ, one_mul]
      · exfalso
        rw [not_or] at hσ
        have hs1 : sig1 s < a.1 := not_le.mp hσ.1
        have hs2 : (a.1 : ℝ) < sig2 s := not_le.mp hσ.2
        set Y' := ellH s a.1 with hY'
        have hY1 : Ylo s < Y' := ellH_strictAnti s hs2
        have hY2 : Y' < Yhi s := ellH_strictAnti s hs1
        have hY0 := Ylo_pos s
        have hYh := Yhi_lt_half s
        obtain ⟨X'', hX1, hX2, hX''⟩ := exists_coe_Ico ((eHom s).symm a.2) (-1 / 4)
        have hw'' : (⟨X'', Y'⟩ : ℂ) ∈ Kfull := mem_Kfull_row hX1 (by linarith) (by linarith) (by linarith)
        have hc := chart_band' s hX1 (by linarith) hY1.le hY2.le hw''
        have ha' : annulusPage s (⟨sigA s (2 * Y'), band_sigma_mem s hY1.le hY2.le⟩,
            eHom s (X'' : AddCircle (1 : ℝ))) = annulusPage s a := by
          congr 1
          refine Prod.ext (Subtype.ext ?_) ?_
          · exact sigA_two_ellH s a.1
          · rw [hX'', Homeomorph.apply_symm_apply]
        rw [ha', ha] at hc
        have he := congrArg Subtype.val ((AfullHomeo s (hRegion s)).injective hc)
        simp only at he
        rw [← hwe] at he
        obtain ⟨m, n, -, hn⟩ := rep_eq he
        have hn0 : n = 0 := int_eq_zero_of (by simp at hn; linarith) (by simp at hn; linarith)
        subst hn0
        simp at hn
        rcases hoff with h | h <;> linarith
    · rw [twistBy_of_not_mem s (aTw s) hr]


/-! ### On the torus -/

variable (kW : ℤ)

/-- **`A τ_a A⁻¹ = W ∘ twTor eHom ∘ W⁻¹`** on the model surface. -/
theorem twSurf_one_apply (y : torSurf) :
    ((twSurf s kW (hRegion s)).H 1 y : Tor) = Wsh s kW (twTor s (eHom s) ((Wsh s kW).symm y)) := by
  show ((Achart s kW (hRegion s)) ((twIso s).H 1 ((Achart s kW (hRegion s)).symm y)) : Tor) = _
  rw [twIso_one, Achart_symm_val, twistBy_chart]
  exact Achart_eq s kW (hRegion s) (AfullHomeo_apply s (hRegion s) _).symm

/-- The circle-chart twist carried to the floor torus by the shear `W`. -/
def twW : Tor ≃ₜ Tor := ((Wsh s kW).symm.trans (twTor s (eHom s))).trans (Wsh s kW)

theorem twW_apply (x : Tor) : twW s kW x = Wsh s kW (twTor s (eHom s) ((Wsh s kW).symm x)) := rfl

theorem twTor_c0 (e : AddCircle (1 : ℝ) ≃ₜ Circle) {v : ℂ} (hv : v ∈ ball OutsideCells.Target.c0 (1 / 40)) :
    twTor s e (π v) = π v := by
  obtain ⟨-, hvi⟩ := ball_c0_bounds hv
  have := abs_lt.mp hvi
  rw [TorusCore.π_apply, twTor_off s e (by linarith) (by linarith) (Or.inr (by linarith [Yhi_lt_half s]))]

/-- **`ext (A τ_a A⁻¹) = W ∘ twTor eHom ∘ W⁻¹`** on the whole torus. -/
theorem twSurf_one_eq : extS ((twSurf s kW (hRegion s)).H 1) (twSurf_fix s kW (hRegion s) 1) = twW s kW := by
  refine Homeomorph.ext fun x => ?_
  by_cases hx : x ∈ torSurf
  · rw [extS_apply_mem _ _ hx, twSurf_one_apply, twW_apply]
  · have hx' : x ∈ π '' ball (0 : ℂ) (1 / 40) := by
      rw [torSurf_eq] at hx; exact not_not.mp hx
    rw [← Wsh_image_ball s kW] at hx'
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx'
    show extFun _ _ = _
    rw [extFun_of_not_mem _ hx, twW_apply, Homeomorph.symm_apply_apply, twTor_c0 s _ hv]

end Poincare4D.ActualBoundaryPsi
