import ActualBoundaryPsiChainSym

/-!
# E2.10f: the torus chain for the actual `Σ'_tor ∘ ρ` and `A τ_a A⁻¹`, both signs

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation.

* `phiS_strictMono`: the band reparametrization is strictly increasing.
* The actual data, for `s = false` directly and for `s = true` after the reflection `conjTor`:
  * `colData` and `colDataT`: `(phiS, ±gS)`, with net turn `2`;
  * `spData` and `spDataT`: `±betaK`;
  * `twData` and `twDataT`: the shear `±Gsh` with `kW = −εS`, and the lift `hLift` of `ahat`;
  * `twChart` and `twChartT`: the lift `P₀` of `eHom`.

Not claimed: E2 before the assembly (next file).
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology Complex
open TorusCore (π Tor torSurf TorIso bandX bandXinv sI sIII)
open Poincare4D.BoundaryPeriodicLocal

/-! ### The band reparametrization is strictly increasing -/

theorem bandX_strictMono : StrictMono bandX := by
  intro a b hab
  have h := TorusCore.sI_lt_sIII
  unfold TorusCore.bandX
  have : (a - sI) / (sIII - sI) < (b - sI) / (sIII - sI) := div_lt_div_of_pos_right (by linarith) (by linarith)
  linarith

theorem bandXinv_strictMono : StrictMono bandXinv := by
  intro a b hab
  have h := TorusCore.sI_lt_sIII
  unfold TorusCore.bandXinv
  nlinarith

theorem bandXinv_mem_Icc {X : ℝ} (h1 : 1 / 4 ≤ X) (h2 : X ≤ 3 / 4) : bandXinv X ∈ Icc sI sIII := by
  have h := TorusCore.sI_lt_sIII
  unfold TorusCore.bandXinv
  constructor <;> nlinarith

theorem phi0_strictMonoOn (s : Bool) : StrictMonoOn (phi0 s) (Icc (-1 / 4) (-1 / 4 + 1)) := by
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  unfold phi0
  by_cases hy4 : y ≤ 1 / 4
  · rw [ite_eq_left (by linarith : x ≤ 1 / 4), ite_eq_left hy4]; exact hxy
  · rw [ite_eq_right hy4]
    have hyb := bandXinv_mem_Icc (not_le.mp hy4).le (by linarith)
    by_cases hx4 : x ≤ 1 / 4
    · rw [ite_eq_left hx4]
      have h1 : σF s sI < σF s (bandXinv y) := σF_strictMonoOn s ⟨le_rfl, TorusCore.sI_lt_sIII.le⟩ hyb
        (by rw [← bandXinv_quarter]; exact bandXinv_strictMono (not_le.mp hy4))
      rw [σF_sI] at h1
      have h2 := bandX_strictMono h1
      rw [TorusCore.bandX_sI] at h2
      linarith
    · rw [ite_eq_right hx4]
      exact bandX_strictMono (σF_strictMonoOn s (bandXinv_mem_Icc (not_le.mp hx4).le (by linarith)) hyb
        (bandXinv_strictMono hxy))

theorem phiS_strictMono (s : Bool) : StrictMono (phiS s) := by
  refine strictMono_of_period (phiS_add_one s) (a := -1 / 4) ?_
  intro x hx y hy hxy
  rw [phiS_eq s hx.1 (by linarith [hx.2]), phiS_eq s hy.1 (by linarith [hy.2])]
  exact phi0_strictMonoOn s hx hy hxy

/-! ### Column and spiral data -/

theorem kS_false : (kS false : ℝ) = ((2 : ℤ) : ℝ) := by simp [kS]
theorem kS_true : (kS true : ℝ) = ((-2 : ℤ) : ℝ) := by simp [kS]

/-- The column data of `Σ'` for `s = false`. -/
def colData : ColData where
  φ := phiS false
  g := gS false
  cφ := continuous_phiS false
  mφ := phiS_strictMono false
  pφ := phiS_add_one false
  zφ := fun x hx => phiS_of_le false (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  cg := continuous_gS false
  pg := fun x => by rw [gS_add_one, kS_false]
  zg := fun x hx => gS_mid false (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])

/-- The column data of `Σ'` for `s = true`, after the reflection. -/
def colDataT : ColData where
  φ := phiS true
  g := fun x => -gS true x
  cφ := continuous_phiS true
  mφ := phiS_strictMono true
  pφ := phiS_add_one true
  zφ := fun x hx => phiS_of_le true (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2])
  cg := (continuous_gS true).neg
  pg := fun x => by rw [gS_add_one, kS_true]; push_cast; ring
  zg := fun x hx => by
    rw [gS_mid true (by linarith [(abs_le.mp hx).1]) (by linarith [(abs_le.mp hx).2]), neg_zero]

theorem epsS_false : epsS false = -1 := by simp [epsS]
theorem epsS_true : epsS true = 1 := by simp [epsS]

/-- The spiral data of `Σ'` for `s = false`. -/
def spData : SpData where
  β := betaK false
  cβ := continuous_betaK false
  zβ := fun r hr => by rw [betaK_corner false hr, epsS_false]; ring
  fβ := fun r hr => betaK_far false hr

/-- The spiral data of `Σ'` for `s = true`, after the reflection. -/
def spDataT : SpData where
  β := fun r => -betaK true r
  cβ := (continuous_betaK true).neg
  zβ := fun r hr => by rw [betaK_corner true hr, epsS_true]; ring
  fβ := fun r hr => by rw [betaK_far true hr, neg_zero]


/-! ### The lift of the twist angle -/

/-- The sign of the twist as an integer. -/
def epsZ (s : Bool) : ℤ := if s then -1 else 1

theorem epsZ_eq (s : Bool) : (epsZ s : ℝ) = epsilon s := by unfold epsilon epsZ; cases s <;> simp

theorem aTw_div (s : Bool) (σ : ℝ) : aTw s σ / (2 * Real.pi) = epsilon s * aW s σ := by
  unfold aTw; field_simp

theorem hLift_period (s : Bool) :
    aTw s (sigY s 0 : ℝ) / (2 * Real.pi) - epsilon s * 0 =
      aTw s (sigY s (0 + 1) : ℝ) / (2 * Real.pi) - epsilon s * (0 + 1) := by
  rw [aTw_div, aTw_div, aW_of_ge s (sigY_ge s le_rfl (Ylo_pos s).le), zero_add,
    aW_of_le s (sigY_le s (by linarith [Yhi_lt_one s]))]
  ring

/-- **The lift of the twist angle**, `hLift (y + 1) = hLift y + ε`. -/
def hLift (s : Bool) (y : ℝ) : ℝ :=
  epsilon s * y + AddCircle.liftIco 1 0 (fun y => aTw s (sigY s y : ℝ) / (2 * Real.pi) - epsilon s * y)
    (y : AddCircle (1 : ℝ))

theorem continuous_hLift (s : Bool) : Continuous (hLift s) := by
  unfold hLift
  have hc : Continuous fun y : ℝ => aTw s (sigY s y : ℝ) / (2 * Real.pi) - epsilon s * y :=
    (((continuous_aTw s).comp (continuous_subtype_val.comp (continuous_sigY s))).div_const _).sub
      (continuous_const.mul continuous_id)
  have h := AddCircle.liftIco_continuous (hLift_period s) hc.continuousOn
  exact (continuous_const.mul continuous_id).add (h.comp (AddCircle.continuous_mk' 1))

theorem hLift_add_one (s : Bool) (y : ℝ) : hLift s (y + 1) = hLift s y + epsilon s := by
  unfold hLift; rw [AddCircle.coe_add_period]; ring

theorem hLift_eq (s : Bool) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) : hLift s y = aTw s (sigY s y : ℝ) / (2 * Real.pi) := by
  unfold hLift; rw [AddCircle.liftIco_coe_apply ⟨h0, by linarith⟩]; ring

theorem hLift_add_int (s : Bool) (y : ℝ) (k : ℤ) : hLift s (y + k) = hLift s y + k * epsZ s := by
  have h : ∀ x, hLift s (x + 1) = hLift s x + ((epsZ s : ℤ) : ℝ) := fun x => by rw [hLift_add_one, epsZ_eq]
  have := TorusCore.shear_int h y k
  rw [this]

theorem ahat_eq_toCircle (s : Bool) (y : ℝ) :
    ahat s (y : AddCircle (1 : ℝ)) = AddCircle.toCircle ((hLift s y : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨Y, h0, h1, hY⟩ := exists_coe_Ico (y : AddCircle (1 : ℝ)) 0
  obtain ⟨k, hk⟩ := TorusCore.coe_eq_coe_iff_int.mp hY.symm
  rw [← hY, ahat_coe s h0 (by linarith), hk, hLift_add_int, show (k : ℝ) * epsZ s = ((k * epsZ s : ℤ) : ℝ) by
    push_cast; ring, coe_add_int, hLift_eq s h0 (by linarith), AddCircle.toCircle_apply_mk]
  unfold ahatR
  congr 1
  field_simp

/-- On the corner rows the lift is an integer. -/
theorem hLift_corner (s : Bool) {y : ℝ} (h1 : Yhi s ≤ y + 1) (h2 : y + 1 < 1) (h0 : 0 ≤ y + 1) :
    hLift s y = 0 := by
  have h := hLift_add_one s y
  rw [hLift_eq s h0 h2, aTw_div, aW_of_le s (sigY_le s h1), mul_one] at h
  linarith

/-! ### The twist data -/

/-- The twist data for `s = false`: `kW = 1`. -/
def twData : TwData where
  b := 1 / 4
  G := Gsh false 1
  cG := continuous_Gsh false 1
  pG := Gsh_add_one false 1
  zG := fun x hx => Gsh_corner false 1 (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2
  h := hLift false
  ch := continuous_hLift false
  ph := fun y => by rw [hLift_add_one]; simp [epsilon]
  zh := fun y hy => by
    have := abs_le.mp hy
    rw [stair_zero_near (by linarith), hLift_corner false (by linarith [Yhi_lt_half false]) (by linarith)
      (by linarith)]

/-- The twist data for `s = true`, after the reflection: `kW = -1`. -/
def twDataT : TwData where
  b := -1 / 4
  G := fun x => -Gsh true (-1) x
  cG := (continuous_Gsh true (-1)).neg
  pG := fun x => by rw [Gsh_add_one]; push_cast; ring
  zG := fun x hx => by
    rw [Gsh_corner true (-1) (by linarith [(abs_le.mp hx).1]) (abs_le.mp hx).2]; norm_num
  h := fun y => hLift true (-y)
  ch := (continuous_hLift true).comp continuous_neg
  ph := fun y => by
    have := hLift_add_one true (-(y + 1))
    rw [show -(y + 1) + 1 = -y by ring] at this
    have he : epsilon true = -1 := by simp [epsilon]
    rw [he] at this
    show hLift true (-(y + 1)) = hLift true (-y) + 1
    linarith
  zh := fun y hy => by
    have := abs_le.mp hy
    show hLift true (-y) = _
    rw [stair_zero_near (by linarith), hLift_corner true (y := -y) (by linarith [Yhi_lt_half true]) (by linarith)
      (by linarith)]


/-! ### The lift of the circle chart -/

theorem PE_period (s : Bool) :
    Elift s (-1 / 4) / (2 * Real.pi) - (-1 / 4) = Elift s (-1 / 4 + 1) / (2 * Real.pi) - (-1 / 4 + 1) := by
  rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num, Elift_end]
  field_simp
  ring

/-- The lift of the circle chart `eHom`: `u + P₀ u = Elift u / 2π` on one period. -/
def PE (s : Bool) : AddCircle (1 : ℝ) → ℝ :=
  AddCircle.liftIco 1 (-1 / 4) (fun u => Elift s u / (2 * Real.pi) - u)

theorem continuous_PE (s : Bool) : Continuous (PE s) := by
  unfold PE
  apply AddCircle.liftIco_continuous (PE_period s)
  rw [show (-1 / 4 + 1 : ℝ) = 3 / 4 by norm_num]
  exact ((continuousOn_Elift s).div_const _).sub continuousOn_id

theorem PE_lift (s : Bool) {u : ℝ} (h1 : -1 / 4 ≤ u) (h2 : u ≤ 3 / 4) :
    u + PE s (u : AddCircle (1 : ℝ)) = Elift s u / (2 * Real.pi) := by
  rcases lt_or_eq_of_le h2 with h2 | rfl
  · unfold PE; rw [AddCircle.liftIco_coe_apply ⟨h1, by linarith⟩]; ring
  · have e : ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) = ((-1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [show (3 / 4 : ℝ) = -1 / 4 + 1 by norm_num, AddCircle.coe_add_period]
    unfold PE
    rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by norm_num⟩, Elift_end]
    field_simp
    ring

theorem PE_strictMono (s : Bool) : StrictMono (fun u : ℝ => u + PE s u) := by
  refine strictMono_of_period (fun u => lift_period (PE s) u) (a := -1 / 4) ?_
  intro x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  simp only
  rw [PE_lift s hx1 (by linarith), PE_lift s hy1 (by linarith)]
  exact div_lt_div_of_pos_right (Elift_strictMonoOn s ⟨hx1, by linarith⟩ ⟨hy1, by linarith⟩ hxy)
    (by positivity)

theorem eHom_eq (s : Bool) (x : AddCircle (1 : ℝ)) : eHom s x = AddCircle.toCircle (circMap (PE s) x) := by
  obtain ⟨u, h1, h2, rfl⟩ := exists_coe_Ico x (-1 / 4)
  rw [eHom_apply, eFun_coe s h1 (by linarith), circMap_coe, PE_lift s h1 (by linarith),
    AddCircle.toCircle_apply_mk]
  congr 1
  field_simp

/-- The chart data for `s = false`. -/
def twChart : TwChart twData where
  P₀ := PE false
  cP := continuous_PE false
  mP := PE_strictMono false
  e := eHom false
  he := eHom_eq false
  a := ahat false
  ca := continuous_ahat false
  ha := ahat_eq_toCircle false

/-- The chart data for `s = true`, after the reflection. -/
def twChartT : TwChart twDataT where
  P₀ := PE true
  cP := continuous_PE true
  mP := PE_strictMono true
  e := eHom true
  he := eHom_eq true
  a := fun x => ahat true (-x)
  ca := (continuous_ahat true).comp continuous_neg
  ha := fun y => by
    show ahat true (-((y : ℝ) : AddCircle (1 : ℝ))) = _
    rw [← AddCircle.coe_neg, ahat_eq_toCircle]; rfl


/-! ### `Σ'_tor ∘ ρ` at the start of the chain -/

/-- `Σ'_tor ∘ ρ` on the model surface. -/
def sigRho (s : Bool) : torSurf ≃ₜ torSurf := (rhoHomeo s).trans (sigmaTor s)

theorem sigRho_apply (s : Bool) (x : torSurf) :
    (sigRho s x : Tor) = VS s (kapT s (TorusCore.qrotTor (xor s true) x)) := by
  show (sigmaTor s (rhoHomeo s x) : Tor) = _
  rw [sigmaTor_col, rhoHomeo_apply]

theorem negI_mul_I : -I * I = 1 := by rw [neg_mul, I_mul_I, neg_neg]

theorem spH_fix (P : SpData) : FixC (spH P) := by
  rintro x ⟨v, hv, rfl⟩
  rw [mem_closedBall_zero_iff] at hv
  rw [spH_π, spiral_corner (by linarith) (P.zβ _ hv)]
  congr 1
  rw [← mul_assoc, mul_comm (-I) v, mul_assoc, negI_mul_I, mul_one]

theorem chainStart_fix (D : ColData) (P : SpData) : FixC ((spH P).trans (colHom D)) := fun x hx => by
  show colHom D (spH P x) = x
  rw [spH_fix P x hx, colHom_fix D x hx]

theorem not_torSurf_corner {x : Tor} (hx : x ∉ torSurf) : x ∈ closedCorner := by
  rw [torSurf_eq, Set.mem_compl_iff, not_not] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨v, Metric.ball_subset_closedBall hv, rfl⟩

theorem spiral_qrot' (s : Bool) (b : Bool) (z : ℂ) :
    TorusCore.spiral (betaK s) (TorusCore.qrot b z) = TorusCore.qrot b (TorusCore.spiral (betaK s) z) :=
  spiral_qrot (betaK s) (R := 1 / 10) (by norm_num) (fun r hr => betaK_far s hr) b z

/-- **`s = false`**: `Σ'_tor ∘ ρ` is the start of the chain. -/
theorem sigRho_false (x : Tor) (hx : x ∈ torSurf) :
    (sigRho false ⟨x, hx⟩ : Tor) = (spH spData).trans (colHom colData) x := by
  obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
  rw [sigRho_apply]
  show VS false (kapT false (TorusCore.qrotTor true (π z))) = colTor colData.φ colData.g (spH spData (π z))
  rw [TorusCore.qrotTor_π, kapT_π, spiral_qrot', spH_π]
  rfl

theorem sigRho_fix_false : CircFix (sigRho false) := fun x hx hc => by
  rw [sigRho_false]; exact chainStart_fix colData spData x hc

theorem ext_sigRho_false : extS (sigRho false) sigRho_fix_false = (spH spData).trans (colHom colData) := by
  refine Homeomorph.ext fun x => ?_
  by_cases hx : x ∈ torSurf
  · rw [extS_apply_mem _ _ hx, sigRho_false]
  · show extFun _ x = _
    rw [extFun_of_not_mem _ hx, chainStart_fix colData spData x (not_torSurf_corner hx)]

/-- **The torus chain for `s = false`** (`kW = 1`). -/
theorem isoRel_sigma_false : IsoRel (extS (sigRho false) sigRho_fix_false) (twW false 1) := by
  rw [ext_sigRho_false]
  have hW : ∀ z, Wsh false 1 (π z) = π (TorusCore.vShear twData.G z) := fun z => by rw [Wsh_π]; rfl
  have h := chain twChart colData spData (Wsh false 1) hW
  have e : twW false 1 = ((Wsh false 1).symm.trans (twTorA twChart.e twChart.a twChart.ca)).trans (Wsh false 1) := by
    unfold twW; rw [twTor_eq_twTorA]; rfl
  rw [e]; exact h


/-! ### `s = true`, through the reflection -/

theorem conj_colMap (φ g : ℝ → ℝ) (w : ℂ) :
    (starRingEnd ℂ) (colMap φ g w) = colMap φ (fun x => -g x) ((starRingEnd ℂ) w) := by
  apply Complex.ext <;> simp [colMap]; ring

theorem conj_negI_mul (w : ℂ) : (starRingEnd ℂ) (-I * w) = I * (starRingEnd ℂ) w := by
  rw [map_mul, map_neg, Complex.conj_I, neg_neg]

/-- **`s = true`**: `Σ'_tor ∘ ρ` is the reflection of the start of the chain. -/
theorem sigRho_true (x : Tor) (hx : x ∈ torSurf) :
    (sigRho true ⟨x, hx⟩ : Tor) = conjTor ((spH spDataT).trans (colHom colDataT) (conjTor x)) := by
  obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
  rw [sigRho_apply]
  show VS true (kapT true (TorusCore.qrotTor false (π z))) =
    conjTor (colTor colDataT.φ colDataT.g (spH spDataT (conjTor (π z))))
  rw [TorusCore.qrotTor_π, kapT_π, spiral_qrot', conjTor_π, spH_π, colTor_π colDataT.pφ colDataT.pg, conjTor_π,
    conj_colMap, conj_negI_mul]
  have hs : (starRingEnd ℂ) (TorusCore.spiral spDataT.β ((starRingEnd ℂ) z)) = TorusCore.spiral (betaK true) z := by
    rw [spiral_conj (spDataT.β) (R := 1 / 10) (by norm_num) (fun r hr => spDataT.fβ r hr), Complex.conj_conj]
    congr 1
    funext r; show -(-betaK true r) = betaK true r; ring
  have e1 : (fun x => -colDataT.g x) = gS true := funext fun x => by show -(-gS true x) = gS true x; ring
  have e2 : TorusCore.qrot false (TorusCore.spiral (betaK true) z) = I * TorusCore.spiral (betaK true) z := by
    unfold TorusCore.qrot; simp
  rw [hs, VS_π, e1, e2]
  rfl

theorem sigRho_fix_true : CircFix (sigRho true) := fun x hx hc => by
  rw [sigRho_true, chainStart_fix colDataT spDataT _ (conjTor_corner hc), conjTor_conjTor]

theorem cj_ext_sigRho_true :
    cj (extS (sigRho true) sigRho_fix_true) = (spH spDataT).trans (colHom colDataT) := by
  refine Homeomorph.ext fun p => ?_
  rw [cj_apply]
  by_cases hc : conjTor p ∈ torSurf
  · rw [extS_apply_mem _ _ hc, sigRho_true, conjTor_conjTor, conjTor_conjTor]
  · show conjTor (extFun _ (conjTor p)) = _
    rw [extFun_of_not_mem _ hc, conjTor_conjTor]
    have hp : p ∈ closedCorner := by
      have := conjTor_corner (not_torSurf_corner hc); rwa [conjTor_conjTor] at this
    rw [chainStart_fix colDataT spDataT p hp]

theorem cj_trans (f g : Tor ≃ₜ Tor) : cj (f.trans g) = (cj f).trans (cj g) :=
  Homeomorph.ext fun x => by simp only [cj_apply, Homeomorph.trans_apply, conjTor_conjTor]

theorem cj_symm (f : Tor ≃ₜ Tor) : cj f.symm = (cj f).symm := by
  refine Homeomorph.ext fun x => ?_
  rw [eq_comm, Homeomorph.symm_apply_eq, cj_apply, cj_apply, conjTor_conjTor, Homeomorph.apply_symm_apply,
    conjTor_conjTor]

theorem cj_twTorA (e : AddCircle (1 : ℝ) ≃ₜ Circle) (a : AddCircle (1 : ℝ) → Circle) (ha : Continuous a) :
    cj (twTorA e a ha) = twTorA e (fun x => a (-x)) (ha.comp continuous_neg) := by
  refine Homeomorph.ext fun p => ?_
  obtain ⟨u, v⟩ := p
  show conjTor (twTorA e a ha (u, -v)) = (e.symm (a (-v) * e u), v)
  show ((e.symm (a (-v) * e u)), -(-v)) = _
  rw [neg_neg]

theorem cjW_π (z : ℂ) : cj (Wsh true (-1)) (π z) = π (TorusCore.vShear twDataT.G z) := by
  rw [cj_apply, conjTor_π, Wsh_π, conjTor_π]
  congr 1
  unfold TorusCore.vShear
  apply Complex.ext <;> simp [twDataT]

/-- **The torus chain for `s = true`** (`kW = −1`). -/
theorem isoRel_sigma_true : IsoRel (extS (sigRho true) sigRho_fix_true) (twW true (-1)) := by
  apply IsoRel.of_conj
  rw [cj_ext_sigRho_true]
  have h := chain twChartT colDataT spDataT (cj (Wsh true (-1))) cjW_π
  have e : cj (twW true (-1)) =
      ((cj (Wsh true (-1))).symm.trans (twTorA twChartT.e twChartT.a twChartT.ca)).trans (cj (Wsh true (-1))) := by
    unfold twW
    rw [twTor_eq_twTorA, cj_trans, cj_trans, cj_symm, cj_twTorA]
    rfl
  rw [e]; exact h

/-! ### Both signs -/

/-- The value of the shear turns, `kW = −εS`. -/
def kW0 (s : Bool) : ℤ := if s then -1 else 1

theorem sigRho_fix (s : Bool) : CircFix (sigRho s) := by
  cases s
  · exact sigRho_fix_false
  · exact sigRho_fix_true

/-- **The torus chain**: `ext (Σ'_tor ∘ ρ) ≃ W ∘ twTor eHom ∘ W⁻¹ = ext (A τ_a A⁻¹)` rel the corner disk, with
`kW = −εS`. -/
theorem isoRel_sigma (s : Bool) : IsoRel (extS (sigRho s) (sigRho_fix s)) (twW s (kW0 s)) := by
  cases s
  · exact isoRel_sigma_false
  · exact isoRel_sigma_true

end Poincare4D.ActualBoundaryPsi
