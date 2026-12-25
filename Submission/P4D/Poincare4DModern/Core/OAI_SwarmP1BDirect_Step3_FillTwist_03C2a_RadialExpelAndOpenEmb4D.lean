import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOffCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C2a:
# Closed-Form 4D Radial Expulsion Diffeomorphisms (Handles & Punctured Tori)
(`OAI_SwarmP1BDirect_Step3_FillTwist_03C2a_RadialExpelAndOpenEmb4D`)

Zero-ODE, explicit inverse-contraction diffeomorphisms for clearing an immersed 2-disc core off
the thickened pieces of a height-2 smooth model grope's guard set `Z_G(G, r_L)`:

1. **`p1bStep3_lift_openEmb_diffeo`**: lifts any compactly supported `C^∞` bijection `H : Euc4 → Euc4`
   with bijective `fderiv` on `W` (supported inside compact `K ⊆ W`) across a smooth open embedding
   `(W, F, inv)` into a global `SmoothDiffeo4D M`.
2. **`p1bStep3_exists_radialContract1D`**: for `0 < ε < r_hi < R`, constructs a `C^∞` strictly
   increasing diffeomorphism `ψ : ℝ → ℝ` with `ψ' ≥ c > 0`, `ψ(t) = t` for `t ≤ ε/4` and `t ≥ R`,
   `ψ(r_hi) < ε`, and `ψ(t) ≤ t` on `[0, r_hi]`.
3. **`p1bStep3_exists_radialExpel_euc4`**: for any `C^∞` cutoff `χ : Euc4 → ℝ` (`0 ≤ χ ≤ 1`)
   radially invariant in the normal `v`-coordinate (`χ(u, t • v) = χ(u, v)` for `t > 0`), lifts the
   inverse of `(u, v) ↦ (u, rc2D ψ (χ(u, v)) v)` to expel `‖v‖ ∈ [ε, r_hi]` to `(r_hi, R)` while
   fixing `v = 0` (`‖v‖ ≤ ε/4`), `‖v‖ ≥ R`, `{χ = 0}`, and `F '' Kᶜ`. Covers leaf collars AND
   `S.baseMap '' puncturedDiscBase`!
4. **`p1bStep3_exists_torus_coneExpel_A`** & **`p1bStep3_exists_torus_coneExpel_B`**: Step T1 in
   `torusThickOpenDom`, radially expelling the polar angle vector `(β, σ_A)` (or `(α, σ_B)`) while
   preserving `θ` (or `φ`) and the normal radius **`r = ‖v‖` IDENTICALLY** (so orbits never exit
   `modelPuncturedTorus4DInt` regardless of how small `ρ_big` is!).
5. **`p1bStep3_exists_torus_radialExpel`**: Step T2 in `torusThickOpenDom`, radially expelling
   `r = ‖v‖ ∈ [ε_r, 1]` to `(1, R_r)` gated to `0` near `∂B°` and inside open cones around
   `basisA` and `basisB`, preserving `(θ, φ, v/‖v‖)` identically.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open Poincare4DModern.DiffTop

section ClosedFormRadialExpel

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Lifting a Compactly Supported `Euc4` Diffeomorphism Across an Open Embedding -/

private lemma ft03c2_comp_hasDerivAt_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : ℝ → E} {x₀ : E} {g' : E}
    {f' : E →L[ℝ] F} (hf : HasFDerivAt f f' x₀) (hg : HasDerivAt g g' 0) (hx : g 0 = x₀) :
    HasDerivAt (fun t => f (g t)) (f' g') 0 := by
  subst hx; exact hf.comp_hasDerivAt (0 : ℝ) hg

private lemma ft03c2_apply_symm (Φ : SmoothDiffeo4D M) (y : M) : Φ (Φ.symm y) = y :=
  Φ.toHomeomorph.apply_symm_apply y

private lemma ft03c2_symm_apply (Φ : SmoothDiffeo4D M) (y : M) : Φ.symm (Φ y) = y :=
  Φ.toHomeomorph.symm_apply_apply y

/-- Lift a smooth globally bijective `H : Euc4 → Euc4` (regular on open `W`, equal to `id` outside
compact `K ⊆ W`) across a smooth open embedding `(W, F, inv)` to a global `SmoothDiffeo4D M`. -/
theorem p1bStep3_lift_openEmb_diffeo
    {W K : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hK_cpt : IsCompact K) (hKW : K ⊆ W)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {H : Euc4 → Euc4}
    (hH_cd : ContDiff ℝ ∞ H) (hH_bij : Bijective H)
    (hH_fd : ∀ z ∈ W, Bijective (fderiv ℝ H z))
    (hH_id : ∀ z ∉ K, H z = z) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ z ∈ W, Φ (F z) = F (H z)) ∧
      (∀ z ∈ W, Φ.symm (F (H z)) = F z) ∧
      (∀ x ∉ F '' K, Φ x = x) ∧
      (∀ x ∉ F '' K, Φ.symm x = x) ∧
      (∀ z ∈ W, H z = z → Φ (F z) = F z ∧ Φ.symm (F z) = F z) := by
  classical
  let eH : Euc4 ≃ Euc4 := Equiv.ofBijective H hH_bij
  have hH_K : ∀ z : Euc4, H z ∈ K ↔ z ∈ K := fun z => by
    constructor
    · intro hHz; by_contra hz; rw [hH_id z hz] at hHz; exact hz hHz
    · intro hz; by_contra hHz
      have := hH_bij.1 (hH_id (H z) hHz)
      exact hHz (this.symm ▸ hz)
  have hHinv_id : ∀ z ∉ K, eH.symm z = z := fun z hz =>
    eH.injective (by rw [eH.apply_symm_apply]; change z = H z; exact (hH_id z hz).symm)
  have hHinv_K : ∀ z : Euc4, eH.symm z ∈ K ↔ z ∈ K := fun z => by
    have h1 := hH_K (eH.symm z)
    have h2 : H (eH.symm z) = z := eH.apply_symm_apply z
    rw [h2] at h1; exact h1.symm
  have hH_W : ∀ z ∈ W, H z ∈ W := fun z hz => by
    by_cases hzk : z ∈ K
    · exact hKW ((hH_K z).mpr hzk)
    · rwa [hH_id z hzk]
  have hHinv_W : ∀ z ∈ W, eH.symm z ∈ W := fun z hz => by
    by_cases hzk : z ∈ K
    · exact hKW ((hHinv_K z).mpr hzk)
    · rwa [hHinv_id z hzk]
  have hHinv_cd : ContDiff ℝ ∞ eH.symm := by
    obtain ⟨W₀, invH, hW₀_o, hK_W₀, _, _, hImg_o, hinvH_md, hinvH_left, _⟩ :=
      exists_open_diffeo_of_compact_injOn (M := Euc4) hW_o hK_cpt hKW
        hH_cd.contMDiff.contMDiffOn (fun z hz => by simpa using hH_fd z hz) (hH_bij.1.injOn)
    have hinvH_cd : ContDiffOn ℝ ∞ invH (H '' W₀) := contMDiffOn_iff_contDiffOn.mp hinvH_md
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ K
    · have hy_img : y ∈ H '' W₀ :=
        ⟨eH.symm y, hK_W₀ ((hHinv_K y).mpr hy), eH.apply_symm_apply y⟩
      have hEq : Set.EqOn eH.symm invH (H '' W₀) := by
        rintro _ ⟨z, hz, rfl⟩
        rw [hinvH_left z hz]; exact eH.symm_apply_apply z
      exact (hinvH_cd.contDiffAt (hImg_o.mem_nhds hy_img)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hImg_o.mem_nhds hy_img) hEq)
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_cpt.isClosed.isOpen_compl.mem_nhds hy) hHinv_id)
  let K_M : Set M := F '' K
  have hKM_cl : IsClosed K_M :=
    (hK_cpt.image_of_continuousOn (hF_cd.continuousOn.mono hKW)).isClosed
  let fwd : M → M := fun x => if x ∈ F '' W then F (H (inv x)) else x
  let bwd : M → M := fun x => if x ∈ F '' W then F (eH.symm (inv x)) else x
  have hinv_W : ∀ x ∈ F '' W, inv x ∈ W := by
    rintro _ ⟨z, hz, rfl⟩; rwa [hleft z hz]
  have hfwd_out : ∀ x ∉ K_M, fwd x = x := fun x hx => by
    dsimp only [fwd]; split_ifs with hxo
    · have hnk : inv x ∉ K := fun hk => hx ⟨inv x, hk, hright x hxo⟩
      rw [hH_id _ hnk, hright x hxo]
    · rfl
  have hbwd_out : ∀ x ∉ K_M, bwd x = x := fun x hx => by
    dsimp only [bwd]; split_ifs with hxo
    · have hnk : inv x ∉ K := fun hk => hx ⟨inv x, hk, hright x hxo⟩
      rw [hHinv_id _ hnk, hright x hxo]
    · rfl
  have hfwd_in : ∀ x ∈ F '' W, fwd x ∈ F '' W := fun x hx => by
    dsimp only [fwd]; rw [if_pos hx]; exact ⟨H (inv x), hH_W _ (hinv_W x hx), rfl⟩
  have hbwd_in : ∀ x ∈ F '' W, bwd x ∈ F '' W := fun x hx => by
    dsimp only [bwd]; rw [if_pos hx]; exact ⟨eH.symm (inv x), hHinv_W _ (hinv_W x hx), rfl⟩
  have hLI : LeftInverse bwd fwd := fun x => by
    by_cases hx : x ∈ F '' W
    · have hfx := hfwd_in x hx
      dsimp only [bwd, fwd] at hfx ⊢
      rw [if_pos hx] at hfx ⊢; rw [if_pos hfx, hleft _ (hH_W _ (hinv_W x hx))]
      change F (eH.symm (eH (inv x))) = x
      rw [eH.symm_apply_apply, hright x hx]
    · dsimp only [bwd, fwd]; rw [if_neg hx, if_neg hx]
  have hRI : RightInverse bwd fwd := fun x => by
    by_cases hx : x ∈ F '' W
    · have hbx := hbwd_in x hx
      dsimp only [fwd, bwd] at hbx ⊢
      rw [if_pos hx] at hbx ⊢; rw [if_pos hbx, hleft _ (hHinv_W _ (hinv_W x hx))]
      change F (eH (eH.symm (inv x))) = x
      rw [eH.apply_symm_apply, hright x hx]
    · dsimp only [fwd, bwd]; rw [if_neg hx, if_neg hx]
  have hfwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ fwd := fun x => by
    by_cases hx : x ∈ F '' W
    · have hev : fwd =ᶠ[𝓝 x] fun y => F (H (inv y)) :=
        Filter.eventually_of_mem (hFW_o.mem_nhds hx) fun y hy => by dsimp only [fwd]; rw [if_pos hy]
      exact ((hF_cd.contMDiffAt (hW_o.mem_nhds (hH_W _ (hinv_W x hx)))).comp x
        (hH_cd.contMDiff.contMDiffAt.comp x (hinv_cd.contMDiffAt (hFW_o.mem_nhds hx)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKM_cl.isOpen_compl.mem_nhds fun h => hx (image_mono hKW h)) hfwd_out)
  have hbwd_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ bwd := fun x => by
    by_cases hx : x ∈ F '' W
    · have hev : bwd =ᶠ[𝓝 x] fun y => F (eH.symm (inv y)) :=
        Filter.eventually_of_mem (hFW_o.mem_nhds hx) fun y hy => by dsimp only [bwd]; rw [if_pos hy]
      exact ((hF_cd.contMDiffAt (hW_o.mem_nhds (hHinv_W _ (hinv_W x hx)))).comp x
        (hHinv_cd.contMDiff.contMDiffAt.comp x (hinv_cd.contMDiffAt (hFW_o.mem_nhds hx)))).congr_of_eventuallyEq hev
    · exact contMDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKM_cl.isOpen_compl.mem_nhds fun h => hx (image_mono hKW h)) hbwd_out)
  let Φ : SmoothDiffeo4D M :=
    { toHomeomorph :=
        { toEquiv := ⟨fwd, bwd, hLI, hRI⟩
          continuous_toFun := hfwd_md.continuous
          continuous_invFun := hbwd_md.continuous }
      contMDiff_fwd := hfwd_md
      contMDiff_bwd := hbwd_md }
  have hΦ_eq : ∀ z ∈ W, Φ (F z) = F (H z) := fun z hz => by
    change fwd (F z) = F (H z); dsimp only [fwd]; rw [if_pos ⟨z, hz, rfl⟩, hleft z hz]
  refine ⟨Φ, hΦ_eq, fun z hz => by
      rw [← hΦ_eq z hz]; exact ft03c2_symm_apply Φ (F z),
    hfwd_out, hbwd_out, fun z hz hHz => ?_⟩
  have h1 : Φ (F z) = F z := (hΦ_eq z hz).trans (congrArg F hHz)
  exact ⟨h1, by calc Φ.symm (F z) = Φ.symm (Φ (F z)) := congrArg Φ.symm h1.symm
                    _ = F z := ft03c2_symm_apply Φ (F z)⟩

/-! ## Section 2 — Explicit 1D Radial Contraction (`ψ`) & 2D Direction-Preserving Contraction -/

/-- Explicit `C^∞` strictly increasing 1D contraction `ψ : ℝ → ℝ` equal to `id` on `(-∞, ε/4]`
and `[R, ∞)`, shrinking `[0, r_hi]` into `[0, ψ r_hi]` with `ψ r_hi < ε` and `ψ t ≤ t` on `[0, r_hi]`. -/
theorem p1bStep3_exists_radialContract1D {ε r_hi R : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < r_hi) (hhi_R : r_hi < R) :
    ∃ (ψ η : ℝ → ℝ) (c : ℝ),
      0 < c ∧ c < 1 ∧
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ η ∧
      (∀ x, HasDerivAt ψ (η x) x) ∧
      (∀ x, c ≤ η x) ∧
      (∀ x ≤ ε / 4, ψ x = x) ∧
      (∀ x ≥ R, ψ x = x) ∧
      ψ r_hi < ε ∧
      (∀ x, 0 ≤ x → x ≤ r_hi → ψ x ≤ x) ∧
      StrictMono ψ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, StrictMono (fun x : ℝ => (1 - s) * x + s * ψ x) ∧
        Bijective (fun x : ℝ => (1 - s) * x + s * ψ x)) := by
  let a : ℝ := ε / 4
  let b : ℝ := ε / 2
  let c : ℝ := (ε / 2) / (r_hi + 1)
  have hc0 : 0 < c := div_pos (half_pos hε0) (by linarith)
  have hc1 : c < 1 := by dsimp [c]; rw [div_lt_one (by linarith)]; linarith
  let d : ℝ := (R - r_hi) / 4
  have hd0 : 0 < d := by dsimp [d]; linarith
  let r₁ : ℝ := r_hi
  let r₂ : ℝ := r_hi + d
  let r₃ : ℝ := r_hi + 2 * d
  let r₄ : ℝ := r_hi + 3 * d
  let r₅ : ℝ := R
  let s1 : ℝ → ℝ := fun t => Real.smoothTransition ((t - a) / (b - a))
  let s2 : ℝ → ℝ := fun t => Real.smoothTransition ((t - r₄) / (r₅ - r₄))
  let η₀ : ℝ → ℝ := fun t => 1 - (1 - c) * s1 t + (1 - c) * s2 t
  have hs1_cd : ContDiff ℝ ∞ s1 :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hs2_cd : ContDiff ℝ ∞ s2 :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hη₀_cd : ContDiff ℝ ∞ η₀ :=
    (contDiff_const.sub (contDiff_const.mul hs1_cd)).add (contDiff_const.mul hs2_cd)
  have hη₀_ge (t : ℝ) : c ≤ η₀ t := by
    have h1 := Real.smoothTransition.le_one ((t - a) / (b - a))
    have h2 := Real.smoothTransition.nonneg ((t - r₄) / (r₅ - r₄))
    dsimp only [η₀, s1, s2]; nlinarith
  have hη₀_le (t : ℝ) : η₀ t ≤ 1 := by
    by_cases htb : t ≤ r₄
    · have h2 : s2 t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [r₄, r₅, d]; linarith))
      have h1 := Real.smoothTransition.nonneg ((t - a) / (b - a))
      dsimp only [η₀]; rw [h2]; dsimp only [s1]; nlinarith
    · push Not at htb
      have h1 : s1 t = 1 := Real.smoothTransition.one_of_one_le
        ((one_le_div (by dsimp [a, b]; linarith)).mpr (by dsimp [a, b, r₄, d] at htb ⊢; linarith))
      have h2 := Real.smoothTransition.le_one ((t - r₄) / (r₅ - r₄))
      dsimp only [η₀]; rw [h1]; dsimp only [s2]; nlinarith
  have hη₀_lo {t : ℝ} (ht : t ≤ a) : η₀ t = 1 := by
    have h1 : s1 t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [a, b]; linarith))
    have h2 : s2 t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by dsimp [a, r₄, d] at ht ⊢; linarith) (by dsimp [r₄, r₅, d]; linarith))
    dsimp only [η₀]; rw [h1, h2]; ring
  have hη₀_mid {t : ℝ} (ht1 : b ≤ t) (ht2 : t ≤ r₄) : η₀ t = c := by
    have h1 : s1 t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by dsimp [a, b]; linarith)).mpr (by dsimp [a, b] at ht1 ⊢; linarith))
    have h2 : s2 t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [r₄, r₅, d]; linarith))
    dsimp only [η₀]; rw [h1, h2]; ring
  have hη₀_hi {t : ℝ} (ht : R ≤ t) : η₀ t = 1 := by
    have h1 : s1 t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by dsimp [a, b]; linarith)).mpr (by dsimp [a, b]; linarith))
    have h2 : s2 t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div (by dsimp [r₄, r₅, d]; linarith)).mpr (by dsimp [r₄, r₅, d]; linarith))
    dsimp only [η₀]; rw [h1, h2]; ring
  let β : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - r₁) / (r₂ - r₁)) *
      (1 - Real.smoothTransition ((t - r₃) / (r₄ - r₃)))
  have hβ_cd : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hβ_nn (t : ℝ) : 0 ≤ β t :=
    mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one ((t - r₃) / (r₄ - r₃))])
  have hβ_le_r1 {t : ℝ} (ht : t ≤ r₁) : β t = 0 := by
    dsimp only [β]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by dsimp [r₁, r₂]; linarith)),
      zero_mul]
  have hβ_ge_r4 {t : ℝ} (ht : r₄ ≤ t) : β t = 0 := by
    dsimp only [β]
    have hpos : 0 < r₄ - r₃ := by dsimp [r₃, r₄]; linarith
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hpos).mpr (by linarith)), sub_self, mul_zero]
  have hβ_mid {t : ℝ} (ht1 : r₂ ≤ t) (ht2 : t ≤ r₃) : β t = 1 := by
    dsimp only [β]
    have hp1 : 0 < r₂ - r₁ := by dsimp [r₁, r₂]; linarith
    have hp2 : 0 < r₄ - r₃ := by dsimp [r₃, r₄]; linarith
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hp1).mpr (by linarith)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hp2.le)]
    ring
  let B : ℝ := ∫ t in (0 : ℝ)..r₁, η₀ t
  let J : ℝ := ∫ t in r₁..r₅, η₀ t
  let Ib : ℝ := ∫ t in r₁..r₅, β t
  have hB_lt : B < ε := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη₀_cd.continuous.intervalIntegrable 0 b) (hη₀_cd.continuous.intervalIntegrable b r₁)).symm
    have h1 : ∫ t in (0 : ℝ)..b, η₀ t ≤ b := by
      have := intervalIntegral.integral_mono_on (μ := volume) (by dsimp [b]; linarith)
        (hη₀_cd.continuous.intervalIntegrable 0 b) intervalIntegrable_const (fun t _ => hη₀_le t)
      simpa using this
    have h2 : ∫ t in b..r₁, η₀ t = c * (r₁ - b) := by
      have hcon : EqOn η₀ (fun _ => c) (uIcc b r₁) := fun t ht => by
        rw [uIcc_of_le (by dsimp [b, r₁]; linarith)] at ht
        exact hη₀_mid ht.1 (by dsimp [r₁, r₄, d] at ht ⊢; linarith [ht.2])
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hcr : c * (r₁ - b) < ε / 2 := by
      have : c * (r_hi + 1) = ε / 2 := by dsimp [c]; field_simp [show r_hi + 1 ≠ 0 by linarith]
      dsimp [r₁, b]; nlinarith
    change ∫ t in (0 : ℝ)..r₁, η₀ t < ε; rw [hsp, h2]; dsimp [b] at h1; linarith
  have hJ_le : J ≤ R - r_hi := by
    have := intervalIntegral.integral_mono_on (μ := volume) (by dsimp [r₁, r₅]; linarith)
      (hη₀_cd.continuous.intervalIntegrable r₁ r₅) intervalIntegrable_const (fun t _ => hη₀_le t)
    simpa [r₁, r₅] using this
  have hIb_pos : 0 < Ib := by
    have hs1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hβ_cd.continuous.intervalIntegrable r₁ r₂) (hβ_cd.continuous.intervalIntegrable r₂ r₅)).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hβ_cd.continuous.intervalIntegrable r₂ r₃) (hβ_cd.continuous.intervalIntegrable r₃ r₅)).symm
    have hi1 : 0 ≤ ∫ t in r₁..r₂, β t :=
      intervalIntegral.integral_nonneg (by dsimp [r₁, r₂]; linarith) fun t _ => hβ_nn t
    have hi3 : 0 ≤ ∫ t in r₃..r₅, β t :=
      intervalIntegral.integral_nonneg (by dsimp [r₃, r₅, d]; linarith) fun t _ => hβ_nn t
    have hi2 : ∫ t in r₂..r₃, β t = d := by
      have hcon : EqOn β (fun _ => (1 : ℝ)) (uIcc r₂ r₃) := fun t ht => by
        rw [uIcc_of_le (by dsimp [r₂, r₃]; linarith)] at ht
        exact hβ_mid ht.1 ht.2
      rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      dsimp [r₂, r₃]; ring
    change 0 < ∫ t in r₁..r₅, β t; rw [hs1, hs2, hi2]; linarith
  let Mc : ℝ := (R - (B + J)) / Ib
  have hMc_pos : 0 < Mc := div_pos (by linarith) hIb_pos
  let η : ℝ → ℝ := fun t => η₀ t + Mc * β t
  have hη_cd : ContDiff ℝ ∞ η := hη₀_cd.add (contDiff_const.mul hβ_cd)
  have hη_ge (t : ℝ) : c ≤ η t := by dsimp only [η]; linarith [hη₀_ge t, mul_nonneg hMc_pos.le (hβ_nn t)]
  let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, η t
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη_cd.continuous.intervalIntegrable 0 x)
      (hη_cd.continuous.stronglyMeasurableAtFilter _ _) hη_cd.continuous.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun y => (hψ_deriv y).differentiableAt,
      by rw [show deriv ψ = η from funext fun y => (hψ_deriv y).deriv]; exact hη_cd⟩
  have hψ_lo : ∀ x ≤ ε / 4, ψ x = x := fun x hx => by
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc 0 x) := fun t ht => by
      have hta : t ≤ a := by
        rcases le_total 0 x with h | h
        · rw [uIcc_of_le h] at ht; exact ht.2.trans hx
        · rw [uIcc_of_ge h] at ht; exact ht.2.trans (by dsimp [a]; positivity)
      dsimp only [η]; rw [hη₀_lo hta, hβ_le_r1 (by dsimp [a, r₁] at hta ⊢; linarith), mul_zero, add_zero]
    dsimp only [ψ]; rw [intervalIntegral.integral_congr hcon]; simp
  have hψ_r1 : ψ r_hi = B := by
    dsimp only [ψ, B]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ r_hi)] at ht
    dsimp only [η]; rw [hβ_le_r1 ht.2, mul_zero, add_zero]
  have hψ_R : ψ R = R := by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη_cd.continuous.intervalIntegrable 0 r₁) (hη_cd.continuous.intervalIntegrable r₁ r₅)).symm
    have hadd := intervalIntegral.integral_add (μ := volume)
      (hη₀_cd.continuous.intervalIntegrable r₁ r₅)
      ((hβ_cd.continuous.const_mul Mc).intervalIntegrable r₁ r₅)
    have hmul := intervalIntegral.integral_const_mul (μ := volume) Mc (fun t => β t) (a := r₁) (b := r₅)
    have h1 : ∫ t in (0 : ℝ)..r₁, η t = B := hψ_r1
    change ∫ t in (0 : ℝ)..r₅, η t = R
    rw [hsp, h1, show (∫ t in r₁..r₅, η t) = J + Mc * Ib by
      dsimp only [η, J, Ib]; rw [hadd, hmul]]
    dsimp only [Mc]; field_simp [hIb_pos.ne']; ring
  have hψ_hi : ∀ x ≥ R, ψ x = x := fun x hx => by
    have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hη_cd.continuous.intervalIntegrable 0 R) (hη_cd.continuous.intervalIntegrable R x)).symm
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc R x) := fun t ht => by
      rw [uIcc_of_le hx] at ht
      dsimp only [η]; rw [hη₀_hi ht.1, hβ_ge_r4 (by dsimp [r₄, d]; linarith [ht.1]), mul_zero, add_zero]
    change ∫ t in (0 : ℝ)..x, η t = x
    rw [hsp, show ∫ t in (0 : ℝ)..R, η t = R from hψ_R, intervalIntegral.integral_congr hcon,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  have hψ_le_id : ∀ x, 0 ≤ x → x ≤ r_hi → ψ x ≤ x := fun x hx0 hxr => by
    have := intervalIntegral.integral_mono_on (μ := volume) hx0
      (hη_cd.continuous.intervalIntegrable 0 x) intervalIntegrable_const fun t ht => by
        dsimp only [η]; rw [hβ_le_r1 (ht.2.trans hxr), mul_zero, add_zero]; exact hη₀_le t
    simpa [ψ] using this
  have hψ_sm : StrictMono ψ := strictMono_of_deriv_pos fun x => by
    rw [(hψ_deriv x).deriv]; linarith [hη_ge x]
  have hblend : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (fun x : ℝ => (1 - s) * x + s * ψ x) ∧
      Bijective (fun x : ℝ => (1 - s) * x + s * ψ x) := fun s hs => by
    let g : ℝ → ℝ := fun x => (1 - s) * x + s * ψ x
    have hsm : StrictMono g := strictMono_of_deriv_pos fun x => by
      have h1 := (hasDerivAt_id x).const_mul (1 - s)
      have h2 := (hψ_deriv x).const_mul s
      have hd : deriv g x = (1 - s) * 1 + s * η x := (HasDerivAt.add h1 h2).deriv
      rw [hd]; nlinarith [hs.1, hs.2, hη_ge x, hc0]
    have hcont : Continuous g :=
      (continuous_const.mul continuous_id).add (continuous_const.mul hψ_cd.continuous)
    have hsur : Surjective g := fun y => by
      let lo := min y 0
      let hi := max y R
      have hlo : g lo = lo := by dsimp [g]; rw [hψ_lo lo (by dsimp [lo]; linarith [min_le_right y 0])]; ring
      have hhi : g hi = hi := by dsimp [g]; rw [hψ_hi hi (le_max_right y R)]; ring
      have hmem : y ∈ Icc (g lo) (g hi) := by
        rw [hlo, hhi]; exact ⟨min_le_left _ _, le_max_left _ _⟩
      obtain ⟨x, _, hgx⟩ := intermediate_value_Icc (by dsimp [lo, hi]; linarith [min_le_right y 0, le_max_right y R])
        hcont.continuousOn hmem
      exact ⟨x, hgx⟩
    exact ⟨hsm, hsm.injective, hsur⟩
  exact ⟨ψ, η, c, hc0, hc1, hψ_cd, hη_cd, hψ_deriv, hη_ge, hψ_lo, hψ_hi,
    hψ_r1 ▸ hB_lt, hψ_le_id, hψ_sm, hblend⟩

/-- Direction-preserving 2D radial contraction `rc2D ψ s v`. -/
def ft03c2_rc2D (ψ : ℝ → ℝ) (s : ℝ) (v : Euc2) : Euc2 :=
  if v = 0 then 0 else (((1 - s) * ‖v‖ + s * ψ ‖v‖) / ‖v‖) • v

private lemma ft03c2_rc2D_eq_self_of_psi_eq {ψ : ℝ → ℝ} {s : ℝ} {v : Euc2}
    (h : ψ ‖v‖ = ‖v‖) : ft03c2_rc2D ψ s v = v := by
  dsimp only [ft03c2_rc2D]; split_ifs with hv
  · exact hv.symm
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [h, show ((1 - s) * ‖v‖ + s * ‖v‖) / ‖v‖ = 1 by field_simp [hn]; ring, one_smul]

private lemma ft03c2_rc2D_zero_s (ψ : ℝ → ℝ) (v : Euc2) : ft03c2_rc2D ψ 0 v = v := by
  dsimp only [ft03c2_rc2D]; split_ifs with hv
  · exact hv.symm
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [show ((1 - (0 : ℝ)) * ‖v‖ + 0 * ψ ‖v‖) / ‖v‖ = 1 by field_simp [hn]; ring, one_smul]

private lemma ft03c2_rc2D_norm {ψ : ℝ → ℝ} (hψ_sm : StrictMono ψ) (hψ0 : ψ 0 = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Euc2) :
    ‖ft03c2_rc2D ψ s v‖ = (1 - s) * ‖v‖ + s * ψ ‖v‖ := by
  dsimp only [ft03c2_rc2D]; split_ifs with hv
  · subst hv; simp [hψ0]
  · have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hψp : 0 < ψ ‖v‖ := by rw [← hψ0]; exact hψ_sm hnp
    have hnum : 0 ≤ (1 - s) * ‖v‖ + s * ψ ‖v‖ := by nlinarith [hs.1, hs.2]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnum hnp.le), div_mul_cancel₀ _ hnp.ne']

private lemma ft03c2_rc2D_unit {ψ : ℝ → ℝ} (hψ_sm : StrictMono ψ) (hψ0 : ψ 0 = 0)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v : Euc2} (hv : v ≠ 0) :
    ‖ft03c2_rc2D ψ s v‖⁻¹ • ft03c2_rc2D ψ s v = ‖v‖⁻¹ • v := by
  have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hψp : 0 < ψ ‖v‖ := by rw [← hψ0]; exact hψ_sm hnp
  have hnum : 0 < (1 - s) * ‖v‖ + s * ψ ‖v‖ := by
    have : min ‖v‖ (ψ ‖v‖) ≤ (1 - s) * ‖v‖ + s * ψ ‖v‖ := by
      nlinarith [min_le_left ‖v‖ (ψ ‖v‖), min_le_right ‖v‖ (ψ ‖v‖), hs.1, hs.2]
    linarith [lt_min hnp hψp]
  rw [ft03c2_rc2D_norm hψ_sm hψ0 hs v]
  dsimp only [ft03c2_rc2D]; rw [if_neg hv, smul_smul]
  congr 1; field_simp [hnp.ne', hnum.ne']

private lemma ft03c2_contDiffOn_norm_euc2 :
    ContDiffOn ℝ ∞ (fun v : Euc2 => ‖v‖) {v : Euc2 | v ≠ 0} := fun v hv =>
  (contDiffAt_norm ℝ (n := ∞) hv).contDiffWithinAt

private lemma ft03c2_contDiff_rc2D {ψ : ℝ → ℝ} {a : ℝ} (ha0 : 0 < a)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_lo : ∀ x ≤ a, ψ x = x) :
    ContDiff ℝ ∞ (fun p : ℝ × Euc2 => ft03c2_rc2D ψ p.1 p.2) := by
  rw [contDiff_iff_contDiffAt]; rintro ⟨s, v⟩
  by_cases hv : ‖v‖ < a
  · have hopen : IsOpen {p : ℝ × Euc2 | ‖p.2‖ < a} := isOpen_lt continuous_snd.norm continuous_const
    refine contDiffAt_snd.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hv) ?_)
    rintro ⟨s', v'⟩ hv'; exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo ‖v'‖ (le_of_lt hv'))
  · push Not at hv
    have hv_ne : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le ha0 hv)
    have hopen : IsOpen {p : ℝ × Euc2 | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have hn : ContDiffAt ℝ ∞ (fun p : ℝ × Euc2 => ‖p.2‖) (s, v) :=
      (contDiffAt_norm ℝ (n := ∞) hv_ne).comp (s, v) contDiffAt_snd
    have hsm : ContDiffAt ℝ ∞ (fun p : ℝ × Euc2 =>
        (((1 - p.1) * ‖p.2‖ + p.1 * ψ ‖p.2‖) / ‖p.2‖) • p.2) (s, v) :=
      ((((contDiffAt_const.sub contDiffAt_fst).mul hn).add
        (contDiffAt_fst.mul (hψ_cd.contDiffAt.comp _ hn))).div hn (norm_ne_zero_iff.mpr hv_ne)).smul
        contDiffAt_snd
    exact hsm.congr_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hv_ne) fun p hp => by
      dsimp only [ft03c2_rc2D]; rw [if_neg hp])

/-- Differentiating `v ↦ ‖v‖⁻¹ • v` at `v ≠ 0`: kernel is `ℝ • v`. -/
private lemma ft03c2_unit_deriv_zero_iff {v dw : Euc2} (hv : v ≠ 0)
    (hd : HasDerivAt (fun t : ℝ => ‖v + t • dw‖⁻¹ • (v + t • dw)) 0 0) :
    ∃ c₀ : ℝ, dw = c₀ • v := by
  have hnp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlin : HasDerivAt (fun t : ℝ => v + t • dw) dw 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add v
  have hnorm_d : DifferentiableAt ℝ (fun t : ℝ => ‖v + t • dw‖) 0 := by
    have hv0 : v + (0 : ℝ) • dw = v := by simp
    exact (((contDiffAt_norm ℝ (n := ∞) (hv0.symm ▸ hv)).differentiableAt (by simp))).comp (0 : ℝ) hlin.differentiableAt
  have hprod := hnorm_d.hasDerivAt.smul hd
  have hev : (fun t : ℝ => ‖v + t • dw‖ • (‖v + t • dw‖⁻¹ • (v + t • dw))) =ᶠ[𝓝 0]
      fun t => v + t • dw := by
    have ho : IsOpen {t : ℝ | v + t • dw ≠ 0} :=
      isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
    filter_upwards [ho.mem_nhds (by simpa using hv)] with t ht
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht), one_smul]
  have heq := (hprod.congr_of_eventuallyEq hev.symm).unique hlin
  simp only [zero_smul, add_zero, zero_add, smul_zero, smul_smul] at heq
  exact ⟨deriv (fun t : ℝ => ‖v + t • dw‖) 0 * ‖v‖⁻¹, heq.symm⟩

/-- Pointwise radial `fderiv` injectivity for `v ↦ rc2D ψ (χ v) v` whenever `χ` is radially invariant! -/
private lemma ft03c2_rc2D_radInv_deriv_inj {ψ η : ℝ → ℝ} {c a : ℝ}
    (hc0 : 0 < c) (ha0 : 0 < a) (hψ_deriv : ∀ x, HasDerivAt ψ (η x) x)
    (hη_ge : ∀ x, c ≤ η x) (hψ_sm : StrictMono ψ) (hψ0 : ψ 0 = 0)
    (hψ_lo : ∀ x ≤ a, ψ x = x)
    {χ : Euc2 → ℝ} (hχ_bnd : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (hχ_rad : ∀ v (t : ℝ), 0 < t → χ (t • v) = χ v)
    {v dw : Euc2}
    (hF_d : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)) 0 0) :
    dw = 0 := by
  by_cases hv : ‖v‖ < a
  · have ho : IsOpen {t : ℝ | ‖v + t • dw‖ < a} :=
      isOpen_lt (continuous_const.add (continuous_id.smul continuous_const)).norm continuous_const
    have hev : (fun t : ℝ => ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)) =ᶠ[𝓝 0]
        fun t => v + t • dw :=
      Filter.eventually_of_mem (ho.mem_nhds (by simpa using hv)) fun t ht =>
        ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ (le_of_lt ht))
    have hlin : HasDerivAt (fun t : ℝ => v + t • dw) dw 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add v
    exact (hlin.unique (hF_d.congr_of_eventuallyEq hev.symm))
  · push Not at hv
    have hnp : 0 < ‖v‖ := lt_of_lt_of_le ha0 hv
    have hv_ne : v ≠ 0 := norm_pos_iff.mp hnp
    have hF0_ne : ft03c2_rc2D ψ (χ v) v ≠ 0 := by
      rw [← norm_pos_iff, ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd v)]
      have hψp : 0 < ψ ‖v‖ := by rw [← hψ0]; exact hψ_sm hnp
      have : min ‖v‖ (ψ ‖v‖) ≤ (1 - χ v) * ‖v‖ + χ v * ψ ‖v‖ := by
        nlinarith [min_le_left ‖v‖ (ψ ‖v‖), min_le_right ‖v‖ (ψ ‖v‖), (hχ_bnd v).1, (hχ_bnd v).2]
      linarith [lt_min hnp hψp]
    have hunit_cd : ContDiffAt ℝ ∞ (fun w : Euc2 => ‖w‖⁻¹ • w) (ft03c2_rc2D ψ (χ v) v) :=
      ((contDiffAt_norm ℝ (n := ∞) hF0_ne).inv (norm_ne_zero_iff.mpr hF0_ne)).smul contDiffAt_id
    have hunit_d0 : HasDerivAt (fun t : ℝ =>
        ‖ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)‖⁻¹ •
          ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)) 0 0 := by
      have hv0 : ft03c2_rc2D ψ (χ (v + (0 : ℝ) • dw)) (v + (0 : ℝ) • dw) = ft03c2_rc2D ψ (χ v) v := by simp
      have hfd := (hv0 ▸ hunit_cd.differentiableAt (by simp)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hF_d
      simpa [Function.comp_def] using hc
    have hev_u : (fun t : ℝ => ‖ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)‖⁻¹ •
          ft03c2_rc2D ψ (χ (v + t • dw)) (v + t • dw)) =ᶠ[𝓝 0]
        fun t => ‖v + t • dw‖⁻¹ • (v + t • dw) := by
      have ho : IsOpen {t : ℝ | v + t • dw ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [ho.mem_nhds (by simpa using hv_ne)] with t ht
      exact ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd _) ht
    obtain ⟨c₀, hdw⟩ := ft03c2_unit_deriv_zero_iff hv_ne (hunit_d0.congr_of_eventuallyEq hev_u.symm)
    subst hdw
    -- Now differentiate the norm along `t ↦ (1 + t * c₀) • v` where `χ` is constant `s := χ v`!
    let s := χ v
    have hnd0 : HasDerivAt (fun t : ℝ => ‖ft03c2_rc2D ψ (χ (v + t • (c₀ • v))) (v + t • (c₀ • v))‖) 0 0 := by
      have hv0 : ft03c2_rc2D ψ (χ (v + (0 : ℝ) • (c₀ • v))) (v + (0 : ℝ) • (c₀ • v)) =
          ft03c2_rc2D ψ (χ v) v := by simp
      have hfd := ((contDiffAt_norm ℝ (n := ∞) (hv0.symm ▸ hF0_ne)).differentiableAt (by simp)).hasFDerivAt
      have hc := hfd.comp_hasDerivAt (0 : ℝ) hF_d
      simpa [Function.comp_def] using hc
    have hev_n : (fun t : ℝ => ‖ft03c2_rc2D ψ (χ (v + t • (c₀ • v))) (v + t • (c₀ • v))‖) =ᶠ[𝓝 0]
        fun t => (1 - s) * ((1 + t * c₀) * ‖v‖) + s * ψ ((1 + t * c₀) * ‖v‖) := by
      have ho : IsOpen {t : ℝ | 0 < 1 + t * c₀} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      filter_upwards [ho.mem_nhds (by norm_num)] with t ht
      have hvt : v + t • (c₀ • v) = (1 + t * c₀) • v := by rw [smul_smul, add_smul, one_smul]
      rw [hvt, ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _), hχ_rad v (1 + t * c₀) ht,
        norm_smul, Real.norm_of_nonneg (le_of_lt ht)]
    have hlin_r : HasDerivAt (fun t : ℝ => (1 + t * c₀) * ‖v‖) (c₀ * ‖v‖) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + t * c₀) c₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c₀).const_add 1
      exact h1.mul_const ‖v‖
    have hψ_r : HasDerivAt (fun t : ℝ => ψ ((1 + t * c₀) * ‖v‖)) (η ‖v‖ * (c₀ * ‖v‖)) 0 := by
      have hc := (hψ_deriv ((1 + 0 * c₀) * ‖v‖)).comp (0 : ℝ) hlin_r
      simpa [Function.comp_def] using hc
    have hd_rhs : deriv (fun t : ℝ => (1 - s) * ((1 + t * c₀) * ‖v‖) + s * ψ ((1 + t * c₀) * ‖v‖)) 0 =
        (1 - s) * (c₀ * ‖v‖) + s * (η ‖v‖ * (c₀ * ‖v‖)) :=
      ((hlin_r.const_mul (1 - s)).add (hψ_r.const_mul s)).deriv
    have hd_lhs : deriv (fun t : ℝ => (1 - s) * ((1 + t * c₀) * ‖v‖) + s * ψ ((1 + t * c₀) * ‖v‖)) 0 = 0 :=
      (hnd0.congr_of_eventuallyEq hev_n.symm).deriv
    have hpos : 0 < ((1 - s) + s * η ‖v‖) * ‖v‖ := by
      have hmin : min (1 : ℝ) (η ‖v‖) ≤ (1 - s) + s * η ‖v‖ := by
        nlinarith [min_le_left (1 : ℝ) (η ‖v‖), min_le_right (1 : ℝ) (η ‖v‖), (hχ_bnd v).1, (hχ_bnd v).2]
      have h1 : 0 < (1 - s) + s * η ‖v‖ :=
        lt_of_lt_of_le (lt_min zero_lt_one (lt_of_lt_of_le hc0 (hη_ge ‖v‖))) hmin
      exact mul_pos h1 hnp
    have hc0_eq : c₀ = 0 :=
      (mul_eq_zero.mp (by linarith : (((1 - s) + s * η ‖v‖) * ‖v‖) * c₀ = 0)).resolve_left hpos.ne'
    rw [hc0_eq, zero_smul]

/-- Bijectivity of `v ↦ rc2D ψ (χ v) v` on `Euc2` when `χ` is radially invariant. -/
private lemma ft03c2_rc2D_radInv_bij {ψ : ℝ → ℝ}
    (hψ_sm : StrictMono ψ) (hψ0 : ψ 0 = 0)
    (hblend : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono (fun x : ℝ => (1 - s) * x + s * ψ x) ∧
      Bijective (fun x : ℝ => (1 - s) * x + s * ψ x))
    {χ : Euc2 → ℝ} (hχ_bnd : ∀ v, χ v ∈ Icc (0 : ℝ) 1)
    (hχ_rad : ∀ v (t : ℝ), 0 < t → χ (t • v) = χ v) :
    Bijective (fun v : Euc2 => ft03c2_rc2D ψ (χ v) v) := by
  constructor
  · intro v₁ v₂ hEq
    by_cases h1 : v₁ = 0
    · subst h1
      have h0 : ‖ft03c2_rc2D ψ (χ v₂) v₂‖ = 0 := by
        dsimp only at hEq; rw [← hEq]; simp [ft03c2_rc2D]
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd v₂)] at h0
      by_contra h2
      have hnp : 0 < ‖v₂‖ := norm_pos_iff.mpr (Ne.symm h2)
      have hψp : 0 < ψ ‖v₂‖ := by rw [← hψ0]; exact hψ_sm hnp
      have : min ‖v₂‖ (ψ ‖v₂‖) ≤ (1 - χ v₂) * ‖v₂‖ + χ v₂ * ψ ‖v₂‖ := by
        nlinarith [min_le_left ‖v₂‖ (ψ ‖v₂‖), min_le_right ‖v₂‖ (ψ ‖v₂‖), (hχ_bnd v₂).1, (hχ_bnd v₂).2]
      linarith [lt_min hnp hψp]
    · have h2 : v₂ ≠ 0 := by
        intro h2; subst h2
        have h0 : ‖ft03c2_rc2D ψ (χ v₁) v₁‖ = 0 := by
          dsimp only at hEq; rw [hEq]; simp [ft03c2_rc2D]
        rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd v₁)] at h0
        have hnp : 0 < ‖v₁‖ := norm_pos_iff.mpr h1
        have hψp : 0 < ψ ‖v₁‖ := by rw [← hψ0]; exact hψ_sm hnp
        have : min ‖v₁‖ (ψ ‖v₁‖) ≤ (1 - χ v₁) * ‖v₁‖ + χ v₁ * ψ ‖v₁‖ := by
          nlinarith [min_le_left ‖v₁‖ (ψ ‖v₁‖), min_le_right ‖v₁‖ (ψ ‖v₁‖), (hχ_bnd v₁).1, (hχ_bnd v₁).2]
        linarith [lt_min hnp hψp]
      have hu : ‖v₁‖⁻¹ • v₁ = ‖v₂‖⁻¹ • v₂ := by
        dsimp only at hEq
        rw [← ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd v₁) h1,
            ← ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd v₂) h2, hEq]
      have hχ_eq : χ v₁ = χ v₂ := by
        have h1' : χ (‖v₁‖⁻¹ • v₁) = χ v₁ := hχ_rad v₁ _ (inv_pos.mpr (norm_pos_iff.mpr h1))
        have h2' : χ (‖v₂‖⁻¹ • v₂) = χ v₂ := hχ_rad v₂ _ (inv_pos.mpr (norm_pos_iff.mpr h2))
        rw [← h1', hu, h2']
      have hn_eq : ‖v₁‖ = ‖v₂‖ := by
        have h := congrArg norm hEq
        rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd v₁), ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd v₂), hχ_eq] at h
        exact (hblend _ (hχ_bnd v₂)).1.injective h
      have := congrArg (fun u : Euc2 => ‖v₁‖ • u) hu
      rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h1), one_smul,
        hn_eq, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h2), one_smul] at this
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by simp [hw, ft03c2_rc2D]⟩
    · have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let s := χ w
      obtain ⟨r, hr⟩ := (hblend s (hχ_bnd w)).2.2 ‖w‖
      have hrp : 0 < r := by
        by_contra hle; push Not at hle
        have h0 := (hblend s (hχ_bnd w)).1.monotone hle
        have hz : (1 - s) * 0 + s * ψ 0 = 0 := by simp [hψ0]
        linarith
      let v : Euc2 := (r / ‖w‖) • w
      have hvn : ‖v‖ = r := by
        dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrp.le hwp.le), div_mul_cancel₀ _ hwp.ne']
      have hχv : χ v = s := hχ_rad w (r / ‖w‖) (div_pos hrp hwp)
      refine ⟨v, ?_⟩
      dsimp only [ft03c2_rc2D]
      have hr' : (1 - s) * r + s * ψ r = ‖w‖ := hr
      rw [if_neg (norm_pos_iff.mp (hvn ▸ hrp)), hχv, hvn, hr']
      dsimp [v]; rw [smul_smul, show ‖w‖ / r * (r / ‖w‖) = 1 by field_simp [hrp.ne', hwp.ne'], one_smul]

/-! ## Section 3 — Universal `Euc4` Normal-Fiber Radial Expulsion (Leaf Collars & `baseMap`) -/

/-- **Universal `Euc4` Normal-Fiber Radial Expulsion (`p1bStep3_exists_radialExpel_euc4`)**:
Across a smooth open embedding `(W, F, inv)`, expels the normal fiber `‖v‖ ∈ [ε, r_hi]` strictly past
`r_hi` (into `(r_hi, R)`) wherever the smooth `u`-cutoff `χ u = 1`, fixing `‖v‖ ≤ ε/4`, `‖v‖ ≥ R`,
`{χ u = 0}`, and `(F '' K)ᶜ`, and never pulling any point with `‖v‖ > r_0` (`r_0 ≤ r_hi`) into
`‖v‖ ≤ r_0`! -/
theorem p1bStep3_exists_radialExpel_euc4
    {W K : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hK_cpt : IsCompact K) (hKW : K ⊆ W)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε r_hi R : ℝ} (hε0 : 0 < ε) (hε_hi : ε < r_hi) (hhi_R : r_hi < R)
    {χ : Euc2 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bnd : ∀ u, χ u ∈ Icc (0 : ℝ) 1)
    (hsupp : ∀ z : Euc4, χ (euc4ToEuc2Prod z).1 ≠ 0 → ‖(euc4ToEuc2Prod z).2‖ ≤ R → z ∈ K) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' K, Φ x = x) ∧
      (∀ z ∈ W, (χ (euc4ToEuc2Prod z).1 = 0 ∨ ‖(euc4ToEuc2Prod z).2‖ ≤ ε / 4 ∨
        R ≤ ‖(euc4ToEuc2Prod z).2‖) → Φ (F z) = F z) ∧
      (∀ y : M, ∀ z ∈ W, χ (euc4ToEuc2Prod z).1 = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ r_hi →
        Φ y = F z → ∃ v₀ : Euc2, euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v₀) ∈ W ∧
          ‖v₀‖ < ε ∧ y = F (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v₀))) ∧
      (∀ y : M, ∀ z ∈ W, ∀ r₀ ≤ r_hi, ‖(euc4ToEuc2Prod z).2‖ ≤ r₀ →
        Φ y = F z → ∃ v₀ : Euc2, euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v₀) ∈ W ∧
          ‖v₀‖ ≤ r₀ ∧ y = F (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, v₀))) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_rhi, hψ_le_id, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hε0 hε_hi hhi_R
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  let H : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2)
  have hH_cd : ContDiff ℝ ∞ H :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).comp
        ((hχ_cd.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)))
  have hH_fst (z : Euc4) : (euc4ToEuc2Prod (H z)).1 = (euc4ToEuc2Prod z).1 := by
    simp [H, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hH_snd (z : Euc4) : (euc4ToEuc2Prod (H z)).2 =
      ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2 := by
    simp [H, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hH_fix (z : Euc4) (h : χ (euc4ToEuc2Prod z).1 = 0 ∨ ‖(euc4ToEuc2Prod z).2‖ ≤ ε / 4 ∨
      R ≤ ‖(euc4ToEuc2Prod z).2‖) : H z = z := by
    have h2 : ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 := by
      rcases h with h | h | h
      · rw [h]; exact ft03c2_rc2D_zero_s ψ _
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ h)
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ h)
    dsimp only [H]; rw [h2, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_id : ∀ z ∉ K, H z = z := fun z hz => by
    apply hH_fix z
    by_cases hχ0 : χ (euc4ToEuc2Prod z).1 = 0
    · exact Or.inl hχ0
    · right; right; by_contra hlt; push Not at hlt; exact hz (hsupp z hχ0 hlt.le)
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      have hf : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq; rwa [hH_fst, hH_fst] at this
      have hs : ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z₁).1) (euc4ToEuc2Prod z₁).2 =
          ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z₁).1) (euc4ToEuc2Prod z₂).2 := by
        have := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
        rw [hH_snd, hH_snd, ← hf] at this; exact this
      have hv := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (fun _ => hχ_bnd _) (fun _ _ _ => rfl)).1 hs
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]
    · intro w
      obtain ⟨v, hv⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
        (fun _ => hχ_bnd (euc4ToEuc2Prod w).1) (fun _ _ _ => rfl)).2 (euc4ToEuc2Prod w).2
      have hv' : ft03c2_rc2D ψ (χ (euc4ToEuc2Prod w).1) v = (euc4ToEuc2Prod w).2 := hv
      refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, v), ?_⟩
      dsimp only [H]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      change euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ft03c2_rc2D ψ (χ (euc4ToEuc2Prod w).1) v) = w
      rw [hv', Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    have hinj : Injective (fderiv ℝ H z) := fun w₁ w₂ hEq => by
      have hfst_d : HasFDerivAt (euc4FstCLM ∘ H) euc4FstCLM z := by
        rw [show euc4FstCLM ∘ H = euc4FstCLM from funext hH_fst]; exact euc4FstCLM.hasFDerivAt
      have heq_f := (euc4FstCLM.hasFDerivAt.comp z (hH_cd.differentiable (by simp) z).hasFDerivAt).unique hfst_d
      let dw : Euc4 := w₁ - w₂
      have hdw0 : fderiv ℝ H z dw = 0 := by simp [dw, map_sub, hEq]
      have hdw_fst : (euc4ToEuc2Prod dw).1 = 0 := by
        have := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L dw) heq_f
        simp only [ContinuousLinearMap.comp_apply, hdw0, map_zero] at this; exact this.symm
      let γ : ℝ → Euc4 := fun t => z + t • dw
      have hγ_d : HasDerivAt γ dw 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z
      have hγ_fst (t : ℝ) : (euc4ToEuc2Prod (γ t)).1 = (euc4ToEuc2Prod z).1 := by
        change euc4FstCLM (z + t • dw) = euc4FstCLM z
        rw [map_add, map_smul, show euc4FstCLM dw = 0 from hdw_fst, smul_zero, add_zero]
      have hγ_snd (t : ℝ) : (euc4ToEuc2Prod (γ t)).2 = (euc4ToEuc2Prod z).2 + t • (euc4ToEuc2Prod dw).2 := by
        change euc4SndCLM (z + t • dw) = euc4SndCLM z + t • euc4SndCLM dw; rw [map_add, map_smul]
      have hγ0 : γ 0 = z := by simp [γ]
      have hcomp := (euc4SndCLM.hasFDerivAt.comp (γ 0)
        (hH_cd.differentiable (by simp) (γ 0)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hγ_d
      rw [hγ0] at hcomp
      have hsd0 : HasDerivAt (fun t : ℝ =>
          ft03c2_rc2D ψ (χ (euc4ToEuc2Prod z).1) ((euc4ToEuc2Prod z).2 + t • (euc4ToEuc2Prod dw).2)) 0 0 := by
        have h1 : HasDerivAt (fun t : ℝ => (euc4ToEuc2Prod (H (γ t))).2) (euc4SndCLM (fderiv ℝ H z dw)) 0 := by
          simpa [Function.comp_def, euc4SndCLM] using hcomp
        rw [hdw0, map_zero] at h1
        simpa only [hH_snd, hγ_fst, hγ_snd] using h1
      have hdw_snd : (euc4ToEuc2Prod dw).2 = 0 :=
        ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
          (fun _ => hχ_bnd _) (fun _ _ _ => rfl) hsd0
      have hp0 : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdw_fst hdw_snd
      have hdw0_eq : dw = 0 := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw, hp0]; exact map_zero euc2ProdToEuc4CLM
      exact sub_eq_zero.mp hdw0_eq
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨Φ_c, hΦc_eq, _, hΦc_out, hΦci_out, hΦc_fix⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hK_cpt hKW hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  -- Take `Φ := Φ_c.symm` (the EXPULSION diffeomorphism)!
  refine ⟨Φ_c.symm, hΦci_out, fun z hz h => (hΦc_fix z hz (hH_fix z h)).2, ?_, ?_⟩
  · intro y z hz hχ1 hzr hΦy
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hz] at this; exact this
    have hHz_W : H z ∈ W := by
      by_cases hzk : z ∈ K
      · apply hKW; by_contra hnk; exact hnk ((hH_bij.1 (hH_id (H z) hnk)).symm ▸ hzk)
      · rwa [hH_id z hzk]
    refine ⟨(euc4ToEuc2Prod (H z)).2, ?_, ?_, ?_⟩
    · rwa [← hH_fst z, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    · rw [hH_snd, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
      have : ψ ‖(euc4ToEuc2Prod z).2‖ ≤ ψ r_hi := hψ_sm.monotone hzr
      linarith
    · rwa [← hH_fst z, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro y z hz r₀ hr₀ hzr hΦy
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hz] at this; exact this
    have hHz_W : H z ∈ W := by
      by_cases hzk : z ∈ K
      · apply hKW; by_contra hnk; exact hnk ((hH_bij.1 (hH_id (H z) hnk)).symm ▸ hzk)
      · rwa [hH_id z hzk]
    refine ⟨(euc4ToEuc2Prod (H z)).2, ?_, ?_, ?_⟩
    · rwa [← hH_fst z, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    · rw [hH_snd, ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _)]
      have hψl := hψ_le_id _ (norm_nonneg _) (hzr.trans hr₀)
      nlinarith [(hχ_bnd (euc4ToEuc2Prod z).1).1, (hχ_bnd (euc4ToEuc2Prod z).1).2]
    · rwa [← hH_fst z, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

/-! ## Section 4 — Smoothness & Inverse Helpers for `torusThickOpenDom` (`‖v‖ < 2`) -/

lemma ft03c2_torusThickMap_mem_openDom {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have h1 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * v 0 ∧ 1 + (1 / 4 : ℝ) * v 0 < 3 / 2 := by
    have := abs_lt.mp hv0; constructor <;> linarith
  have h2 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * v 1 ∧ 1 + (1 / 4 : ℝ) * v 1 < 3 / 2 := by
    have := abs_lt.mp hv1; constructor <;> linarith
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos (by linarith)]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ft03c2_torusThickInv_leftInverse {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ, mul_one, abs_of_pos hc0]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ, mul_one, abs_of_pos hc1]
  refine ⟨?_, ?_, ?_⟩
  · unfold torusThickInvTheta; rw [hn1]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]; unfold torusThickMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
  · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp

lemma ft03c2_torusThickInv_norm {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  constructor
  · unfold torusThickInvTheta; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1.le), inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2.le), inv_mul_cancel₀ h2.ne']

private lemma ft03c2_contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  have hp0 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hp1 : ContDiff ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hp0)).smul (contDiff_fst.comp contDiff_fst)).prodMk
      ((contDiff_const.add (contDiff_const.mul hp1)).smul (contDiff_snd.comp contDiff_fst)))

private lemma ft03c2_contDiffOn_torusThickInv :
    ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom ∧
    ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom ∧
    ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom := by
  have hn1 : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) torusThickOpenDom :=
    fun z hz => ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp (show 0 < ‖euc4FstCLM z‖ by
      change 0 < ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]))).comp z
      euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hn2 : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) torusThickOpenDom :=
    fun z hz => ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp (show 0 < ‖euc4SndCLM z‖ by
      change 0 < ‖(euc4ToEuc2Prod z).2‖; linarith [hz.2.2.1]))).comp z
      euc4SndCLM.contDiff.contDiffAt).contDiffWithinAt
  refine ⟨(hn1.inv fun z hz => (show 0 < ‖(euc4ToEuc2Prod z).1‖ by linarith [hz.1]).ne').smul
      euc4FstCLM.contDiff.contDiffOn,
    (hn2.inv fun z hz => (show 0 < ‖(euc4ToEuc2Prod z).2‖ by linarith [hz.2.2.1]).ne').smul
      euc4SndCLM.contDiff.contDiffOn, ?_⟩
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have heq : torusThickInvV = fun z => mkL (4 * (‖(euc4ToEuc2Prod z).1‖ - 1), 4 * (‖(euc4ToEuc2Prod z).2‖ - 1)) := by
    funext z; ext i; fin_cases i <;>
      simp [torusThickInvV, mkL, euc2BasisFun, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact mkL.contDiff.comp_contDiffOn
    ((contDiffOn_const.mul (hn1.sub contDiffOn_const)).prodMk (contDiffOn_const.mul (hn2.sub contDiffOn_const)))

private lemma ft03c2_contDiff_rotAngle2D_const (u : Euc2) :
    ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t u) := by
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have heq : (fun t => rotAngle2D t u) =
      fun t => mkL (Real.cos t * u 0 - Real.sin t * u 1, Real.sin t * u 0 + Real.cos t * u 1) := by
    funext t; ext i; fin_cases i <;>
      simp [rotAngle2D, mkL, euc2BasisFun, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact mkL.contDiff.comp
    (((Real.contDiff_cos.mul contDiff_const).sub (Real.contDiff_sin.mul contDiff_const)).prodMk
      ((Real.contDiff_sin.mul contDiff_const).add (Real.contDiff_cos.mul contDiff_const)))

private lemma ft03c2_rotAngle2D_neg (t : ℝ) (u : Euc2) :
    rotAngle2D t (-u) = -rotAngle2D t u := by
  ext i; fin_cases i <;> simp [rotAngle2D] <;> ring

private lemma ft03c2_torusBaseE0_eq_neg : torusBaseE0 = -torusAntiE0 := by
  ext i; fin_cases i <;> simp [torusBaseE0, torusAntiE0]

private lemma ft03c2_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [torusAntiE0, Fin.sum_univ_two]
  nlinarith [norm_nonneg torusAntiE0]

private lemma ft03c2_norm_torusBaseE0 : ‖torusBaseE0‖ = 1 := by
  rw [ft03c2_torusBaseE0_eq_neg, norm_neg, ft03c2_norm_torusAntiE0]

private lemma ft03c2_abs_le_norm (w : Euc2) (i : Fin 2) : |w i| ≤ ‖w‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i

lemma ft03c2_theta0_le_neg_half {θ : Euc2} (hθn : ‖θ‖ = 1) (hθ0 : θ 0 < 1)
    (ha : |torusUnitAngle θ| ≤ 1 / 4) : θ 0 ≤ -(1 / 2 : ℝ) := by
  have hrot := rotAngle2D_torusUnitAngle hθn hθ0
  have h0 := congrArg (fun u : Euc2 => u 0) hrot
  change Real.cos (torusUnitAngle θ) * (-1) - Real.sin (torusUnitAngle θ) * 0 = θ 0 at h0
  have hsq : (torusUnitAngle θ) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith only [ha, abs_nonneg (torusUnitAngle θ)]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := torusUnitAngle θ)
  linarith only [h0, hsq, hcos]

/-- Polar angle of unit vector `om` centered at `torusBaseE0` (`isA = true`) or `torusAntiE0` (`isA = false`). -/
def ft03c2_signVec (isA : Bool) (om : Euc2) : Euc2 := if isA then -om else om

private lemma ft03c2_mkEuc2_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) := by
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have heq : (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) = mkL := by
    funext ⟨x, y⟩; ext i; fin_cases i <;>
      simp [mkEuc2, mkL, euc2BasisFun, EuclideanSpace.basisFun_apply]
  rw [heq]; exact mkL.contDiff

/-- Smooth bump `= 0` outside `(a, d)` and `= 1` on `[b, c]`. -/
def ft03c2_bump1D (a b c d t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a)) * (1 - Real.smoothTransition ((t - c) / (d - c)))

lemma ft03c2_bump1D_cd (a b c d : ℝ) : ContDiff ℝ ∞ (ft03c2_bump1D a b c d) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

lemma ft03c2_bump1D_bnd (a b c d t : ℝ) : ft03c2_bump1D a b c d t ∈ Icc (0 : ℝ) 1 := by
  have h1 := Real.smoothTransition.nonneg ((t - a) / (b - a))
  have h2 := Real.smoothTransition.le_one ((t - a) / (b - a))
  have h3 := Real.smoothTransition.nonneg ((t - c) / (d - c))
  have h4 := Real.smoothTransition.le_one ((t - c) / (d - c))
  dsimp only [ft03c2_bump1D]; constructor <;> nlinarith

lemma ft03c2_bump1D_zero_left {a b c d t : ℝ} (hab : a < b) (ht : t ≤ a) :
    ft03c2_bump1D a b c d t = 0 := by
  dsimp only [ft03c2_bump1D]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul]

lemma ft03c2_bump1D_zero_right {a b c d t : ℝ} (hcd : c < d) (ht : d ≤ t) :
    ft03c2_bump1D a b c d t = 0 := by
  dsimp only [ft03c2_bump1D]
  have h1 : Real.smoothTransition ((t - c) / (d - c)) = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith))
  rw [h1, sub_self, mul_zero]

lemma ft03c2_bump1D_one {a b c d t : ℝ} (hab : a < b) (hcd : c < d) (h1 : b ≤ t) (h2 : t ≤ c) :
    ft03c2_bump1D a b c d t = 1 := by
  dsimp only [ft03c2_bump1D]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).mpr (by linarith)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

/-! ## Section 5 — Torus Step T1: Radius-Preserving `(β, σ_A)` / `(α, σ_B)` Cone Expulsion -/

set_option maxHeartbeats 600000 in
/-- **Step T1-A (`p1bStep3_exists_torus_coneExpel_A`)**:
Inside `(W, F, inv)` (`W ⊆ torusThickOpenDom`), radially expels the polar angle disc
`‖(torusUnitAngle φ, torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ∈ [ε_w, w_hi]` strictly past `w_hi`
(into `(w_hi, w_R)` with `w_R < 1/4`) for `‖v‖ ∈ [r_lo_in, r_hi_in]`, preserving `θ` AND
**`‖v‖` IDENTICALLY**, supported strictly inside `modelPuncturedTorus4DInt ∩ {r_lo ≤ ‖v‖ ≤ r_hi_r, φ 0 ≤ -1/2, v 0 > 0}`! -/
theorem p1bStep3_exists_torus_coneExpel_A
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {r_lo r_lo_in r_hi_in r_hi_r ε_w w_hi w_R : ℝ}
    (hr0 : 0 < r_lo) (hr1 : r_lo < r_lo_in) (hr2 : r_lo_in < r_hi_in)
    (hr3 : r_hi_in < r_hi_r) (hr4 : r_hi_r < 1)
    (hw0 : 0 < ε_w) (hw1 : ε_w < w_hi) (hw2 : w_hi < w_R) (hw3 : w_R < 1 / 4)
    (hK_sub_W : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → φ 0 < 1 →
      |torusUnitAngle φ| ≤ 1 / 4 → ‖v‖ ≤ 1 → torusThickMap θ φ v ∈ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' (modelPuncturedTorus4DInt ∩
          {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
            ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvV z) 0 > 0 ∧
            (torusThickInvPhi z) 0 ≤ -(1 / 2)}), Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
        r_lo_in ≤ ‖v‖ → ‖v‖ ≤ r_hi_in → φ 0 < 0 → v 0 > 0 →
        ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ w_hi →
        Φ y = F (torusThickMap θ φ v) →
        ∃ φ₀ v₀ : Euc2, ‖φ₀‖ = 1 ∧ ‖v₀‖ = ‖v‖ ∧ φ₀ 0 ≤ -(1 / 2) ∧ v₀ 0 > 0 ∧
          ‖mkEuc2 (torusUnitAngle φ₀) (torusUnitAngle (-(‖v₀‖⁻¹ • v₀)))‖ < ε_w ∧
          y = F (torusThickMap θ φ₀ v₀)) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        Φ y = F (torusThickMap θ φ v) →
        ∃ φ₀ v₀ : Euc2, ‖φ₀‖ = 1 ∧ ‖v₀‖ = ‖v‖ ∧ y = F (torusThickMap θ φ₀ v₀) ∧
          (φ 0 < 0 → v 0 > 0 →
            ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ ≤ w_hi →
            φ₀ 0 ≤ -(1 / 2) ∧ v₀ 0 > 0 ∧
            ‖mkEuc2 (torusUnitAngle φ₀) (torusUnitAngle (-(‖v₀‖⁻¹ • v₀)))‖ ≤
              ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖)) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_whi, hψ_le_id, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hw0 hw1 hw2
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  have hpi : (1 / 4 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  let χr : ℝ → ℝ := ft03c2_bump1D r_lo r_lo_in r_hi_in r_hi_r
  let U_A : Set Euc4 := {z : Euc4 | z ∈ torusThickOpenDom ∧ (torusThickInvPhi z) 0 < 0 ∧
    0 < (torusThickInvV z) 0}
  have hUA_o : IsOpen U_A := by
    have ⟨_, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hφc.continuousOn).isOpen_inter_preimage
      isOpen_torusThickOpenDom (isOpen_Iio (a := (0 : ℝ)))
    have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hvc.continuousOn).isOpen_inter_preimage
      isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
    convert h1.inter h2 using 1; ext z; simp [U_A, and_assoc, and_left_comm, and_comm]
  let wA (z : Euc4) : Euc2 :=
    mkEuc2 (torusUnitAngle (torusThickInvPhi z))
      (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))
  let rawH (z : Euc4) : Euc4 :=
    let θ := torusThickInvTheta z
    let r := ‖torusThickInvV z‖
    let w' := ft03c2_rc2D ψ (χr r) (wA z)
    torusThickMap θ (rotAngle2D (w' 0) torusAntiE0) (r • rotAngle2D (w' 1) torusBaseE0)
  let K_A : Set Euc4 :=
    (fun p : (BoundaryS1 × ClosedD2) × Icc r_lo r_hi_r =>
      torusThickMap p.1.1.1 (rotAngle2D (w_R * (p.1.2.1 0)) torusAntiE0)
        (p.2.1 • rotAngle2D (w_R * (p.1.2.1 1)) torusBaseE0)) '' Set.univ
  have hKA_cpt : IsCompact K_A := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace (Icc r_lo r_hi_r) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine isCompact_univ.image ?_
    have hθ : Continuous (fun p : (BoundaryS1 × ClosedD2) × Icc r_lo r_hi_r => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h0 : Continuous (fun p : (BoundaryS1 × ClosedD2) × Icc r_lo r_hi_r => w_R * p.1.2.1 0) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    have h1' : Continuous (fun p : (BoundaryS1 × ClosedD2) × Icc r_lo r_hi_r => w_R * p.1.2.1 1) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
    have hr : Continuous (fun p : (BoundaryS1 × ClosedD2) × Icc r_lo r_hi_r => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact ft03c2_contDiff_torusThickMap.continuous.comp
      ((hθ.prodMk ((ft03c2_contDiff_rotAngle2D_const _).continuous.comp h0)).prodMk
        (hr.smul ((ft03c2_contDiff_rotAngle2D_const _).continuous.comp h1')))
  have hKA_char (z : Euc4) : z ∈ K_A ↔
      z ∈ U_A ∧ r_lo ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ r_hi_r ∧ ‖wA z‖ ≤ w_R := by
    constructor
    · rintro ⟨⟨⟨θ, u⟩, ⟨r, hrl, hrh⟩⟩, -, rfl⟩
      have hθn : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
      have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have h0le : |w_R * u.1 0| ≤ w_R := by
        rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [ft03c2_abs_le_norm u.1 0]
      have h1le : |w_R * u.1 1| ≤ w_R := by
        rw [abs_mul, abs_of_pos (by linarith)]; nlinarith [ft03c2_abs_le_norm u.1 1]
      let φ := rotAngle2D (w_R * u.1 0) torusAntiE0
      let om := rotAngle2D (w_R * u.1 1) torusBaseE0
      have hφn : ‖φ‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
      have homn : ‖om‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
      have hrp : 0 < r := lt_of_lt_of_le hr0 hrl
      have hvn : ‖r • om‖ = r := by rw [norm_smul, Real.norm_of_nonneg hrp.le, homn, mul_one]
      have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖r • om‖ < 2)
      have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith : ‖r • om‖ < 2)
      have hφ_ang : torusUnitAngle φ = w_R * u.1 0 := torusUnitAngle_rotAngle2D (by linarith)
      have hnegom : -(r⁻¹ • (r • om)) = rotAngle2D (w_R * u.1 1) torusAntiE0 := by
        rw [smul_smul, inv_mul_cancel₀ hrp.ne', one_smul]
        dsimp [om]; rw [ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, neg_neg]
      have hom_ang : torusUnitAngle (-(r⁻¹ • (r • om))) = w_R * u.1 1 := by
        rw [hnegom]; exact torusUnitAngle_rotAngle2D (by linarith)
      have hφ0 : φ 0 ≤ -(1 / 2) := by
        have hlt : φ 0 < 1 := by
          have h0a := abs_le.mp h0le
          have hcp := Real.cos_pos_of_mem_Ioo (x := w_R * u.1 0)
            ⟨by linarith [h0a.1, hw3, Real.pi_gt_three], by linarith [h0a.2, hw3, Real.pi_gt_three]⟩
          have hf0 : φ 0 = -Real.cos (w_R * u.1 0) := by simp [φ, rotAngle2D, torusAntiE0]
          linarith
        exact ft03c2_theta0_le_neg_half hφn hlt (by rw [hφ_ang]; linarith)
      have hom0 : 1 / 2 ≤ om 0 := by
        have hneg0 : (-(r⁻¹ • (r • om))) 0 ≤ -(1 / 2) := by
          rw [hnegom]
          have hlt : (rotAngle2D (w_R * u.1 1) torusAntiE0) 0 < 1 := by
            have h1a := abs_le.mp h1le
            have hcp := Real.cos_pos_of_mem_Ioo (x := w_R * u.1 1)
              ⟨by linarith [h1a.1, hw3, Real.pi_gt_three], by linarith [h1a.2, hw3, Real.pi_gt_three]⟩
            have hf0 : (rotAngle2D (w_R * u.1 1) torusAntiE0) 0 = -Real.cos (w_R * u.1 1) := by
              simp [rotAngle2D, torusAntiE0]
            linarith
          exact ft03c2_theta0_le_neg_half
            (by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]) hlt
            (by rw [torusUnitAngle_rotAngle2D (by linarith)]; linarith)
        rw [smul_smul, inv_mul_cancel₀ hrp.ne', one_smul, PiLp.neg_apply] at hneg0; linarith
      refine ⟨⟨hdom, by rw [hinv.2.1]; linarith, by rw [hinv.2.2, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
        by rw [hinv.2.2, hvn]; exact hrl, by rw [hinv.2.2, hvn]; exact hrh, ?_⟩
      have hweq : wA (torusThickMap θ.1 φ (r • om)) = w_R • u.1 := by
        ext i; dsimp [wA]; rw [hinv.2.1, hinv.2.2, hvn, hφ_ang, hom_ang]
        fin_cases i <;> simp [mkEuc2]
      rw [hweq, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith
    · rintro ⟨⟨hdom, hφ0, hv0⟩, hrl, hrh, hwle⟩
      let θ := torusThickInvTheta z
      let φ := torusThickInvPhi z
      let v := torusThickInvV z
      have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
      have hrp : 0 < ‖v‖ := lt_of_lt_of_le hr0 hrl
      have hwRp : 0 < w_R := by linarith
      let u : ClosedD2 := ⟨w_R⁻¹ • wA z, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwRp.le), inv_mul_eq_div, div_le_one hwRp]; exact hwle)⟩
      refine ⟨⟨(⟨θ, mem_sphere_zero_iff_norm.mpr hθn⟩, u), ⟨‖v‖, hrl, hrh⟩⟩, trivial, ?_⟩
      have h0 : w_R * u.1 0 = torusUnitAngle φ := by
        change w_R * (w_R⁻¹ * (wA z) 0) = torusUnitAngle φ
        rw [← mul_assoc, mul_inv_cancel₀ hwRp.ne', one_mul]; simp [wA, mkEuc2, φ]
      have h1 : w_R * u.1 1 = torusUnitAngle (-(‖v‖⁻¹ • v)) := by
        change w_R * (w_R⁻¹ * (wA z) 1) = torusUnitAngle (-(‖v‖⁻¹ • v))
        rw [← mul_assoc, mul_inv_cancel₀ hwRp.ne', one_mul]; simp [wA, mkEuc2, v]
      have homn : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le), inv_mul_cancel₀ hrp.ne']
      have hom0 : (-(‖v‖⁻¹ • v)) 0 < 1 := by
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have : 0 < ‖v‖⁻¹ * v 0 := mul_pos (inv_pos.mpr hrp) hv0; linarith
      change torusThickMap θ (rotAngle2D (w_R * u.1 0) torusAntiE0)
        (‖v‖ • rotAngle2D (w_R * u.1 1) torusBaseE0) = z
      rw [h0, h1, rotAngle2D_torusUnitAngle hφn (by linarith),
        ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, rotAngle2D_torusUnitAngle homn hom0,
        neg_neg, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
      exact torusThickMap_rightInverse hdom
  have hKA_sub_int : K_A ⊆ modelPuncturedTorus4DInt ∩
      {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
        ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvV z) 0 > 0 ∧
        (torusThickInvPhi z) 0 ≤ -(1 / 2)} := fun z hz => by
    obtain ⟨⟨hdom, hφ0, hv0⟩, hrl, hrh, hwle⟩ := (hKA_char z).mp hz
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
    have hβle : |torusUnitAngle (torusThickInvPhi z)| ≤ 1 / 4 := by
      have := ft03c2_abs_le_norm (wA z) 0
      change |torusUnitAngle (torusThickInvPhi z)| ≤ ‖wA z‖ at this; linarith
    have hφ_neg : (torusThickInvPhi z) 0 ≤ -(1 / 2) :=
      ft03c2_theta0_le_neg_half hφn (by linarith) hβle
    refine ⟨⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
        ⟨torusThickInvV z, mem_closedBall_zero_iff.mpr (by linarith)⟩),
        ⟨?_, mem_ball_zero_iff.mpr (by linarith)⟩,
        torusThickMap_rightInverse hdom⟩, hdom, hrl, hrh, hv0, hφ_neg⟩
    change (1 / 16 : ℝ) < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2
    have hphi_d : (3 / 2 : ℝ) ≤ ‖torusThickInvPhi z - torusBaseE0‖ := by
      have h := ft03c2_abs_le_norm (torusThickInvPhi z - torusBaseE0) 0
      have hsub0 : (torusThickInvPhi z - torusBaseE0) 0 = (torusThickInvPhi z) 0 - 1 := by
        simp [torusBaseE0]
      rw [hsub0] at h; linarith [(abs_le.mp h).1]
    nlinarith [norm_nonneg (torusThickInvTheta z - torusBaseE0)]
  have hKA_sub_W : K_A ⊆ W := fun z hz => by
    obtain ⟨⟨hdom, hφ0, _⟩, _, hrh, hwle⟩ := (hKA_char z).mp hz
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
    have hβle : |torusUnitAngle (torusThickInvPhi z)| ≤ 1 / 4 := by
      have := ft03c2_abs_le_norm (wA z) 0
      change |torusUnitAngle (torusThickInvPhi z)| ≤ ‖wA z‖ at this; linarith
    rw [← torusThickMap_rightInverse hdom]
    exact hK_sub_W _ _ _ hθn hφn (by linarith) hβle (by linarith)
  have hrawH_eq_id {z : Euc4} (hz : z ∈ U_A)
      (h : ‖torusThickInvV z‖ ≤ r_lo ∨ r_hi_r ≤ ‖torusThickInvV z‖ ∨ w_R ≤ ‖wA z‖) :
      rawH z = z := by
    obtain ⟨hdom, hφ0, hv0⟩ := hz
    have ⟨_, hφn⟩ := ft03c2_torusThickInv_norm hdom
    have hrp : 0 < ‖torusThickInvV z‖ := by
      have := ft03c2_abs_le_norm (torusThickInvV z) 0; linarith [(abs_le.mp this).2]
    have hw' : ft03c2_rc2D ψ (χr ‖torusThickInvV z‖) (wA z) = wA z := by
      rcases h with h | h | h
      · change ft03c2_rc2D ψ (ft03c2_bump1D r_lo r_lo_in r_hi_in r_hi_r _) _ = _
        rw [ft03c2_bump1D_zero_left hr1 h]; exact ft03c2_rc2D_zero_s ψ _
      · change ft03c2_rc2D ψ (ft03c2_bump1D r_lo r_lo_in r_hi_in r_hi_r _) _ = _
        rw [ft03c2_bump1D_zero_right hr3 h]; exact ft03c2_rc2D_zero_s ψ _
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ h)
    dsimp only [rawH]; rw [hw']
    have homn : ‖-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le), inv_mul_cancel₀ hrp.ne']
    have hom0 : (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) 0 < 1 := by
      simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      have : 0 < ‖torusThickInvV z‖⁻¹ * (torusThickInvV z) 0 := mul_pos (inv_pos.mpr hrp) hv0; linarith
    simp only [wA, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [rotAngle2D_torusUnitAngle hφn (by linarith),
      ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, rotAngle2D_torusUnitAngle homn hom0,
      neg_neg, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
    exact torusThickMap_rightInverse hdom
  let H : Euc4 → Euc4 := fun z => if z ∈ U_A then rawH z else z
  have hH_id : ∀ z ∉ K_A, H z = z := fun z hz => by
    dsimp only [H]; split_ifs with hzu
    · apply hrawH_eq_id hzu
      by_contra hno; push Not at hno
      exact hz ((hKA_char z).mpr ⟨hzu, hno.1.le, hno.2.1.le, hno.2.2.le⟩)
    · rfl
  have hwA_cd : ContDiffOn ℝ ∞ wA U_A := by
    have ⟨_, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hvn : ContDiffOn ℝ ∞ (fun z => ‖torusThickInvV z‖) U_A := fun z hz => by
      have hp : 0 < ‖torusThickInvV z‖ := by
        have := ft03c2_abs_le_norm (torusThickInvV z) 0; linarith [(abs_le.mp this).2, hz.2.2]
      exact ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hp)).comp z
        (hvc.contMDiffOn.contMDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1) |> contMDiffAt_iff_contDiffAt.mp)).contDiffWithinAt
    have h1 : ContDiffOn ℝ ∞ (fun z => torusUnitAngle (torusThickInvPhi z)) U_A :=
      contDiffOn_torusUnitAngle.comp (hφc.mono fun _ h => h.1) fun z hz => by
        show (torusThickInvPhi z) 0 < 1; linarith [hz.2.1]
    have hunit : ContDiffOn ℝ ∞ (fun z => -(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) U_A :=
      ((hvn.inv fun z hz => by
        have := ft03c2_abs_le_norm (torusThickInvV z) 0
        exact (show 0 < ‖torusThickInvV z‖ by linarith [(abs_le.mp this).2, hz.2.2]).ne').smul
        (hvc.mono fun _ h => h.1)).neg
    have h2 : ContDiffOn ℝ ∞ (fun z => torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z))) U_A :=
      contDiffOn_torusUnitAngle.comp hunit fun z hz => by
        change (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) 0 < 1
        simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
        have hp : 0 < ‖torusThickInvV z‖ := by
          have := ft03c2_abs_le_norm (torusThickInvV z) 0; linarith [(abs_le.mp this).2, hz.2.2]
        have : 0 < ‖torusThickInvV z‖⁻¹ * (torusThickInvV z) 0 := mul_pos (inv_pos.mpr hp) hz.2.2
        linarith
    exact ft03c2_mkEuc2_cd.comp_contDiffOn (h1.prodMk h2)
  have hrawH_cd : ContDiffOn ℝ ∞ rawH U_A := by
    have ⟨hθc, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hvn : ContDiffOn ℝ ∞ (fun z => ‖torusThickInvV z‖) U_A := fun z hz => by
      have hp : 0 < ‖torusThickInvV z‖ := by
        have := ft03c2_abs_le_norm (torusThickInvV z) 0; linarith [(abs_le.mp this).2, hz.2.2]
      exact ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hp)).comp z
        (hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1))).contDiffWithinAt
    have hrc : ContDiffOn ℝ ∞ (fun z => ft03c2_rc2D ψ (χr ‖torusThickInvV z‖) (wA z)) U_A :=
      (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).comp_contDiffOn
        (((ft03c2_bump1D_cd _ _ _ _).comp_contDiffOn hvn).prodMk hwA_cd)
    have hφ' := (ft03c2_contDiff_rotAngle2D_const torusAntiE0).comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hrc)
    have hom' := (ft03c2_contDiff_rotAngle2D_const torusBaseE0).comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hrc)
    exact ft03c2_contDiff_torusThickMap.comp_contDiffOn
      (((hθc.mono (by exact fun _ h => h.1)).prodMk hφ').prodMk (hvn.smul hom'))
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzu : z ∈ U_A
    · exact (hrawH_cd.contDiffAt (hUA_o.mem_nhds hzu)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUA_o.mem_nhds hzu) fun y hy => by dsimp [H]; rw [if_pos hy])
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKA_cpt.isClosed.isOpen_compl.mem_nhds fun hk =>
          hzu ((hKA_char z).mp hk).1) hH_id)
  have hH_coords {z : Euc4} (hz : z ∈ K_A) :
      H z ∈ K_A ∧
      torusThickInvTheta (H z) = torusThickInvTheta z ∧
      ‖torusThickInvV (H z)‖ = ‖torusThickInvV z‖ ∧
      wA (H z) = ft03c2_rc2D ψ (χr ‖torusThickInvV z‖) (wA z) := by
    obtain ⟨hzu, hrl, hrh, hwle⟩ := (hKA_char z).mp hz
    have ⟨hθn, _⟩ := ft03c2_torusThickInv_norm hzu.1
    let r := ‖torusThickInvV z‖
    have hrp : 0 < r := lt_of_lt_of_le hr0 hrl
    let w' := ft03c2_rc2D ψ (χr r) (wA z)
    have hw'_le : ‖w'‖ ≤ w_R := by
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (ft03c2_bump1D_bnd _ _ _ _ r)]
      have : ψ ‖wA z‖ ≤ w_R := (hψ_sm.monotone hwle).trans (le_of_eq (hψ_hi w_R le_rfl))
      have hb := ft03c2_bump1D_bnd r_lo r_lo_in r_hi_in r_hi_r r
      nlinarith [hb.1, hb.2]
    have h0le : |w' 0| ≤ w_R := (ft03c2_abs_le_norm w' 0).trans hw'_le
    have h1le : |w' 1| ≤ w_R := (ft03c2_abs_le_norm w' 1).trans hw'_le
    have hHz : H z = rawH z := by dsimp [H]; rw [if_pos hzu]
    have hφ'n : ‖rotAngle2D (w' 0) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
    have hom'n : ‖rotAngle2D (w' 1) torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, ft03c2_norm_torusBaseE0]
    have hv'n : ‖r • rotAngle2D (w' 1) torusBaseE0‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hrp.le, hom'n, mul_one]
    have hinv := ft03c2_torusThickInv_leftInverse hθn hφ'n (by linarith : ‖r • rotAngle2D (w' 1) torusBaseE0‖ < 2)
    have hdom' := ft03c2_torusThickMap_mem_openDom hθn hφ'n (by linarith : ‖r • rotAngle2D (w' 1) torusBaseE0‖ < 2)
    have hwA_eq : wA (H z) = w' := by
      rw [hHz]; dsimp only [rawH, wA]; rw [hinv.2.1, hinv.2.2, hv'n]
      have hneg : -(r⁻¹ • (r • rotAngle2D (w' 1) torusBaseE0)) = rotAngle2D (w' 1) torusAntiE0 := by
        rw [smul_smul, inv_mul_cancel₀ hrp.ne', one_smul, ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, neg_neg]
      rw [hneg, torusUnitAngle_rotAngle2D (by linarith), torusUnitAngle_rotAngle2D (by linarith)]
      ext i; fin_cases i <;> simp [mkEuc2]
    have hmem : H z ∈ K_A := by
      have hwRp : 0 < w_R := by linarith
      refine ⟨⟨(⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩,
        ⟨w_R⁻¹ • w', mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwRp.le), inv_mul_eq_div, div_le_one hwRp]; exact hw'_le)⟩),
        ⟨r, hrl, hrh⟩⟩, trivial, ?_⟩
      rw [hHz]; dsimp only [rawH]
      have h0 : w_R * (w_R⁻¹ • w') 0 = w' 0 := by simp [← mul_assoc, mul_inv_cancel₀ hwRp.ne']
      have h1 : w_R * (w_R⁻¹ • w') 1 = w' 1 := by simp [← mul_assoc, mul_inv_cancel₀ hwRp.ne']
      rw [h0, h1]
    exact ⟨hmem, by rw [hHz]; exact hinv.1, by rw [hHz]; dsimp only [rawH]; rw [hinv.2.2, hv'n], hwA_eq⟩
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      by_cases h1 : z₁ ∈ K_A <;> by_cases h2 : z₂ ∈ K_A
      · have c1 := hH_coords h1; have c2 := hH_coords h2
        have hθe : torusThickInvTheta z₁ = torusThickInvTheta z₂ := by rw [← c1.2.1, ← c2.2.1, hEq]
        have hre : ‖torusThickInvV z₁‖ = ‖torusThickInvV z₂‖ := by rw [← c1.2.2.1, ← c2.2.2.1, hEq]
        have hwe : wA z₁ = wA z₂ := by
          have := c1.2.2.2.symm.trans ((congrArg wA hEq).trans c2.2.2.2)
          rw [hre] at this
          exact (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (fun _ => ft03c2_bump1D_bnd _ _ _ _ _)
            (fun _ _ _ => rfl)).1 this
        have h1' := (hKA_char z₁).mp h1; have h2' := (hKA_char z₂).mp h2
        have ⟨_, hφ1n⟩ := ft03c2_torusThickInv_norm h1'.1.1
        have ⟨_, hφ2n⟩ := ft03c2_torusThickInv_norm h2'.1.1
        have hφe : torusThickInvPhi z₁ = torusThickInvPhi z₂ := by
          rw [← rotAngle2D_torusUnitAngle hφ1n (by linarith [h1'.1.2.1]),
              ← rotAngle2D_torusUnitAngle hφ2n (by linarith [h2'.1.2.1])]
          congr 1; simpa [wA, mkEuc2] using congrArg (fun w : Euc2 => w 0) hwe
        have hve : torusThickInvV z₁ = torusThickInvV z₂ := by
          have hr1p : 0 < ‖torusThickInvV z₁‖ := lt_of_lt_of_le hr0 h1'.2.1
          have hr2p : 0 < ‖torusThickInvV z₂‖ := lt_of_lt_of_le hr0 h2'.2.1
          have hu1n : ‖-(‖torusThickInvV z₁‖⁻¹ • torusThickInvV z₁)‖ = 1 := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr1p.le), inv_mul_cancel₀ hr1p.ne']
          have hu2n : ‖-(‖torusThickInvV z₂‖⁻¹ • torusThickInvV z₂)‖ = 1 := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2p.le), inv_mul_cancel₀ hr2p.ne']
          have hu10 : (-(‖torusThickInvV z₁‖⁻¹ • torusThickInvV z₁)) 0 < 1 := by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
            linarith [mul_pos (inv_pos.mpr hr1p) h1'.1.2.2]
          have hu20 : (-(‖torusThickInvV z₂‖⁻¹ • torusThickInvV z₂)) 0 < 1 := by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
            linarith [mul_pos (inv_pos.mpr hr2p) h2'.1.2.2]
          have hue : -(‖torusThickInvV z₁‖⁻¹ • torusThickInvV z₁) =
              -(‖torusThickInvV z₂‖⁻¹ • torusThickInvV z₂) := by
            rw [← rotAngle2D_torusUnitAngle hu1n hu10, ← rotAngle2D_torusUnitAngle hu2n hu20]
            congr 1; simpa [wA, mkEuc2] using congrArg (fun w : Euc2 => w 1) hwe
          have hue' := neg_inj.mp hue
          have := congrArg (fun u : Euc2 => ‖torusThickInvV z₁‖ • u) hue'
          rwa [smul_smul, mul_inv_cancel₀ hr1p.ne', one_smul, hre,
            smul_smul, mul_inv_cancel₀ hr2p.ne', one_smul] at this
        rw [← torusThickMap_rightInverse h1'.1.1, ← torusThickMap_rightInverse h2'.1.1, hθe, hφe, hve]
      · rw [hH_id z₂ h2] at hEq; exact absurd (hEq ▸ (hH_coords h1).1) h2
      · rw [hH_id z₁ h1] at hEq; exact absurd (hEq.symm ▸ (hH_coords h2).1) h1
      · rwa [hH_id z₁ h1, hH_id z₂ h2] at hEq
    · intro y
      by_cases hy : y ∈ K_A
      · obtain ⟨hyu, hrl, hrh, hwle⟩ := (hKA_char y).mp hy
        have ⟨hθn, _⟩ := ft03c2_torusThickInv_norm hyu.1
        let r := ‖torusThickInvV y‖
        have hrp : 0 < r := lt_of_lt_of_le hr0 hrl
        obtain ⟨w, hw⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
          (fun _ => ft03c2_bump1D_bnd _ _ _ _ r) (fun _ _ _ => rfl)).2 (wA y)
        have hw_le : ‖w‖ ≤ w_R := by
          by_contra hgt; push Not at hgt
          have hw' : ft03c2_rc2D ψ (χr r) w = wA y := hw
          rw [ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hgt.le)] at hw'
          linarith [show ‖w‖ = ‖wA y‖ from congrArg norm hw']
        have hwRp : 0 < w_R := by linarith
        let z := torusThickMap (torusThickInvTheta y) (rotAngle2D (w 0) torusAntiE0)
          (r • rotAngle2D (w 1) torusBaseE0)
        have hzK : z ∈ K_A := by
          refine ⟨⟨(⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩,
            ⟨w_R⁻¹ • w, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwRp.le), inv_mul_eq_div, div_le_one hwRp]; exact hw_le)⟩),
            ⟨r, hrl, hrh⟩⟩, trivial, ?_⟩
          change torusThickMap (torusThickInvTheta y)
            (rotAngle2D (w_R * (w_R⁻¹ * w 0)) torusAntiE0)
            (r • rotAngle2D (w_R * (w_R⁻¹ * w 1)) torusBaseE0) = z
          rw [← mul_assoc, mul_inv_cancel₀ hwRp.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hwRp.ne', one_mul]
        have hφw_n : ‖rotAngle2D (w 0) torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, ft03c2_norm_torusAntiE0]
        have hvw_n : ‖r • rotAngle2D (w 1) torusBaseE0‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hrp.le, norm_rotAngle2D, ft03c2_norm_torusBaseE0, mul_one]
        have hz_inv := ft03c2_torusThickInv_leftInverse hθn hφw_n (show ‖r • rotAngle2D (w 1) torusBaseE0‖ < 2 by linarith)
        have hzv : ‖torusThickInvV z‖ = r := by dsimp only [z]; rw [hz_inv.2.2, hvw_n]
        have hzw : wA z = w := by
          dsimp only [wA]; rw [hz_inv.2.1, hz_inv.2.2, hvw_n]
          have h0 : |w 0| ≤ w_R := (ft03c2_abs_le_norm w 0).trans hw_le
          have h1 : |w 1| ≤ w_R := (ft03c2_abs_le_norm w 1).trans hw_le
          have hneg : -(r⁻¹ • (r • rotAngle2D (w 1) torusBaseE0)) = rotAngle2D (w 1) torusAntiE0 := by
            rw [smul_smul, inv_mul_cancel₀ hrp.ne', one_smul, ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, neg_neg]
          rw [hneg, torusUnitAngle_rotAngle2D (by linarith), torusUnitAngle_rotAngle2D (by linarith)]
          ext i; fin_cases i <;> simp [mkEuc2]
        refine ⟨z, ?_⟩
        have hzu := ((hKA_char z).mp hzK).1
        dsimp only [H]; rw [if_pos hzu]; dsimp only [rawH]
        have hw' : ft03c2_rc2D ψ (χr r) w = wA y := hw
        rw [hz_inv.1, hzv, hzw, hw']
        have ⟨_, hφyn⟩ := ft03c2_torusThickInv_norm hyu.1
        have huyn : ‖-(r⁻¹ • torusThickInvV y)‖ = 1 := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le), inv_mul_cancel₀ hrp.ne']
        have huy0 : (-(r⁻¹ • torusThickInvV y)) 0 < 1 := by
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
          linarith [mul_pos (inv_pos.mpr hrp) hyu.2.2]
        simp only [wA, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [rotAngle2D_torusUnitAngle hφyn (by linarith [hyu.2.1]),
          ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, rotAngle2D_torusUnitAngle huyn huy0,
          neg_neg, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
        exact torusThickMap_rightInverse hyu.1
      · exact ⟨y, hH_id y hy⟩
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    by_cases hzk : z ∈ K_A
    · have hzu := ((hKA_char z).mp hzk).1
      -- On the open neighborhood `U_loc := {y ∈ U_A | ‖torusThickInvV y‖ < 3/2 ∧ ‖wA y‖ < 1/4}`,
      -- `H = rawH` preserves `θ` and `r = ‖v‖` and applies `rc2D ψ (χr r)` to `wA`!
      have ⟨hθc, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hvn_cd : ContDiffOn ℝ ∞ (fun y => ‖torusThickInvV y‖) U_A := fun y hy => by
        have hp : 0 < ‖torusThickInvV y‖ := by
          have := ft03c2_abs_le_norm (torusThickInvV y) 0; linarith [(abs_le.mp this).2, hy.2.2]
        exact ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hp)).comp y
          (hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy.1))).contDiffWithinAt
      let U_loc : Set Euc4 := U_A ∩ {y | ‖torusThickInvV y‖ < 3 / 2} ∩ {y | ‖wA y‖ < 1 / 4}
      have hUloc_o : IsOpen U_loc := by
        have h1 := hvn_cd.continuousOn.isOpen_inter_preimage hUA_o (isOpen_Iio (a := (3 / 2 : ℝ)))
        have h2 := hwA_cd.continuousOn.norm.isOpen_inter_preimage hUA_o (isOpen_Iio (a := (1 / 4 : ℝ)))
        convert h1.inter h2 using 1; ext y; simp [U_loc, and_assoc, and_left_comm, and_comm]
      have hz_loc : z ∈ U_loc := by
        have h := (hKA_char z).mp hzk
        exact ⟨⟨h.1, show ‖torusThickInvV z‖ < 3 / 2 by linarith [h.2.2.1]⟩,
          show ‖wA z‖ < 1 / 4 by linarith [h.2.2.2]⟩
      have hUloc_eq : ∀ y ∈ U_loc, torusThickInvTheta (H y) = torusThickInvTheta y ∧
          ‖torusThickInvV (H y)‖ = ‖torusThickInvV y‖ ∧
          wA (H y) = ft03c2_rc2D ψ (χr ‖torusThickInvV y‖) (wA y) := fun y hy => by
        by_cases hyk : y ∈ K_A
        · exact (hH_coords hyk).2
        · rw [hH_id y hyk]
          refine ⟨rfl, rfl, (?_ : ft03c2_rc2D ψ (χr ‖torusThickInvV y‖) (wA y) = wA y).symm⟩
          by_contra hne
          apply hyk; rw [hKA_char]
          refine ⟨hy.1.1, ?_, ?_, ?_⟩
          · by_contra hlt; push Not at hlt
            exact hne (by change ft03c2_rc2D ψ (ft03c2_bump1D _ _ _ _ _) _ = _
                          rw [ft03c2_bump1D_zero_left hr1 hlt.le]; exact ft03c2_rc2D_zero_s ψ _)
          · by_contra hlt; push Not at hlt
            exact hne (by change ft03c2_rc2D ψ (ft03c2_bump1D _ _ _ _ _) _ = _
                          rw [ft03c2_bump1D_zero_right hr3 hlt.le]; exact ft03c2_rc2D_zero_s ψ _)
          · by_contra hlt; push Not at hlt
            exact hne (ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hlt.le))
      have hinj : Injective (fderiv ℝ H z) := fun a b hab => by
        let dz : Euc4 := a - b
        have hdz0 : fderiv ℝ H z dz = 0 := by simp [dz, map_sub, hab]
        let γ : ℝ → Euc4 := fun t => z + t • dz
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_d : HasDerivAt γ dz 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
        have hHγ0 : HasDerivAt (fun t => H (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq (hH_cd.differentiable (by simp) z).hasFDerivAt hγ_d hγ0
          rwa [hdz0] at hc
        have hev_loc : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_loc :=
          hγ_d.continuousAt.preimage_mem_nhds (hUloc_o.mem_nhds (hγ0.symm ▸ hz_loc))
        have hHz_u : H z ∈ U_A := ((hKA_char (H z)).mp (hH_coords hzk).1).1
        have hθ_d0 : HasDerivAt (fun t => torusThickInvTheta (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_u.1)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev_loc.mono fun t ht => (hUloc_eq _ ht).1.symm)
        have hr_d0 : HasDerivAt (fun t => ‖torusThickInvV (γ t)‖) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hvn_cd.contDiffAt (hUA_o.mem_nhds hHz_u)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev_loc.mono fun t ht => (hUloc_eq _ ht).2.1.symm)
        have hw_cd_at := hwA_cd.contDiffAt (hUA_o.mem_nhds hzu)
        let dw := fderiv ℝ wA z dz
        have hdw_def : HasDerivAt (fun t => wA (γ t)) dw 0 :=
          ft03c2_comp_hasDerivAt_eq (hw_cd_at.differentiableAt (by simp)).hasFDerivAt hγ_d hγ0
        have hrc_d0 : HasDerivAt (fun t => ft03c2_rc2D ψ (χr ‖torusThickInvV (γ t)‖) (wA (γ t))) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hwA_cd.contDiffAt (hUA_o.mem_nhds hHz_u)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev_loc.mono fun t ht => (hUloc_eq _ ht).2.2.symm)
        have hrc_d1 : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ (χr ‖torusThickInvV z‖) (wA z + t • dw)) 0 0 := by
          let G2 : ℝ × Euc2 → Euc2 := fun p => ft03c2_rc2D ψ p.1 p.2
          have hG2_d := ((ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).differentiable (by simp)
            (χr ‖torusThickInvV z‖, wA z)).hasFDerivAt
          have hχ_d0 : HasDerivAt (fun t => χr ‖torusThickInvV (γ t)‖) 0 0 := by
            have hc := ft03c2_comp_hasDerivAt_eq
              ((ft03c2_bump1D_cd r_lo r_lo_in r_hi_in r_hi_r).differentiable (by simp)
                ‖torusThickInvV z‖).hasFDerivAt hr_d0 (congrArg (fun x => ‖torusThickInvV x‖) hγ0)
            rwa [map_zero] at hc
          have hc1 := ft03c2_comp_hasDerivAt_eq hG2_d (hχ_d0.prodMk hdw_def)
            (Prod.ext (congrArg (fun x => χr ‖torusThickInvV x‖) hγ0) (congrArg wA hγ0))
          have hval : fderiv ℝ G2 (χr ‖torusThickInvV z‖, wA z) (0, dw) = 0 := hc1.unique hrc_d0
          have hlin : HasDerivAt (fun t : ℝ => (χr ‖torusThickInvV z‖, wA z + t • dw)) (0, dw) 0 :=
            (hasDerivAt_const (0 : ℝ) _).prodMk
              (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add (wA z))
          have hc2 := ft03c2_comp_hasDerivAt_eq hG2_d hlin (by simp)
          rw [hval] at hc2; exact hc2
        have hdw0 : dw = 0 :=
          ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
            (fun _ => ft03c2_bump1D_bnd _ _ _ _ _) (fun _ _ _ => rfl) hrc_d1
        -- Now reconstruct `γ t` from `(θ(γ t), r(γ t), wA(γ t))` — all three have derivative 0 at 0!
        have hw_d0 : HasDerivAt (fun t => wA (γ t)) 0 0 := hdw0 ▸ hdw_def
        have hrec_ev : (fun t => torusThickMap (torusThickInvTheta (γ t))
            (rotAngle2D ((wA (γ t)) 0) torusAntiE0)
            (‖torusThickInvV (γ t)‖ • rotAngle2D ((wA (γ t)) 1) torusBaseE0)) =ᶠ[𝓝 0] γ :=
          hev_loc.mono fun t ht => by
            have hdom := ht.1.1.1
            have ⟨_, hφn⟩ := ft03c2_torusThickInv_norm hdom
            have hrp : 0 < ‖torusThickInvV (γ t)‖ := by
              have := ft03c2_abs_le_norm (torusThickInvV (γ t)) 0; linarith [(abs_le.mp this).2, ht.1.1.2.2]
            have homn : ‖-(‖torusThickInvV (γ t)‖⁻¹ • torusThickInvV (γ t))‖ = 1 := by
              rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp.le), inv_mul_cancel₀ hrp.ne']
            have hom0 : (-(‖torusThickInvV (γ t)‖⁻¹ • torusThickInvV (γ t))) 0 < 1 := by
              simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
              linarith [mul_pos (inv_pos.mpr hrp) ht.1.1.2.2]
            simp only [wA, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
            rw [rotAngle2D_torusUnitAngle hφn (by linarith [ht.1.1.2.1]),
              ft03c2_torusBaseE0_eq_neg, ft03c2_rotAngle2D_neg, rotAngle2D_torusUnitAngle homn hom0,
              neg_neg, smul_smul, mul_inv_cancel₀ hrp.ne', one_smul]
            exact torusThickMap_rightInverse hdom
        have hφ_d0 : HasDerivAt (fun t => rotAngle2D ((wA (γ t)) 0) torusAntiE0) 0 0 := by
          have hp0 : HasDerivAt (fun t => (wA (γ t)) 0) 0 0 := by
            have := ft03c2_comp_hasDerivAt_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt hw_d0 rfl
            rwa [map_zero] at this
          have hc := ft03c2_comp_hasDerivAt_eq
            ((ft03c2_contDiff_rotAngle2D_const torusAntiE0).differentiable (by simp) _).hasFDerivAt hp0 rfl
          rwa [map_zero] at hc
        have hom_d0 : HasDerivAt (fun t => rotAngle2D ((wA (γ t)) 1) torusBaseE0) 0 0 := by
          have hp1 : HasDerivAt (fun t => (wA (γ t)) 1) 0 0 := by
            have := ft03c2_comp_hasDerivAt_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt hw_d0 rfl
            rwa [map_zero] at this
          have hc := ft03c2_comp_hasDerivAt_eq
            ((ft03c2_contDiff_rotAngle2D_const torusBaseE0).differentiable (by simp) _).hasFDerivAt hp1 rfl
          rwa [map_zero] at hc
        have hv_d0 : HasDerivAt (fun t => ‖torusThickInvV (γ t)‖ • rotAngle2D ((wA (γ t)) 1) torusBaseE0) 0 0 := by
          have h := hr_d0.smul hom_d0
          rw [zero_smul, smul_zero, add_zero] at h
          exact h
        have hγ_d0 : HasDerivAt γ 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            (ft03c2_contDiff_torusThickMap.differentiable (by simp) _).hasFDerivAt
            ((hθ_d0.prodMk hφ_d0).prodMk hv_d0) rfl
          rw [show ((0, 0), 0) = (0 : (Euc2 × Euc2) × Euc2) from rfl, map_zero] at hc
          exact hc.congr_of_eventuallyEq hrec_ev.symm
        exact sub_eq_zero.mp (hγ_d.unique hγ_d0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hev : H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hKA_cpt.isClosed.isOpen_compl.mem_nhds hzk) hH_id
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
  obtain ⟨Φ_c, hΦc_eq, _, _, hΦci_out, _⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hKA_cpt hKA_sub_W hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  refine ⟨Φ_c.symm, fun x hx => hΦci_out x fun hk => hx (image_mono hKA_sub_int hk), ?_, ?_⟩
  · intro y θ φ v hθn hφn hrl hrh hφ0 hv0 hwle hΦy
    let z := torusThickMap θ φ v
    have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith : ‖v‖ < 2)
    have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
    have hzK : z ∈ K_A := (hKA_char z).mpr ⟨⟨hdom, by rwa [hinv.2.1], by rwa [hinv.2.2]⟩,
      by rw [hinv.2.2]; linarith, by rw [hinv.2.2]; linarith,
      by dsimp [wA]; rw [hinv.2.1, hinv.2.2]; linarith⟩
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hKA_sub_W hzK)] at this; exact this
    have hc := hH_coords hzK
    have hHz_int := hKA_sub_int hc.1
    refine ⟨torusThickInvPhi (H z), torusThickInvV (H z),
      (ft03c2_torusThickInv_norm hHz_int.2.1).2,
      by rw [hc.2.2.1, hinv.2.2], hHz_int.2.2.2.2.2, hHz_int.2.2.2.2.1, ?_, ?_⟩
    · change ‖wA (H z)‖ < ε_w
      rw [hc.2.2.2, hinv.2.2]
      dsimp only [χr]
      rw [ft03c2_bump1D_one hr1 hr3 hrl hrh,
        ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
      have : ψ ‖wA z‖ ≤ ψ w_hi := hψ_sm.monotone (by dsimp [wA]; rw [hinv.2.1, hinv.2.2]; exact hwle)
      linarith
    · rw [hy, ← hinv.1, ← hc.2.1, torusThickMap_rightInverse hHz_int.2.1]
  · intro y θ φ v hθn hφn hv1 hzW hΦy
    let z := torusThickMap θ φ v
    by_cases hzk : z ∈ K_A
    · have hinv := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith : ‖v‖ < 2)
      have hy : y = F (H z) := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hKA_sub_W hzk)] at this; exact this
      have hc := hH_coords hzk
      have hHz_int := hKA_sub_int hc.1
      refine ⟨torusThickInvPhi (H z), torusThickInvV (H z),
        (ft03c2_torusThickInv_norm hHz_int.2.1).2,
        by rw [hc.2.2.1, hinv.2.2],
        by rw [hy, ← hinv.1, ← hc.2.1, torusThickMap_rightInverse hHz_int.2.1],
        fun _ _ hwle => ⟨hHz_int.2.2.2.2.2, hHz_int.2.2.2.2.1, ?_⟩⟩
      change ‖wA (H z)‖ ≤ _
      rw [hc.2.2.2, ft03c2_rc2D_norm hψ_sm hψ0 (ft03c2_bump1D_bnd _ _ _ _ _)]
      have hwa : ‖wA z‖ = ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ := by
        dsimp [wA]; rw [hinv.2.1, hinv.2.2]
      rw [hwa]
      have hψl := hψ_le_id _ (norm_nonneg _) hwle
      have hb := ft03c2_bump1D_bnd r_lo r_lo_in r_hi_in r_hi_r ‖torusThickInvV z‖
      nlinarith [hb.1, hb.2]
    · have hy : y = F z := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW, hH_id z hzk] at this; exact this
      refine ⟨φ, v, hφn, rfl, hy, fun hφ0 hv0 hwle => ?_⟩
      have hβle : |torusUnitAngle φ| ≤ 1 / 4 := by
        have h1 := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 0
        rw [show (mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))) 0 = torusUnitAngle φ by simp [mkEuc2]] at h1
        linarith
      exact ⟨ft03c2_theta0_le_neg_half hφn (by linarith) hβle, hv0, le_rfl⟩

/-- **Step T1-B (`p1bStep3_exists_torus_coneExpel_B`)**:
Exact mirror of `p1bStep3_exists_torus_coneExpel_A` around `basisB` (`θ ≈ (-1,0)`, `v ≈ -r • e₀`),
obtained by conjugating `p1bStep3_exists_torus_coneExpel_A` via the linear isometric involution
`S_AB (p₁, p₂) := (p₂, p₁)`? Note `torusThickMap` swaps `θ ↔ φ` and `v₀ ↔ v₁`, whereas `basisB`
has `v = r • rotAngle2D σ_B (-1, 0)` (so `v 0 < 0`!). Thus we conjugate by `swap(p₁, p₂)` AND
`v ↦ (-v₁, -v₀)` directly inside `torusThickOpenDom`? Even cleaner: mirror `w_A` with `(θ, +om)` via
the exact same involution `J(θ, φ, v) := (φ, θ, -v)` on `torusThickOpenDom` (`J² = id`!). -/
theorem p1bStep3_exists_torus_coneExpel_B
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {r_lo r_lo_in r_hi_in r_hi_r ε_w w_hi w_R : ℝ}
    (hr0 : 0 < r_lo) (hr1 : r_lo < r_lo_in) (hr2 : r_lo_in < r_hi_in)
    (hr3 : r_hi_in < r_hi_r) (hr4 : r_hi_r < 1)
    (hw0 : 0 < ε_w) (hw1 : ε_w < w_hi) (hw2 : w_hi < w_R) (hw3 : w_R < 1 / 4)
    (hK_sub_W : ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → θ 0 < 1 →
      |torusUnitAngle θ| ≤ 1 / 4 → ‖v‖ ≤ 1 → torusThickMap θ φ v ∈ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' (modelPuncturedTorus4DInt ∩
          {z : Euc4 | z ∈ torusThickOpenDom ∧ r_lo ≤ ‖torusThickInvV z‖ ∧
            ‖torusThickInvV z‖ ≤ r_hi_r ∧ (torusThickInvV z) 0 < 0 ∧
            (torusThickInvTheta z) 0 ≤ -(1 / 2)}), Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 →
        r_lo_in ≤ ‖v‖ → ‖v‖ ≤ r_hi_in → θ 0 < 0 → v 0 < 0 →
        ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ w_hi →
        Φ y = F (torusThickMap θ φ v) →
        ∃ θ₀ v₀ : Euc2, ‖θ₀‖ = 1 ∧ ‖v₀‖ = ‖v‖ ∧ θ₀ 0 ≤ -(1 / 2) ∧ v₀ 0 < 0 ∧
          ‖mkEuc2 (torusUnitAngle θ₀) (torusUnitAngle (‖v₀‖⁻¹ • v₀))‖ < ε_w ∧
          y = F (torusThickMap θ₀ φ v₀)) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        Φ y = F (torusThickMap θ φ v) →
        ∃ θ₀ v₀ : Euc2, ‖θ₀‖ = 1 ∧ ‖v₀‖ = ‖v‖ ∧ y = F (torusThickMap θ₀ φ v₀) ∧
          (θ 0 < 0 → v 0 < 0 →
            ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ ≤ w_hi →
            θ₀ 0 ≤ -(1 / 2) ∧ v₀ 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ₀) (torusUnitAngle (‖v₀‖⁻¹ • v₀))‖ ≤
              ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖)) := by
  -- Smooth involution `J z := torusThickMap (invPhi z) (invTheta z) (-invV z)` on `torusThickOpenDom`!
  let J : Euc4 → Euc4 := fun z =>
    torusThickMap (torusThickInvPhi z) (torusThickInvTheta z) (-torusThickInvV z)
  have hJ_cd : ContDiffOn ℝ ∞ J torusThickOpenDom := by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    exact ft03c2_contDiff_torusThickMap.comp_contDiffOn ((hφc.prodMk hθc).prodMk hvc.neg)
  have hJ_map {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
      J (torusThickMap θ φ v) = torusThickMap φ θ (-v) := by
    have hi := ft03c2_torusThickInv_leftInverse hθ hφ hv
    dsimp [J]; rw [hi.1, hi.2.1, hi.2.2]
  have hJ_dom {z : Euc4} (hz : z ∈ torusThickOpenDom) : J z ∈ torusThickOpenDom := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    have h1 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0 ∧
        1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0 < 3 / 2 := by
      simp [torusThickInvV]; constructor <;> linarith [hz.1, hz.2.1]
    have h2 : (1 / 2 : ℝ) < 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1 ∧
        1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1 < 3 / 2 := by
      simp [torusThickInvV]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    have hJ1 : (euc4ToEuc2Prod (J z)).1 = (1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0) • torusThickInvPhi z := by
      dsimp [J, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hJ2 : (euc4ToEuc2Prod (J z)).2 = (1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1) • torusThickInvTheta z := by
      dsimp [J, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn1 : ‖(euc4ToEuc2Prod (J z)).1‖ = 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0 := by
      rw [hJ1, norm_smul, Real.norm_of_nonneg (by linarith [h1.1]), hφn, mul_one]
    have hn2 : ‖(euc4ToEuc2Prod (J z)).2‖ = 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1 := by
      rw [hJ2, norm_smul, Real.norm_of_nonneg (by linarith [h2.1]), hθn, mul_one]
    exact ⟨hn1.symm ▸ h1.1, hn1.symm ▸ h1.2, hn2.symm ▸ h2.1, hn2.symm ▸ h2.2⟩
  have hJ_inv {z : Euc4} (hz : z ∈ torusThickOpenDom) : J (J z) = z := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    have h1 : 0 < 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0 := by
      simp [torusThickInvV]; linarith [hz.2.1]
    have h2 : 0 < 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1 := by
      simp [torusThickInvV]; linarith [hz.2.2.2]
    have hJ1 : (euc4ToEuc2Prod (J z)).1 = (1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0) • torusThickInvPhi z := by
      dsimp [J, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hJ2 : (euc4ToEuc2Prod (J z)).2 = (1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1) • torusThickInvTheta z := by
      dsimp [J, torusThickMap]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hn1 : ‖(euc4ToEuc2Prod (J z)).1‖ = 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 0 := by
      rw [hJ1, norm_smul, Real.norm_of_nonneg h1.le, hφn, mul_one]
    have hn2 : ‖(euc4ToEuc2Prod (J z)).2‖ = 1 + (1 / 4 : ℝ) * (-torusThickInvV z) 1 := by
      rw [hJ2, norm_smul, Real.norm_of_nonneg h2.le, hθn, mul_one]
    have ht : torusThickInvTheta (J z) = torusThickInvPhi z := by
      unfold torusThickInvTheta; rw [hn1, hJ1, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
    have hp : torusThickInvPhi (J z) = torusThickInvTheta z := by
      unfold torusThickInvPhi; rw [hn2, hJ2, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
    have hv : torusThickInvV (J z) = -torusThickInvV z := by
      ext i; fin_cases i
      · change 4 * (‖(euc4ToEuc2Prod (J z)).1‖ - 1) = (-torusThickInvV z) 0; rw [hn1]; ring
      · change 4 * (‖(euc4ToEuc2Prod (J z)).2‖ - 1) = (-torusThickInvV z) 1; rw [hn2]; ring
    change torusThickMap (torusThickInvPhi (J z)) (torusThickInvTheta (J z)) (-torusThickInvV (J z)) = z
    rw [hp, ht, hv, neg_neg]; exact torusThickMap_rightInverse hz
  let W' : Set Euc4 := torusThickOpenDom ∩ J ⁻¹' W
  have hW'_o : IsOpen W' := hJ_cd.continuousOn.isOpen_inter_preimage isOpen_torusThickOpenDom hW_o
  have himg_eq : (F ∘ J) '' W' = F '' W := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨J z, hz.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨J w, ⟨hJ_dom (hW_tor hw), by change J (J w) ∈ W; rwa [hJ_inv (hW_tor hw)]⟩,
        by change F (J (J w)) = F w; rw [hJ_inv (hW_tor hw)]⟩
  obtain ⟨Φ, hΦ_out, hΦ_exp, hΦ_mon⟩ := p1bStep3_exists_torus_coneExpel_A
    (W := W') (F := F ∘ J) (inv := J ∘ inv) hW'_o inter_subset_left
    (himg_eq.symm ▸ hFW_o)
    (hF_cd.comp (hJ_cd.contMDiffOn.mono inter_subset_left) fun _ h => h.2)
    ((hJ_cd.contMDiffOn.mono hW_tor).comp (himg_eq.symm ▸ hinv_cd) fun y hy => by
      rw [himg_eq] at hy; rcases hy with ⟨w, hw, rfl⟩; change inv (F w) ∈ W; rwa [hleft w hw])
    (fun z hz => by change J (inv (F (J z))) = z; rw [hleft _ hz.2, hJ_inv hz.1])
    (fun y hy => by
      rw [himg_eq] at hy; rcases hy with ⟨w, hw, rfl⟩
      change F (J (J (inv (F w)))) = F w; rw [hleft w hw, hJ_inv (hW_tor hw)])
    hr0 hr1 hr2 hr3 hr4 hw0 hw1 hw2 hw3
    (fun θ φ v hθn hφn hφ0 hβ hv1 =>
      ⟨ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith), by
        change J (torusThickMap θ φ v) ∈ W
        rw [hJ_map hθn hφn (by linarith)]
        exact hK_sub_W φ θ (-v) hφn hθn hφ0 hβ (by rwa [norm_neg])⟩)
  refine ⟨Φ, fun x hx => hΦ_out x ?_, ?_, ?_⟩
  · rintro ⟨z, ⟨⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, h2⟩, rfl⟩, hdom, hrl, hrh, hv0, hφ0⟩, rfl⟩
    have hθn := mem_sphere_zero_iff_norm.mp θ.2
    have hφn := mem_sphere_zero_iff_norm.mp φ.2
    have hvn : ‖v.1‖ < 1 := mem_ball_zero_iff.mp h2
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
    have hi' := ft03c2_torusThickInv_leftInverse hφn hθn (by rw [norm_neg]; linarith)
    apply hx; refine ⟨torusThickMap φ.1 θ.1 (-v.1), ⟨?_, ?_⟩, ?_⟩
    · refine ⟨((φ, θ), ⟨-v.1, mem_closedBall_zero_iff.mpr (by rw [norm_neg]; linarith)⟩), ⟨?_, ?_⟩, rfl⟩
      · change (1 / 16 : ℝ) < ‖φ.1 - torusBaseE0‖ ^ 2 + ‖θ.1 - torusBaseE0‖ ^ 2
        have h1' : (1 / 16 : ℝ) < ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := h1; linarith
      · exact mem_ball_zero_iff.mpr (by rw [norm_neg]; exact hvn)
    · refine ⟨ft03c2_torusThickMap_mem_openDom hφn hθn (by rw [norm_neg]; linarith),
        by rw [hi'.2.2, norm_neg]; rwa [hi.2.2] at hrl,
        by rw [hi'.2.2, norm_neg]; rwa [hi.2.2] at hrh,
        by rw [hi'.2.2, PiLp.neg_apply]; rw [hi.2.2] at hv0; linarith,
        by rw [hi'.1]; rwa [hi.2.1] at hφ0⟩
    · change F (torusThickMap φ.1 θ.1 (-v.1)) = F (J (torusThickMap θ.1 φ.1 v.1))
      rw [hJ_map hθn hφn (by linarith)]
  · intro y θ φ v hθn hφn hrl hrh hθ0 hv0 hwle hΦy
    have hΦy' : Φ y = (F ∘ J) (torusThickMap φ θ (-v)) := by
      change Φ y = F (J (torusThickMap φ θ (-v)))
      rw [hJ_map hφn hθn (by rw [norm_neg]; linarith), neg_neg]; exact hΦy
    obtain ⟨θ₀, v₀', hθ₀n, hv₀'n, hθ₀_le, hv₀'0, hw₀_lt, hy⟩ :=
      hΦ_exp y φ θ (-v) hφn hθn (by rwa [norm_neg]) (by rwa [norm_neg]) hθ0
        (by simp [hv0]) (by simpa [norm_neg, smul_neg, neg_neg] using hwle) hΦy'
    refine ⟨θ₀, -v₀', hθ₀n, by rw [norm_neg, hv₀'n, norm_neg], hθ₀_le,
      by simp [hv₀'0], by simpa [norm_neg, smul_neg, neg_neg] using hw₀_lt, ?_⟩
    rw [hy]; change F (J (torusThickMap φ θ₀ v₀')) = _
    rw [hJ_map hφn hθ₀n (by rw [hv₀'n, norm_neg]; linarith)]
  · intro y θ φ v hθn hφn hv1 hzW hΦy
    have hΦy' : Φ y = (F ∘ J) (torusThickMap φ θ (-v)) := by
      change Φ y = F (J (torusThickMap φ θ (-v)))
      rw [hJ_map hφn hθn (by rw [norm_neg]; linarith), neg_neg]; exact hΦy
    have hzW' : torusThickMap φ θ (-v) ∈ W' :=
      ⟨ft03c2_torusThickMap_mem_openDom hφn hθn (by rw [norm_neg]; linarith), by
        change J (torusThickMap φ θ (-v)) ∈ W
        rwa [hJ_map hφn hθn (by rw [norm_neg]; linarith), neg_neg]⟩
    obtain ⟨θ₀, v₀', hθ₀n, hv₀'n, hy, hmon⟩ :=
      hΦ_mon y φ θ (-v) hφn hθn (by rwa [norm_neg]) hzW' hΦy'
    refine ⟨θ₀, -v₀', hθ₀n, by rw [norm_neg, hv₀'n, norm_neg], ?_, fun hθ0 hv0 hwle => ?_⟩
    · rw [hy]; change F (J (torusThickMap φ θ₀ v₀')) = _
      rw [hJ_map hφn hθ₀n (by rw [hv₀'n, norm_neg]; linarith)]
    · obtain ⟨h1, h2, h3⟩ := hmon hθ0 (by simp [hv0]) (by simpa [norm_neg, smul_neg, neg_neg] using hwle)
      exact ⟨h1, by simp [h2], by simpa [norm_neg, smul_neg, neg_neg] using h3⟩

/-! ## Section 6 — Torus Step T2: Cone-Gated Radial `v`-Expulsion -/

/-- Smooth angular cutoff `χ_cone(u, om) ∈ [0, 1]` on `S¹ × S¹` equal to `0` on
`{u 0 < 0 ∧ om 0 < 0 ∧ (torusUnitAngle u)² + (torusUnitAngle om)² ≤ c_lo²}` and `1` outside
`{u 0 < 0 ∧ om 0 < 0 ∧ (torusUnitAngle u)² + (torusUnitAngle om)² < c_hi²}` (`0 < c_lo < c_hi < 1/4`). -/
def ft03c2_coneCutoff (c_lo c_hi : ℝ) (u om : Euc2) : ℝ :=
  if u 0 < -(1 / 8 : ℝ) ∧ om 0 < -(1 / 8 : ℝ) then
    Real.smoothTransition
      (((torusUnitAngle u) ^ 2 + (torusUnitAngle om) ^ 2 - c_lo ^ 2) / (c_hi ^ 2 - c_lo ^ 2))
  else 1

private lemma ft03c2_coneCutoff_bnd (c_lo c_hi : ℝ) (u om : Euc2) :
    ft03c2_coneCutoff c_lo c_hi u om ∈ Icc (0 : ℝ) 1 := by
  dsimp [ft03c2_coneCutoff]; split_ifs
  · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma ft03c2_coneCutoff_zero {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hlh : c_lo < c_hi) (hhi : c_hi < 1 / 4)
    {u om : Euc2} (hun : ‖u‖ = 1) (homn : ‖om‖ = 1) (hu0 : u 0 < 0) (hom0 : om 0 < 0)
    (hle : ‖mkEuc2 (torusUnitAngle u) (torusUnitAngle om)‖ ≤ c_lo) :
    ft03c2_coneCutoff c_lo c_hi u om = 0 := by
  have hsq : (torusUnitAngle u) ^ 2 + (torusUnitAngle om) ^ 2 ≤ c_lo ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hle 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [mkEuc2, Real.norm_eq_abs, sq_abs] using h
  have hbu : |torusUnitAngle u| ≤ 1 / 4 := by
    have h := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle u) (torusUnitAngle om)) 0
    change |torusUnitAngle u| ≤ _ at h; linarith
  have hbom : |torusUnitAngle om| ≤ 1 / 4 := by
    have h := ft03c2_abs_le_norm (mkEuc2 (torusUnitAngle u) (torusUnitAngle om)) 1
    change |torusUnitAngle om| ≤ _ at h; linarith
  have hu' := ft03c2_theta0_le_neg_half hun (by linarith) hbu
  have hom' := ft03c2_theta0_le_neg_half homn (by linarith) hbom
  dsimp [ft03c2_coneCutoff]; rw [if_pos ⟨by linarith, by linarith⟩]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))

private lemma ft03c2_coneCutoff_one {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hlh : c_lo < c_hi)
    {u om : Euc2} (h : ¬(u 0 < 0 ∧ om 0 < 0 ∧ ‖mkEuc2 (torusUnitAngle u) (torusUnitAngle om)‖ < c_hi)) :
    ft03c2_coneCutoff c_lo c_hi u om = 1 := by
  dsimp [ft03c2_coneCutoff]; split_ifs with hc
  · have hge : c_hi ≤ ‖mkEuc2 (torusUnitAngle u) (torusUnitAngle om)‖ := by
      by_contra hlt; push Not at hlt; exact h ⟨by linarith [hc.1], by linarith [hc.2], hlt⟩
    have hsq : c_hi ^ 2 ≤ (torusUnitAngle u) ^ 2 + (torusUnitAngle om) ^ 2 := by
      have h := pow_le_pow_left₀ (by linarith) hge 2
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [mkEuc2, Real.norm_eq_abs, sq_abs] using h
    exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by linarith))
  · rfl

private lemma ft03c2_contDiffAt_coneCutoff {c_lo c_hi : ℝ} (hlo : 0 < c_lo) (hlh : c_lo < c_hi)
    (hhi : c_hi < 1 / 4) {u om : Euc2} (hun : ‖u‖ = 1) (homn : ‖om‖ = 1) :
    ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => ft03c2_coneCutoff c_lo c_hi p.1 p.2) (u, om) := by
  by_cases hc : u 0 < -(1 / 8 : ℝ) ∧ om 0 < -(1 / 8 : ℝ)
  · have ho : IsOpen {p : Euc2 × Euc2 | p.1 0 < -(1 / 8 : ℝ) ∧ p.2 0 < -(1 / 8 : ℝ)} :=
      (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst) continuous_const).inter
        (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd) continuous_const)
    have h1a : ContDiffAt ℝ ∞ torusUnitAngle u :=
      contDiffOn_torusUnitAngle.contDiffAt ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).mem_nhds (show u 0 < 1 by linarith [hc.1]))
    have h2a : ContDiffAt ℝ ∞ torusUnitAngle om :=
      contDiffOn_torusUnitAngle.contDiffAt ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        continuous_const).mem_nhds (show om 0 < 1 by linarith [hc.2]))
    have h1 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => torusUnitAngle p.1) (u, om) :=
      ContDiffAt.comp (g := torusUnitAngle) (u, om) h1a contDiffAt_fst
    have h2 : ContDiffAt ℝ ∞ (fun p : Euc2 × Euc2 => torusUnitAngle p.2) (u, om) :=
      ContDiffAt.comp (g := torusUnitAngle) (u, om) h2a contDiffAt_snd
    exact (Real.smoothTransition.contDiff.contDiffAt.comp _
      ((((h1.pow 2).add (h2.pow 2)).sub contDiffAt_const).div_const _)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ho.mem_nhds hc) fun p hp => by dsimp [ft03c2_coneCutoff]; rw [if_pos ⟨hp.1, hp.2⟩])
  · have hbig : -(1 / 4 : ℝ) < u 0 ∨ -(1 / 4 : ℝ) < om 0 := by
      rcases not_and_or.mp hc with h | h <;> [left; right] <;> linarith
    have hgt_unit : ∀ {x : Euc2}, ‖x‖ = 1 → -(1 / 4 : ℝ) < x 0 → x 0 < 1 → c_hi < |torusUnitAngle x| := by
      intro x hxn hx0 hx1
      by_contra hle; push Not at hle
      linarith [ft03c2_theta0_le_neg_half hxn hx1 (hle.trans hhi.le)]
    have h1_ev : ∀ᶠ p : Euc2 × Euc2 in 𝓝 (u, om), ft03c2_coneCutoff c_lo c_hi p.1 p.2 = 1 := by
      rcases hbig with hu | hom
      · by_cases hu_hi : -(1 / 8 : ℝ) < u 0
        · filter_upwards [(isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            continuous_fst)).mem_nhds (show -(1 / 8 : ℝ) < u 0 from hu_hi)] with p hp
          dsimp [ft03c2_coneCutoff]
          have hp' : -(1 / 8 : ℝ) < p.1 0 := hp
          rw [if_neg fun h => by linarith [h.1, hp']]
        · have hgt : c_hi < |torusUnitAngle u| := hgt_unit hun hu (by linarith)
          have hta : ContinuousAt torusUnitAngle u :=
            contDiffOn_torusUnitAngle.continuousOn.continuousAt
              ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
                (show u 0 < 1 by linarith))
          have hct : ContinuousAt (fun p : Euc2 × Euc2 => |torusUnitAngle p.1|) (u, om) :=
            (hta.abs.comp (continuousAt_fst (p := (u, om))) :
              ContinuousAt ((fun x : Euc2 => |torusUnitAngle x|) ∘ Prod.fst) (u, om))
          filter_upwards [hct.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with p hp
          dsimp [ft03c2_coneCutoff]; split_ifs
          · exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by
              have hp' : c_hi < |torusUnitAngle p.1| := hp
              have : c_hi ^ 2 ≤ (torusUnitAngle p.1) ^ 2 := by
                rw [← sq_abs (torusUnitAngle p.1)]; exact pow_le_pow_left₀ (by linarith) (le_of_lt hp') 2
              nlinarith [sq_nonneg (torusUnitAngle p.2)]))
          · rfl
      · by_cases hom_hi : -(1 / 8 : ℝ) < om 0
        · filter_upwards [(isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
            continuous_snd)).mem_nhds (show -(1 / 8 : ℝ) < om 0 from hom_hi)] with p hp
          dsimp [ft03c2_coneCutoff]
          have hp' : -(1 / 8 : ℝ) < p.2 0 := hp
          rw [if_neg fun h => by linarith [h.2, hp']]
        · have hgt : c_hi < |torusUnitAngle om| := hgt_unit homn hom (by linarith)
          have hta : ContinuousAt torusUnitAngle om :=
            contDiffOn_torusUnitAngle.continuousOn.continuousAt
              ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous continuous_const).mem_nhds
                (show om 0 < 1 by linarith))
          have hct : ContinuousAt (fun p : Euc2 × Euc2 => |torusUnitAngle p.2|) (u, om) :=
            (hta.abs.comp (continuousAt_snd (p := (u, om))) :
              ContinuousAt ((fun x : Euc2 => |torusUnitAngle x|) ∘ Prod.snd) (u, om))
          filter_upwards [hct.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)] with p hp
          dsimp [ft03c2_coneCutoff]; split_ifs
          · exact Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr (by
              have hp' : c_hi < |torusUnitAngle p.2| := hp
              have : c_hi ^ 2 ≤ (torusUnitAngle p.2) ^ 2 := by
                rw [← sq_abs (torusUnitAngle p.2)]; exact pow_le_pow_left₀ (by linarith) (le_of_lt hp') 2
              nlinarith [sq_nonneg (torusUnitAngle p.1)]))
          · rfl
    exact contDiffAt_const.congr_of_eventuallyEq h1_ev

/-- **Compact support set `ft03c2_torusT2Support`** for Step T2 cone-gated radial `v`-expulsion. -/
def ft03c2_torusT2Support (ε_r R_r δ_seam c_lo : ℝ) : Set Euc4 :=
  {z : Euc4 | z ∈ torusThickOpenDom ∧
    ε_r / 4 ≤ ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ ≤ R_r ∧
    (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ∧
    ¬((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
        ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
          (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo) ∧
    ¬((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
        ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
          (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo)}

lemma ft03c2_torusT2Support_isCompact {ε_r R_r δ_seam c_lo : ℝ}
    (hε0 : 0 < ε_r) (hR2 : R_r < 2) :
    IsCompact (ft03c2_torusT2Support ε_r R_r δ_seam c_lo) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let D_R : Set Euc2 := Metric.closedBall 0 R_r
  have hDR_cpt : IsCompact D_R := isCompact_closedBall 0 R_r
  let K_box : Set Euc4 :=
    (fun p : (BoundaryS1 × BoundaryS1) × Euc2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      (Set.univ ×ˢ D_R)
  have hKbox_cpt : IsCompact K_box :=
    (isCompact_univ.prod hDR_cpt).image (ft03c2_contDiff_torusThickMap.continuous.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))
  have hsub : ft03c2_torusT2Support ε_r R_r δ_seam c_lo ⊆ K_box := fun z hz => by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1
    exact ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθn⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφn⟩),
      torusThickInvV z), ⟨trivial, mem_closedBall_zero_iff.mpr hz.2.2.1⟩, torusThickMap_rightInverse hz.1⟩
  have hKbox_dom : K_box ⊆ torusThickOpenDom := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, hv⟩, rfl⟩
    exact ft03c2_torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) ((mem_closedBall_zero_iff.mp hv).trans_lt hR2)
  have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
  have hvn_c := hvc.continuousOn.norm
  let U_pos : Set Euc4 := torusThickOpenDom ∩ {z | 0 < ‖torusThickInvV z‖}
  have hUpos_o : IsOpen U_pos := hvn_c.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi
  have hcl_in : IsClosed (K_box ∩ {z | ε_r / 4 ≤ ‖torusThickInvV z‖ ∧
      (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := by
    refine IsSeqClosed.isClosed fun s z hs hsz => ?_
    have hzK : z ∈ K_box := hKbox_cpt.isClosed.mem_of_tendsto hsz (Eventually.of_forall fun n => (hs n).1)
    have hzd : z ∈ torusThickOpenDom := hKbox_dom hzK
    refine ⟨hzK,
      ge_of_tendsto ((hvn_c.continuousAt (isOpen_torusThickOpenDom.mem_nhds hzd)).tendsto.comp hsz)
        (Eventually.of_forall fun n => (hs n).2.1),
      ge_of_tendsto (((((hθc.continuousOn.sub continuousOn_const).norm.pow 2).add
        ((hφc.continuousOn.sub continuousOn_const).norm.pow 2)).continuousAt
          (isOpen_torusThickOpenDom.mem_nhds hzd)).tendsto.comp hsz)
        (Eventually.of_forall fun n => (hs n).2.2)⟩
  let OA : Set Euc4 := {z | z ∈ U_pos ∧ (torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
    ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
      (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo}
  let OB : Set Euc4 := {z | z ∈ U_pos ∧ (torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
    ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
      (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo}
  have hOA_o : IsOpen OA := by
    let U₁ := U_pos ∩ {z | (torusThickInvPhi z) 0 < 0} ∩ {z | 0 < (torusThickInvV z) 0}
    have hU₁ : IsOpen U₁ := by
      have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hφc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hvc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Ioi (a := (0 : ℝ)))
      have heqU : U₁ = (U_pos ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Iio 0) ∩
          (U_pos ∩ (fun z => (torusThickInvV z) 0) ⁻¹' Ioi 0) := by
        ext z; simp [U₁, and_assoc, and_left_comm, and_comm]
      rw [heqU]; exact ha.inter hb
    have hcont : ContinuousOn (fun z => ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
        (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖) U₁ :=
      (ft03c2_mkEuc2_cd.continuous.comp_continuousOn
        ((contDiffOn_torusUnitAngle.continuousOn.comp (hφc.continuousOn.mono (by exact fun _ h => h.1.1.1))
          fun z h => show (torusThickInvPhi z) 0 < 1 by have : (torusThickInvPhi z) 0 < 0 := h.1.2; linarith).prodMk
        (contDiffOn_torusUnitAngle.continuousOn.comp
          (((hvn_c.mono (by
            exact fun _ h => h.1.1.1)).inv₀ (by
            exact fun z h =>
              (show 0 < ‖torusThickInvV z‖ from h.1.1.2).ne')).smul
            (hvc.continuousOn.mono (by exact fun _ h => h.1.1.1))).neg
          fun z h => by
            show (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)) 0 < 1
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
            have hp : 0 < ‖torusThickInvV z‖ := h.1.1.2
            have hv0 : 0 < (torusThickInvV z) 0 := h.2
            linarith [mul_pos (inv_pos.mpr hp) hv0]))).norm
    convert hcont.isOpen_inter_preimage hU₁ (isOpen_Iio (a := c_lo)) using 1
    ext z; simp only [OA, U₁, mem_inter_iff, mem_preimage, mem_Iio, mem_setOf_eq]; tauto
  have hOB_o : IsOpen OB := by
    let U₁ := U_pos ∩ {z | (torusThickInvTheta z) 0 < 0} ∩ {z | (torusThickInvV z) 0 < 0}
    have hU₁ : IsOpen U₁ := by
      have ha := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hθc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have hb := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        (hvc.continuousOn.mono inter_subset_left)).isOpen_inter_preimage hUpos_o (isOpen_Iio (a := (0 : ℝ)))
      have heqU : U₁ = (U_pos ∩ (fun z => (torusThickInvTheta z) 0) ⁻¹' Iio 0) ∩
          (U_pos ∩ (fun z => (torusThickInvV z) 0) ⁻¹' Iio 0) := by
        ext z; simp [U₁, and_assoc, and_left_comm, and_comm]
      rw [heqU]; exact ha.inter hb
    have hcont : ContinuousOn (fun z => ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
        (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖) U₁ :=
      (ft03c2_mkEuc2_cd.continuous.comp_continuousOn
        ((contDiffOn_torusUnitAngle.continuousOn.comp (hθc.continuousOn.mono (by exact fun _ h => h.1.1.1))
          fun z h => show (torusThickInvTheta z) 0 < 1 by have : (torusThickInvTheta z) 0 < 0 := h.1.2; linarith).prodMk
        (contDiffOn_torusUnitAngle.continuousOn.comp
          (((hvn_c.mono (by
            exact fun _ h => h.1.1.1)).inv₀ (by
            exact fun z h =>
              (show 0 < ‖torusThickInvV z‖ from h.1.1.2).ne')).smul
            (hvc.continuousOn.mono (by exact fun _ h => h.1.1.1)))
          fun z h => by
            show (‖torusThickInvV z‖⁻¹ • torusThickInvV z) 0 < 1
            simp only [PiLp.smul_apply, smul_eq_mul]
            have hp : 0 < ‖torusThickInvV z‖ := h.1.1.2
            have hv0 : (torusThickInvV z) 0 < 0 := h.2
            linarith [mul_neg_of_pos_of_neg (inv_pos.mpr hp) hv0]))).norm
    convert hcont.isOpen_inter_preimage hU₁ (isOpen_Iio (a := c_lo)) using 1
    ext z; simp only [OB, U₁, mem_inter_iff, mem_preimage, mem_Iio, mem_setOf_eq]; tauto
  have heq : ft03c2_torusT2Support ε_r R_r δ_seam c_lo =
      (K_box ∩ {z | ε_r / 4 ≤ ‖torusThickInvV z‖ ∧
        (1 / 16 : ℝ) + δ_seam ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) \
        (OA ∪ OB) := by
    ext z; constructor
    · intro hz
      refine ⟨⟨hsub hz, hz.2.1, hz.2.2.2.1⟩, ?_⟩
      rintro (h | h)
      · exact hz.2.2.2.2.1 h.2
      · exact hz.2.2.2.2.2 h.2
    · rintro ⟨⟨hzK, hrl, hds⟩, hno⟩
      rcases hzK with ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, hv⟩, rfl⟩
      have hvn := mem_closedBall_zero_iff.mp hv
      have hdom := ft03c2_torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (hvn.trans_lt hR2)
      have hi := ft03c2_torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (hvn.trans_lt hR2)
      have hpos : torusThickMap θ.1 φ.1 v ∈ U_pos :=
        ⟨hdom, show 0 < ‖torusThickInvV (torusThickMap θ.1 φ.1 v)‖ by linarith⟩
      exact ⟨hdom, hrl, by rwa [hi.2.2], hds,
        fun h => hno (Or.inl ⟨hpos, h⟩), fun h => hno (Or.inr ⟨hpos, h⟩)⟩
  rw [heq]
  exact hKbox_cpt.of_isClosed_subset (hcl_in.sdiff (hOA_o.union hOB_o)) (sdiff_subset.trans inter_subset_left)

/-- **Step T2 (`p1bStep3_exists_torus_radialExpel`)**:
Inside `(W, F, inv)` (`W ⊆ torusThickOpenDom`), expels `‖v‖ ∈ [ε_r, 1]` strictly past `1`
(into `(1, R_r)`) on `{1/16 + 2 * δ_seam ≤ d(θ, φ)}` outside the open `c_hi`-cones around `basisA`
and `basisB`, supported inside `F '' ft03c2_torusT2Support ε_r R_r δ_seam c_lo`! -/
theorem p1bStep3_exists_torus_radialExpel
    {W : Set Euc4} {F : Euc4 → M} {inv : M → Euc4}
    (hW_o : IsOpen W) (hW_tor : W ⊆ torusThickOpenDom)
    (hFW_o : IsOpen (F '' W))
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F W)
    (hinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv (F '' W))
    (hleft : ∀ z ∈ W, inv (F z) = z)
    (hright : ∀ y ∈ F '' W, F (inv y) = y)
    {ε_r R_r δ_seam c_lo c_hi : ℝ}
    (hε0 : 0 < ε_r) (hε1 : ε_r < 1) (h1R : 1 < R_r) (hR2 : R_r < 3 / 2)
    (hδ0 : 0 < δ_seam) (hclo : 0 < c_lo) (hch : c_lo < c_hi) (hchi : c_hi < 1 / 4)
    (hK_sub_W : ft03c2_torusT2Support ε_r R_r δ_seam c_lo ⊆ W) :
    ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ F '' ft03c2_torusT2Support ε_r R_r δ_seam c_lo, Φ x = x) ∧
      (∀ y : M, ∀ θ φ v : Euc2, ‖θ‖ = 1 → ‖φ‖ = 1 → ‖v‖ ≤ 1 →
        torusThickMap θ φ v ∈ W →
        (1 / 16 : ℝ) + 2 * δ_seam ≤ ‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 →
        ¬(φ 0 < 0 ∧ 0 < v 0 ∧
            ‖mkEuc2 (torusUnitAngle φ) (torusUnitAngle (-(‖v‖⁻¹ • v)))‖ < c_hi) →
        ¬(θ 0 < 0 ∧ v 0 < 0 ∧
            ‖mkEuc2 (torusUnitAngle θ) (torusUnitAngle (‖v‖⁻¹ • v))‖ < c_hi) →
        Φ y = F (torusThickMap θ φ v) →
        ∃ v₀ : Euc2, ‖v₀‖ < ε_r ∧ y = F (torusThickMap θ φ v₀)) := by
  classical
  obtain ⟨ψ, η, c, hc0, _, hψ_cd, _, hψ_deriv, hη_ge, hψ_lo, hψ_hi, hψ_1, _, hψ_sm, hblend⟩ :=
    p1bStep3_exists_radialContract1D hε0 hε1 h1R
  have hψ0 : ψ 0 = 0 := hψ_lo 0 (by positivity)
  let K_T2 := ft03c2_torusT2Support ε_r R_r δ_seam c_lo
  have hKT2_cpt : IsCompact K_T2 := ft03c2_torusT2Support_isCompact hε0 (by linarith)
  let χs (θ φ : Euc2) : ℝ :=
    Real.smoothTransition ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
  let χang (θ φ v : Euc2) : ℝ :=
    if v = 0 then 0 else
      χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
  have hχ_bnd (θ φ v : Euc2) : χang θ φ v ∈ Icc (0 : ℝ) 1 := by
    dsimp [χang]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · have h1 := Real.smoothTransition.nonneg ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h2 := Real.smoothTransition.le_one ((‖θ - torusBaseE0‖ ^ 2 + ‖φ - torusBaseE0‖ ^ 2 - (1 / 16 + δ_seam)) / δ_seam)
      have h3 := ft03c2_coneCutoff_bnd c_lo c_hi φ (-(‖v‖⁻¹ • v))
      have h4 := ft03c2_coneCutoff_bnd c_lo c_hi θ (‖v‖⁻¹ • v)
      constructor
      · exact mul_nonneg (mul_nonneg h1 h3.1) h4.1
      · calc χs θ φ * ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) * ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v)
            ≤ 1 * 1 * 1 := mul_le_mul (mul_le_mul h2 h3.2 h3.1 zero_le_one) h4.2 h4.1 (by norm_num)
          _ = 1 := by ring
  have hχ_rad (θ φ v : Euc2) (t : ℝ) (ht : 0 < t) : χang θ φ (t • v) = χang θ φ v := by
    by_cases hv : v = 0
    · simp [hv, χang]
    · have htv : t • v ≠ 0 := smul_ne_zero ht.ne' hv
      have hu : ‖t • v‖⁻¹ • (t • v) = ‖v‖⁻¹ • v := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul,
          show t⁻¹ * ‖v‖⁻¹ * t = ‖v‖⁻¹ by field_simp [ht.ne']]
      dsimp [χang]; rw [if_neg htv, if_neg hv, hu]
  let U_v : Set Euc4 := torusThickOpenDom ∩ {z | ε_r / 8 < ‖torusThickInvV z‖} ∩ {z | ‖torusThickInvV z‖ < 7 / 4}
  have hUv_o : IsOpen U_v := by
    have ⟨_, _, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have h1 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := ε_r / 8))
    have h2 := hvc.continuousOn.norm.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (7 / 4 : ℝ)))
    convert h1.inter h2 using 1; ext z; simp [U_v, and_left_comm, and_comm]
  let H : Euc4 → Euc4 := fun z =>
    if z ∈ torusThickOpenDom then
      torusThickMap (torusThickInvTheta z) (torusThickInvPhi z)
        (ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) (torusThickInvV z))
    else z
  have hH_id : ∀ z ∉ K_T2, H z = z := fun z hz => by
    dsimp only [H]; split_ifs with hdom
    · suffices hrc : ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) = torusThickInvV z by
        rw [hrc]; exact torusThickMap_rightInverse hdom
      by_cases hlo : ‖torusThickInvV z‖ ≤ ε_r / 4
      · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_lo _ hlo)
      · push Not at hlo
        by_cases hhi : R_r ≤ ‖torusThickInvV z‖
        · exact ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hhi)
        · push Not at hhi
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith)
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hdom
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]
          suffices hχ0 : χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) = 0 by
            rw [hχ0]; exact ft03c2_rc2D_zero_s ψ _
          by_cases hds : ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 ≤ 1 / 16 + δ_seam
          · dsimp [χang, χs]; rw [if_neg hvne, Real.smoothTransition.zero_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le), zero_mul, zero_mul]
          · push Not at hds
            have hnot_both : ((torusThickInvPhi z) 0 < 0 ∧ 0 < (torusThickInvV z) 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvPhi z))
                  (torusUnitAngle (-(‖torusThickInvV z‖⁻¹ • torusThickInvV z)))‖ < c_lo) ∨
              ((torusThickInvTheta z) 0 < 0 ∧ (torusThickInvV z) 0 < 0 ∧
                ‖mkEuc2 (torusUnitAngle (torusThickInvTheta z))
                  (torusUnitAngle (‖torusThickInvV z‖⁻¹ • torusThickInvV z))‖ < c_lo) := by
              by_contra hno; push Not at hno
              exact hz ⟨hdom, hlo.le, hhi.le, hds.le,
                fun h => by linarith [hno.1 h.1 h.2.1, h.2.2],
                fun h => by linarith [hno.2 h.1 h.2.1, h.2.2]⟩
            dsimp [χang]; rw [if_neg hvne]
            rcases hnot_both with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hφn (by rwa [norm_neg]) h1
                (by simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
                    linarith [mul_pos (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2])
                h3.le, mul_zero, zero_mul]
            · rw [ft03c2_coneCutoff_zero hclo hch hchi hθn homn h1
                (by simp only [PiLp.smul_apply, smul_eq_mul]
                    exact mul_neg_of_pos_of_neg (inv_pos.mpr (show 0 < ‖torusThickInvV z‖ by linarith)) h2)
                h3.le, mul_zero]
    · rfl
  have hχ_cd_on : ContDiffOn ℝ ∞
      (fun z => χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) U_v := fun z hz => by
    have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
    have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1.1)
    have hvne : torusThickInvV z ≠ 0 :=
      norm_pos_iff.mp (by have hz2 : ε_r / 8 < ‖torusThickInvV z‖ := hz.1.2; linarith)
    have hvna : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖) z :=
      (contDiffAt_norm ℝ (n := ∞) hvne).comp z hva
    have homa : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvV y‖⁻¹ • torusThickInvV y) z :=
      (hvna.inv (norm_ne_zero_iff.mpr hvne)).smul hva
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz.1.1
    have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
    have hsq_a : ContDiffAt ℝ ∞ (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) z := by
      let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
      have hfsq : ContDiff ℝ ∞ fsq :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
      have heq : (fun y => ‖torusThickInvTheta y - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi y - torusBaseE0‖ ^ 2) =
          fun y => fsq (torusThickInvTheta y - torusBaseE0) + fsq (torusThickInvPhi y - torusBaseE0) := by
        funext y; simp [fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rw [heq]
      exact (hfsq.contDiffAt.comp z (hθa.sub contDiffAt_const)).add
        (hfsq.contDiffAt.comp z (hφa.sub contDiffAt_const))
    have hcs : ContDiffAt ℝ ∞ (fun y => χs (torusThickInvTheta y) (torusThickInvPhi y)) z :=
      Real.smoothTransition.contDiff.contDiffAt.comp z ((hsq_a.sub contDiffAt_const).div_const δ_seam)
    have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp z (hφa.prodMk homa.neg)
    have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp z (hθa.prodMk homa)
    exact (((hcs.mul hcA).mul hcB).congr_of_eventuallyEq (by
      filter_upwards [hUv_o.mem_nhds hz] with y hy
      dsimp [χang]
      rw [if_neg (norm_pos_iff.mp (by have hy2 : ε_r / 8 < ‖torusThickInvV y‖ := hy.1.2; linarith))])).contDiffWithinAt
  have hH_cd : ContDiff ℝ ∞ H := contDiff_iff_contDiffAt.mpr fun z => by
    by_cases hzv : z ∈ U_v
    · have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hθa := hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hφa := hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hva := hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzv.1.1)
      have hrc := (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp z
        ((hχ_cd_on.contDiffAt (hUv_o.mem_nhds hzv)).prodMk hva)
      exact (ft03c2_contDiff_torusThickMap.contDiffAt.comp z ((hθa.prodMk hφa).prodMk hrc)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hUv_o.mem_nhds hzv) fun y hy => by dsimp [H]; rw [if_pos hy.1.1])
    · exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds fun hk =>
          hzv ⟨⟨hk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hk.2.1]⟩,
               show ‖torusThickInvV z‖ < 7 / 4 by linarith [hk.2.2.1]⟩) hH_id)
  have hH_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) (hv2 : ‖torusThickInvV z‖ < 2) :
      H z ∈ torusThickOpenDom ∧
      torusThickInvTheta (H z) = torusThickInvTheta z ∧
      torusThickInvPhi (H z) = torusThickInvPhi z ∧
      torusThickInvV (H z) =
        ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
          (torusThickInvV z) := by
    have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hz
    let v' := ft03c2_rc2D ψ (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z))
      (torusThickInvV z)
    have hv'2 : ‖v'‖ < 2 := by
      rw [ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _)]
      have hψl : ψ ‖torusThickInvV z‖ < 2 := by
        calc ψ ‖torusThickInvV z‖ < ψ 2 := hψ_sm hv2
          _ = 2 := hψ_hi 2 (by linarith)
      have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
      have hmax : (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
          χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ ≤
          max ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖) := by
        nlinarith [le_max_left ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖),
          le_max_right ‖torusThickInvV z‖ (ψ ‖torusThickInvV z‖), hb.1, hb.2]
      exact lt_of_le_of_lt hmax (max_lt hv2 hψl)
    have hHz : H z = torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) v' := by
      dsimp [H]; rw [if_pos hz]
    have hi := ft03c2_torusThickInv_leftInverse hθn hφn hv'2
    exact ⟨hHz ▸ ft03c2_torusThickMap_mem_openDom hθn hφn hv'2,
      hHz ▸ hi.1, hHz ▸ hi.2.1, hHz ▸ hi.2.2⟩
  have hH_in_KT2 {z : Euc4} (hz : z ∈ K_T2) : H z ∈ K_T2 := by
    have hc := hH_coords hz.1 (by linarith [hz.2.2.1])
    have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hz.2.1])
    have hu := ft03c2_rc2D_unit hψ_sm hψ0 (hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) hvne
    have hnorm : ‖torusThickInvV (H z)‖ =
        (1 - χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)) * ‖torusThickInvV z‖ +
        χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z) * ψ ‖torusThickInvV z‖ := by
      rw [hc.2.2.2]; exact ft03c2_rc2D_norm hψ_sm hψ0 (hχ_bnd _ _ _) (torusThickInvV z)
    have hb := hχ_bnd (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z)
    have hlo : ε_r / 4 ≤ ‖torusThickInvV (H z)‖ := by
      rw [hnorm]
      have : ε_r / 4 ≤ ψ ‖torusThickInvV z‖ := by
        rw [← hψ_lo (ε_r / 4) le_rfl]; exact hψ_sm.monotone hz.2.1
      nlinarith [hb.1, hb.2, hz.2.1]
    have hhi : ‖torusThickInvV (H z)‖ ≤ R_r := by
      rw [hnorm]
      have : ψ ‖torusThickInvV z‖ ≤ R_r := by
        rw [← hψ_hi R_r le_rfl]; exact hψ_sm.monotone hz.2.2.1
      nlinarith [hb.1, hb.2, hz.2.2.1]
    have hsgn : ∀ c : ℝ, 0 < c → (c * (torusThickInvV z) 0 > 0 ↔ (torusThickInvV z) 0 > 0) :=
      fun c hc => mul_pos_iff_of_pos_left hc
    have hvp' : 0 < ‖torusThickInvV (H z)‖ := by linarith
    have hv0_eq : (torusThickInvV (H z)) 0 =
        (‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹) * (torusThickInvV z) 0 := by
      have := congrArg (fun w : Euc2 => (‖torusThickInvV (H z)‖ • w) 0) (hc.2.2.2 ▸ hu)
      simp only [smul_smul, mul_inv_cancel₀ hvp'.ne', one_smul, PiLp.smul_apply, smul_eq_mul] at this
      exact this
    have hsc_pos : 0 < ‖torusThickInvV (H z)‖ * ‖torusThickInvV z‖⁻¹ :=
      mul_pos hvp' (inv_pos.mpr (by linarith [hz.2.1]))
    refine ⟨hc.1, hlo, hhi, by rw [hc.2.1, hc.2.2.1]; exact hz.2.2.2.1, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.1
      rw [hc.2.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, (mul_pos_iff_of_pos_left hsc_pos).mp (hv0_eq ▸ h2), h3⟩
    · rintro ⟨h1, h2, h3⟩; apply hz.2.2.2.2.2
      rw [hc.2.1] at h1 h3; rw [← hc.2.2.2] at hu; rw [hu] at h3
      exact ⟨h1, by nlinarith [hv0_eq, h2, hsc_pos], h3⟩
  have hH_bij : Bijective H := by
    constructor
    · intro z₁ z₂ hEq
      by_cases h1 : z₁ ∈ K_T2 <;> by_cases h2 : z₂ ∈ K_T2
      · have c1 := hH_coords h1.1 (by linarith [h1.2.2.1])
        have c2 := hH_coords h2.1 (by linarith [h2.2.2.1])
        have hθe : torusThickInvTheta z₁ = torusThickInvTheta z₂ := by rw [← c1.2.1, ← c2.2.1, hEq]
        have hφe : torusThickInvPhi z₁ = torusThickInvPhi z₂ := by rw [← c1.2.2.1, ← c2.2.2.1, hEq]
        have hve : torusThickInvV z₁ = torusThickInvV z₂ := by
          have := c1.2.2.2.symm.trans ((congrArg torusThickInvV hEq).trans c2.2.2.2)
          rw [hθe, hφe] at this
          exact (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend (hχ_bnd _ _) (hχ_rad _ _)).1 this
        rw [← torusThickMap_rightInverse h1.1, ← torusThickMap_rightInverse h2.1, hθe, hφe, hve]
      · rw [hH_id z₂ h2] at hEq; exact absurd (hEq ▸ hH_in_KT2 h1) h2
      · rw [hH_id z₁ h1] at hEq; exact absurd (hEq.symm ▸ hH_in_KT2 h2) h1
      · rwa [hH_id z₁ h1, hH_id z₂ h2] at hEq
    · intro y
      by_cases hy : y ∈ K_T2
      · have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hy.1
        obtain ⟨v, hv⟩ := (ft03c2_rc2D_radInv_bij hψ_sm hψ0 hblend
          (hχ_bnd (torusThickInvTheta y) (torusThickInvPhi y))
          (hχ_rad (torusThickInvTheta y) (torusThickInvPhi y))).2 (torusThickInvV y)
        have hv' : ft03c2_rc2D ψ (χang (torusThickInvTheta y) (torusThickInvPhi y) v) v = torusThickInvV y := hv
        have hv_le : ‖v‖ ≤ R_r := by
          by_contra hgt; push Not at hgt
          rw [ft03c2_rc2D_eq_self_of_psi_eq (hψ_hi _ hgt.le)] at hv'
          linarith [show ‖v‖ = ‖torusThickInvV y‖ from congrArg norm hv', hy.2.2.1]
        let z := torusThickMap (torusThickInvTheta y) (torusThickInvPhi y) v
        have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (by linarith)
        have hi := ft03c2_torusThickInv_leftInverse hθn hφn (by linarith)
        refine ⟨z, ?_⟩
        dsimp [H]; rw [if_pos hdom, hi.1, hi.2.1, hi.2.2, hv']; exact torusThickMap_rightInverse hy.1
      · exact ⟨y, hH_id y hy⟩
  have hH_fd (z : Euc4) : Bijective (fderiv ℝ H z) := by
    by_cases hzk : z ∈ K_T2
    · have hzv : z ∈ U_v :=
        ⟨⟨hzk.1, show ε_r / 8 < ‖torusThickInvV z‖ by linarith [hzk.2.1]⟩,
         show ‖torusThickInvV z‖ < 7 / 4 by linarith [hzk.2.2.1]⟩
      have ⟨hθc, hφc, hvc⟩ := ft03c2_contDiffOn_torusThickInv
      have hinj : Injective (fderiv ℝ H z) := fun a b hab => by
        let dz : Euc4 := a - b
        have hdz0 : fderiv ℝ H z dz = 0 := by simp [dz, map_sub, hab]
        let γ : ℝ → Euc4 := fun t => z + t • dz
        have hγ0 : γ 0 = z := by simp [γ]
        have hγ_d : HasDerivAt γ dz 0 := by simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dz).const_add z
        have hHγ0 : HasDerivAt (fun t => H (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq (hH_cd.differentiable (by simp) z).hasFDerivAt hγ_d hγ0
          rwa [hdz0] at hc
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U_v :=
          hγ_d.continuousAt.preimage_mem_nhds (hUv_o.mem_nhds (hγ0.symm ▸ hzv))
        have hHz_d : H z ∈ torusThickOpenDom := (hH_in_KT2 hzk).1
        have hθ_d0 : HasDerivAt (fun t => torusThickInvTheta (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hθc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.1.symm)
        have hφ_d0 : HasDerivAt (fun t => torusThickInvPhi (γ t)) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hφc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.1.symm)
        have hrc_d0 : HasDerivAt (fun t => ft03c2_rc2D ψ
            (χang (torusThickInvTheta (γ t)) (torusThickInvPhi (γ t)) (torusThickInvV (γ t)))
            (torusThickInvV (γ t))) 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hHz_d)).differentiableAt (by simp)).hasFDerivAt
            hHγ0 (congrArg H hγ0)
          rw [map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (hH_coords ht.1.1 (by have : ‖torusThickInvV (γ t)‖ < 7 / 4 := ht.2; linarith)).2.2.2.symm)
        let dv : Euc2 := fderiv ℝ torusThickInvV z dz
        have hdv_def : HasDerivAt (fun t => torusThickInvV (γ t)) dv 0 :=
          ft03c2_comp_hasDerivAt_eq
            ((hvc.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hzk.1)).differentiableAt (by simp)).hasFDerivAt
            hγ_d hγ0
        let p0 : (Euc2 × Euc2) × Euc2 := ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z)
        let G3 : (Euc2 × Euc2) × Euc2 → Euc2 := fun p => ft03c2_rc2D ψ (χang p.1.1 p.1.2 p.2) p.2
        have hG3_cd : ContDiffAt ℝ ∞ G3 p0 := by
          have ⟨hθn, hφn⟩ := ft03c2_torusThickInv_norm hzk.1
          have hvne : torusThickInvV z ≠ 0 := norm_pos_iff.mp (by linarith [hzk.2.1])
          have hvn : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖) p0 :=
            (contDiffAt_norm ℝ (n := ∞) hvne).comp p0 contDiffAt_snd
          have hom : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => ‖p.2‖⁻¹ • p.2) p0 :=
            (hvn.inv (norm_ne_zero_iff.mpr hvne)).smul contDiffAt_snd
          have homn : ‖‖torusThickInvV z‖⁻¹ • torusThickInvV z‖ = 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
          let fsq : Euc2 → ℝ := fun u => (u 0) ^ 2 + (u 1) ^ 2
          have hfsq : ContDiff ℝ ∞ fsq :=
            ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
              ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
          have hcs : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) p0 := by
            have heq : (fun p : (Euc2 × Euc2) × Euc2 => χs p.1.1 p.1.2) = fun p =>
                Real.smoothTransition ((fsq (p.1.1 - torusBaseE0) + fsq (p.1.2 - torusBaseE0) - (1 / 16 + δ_seam)) / δ_seam) := by
              funext p; simp [χs, fsq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            rw [heq]
            exact Real.smoothTransition.contDiff.contDiffAt.comp p0
              ((((hfsq.contDiffAt.comp p0 ((contDiffAt_fst.comp p0 contDiffAt_fst).sub contDiffAt_const)).add
                (hfsq.contDiffAt.comp p0 ((contDiffAt_snd.comp p0 contDiffAt_fst).sub contDiffAt_const))).sub
                  contDiffAt_const).div_const δ_seam)
          have hcA := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hφn (by rwa [norm_neg])).comp p0
            ((contDiffAt_snd.comp p0 contDiffAt_fst).prodMk hom.neg)
          have hcB := (ft03c2_contDiffAt_coneCutoff hclo hch hchi hθn homn).comp p0
            ((contDiffAt_fst.comp p0 contDiffAt_fst).prodMk hom)
          have hχa : ContDiffAt ℝ ∞ (fun p : (Euc2 × Euc2) × Euc2 => χang p.1.1 p.1.2 p.2) p0 :=
            ((hcs.mul hcA).mul hcB).congr_of_eventuallyEq
              (Filter.eventually_of_mem ((isOpen_ne.preimage continuous_snd).mem_nhds hvne) fun p hp => by
                dsimp [χang]; rw [if_neg hp])
          exact (ft03c2_contDiff_rc2D (by positivity) hψ_cd hψ_lo).contDiffAt.comp p0 (hχa.prodMk contDiffAt_snd)
        have hG3_d := (hG3_cd.differentiableAt (by simp)).hasFDerivAt
        have hc1 := ft03c2_comp_hasDerivAt_eq hG3_d ((hθ_d0.prodMk hφ_d0).prodMk hdv_def)
          (by simp [p0, hγ0])
        have hval : fderiv ℝ G3 p0 ((0, 0), dv) = 0 := hc1.unique hrc_d0
        have hlin : HasDerivAt (fun t : ℝ => ((torusThickInvTheta z, torusThickInvPhi z), torusThickInvV z + t • dv))
            ((0, 0), dv) 0 :=
          ((hasDerivAt_const (0 : ℝ) _).prodMk (hasDerivAt_const (0 : ℝ) _)).prodMk
            (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dv).const_add (torusThickInvV z))
        have hrc_d1 : HasDerivAt (fun t : ℝ => ft03c2_rc2D ψ
            (χang (torusThickInvTheta z) (torusThickInvPhi z) (torusThickInvV z + t • dv))
            (torusThickInvV z + t • dv)) 0 (0 : ℝ) := by
          have hc2 := ft03c2_comp_hasDerivAt_eq hG3_d hlin (by simp [p0])
          rw [hval] at hc2; exact hc2
        have hdv0 : dv = 0 :=
          ft03c2_rc2D_radInv_deriv_inj hc0 (by positivity) hψ_deriv hη_ge hψ_sm hψ0 hψ_lo
            (hχ_bnd _ _) (hχ_rad _ _) hrc_d1
        have hv_d0 : HasDerivAt (fun t => torusThickInvV (γ t)) 0 0 := hdv0 ▸ hdv_def
        have hγ_d0 : HasDerivAt γ 0 0 := by
          have hc := ft03c2_comp_hasDerivAt_eq
            (ft03c2_contDiff_torusThickMap.differentiable (by simp) _).hasFDerivAt
            ((hθ_d0.prodMk hφ_d0).prodMk hv_d0) rfl
          rw [show ((0, 0), 0) = (0 : (Euc2 × Euc2) × Euc2) from rfl, map_zero] at hc
          exact hc.congr_of_eventuallyEq (hev.mono fun t ht => (torusThickMap_rightInverse ht.1.1).symm)
        exact sub_eq_zero.mp (hγ_d.unique hγ_d0)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    · have hev : H =ᶠ[𝓝 z] id :=
        Filter.eventually_of_mem (hKT2_cpt.isClosed.isOpen_compl.mem_nhds hzk) hH_id
      rw [hev.fderiv_eq, fderiv_id]; exact bijective_id
  obtain ⟨Φ_c, hΦc_eq, _, _, hΦci_out, _⟩ :=
    p1bStep3_lift_openEmb_diffeo hW_o hKT2_cpt hK_sub_W hFW_o hF_cd hinv_cd hleft hright
      hH_cd hH_bij (fun z _ => hH_fd z) hH_id
  refine ⟨Φ_c.symm, hΦci_out, ?_⟩
  intro y θ φ v hθn hφn hv1 hzW hds hnA hnB hΦy
  let z := torusThickMap θ φ v
  have hdom := ft03c2_torusThickMap_mem_openDom hθn hφn (show ‖v‖ < 2 by linarith)
  have hi := ft03c2_torusThickInv_leftInverse hθn hφn (show ‖v‖ < 2 by linarith)
  by_cases hv_sm : ‖v‖ < ε_r
  · -- If `‖v‖ ≤ ε_r / 4`, `z ∉ K_T2`; if `ε_r / 4 < ‖v‖ < ε_r`, `z ∈ K_T2` and `H z` has `‖v₀‖ = ψ ‖v‖ ≤ ψ 1 < ε_r`!
    by_cases hzk : z ∈ K_T2
    · have hy : y = F (H z) := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzk)] at this; exact this
      have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
      have hvne : v ≠ 0 := norm_pos_iff.mp (by
        have h1 : ε_r / 4 ≤ ‖torusThickInvV z‖ := hzk.2.1; rw [hi.2.2] at h1; linarith)
      have hχ1 : χang θ φ v = 1 := by
        dsimp [χang]; rw [if_neg hvne]
        have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
        have h2 : ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnA ⟨ha, by
            simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
            have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
            exact (mul_pos_iff_of_pos_left (inv_pos.mpr hvp)).mp (by linarith), hc'⟩
        have h3 : ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v) = 1 :=
          ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnB ⟨ha, by
            simp only [PiLp.smul_apply, smul_eq_mul] at hb
            have hvp : 0 < ‖v‖ := norm_pos_iff.mpr hvne
            nlinarith [inv_pos.mpr hvp], hc'⟩
        rw [h1, h2, h3]; ring
      refine ⟨torusThickInvV (H z), ?_, ?_⟩
      · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
        linarith [hψ_sm.monotone hv1]
      · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])
    · have hy : y = F z := by
        have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z hzW, hH_id z hzk] at this; exact this
      exact ⟨v, hv_sm, hy⟩
  · push Not at hv_sm
    have hzK : z ∈ K_T2 := by
      refine ⟨hdom, by rw [hi.2.2]; linarith, by rw [hi.2.2]; linarith,
        by rw [hi.1, hi.2.1]; linarith, ?_, ?_⟩
      · rw [hi.2.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnA ⟨h1, h2, h3.trans hch⟩
      · rw [hi.1, hi.2.2]; rintro ⟨h1, h2, h3⟩; exact hnB ⟨h1, h2, h3.trans hch⟩
    have hy : y = F (H z) := by
      have := congrArg Φ_c hΦy; rw [ft03c2_apply_symm Φ_c, hΦc_eq z (hK_sub_W hzK)] at this; exact this
    have hc := hH_coords hdom (by rw [hi.2.2]; linarith)
    have hvne : v ≠ 0 := norm_pos_iff.mp (by linarith)
    have hχ1 : χang θ φ v = 1 := by
      dsimp [χang]; rw [if_neg hvne]
      have h1 : χs θ φ = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ0).mpr (by linarith))
      have h2 : ft03c2_coneCutoff c_lo c_hi φ (-(‖v‖⁻¹ • v)) = 1 :=
        ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnA ⟨ha, by
          simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at hb
          exact (mul_pos_iff_of_pos_left (inv_pos.mpr (norm_pos_iff.mpr hvne))).mp (by linarith), hc'⟩
      have h3 : ft03c2_coneCutoff c_lo c_hi θ (‖v‖⁻¹ • v) = 1 :=
        ft03c2_coneCutoff_one hclo hch fun ⟨ha, hb, hc'⟩ => hnB ⟨ha, by
          simp only [PiLp.smul_apply, smul_eq_mul] at hb
          nlinarith [inv_pos.mpr (norm_pos_iff.mpr hvne)], hc'⟩
      rw [h1, h2, h3]; ring
    refine ⟨torusThickInvV (H z), ?_, ?_⟩
    · rw [hc.2.2.2, hi.1, hi.2.1, hi.2.2, hχ1, ft03c2_rc2D_norm hψ_sm hψ0 ⟨zero_le_one, le_rfl⟩]
      linarith [hψ_sm.monotone hv1]
    · rw [hy]; congr 1; exact (torusThickMap_rightInverse hc.1).symm.trans (by rw [hc.2.1, hc.2.2.1, hi.1, hi.2.1])

end ClosedFormRadialExpel

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_lift_openEmb_diffeo
#print axioms Poincare4DModern.Core.p1bStep3_exists_radialContract1D
#print axioms Poincare4DModern.Core.p1bStep3_exists_radialExpel_euc4
#print axioms Poincare4DModern.Core.p1bStep3_exists_torus_coneExpel_A
#print axioms Poincare4DModern.Core.p1bStep3_exists_torus_coneExpel_B
#print axioms Poincare4DModern.Core.p1bStep3_exists_torus_radialExpel
