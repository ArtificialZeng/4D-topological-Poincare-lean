import ActualBoundaryPsiChainA

/-!
# E2.10d: the torus chain, second half — conjugating shears, twist profile, circle chart

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation, orientation of `s = false`.

The data (`TwData`):
* a vertical shear profile `G` of net turn `1`, constant `= b` on the corner column `|X| ≤ 1/40`;
* a horizontal twist profile `h` of net turn `1`, with `h y = stair (y + b)` on the rows `|y + b| ≤ 1/40`. Those rows
  are where `vShear G` puts the corner disk.

The chart data (`TwChart`):
* a circle chart `e = toCircle ∘ circMap P₀`, with `u ↦ u + P₀ u` strictly increasing;
* a twist angle `a`, with `a y = toCircle (h y)`.

The steps, each an isotopy rel the corner disk:

    T_b^{-1} T_a T_b = vShear stair ∘ T_a ∘ vShear (−stair)
      ≃ vShear (G − b) ∘ T_a ∘ vShear (−(G − b))         -- conjugating shears (chainB1)
      = vShear G ∘ hShear (stair (· + b)) ∘ vShear (−G)
      ≃ vShear G ∘ hShear h ∘ vShear (−G)                -- twist profiles (chainB2)
      ≃ W ∘ twTorA e a ∘ W⁻¹                             -- circle charts (chainB3)

**`chainB`**: the composite. **`chain`**: with `chainA`, the whole torus chain.

Not claimed: the identification of the data with `Σ'_tor ∘ ρ` and `A τ_a A⁻¹`, the mirror for `s = true`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology Complex
open TorusCore (π Tor torSurf TorIso)

/-! ### The circle-chart twist with a general angle -/

/-- The circle-chart twist `(u, v) ↦ (e⁻¹ (a v · e u), v)`. -/
def twTorA (e : AddCircle (1 : ℝ) ≃ₜ Circle) (a : AddCircle (1 : ℝ) → Circle) (ha : Continuous a) : Tor ≃ₜ Tor where
  toFun p := (e.symm (a p.2 * e p.1), p.2)
  invFun p := (e.symm ((a p.2)⁻¹ * e p.1), p.2)
  left_inv p := by
    simp only [Homeomorph.apply_symm_apply, ← mul_assoc, inv_mul_cancel, one_mul, Homeomorph.symm_apply_apply]
  right_inv p := by
    simp only [Homeomorph.apply_symm_apply, ← mul_assoc, mul_inv_cancel, one_mul, Homeomorph.symm_apply_apply]
  continuous_toFun := (e.symm.continuous.comp ((ha.comp continuous_snd).mul
    (e.continuous.comp continuous_fst))).prodMk continuous_snd
  continuous_invFun := (e.symm.continuous.comp ((ha.comp continuous_snd).inv.mul
    (e.continuous.comp continuous_fst))).prodMk continuous_snd

theorem twTor_eq_twTorA (s : Bool) (e : AddCircle (1 : ℝ) ≃ₜ Circle) :
    twTor s e = twTorA e (ahat s) (continuous_ahat s) := Homeomorph.ext fun _ => rfl

/-! ### The data -/

/-- The shear and twist profiles of the second half. -/
structure TwData where
  b : ℝ
  G : ℝ → ℝ
  cG : Continuous G
  pG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ)
  zG : ∀ x, |x| ≤ 1 / 40 → G x = b
  h : ℝ → ℝ
  ch : Continuous h
  ph : ∀ y, h (y + 1) = h y + 1
  zh : ∀ y, |y + b| ≤ 1 / 40 → h y = TorusCore.stair (1 / 8) (y + b)

theorem stair_add_one (y : ℝ) : TorusCore.stair (1 / 8) (y + 1) = TorusCore.stair (1 / 8) y + 1 := by
  have := TorusCore.stair_add_int (1 / 8) y 1; push_cast at this; exact this

theorem compat_hShear {g : ℝ → ℝ} (hg : ∀ y, g (y + 1) = g y + 1) : TorusCore.Compat (TorusCore.hShear g) :=
  fun z m n => ⟨m + n, n, TorusCore.hShear_add_lat (fun y k => shift_int hg y k) z m n⟩

theorem compat_hShear_neg {g : ℝ → ℝ} (hg : ∀ y, g (y + 1) = g y + 1) :
    TorusCore.Compat (TorusCore.hShear (fun y => -g y)) := by
  intro z m n
  refine ⟨m - n, n, ?_⟩
  unfold TorusCore.hShear
  have h : (z + ((m : ℂ) + n * I)).im = z.im + n := by simp
  rw [h]
  show z + ((m : ℂ) + n * I) + ((-g (z.im + n) : ℝ) : ℂ) = z + ((-g z.im : ℝ) : ℂ) + (((m - n : ℤ) : ℂ) + n * I)
  rw [shift_int hg]; push_cast; ring

theorem compat_vShear1 {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ)) :
    TorusCore.Compat (TorusCore.vShear G) := TorusCore.compat_vShear hG

theorem compat_vShear1neg {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ)) :
    TorusCore.Compat (TorusCore.vShear (fun x => -G x)) :=
  TorusCore.compat_vShear (k := -1) (fun x => by rw [hG]; push_cast; ring)

/-- `vShear G ∘ T ∘ vShear (−G)`. -/
def conjV (G : ℝ → ℝ) (T : ℂ → ℂ) (z : ℂ) : ℂ := TorusCore.vShear G (T (TorusCore.vShear (fun x => -G x) z))

theorem compat_conjV {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ)) {T : ℂ → ℂ}
    (hT : TorusCore.Compat T) : TorusCore.Compat (conjV G T) := by
  have h := TorusCore.Compat.comp' (TorusCore.Compat.comp' (compat_vShear1neg hG) hT) (compat_vShear1 hG)
  exact h

theorem conjV_inv (G : ℝ → ℝ) (g : ℝ → ℝ) (z : ℂ) :
    conjV G (TorusCore.hShear (fun y => -g y)) (conjV G (TorusCore.hShear g) z) = z := by
  unfold conjV
  rw [TorusCore.vShear_neg, TorusCore.hShear_neg, TorusCore.neg_vShear]

theorem conjV_inv' (G : ℝ → ℝ) (g : ℝ → ℝ) (z : ℂ) :
    conjV G (TorusCore.hShear g) (conjV G (TorusCore.hShear (fun y => -g y)) z) = z := by
  unfold conjV
  rw [TorusCore.vShear_neg, TorusCore.neg_hShear, TorusCore.neg_vShear]

theorem conjV_bijective {G : ℝ → ℝ} (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ)) {g : ℝ → ℝ}
    (hg : ∀ y, g (y + 1) = g y + 1) : Function.Bijective (TorusCore.descend (conjV G (TorusCore.hShear g))) :=
  descend_bijective (compat_conjV hG (compat_hShear hg))
    (compat_conjV hG (compat_hShear_neg hg))
    (conjV_inv G g) (conjV_inv' G g)

theorem conjV_eq (G g : ℝ → ℝ) (z : ℂ) : conjV G (TorusCore.hShear g) z =
    ((z.re + g (z.im - G z.re) : ℝ) : ℂ) +
      ((z.im - G z.re + G (z.re + g (z.im - G z.re)) : ℝ) : ℂ) * I := by
  unfold conjV TorusCore.vShear TorusCore.hShear
  apply Complex.ext <;> simp [sub_eq_add_neg]

theorem conjV_fix {G g : ℝ → ℝ} {c : ℝ} (hG : ∀ x, |x| ≤ 1 / 40 → G x = c)
    (hg : ∀ y, |y + c| ≤ 1 / 40 → g y = 0) {v : ℂ} (hv : ‖v‖ ≤ 1 / 40) :
    conjV G (TorusCore.hShear g) v = v := by
  have hre : |v.re| ≤ 1 / 40 := (Complex.abs_re_le_norm v).trans hv
  have him : |v.im| ≤ 1 / 40 := (Complex.abs_im_le_norm v).trans hv
  rw [conjV_eq, hG _ hre, hg _ (by rw [sub_add_cancel]; exact him), add_zero, hG _ hre]
  apply Complex.ext <;> simp


theorem continuous_conjV_family {T : Type*} [TopologicalSpace T] {Gf gf : T → ℝ → ℝ}
    (hG : Continuous (fun q : T × ℝ => Gf q.1 q.2)) (hg : Continuous (fun q : T × ℝ => gf q.1 q.2)) :
    Continuous (fun q : T × ℂ => conjV (Gf q.1) (TorusCore.hShear (gf q.1)) q.2) := by
  have e : (fun q : T × ℂ => conjV (Gf q.1) (TorusCore.hShear (gf q.1)) q.2) = fun q =>
      ((q.2.re + gf q.1 (q.2.im - Gf q.1 q.2.re) : ℝ) : ℂ) +
        ((q.2.im - Gf q.1 q.2.re + Gf q.1 (q.2.re + gf q.1 (q.2.im - Gf q.1 q.2.re)) : ℝ) : ℂ) * I :=
    funext fun q => conjV_eq _ _ _
  rw [e]
  have hre : Continuous (fun q : T × ℂ => q.2.re) := Complex.continuous_re.comp continuous_snd
  have him : Continuous (fun q : T × ℂ => q.2.im) := Complex.continuous_im.comp continuous_snd
  have hA : Continuous (fun q : T × ℂ => q.2.im - Gf q.1 q.2.re) := him.sub (hG.comp (continuous_fst.prodMk hre))
  have hB : Continuous (fun q : T × ℂ => q.2.re + gf q.1 (q.2.im - Gf q.1 q.2.re)) :=
    hre.add (hg.comp (continuous_fst.prodMk hA))
  have hC : Continuous (fun q : T × ℂ => q.2.im - Gf q.1 q.2.re + Gf q.1 (q.2.re + gf q.1 (q.2.im - Gf q.1 q.2.re))) :=
    hA.add (hG.comp (continuous_fst.prodMk hB))
  exact (Complex.continuous_ofReal.comp hB).add ((Complex.continuous_ofReal.comp hC).mul continuous_const)

theorem continuous_conjV {G g : ℝ → ℝ} (hG : Continuous G) (hg : Continuous g) :
    Continuous (conjV G (TorusCore.hShear g)) := by
  have h := continuous_conjV_family (T := Unit) (Gf := fun _ => G) (gf := fun _ => g)
    (hG.comp continuous_snd) (hg.comp continuous_snd)
  have h2 := h.comp (continuous_const.prodMk continuous_id : Continuous fun z : ℂ => ((), z))
  exact h2

/-- The descended conjugated twist as a homeomorphism of the torus. -/
def cvH (G g : ℝ → ℝ) (hGc : Continuous G) (hgc : Continuous g) (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ))
    (hg : ∀ y, g (y + 1) = g y + 1) : Tor ≃ₜ Tor :=
  torHomeo (TorusCore.descend (conjV G (TorusCore.hShear g)))
    (TorusCore.continuous_descend (compat_conjV hG (compat_hShear hg)) (continuous_conjV hGc hgc))
    (conjV_bijective hG hg)

theorem cvH_π {G g : ℝ → ℝ} (hGc : Continuous G) (hgc : Continuous g) (hG : ∀ x, G (x + 1) = G x + ((1 : ℤ) : ℝ))
    (hg : ∀ y, g (y + 1) = g y + 1) (z : ℂ) :
    cvH G g hGc hgc hG hg (π z) = π (conjV G (TorusCore.hShear g) z) :=
  TorusCore.descend_π (compat_conjV hG (compat_hShear hg)) z

/-! ### Step 5: the conjugating shears -/

/-- The interpolated conjugating shear. -/
def Gp (D : TwData) (t : unitInterval) (x : ℝ) : ℝ :=
  (1 - (t : ℝ)) * TorusCore.stair (1 / 8) x + (t : ℝ) * (D.G x - D.b)

theorem Gp_add_one (D : TwData) (t : unitInterval) (x : ℝ) : Gp D t (x + 1) = Gp D t x + ((1 : ℤ) : ℝ) := by
  unfold Gp; rw [stair_add_one, D.pG]; push_cast; ring

theorem Gp_zero (D : TwData) (t : unitInterval) (x : ℝ) (hx : |x| ≤ 1 / 40) : Gp D t x = 0 := by
  unfold Gp; rw [stair_zero_near (by linarith), D.zG x hx]; ring

theorem continuous_Gp (D : TwData) : Continuous (fun q : unitInterval × ℝ => Gp D q.1 q.2) := by
  unfold Gp
  have ht : Continuous (fun q : unitInterval × ℝ => ((q.1 : ℝ))) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).mul ((TorusCore.continuous_stair bδ bδ2).comp continuous_snd)).add
    (ht.mul ((D.cG.comp continuous_snd).sub continuous_const))

theorem cGb (D : TwData) : Continuous (fun x => D.G x - D.b) := D.cG.sub continuous_const
theorem pGb (D : TwData) (x : ℝ) : D.G (x + 1) - D.b = (D.G x - D.b) + ((1 : ℤ) : ℝ) := by rw [D.pG]; ring

/-- **Step 5**: `T_b^{-1} T_a T_b ≃ vShear (G − b) ∘ T_a ∘ vShear (−(G − b))`. -/
theorem chainB1 (D : TwData) :
    IsoRel ((braidT.H 2).trans (colHom colB2))
      (cvH (fun x => D.G x - D.b) (TorusCore.stair (1 / 8)) (cGb D) (TorusCore.continuous_stair bδ bδ2)
        (pGb D) stair_add_one) := by
  refine IsoRel.ofFam (fun t x => TorusCore.descend (conjV (Gp D t) (TorusCore.hShear (TorusCore.stair (1 / 8)))) x)
    ?_ ?_ ?_ ?_ ?_
  · exact continuous_descend_family' (fun t => compat_conjV (Gp_add_one D t) (compat_hShear stair_add_one))
      (continuous_conjV_family (gf := fun _ => TorusCore.stair (1 / 8)) (continuous_Gp D)
        ((TorusCore.continuous_stair bδ bδ2).comp continuous_snd))
  · exact fun t => conjV_bijective (Gp_add_one D t) stair_add_one
  · rintro t x ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    show TorusCore.descend _ (π v) = π v
    rw [TorusCore.descend_π (compat_conjV (Gp_add_one D t) (compat_hShear stair_add_one))]
    rw [conjV_fix (c := 0) (Gp_zero D t) (fun y hy => stair_zero_near (by rw [add_zero] at hy; linarith)) hv]
  · intro x
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    rw [braid2_col, TorusCore.descend_π (compat_conjV (Gp_add_one D 0) (compat_hShear stair_add_one))]
    congr 1
    unfold conjV conjTb
    have : Gp D 0 = TorusCore.stair (1 / 8) := funext fun x => by unfold Gp; simp
    rw [this]
  · intro x
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    rw [cvH_π, TorusCore.descend_π (compat_conjV (Gp_add_one D 1) (compat_hShear stair_add_one))]
    congr 1
    have : Gp D 1 = fun x => D.G x - D.b := funext fun x => by unfold Gp; simp
    rw [this]

/-! ### Step 6: the twist profiles -/

/-- The interpolated twist profile. -/
def hp (D : TwData) (t : unitInterval) (y : ℝ) : ℝ :=
  (1 - (t : ℝ)) * TorusCore.stair (1 / 8) (y + D.b) + (t : ℝ) * D.h y

theorem hp_add_one (D : TwData) (t : unitInterval) (y : ℝ) : hp D t (y + 1) = hp D t y + 1 := by
  unfold hp; rw [show y + 1 + D.b = (y + D.b) + 1 by ring, stair_add_one, D.ph]; ring

theorem hp_zero (D : TwData) (t : unitInterval) (y : ℝ) (hy : |y + D.b| ≤ 1 / 40) : hp D t y = 0 := by
  unfold hp; rw [D.zh y hy, stair_zero_near (by linarith)]; ring

theorem continuous_hp (D : TwData) : Continuous (fun q : unitInterval × ℝ => hp D q.1 q.2) := by
  unfold hp
  have ht : Continuous (fun q : unitInterval × ℝ => ((q.1 : ℝ))) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).mul ((TorusCore.continuous_stair bδ bδ2).comp
    (continuous_snd.add continuous_const))).add (ht.mul (D.ch.comp continuous_snd))

theorem conjV_shift (D : TwData) (z : ℂ) :
    conjV D.G (TorusCore.hShear (fun y => TorusCore.stair (1 / 8) (y + D.b))) z =
      conjV (fun x => D.G x - D.b) (TorusCore.hShear (TorusCore.stair (1 / 8))) z := by
  rw [conjV_eq, conjV_eq]
  apply Complex.ext <;> simp <;> ring_nf

/-- **Step 6**: the twist profiles `stair (· + b) ≃ h`, conjugated by `vShear G`. -/
theorem chainB2 (D : TwData) :
    IsoRel (cvH (fun x => D.G x - D.b) (TorusCore.stair (1 / 8)) (cGb D) (TorusCore.continuous_stair bδ bδ2)
        (pGb D) stair_add_one) (cvH D.G D.h D.cG D.ch D.pG D.ph) := by
  refine IsoRel.ofFam (fun t x => TorusCore.descend (conjV D.G (TorusCore.hShear (hp D t))) x) ?_ ?_ ?_ ?_ ?_
  · exact continuous_descend_family' (fun t => compat_conjV D.pG (compat_hShear (hp_add_one D t)))
      (continuous_conjV_family (Gf := fun _ => D.G) (D.cG.comp continuous_snd) (continuous_hp D))
  · exact fun t => conjV_bijective D.pG (hp_add_one D t)
  · rintro t x ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    show TorusCore.descend _ (π v) = π v
    rw [TorusCore.descend_π (compat_conjV D.pG (compat_hShear (hp_add_one D t))),
      conjV_fix (c := D.b) D.zG (hp_zero D t) hv]
  · intro x
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    rw [cvH_π, TorusCore.descend_π (compat_conjV D.pG (compat_hShear (hp_add_one D 0)))]
    congr 1
    have : hp D 0 = fun y => TorusCore.stair (1 / 8) (y + D.b) := funext fun y => by unfold hp; simp
    rw [this, conjV_shift]
  · intro x
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    rw [cvH_π, TorusCore.descend_π (compat_conjV D.pG (compat_hShear (hp_add_one D 1)))]
    congr 1
    have : hp D 1 = D.h := funext fun y => by unfold hp; simp
    rw [this]


/-! ### Step 7: the circle charts -/

/-- The circle chart of the twist and its angle, lifted to the standard chart. -/
structure TwChart (D : TwData) where
  P₀ : AddCircle (1 : ℝ) → ℝ
  cP : Continuous P₀
  mP : StrictMono (fun u : ℝ => u + P₀ u)
  e : AddCircle (1 : ℝ) ≃ₜ Circle
  he : ∀ x, e x = AddCircle.toCircle (circMap P₀ x)
  a : AddCircle (1 : ℝ) → Circle
  ca : Continuous a
  ha : ∀ y : ℝ, a y = AddCircle.toCircle ((D.h y : ℝ) : AddCircle (1 : ℝ))

variable {D : TwData} (C : TwChart D)

/-- The interpolated circle maps `ψ_t = circMap ((1 − t) P₀)`. -/
def ψt (t : unitInterval) : AddCircle (1 : ℝ) → AddCircle (1 : ℝ) := circMap (fun x => (1 - (t : ℝ)) * C.P₀ x)

theorem ψt_bijective (t : unitInterval) : Function.Bijective (ψt C t) := by
  refine circMap_bijective (continuous_const.mul C.cP) ?_
  intro u v huv
  have h1 := C.mP huv
  have ht0 := t.2.1
  have ht1 := t.2.2
  simp only at h1 ⊢
  have hA := mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr h1).le
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; linarith
  · have hB := mul_pos h (sub_pos.mpr huv)
    nlinarith

theorem continuous_ψt : Continuous (fun q : unitInterval × AddCircle (1 : ℝ) => ψt C q.1 q.2) := by
  unfold ψt circMap
  have ht : Continuous (fun q : unitInterval × AddCircle (1 : ℝ) => ((q.1 : ℝ))) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_snd.add ((AddCircle.continuous_mk' 1).comp ((continuous_const.sub ht).mul (C.cP.comp continuous_snd)))

/-- The angle of the twist in the standard chart. -/
def αC (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm (C.a x)

theorem continuous_αC : Continuous (αC C) := (AddCircle.homeomorphCircle _).symm.continuous.comp C.ca

theorem αC_coe (y : ℝ) : αC C (y : AddCircle (1 : ℝ)) = ((D.h y : ℝ) : AddCircle (1 : ℝ)) := by
  unfold αC
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, C.ha]

theorem toCircle_αC (x : AddCircle (1 : ℝ)) : AddCircle.toCircle (αC C x) = C.a x := by
  unfold αC
  rw [← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0), Homeomorph.apply_symm_apply]

/-- **Step 7**: the chart interpolation `W ∘ twTorA e a ∘ W⁻¹ ≃ vShear G ∘ hShear h ∘ vShear (−G)`. -/
theorem chainB3 (W' : Tor ≃ₜ Tor) (hW : ∀ z, W' (π z) = π (TorusCore.vShear D.G z)) :
    IsoRel ((W'.symm.trans (twTorA C.e C.a C.ca)).trans W') (cvH D.G D.h D.cG D.ch D.pG D.ph) := by
  obtain ⟨Gi, hGc, hGF, hFG⟩ := exists_inv_family (ψt C) (continuous_ψt C) (ψt_bijective C)
  have hWs : ∀ z, W'.symm (π z) = π (TorusCore.vShear (fun x => -D.G x) z) := by
    intro z; rw [Homeomorph.symm_apply_eq, hW, TorusCore.neg_vShear]
  let K : unitInterval → Tor → Tor := fun t p => (Gi t (ψt C t p.1 + αC C p.2), p.2)
  have hKc : Continuous (fun q : unitInterval × Tor => K q.1 q.2) := by
    have h1 : Continuous (fun q : unitInterval × Tor => ψt C q.1 q.2.1 + αC C q.2.2) :=
      ((continuous_ψt C).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
        ((continuous_αC C).comp (continuous_snd.comp continuous_snd))
    exact (hGc.comp (continuous_fst.prodMk h1)).prodMk (continuous_snd.comp continuous_snd)
  have hKb : ∀ t, Function.Bijective (K t) := by
    intro t
    constructor
    · rintro ⟨u, v⟩ ⟨u', v'⟩ h
      simp only [K, Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 := congrArg (ψt C t) h1
      rw [hFG, hFG, add_left_inj] at h2
      rw [(ψt_bijective C t).1 h2]
    · rintro ⟨u, v⟩
      refine ⟨(Gi t (ψt C t u - αC C v), v), ?_⟩
      simp only [K, hFG, sub_add_cancel, hGF]
  refine IsoRel.ofFam (fun t p => W' (K t (W'.symm p))) ?_ ?_ ?_ ?_ ?_
  · exact W'.continuous.comp (hKc.comp (continuous_fst.prodMk (W'.symm.continuous.comp continuous_snd)))
  · exact fun t => W'.bijective.comp ((hKb t).comp W'.symm.bijective)
  · rintro t x ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    have hre : |v.re| ≤ 1 / 40 := (Complex.abs_re_le_norm v).trans hv
    have him : |v.im| ≤ 1 / 40 := (Complex.abs_im_le_norm v).trans hv
    show W' (K t (W'.symm (π v))) = π v
    have hw : TorusCore.vShear (fun x => -D.G x) v = ⟨v.re, v.im - D.b⟩ := by
      unfold TorusCore.vShear; apply Complex.ext <;> simp [D.zG _ hre, sub_eq_add_neg]
    have hK : K t (π ⟨v.re, v.im - D.b⟩) = π ⟨v.re, v.im - D.b⟩ := by
      simp only [K, TorusCore.π_apply]
      rw [αC_coe, D.zh _ (by rw [sub_add_cancel]; exact him), sub_add_cancel, stair_zero_near (by linarith),
        AddCircle.coe_zero, add_zero, hGF]
    rw [hWs, hw, hK, hW]
    congr 1
    unfold TorusCore.vShear; apply Complex.ext <;> simp [D.zG _ hre]
  · intro p
    show W' (K 0 (W'.symm p)) = W' (twTorA C.e C.a C.ca (W'.symm p))
    congr 1
    obtain ⟨u, v⟩ := W'.symm p
    show (Gi 0 (ψt C 0 u + αC C v), v) = (C.e.symm (C.a v * C.e u), v)
    congr 1
    rw [eq_comm, Homeomorph.symm_apply_eq]
    have hψ : circMap C.P₀ = ψt C 0 := by
      unfold ψt; congr 1; funext x; simp
    simp only [C.he]
    rw [hψ, hFG, AddCircle.toCircle_add, toCircle_αC, mul_comm]
  · intro p
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective p
    show W' (K 1 (W'.symm (π z))) = cvH D.G D.h D.cG D.ch D.pG D.ph (π z)
    have hψ1 : ∀ x, ψt C 1 x = x := by
      intro x; unfold ψt circMap; simp
    have hG1 : ∀ x, Gi 1 x = x := by
      intro x; have := hGF 1 x; rwa [hψ1] at this
    rw [cvH_π, hWs]
    have hK : K 1 (π (TorusCore.vShear (fun x => -D.G x) z)) =
        π (TorusCore.hShear D.h (TorusCore.vShear (fun x => -D.G x) z)) := by
      simp only [K, TorusCore.π_apply, hψ1, hG1, αC_coe]
      unfold TorusCore.hShear
      simp
    rw [hK, hW]
    rfl

/-! ### The whole chain -/

/-- **The second half of the torus chain.** -/
theorem chainB (W' : Tor ≃ₜ Tor) (hW : ∀ z, W' (π z) = π (TorusCore.vShear D.G z)) :
    IsoRel ((braidT.H 2).trans (colHom colB2)) ((W'.symm.trans (twTorA C.e C.a C.ca)).trans W') :=
  (chainB1 D).trans ((chainB2 D).trans (chainB3 C W' hW).symm)

/-- **The torus chain** (orientation of `s = false`):
`colTor φ g ∘ (−I · spiral β) ≃ W ∘ twTorA e a ∘ W⁻¹` rel the corner disk. -/
theorem chain (Dc : ColData) (P : SpData) (W' : Tor ≃ₜ Tor) (hW : ∀ z, W' (π z) = π (TorusCore.vShear D.G z)) :
    IsoRel ((spH P).trans (colHom Dc)) ((W'.symm.trans (twTorA C.e C.a C.ca)).trans W') :=
  (chainA Dc P).trans (chainB C W' hW)

end Poincare4D.ActualBoundaryPsi
