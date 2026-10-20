import ActualBoundaryPsiIsoTools

/-!
# E2.10c: the torus chain, first half — spiral profile, braid relation, column family

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation, in the orientation of `s = false`. Braid
parameters: `δ = 1/8`, `ε = 1/40`, `R = 1/10`, so the braid isotopy fixes the closed corner disk.

The data are:
* a column map `(φ, g)` with net vertical turn `2`, trivial on the columns `|X| ≤ 1/8` (`ColData`);
* a corner spiral profile `β`, equal to `π/2` on `[0, 1/40]` and to `0` from `1/10` (`SpData`).

The chain, each step an isotopy rel the corner disk (`IsoRel.ofFam`), with `T_a = hShear stair`,
`T_b = vShear (-stair)`:

    colTor φ g ∘ (−I · spiral β)
      ≃ colTor φ g ∘ (−I · spiral (spiralAngle ε R 1))   -- spiral profiles (chainA1)
      = colTor φ g ∘ braid 1
      ≃ colTor φ g ∘ braid 0 = colTor φ g ∘ T_a T_b T_a   -- braid isotopy, reversed (chainA2)
      ≃ T_b^{-2} ∘ T_a T_b T_a                           -- column family (chainA3)
      ≃ T_b^{-2} ∘ T_b T_a T_b = T_b^{-1} T_a T_b       -- braid isotopy (chainA4)

**`chainA`**: the composite, `IsoRel (colTor φ g ∘ (−I · spiral β)) (T_b^{-1} T_a T_b)`.

Not claimed: the second half of the chain, the identification with `Σ'_tor ∘ ρ`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology Complex
open TorusCore (π Tor torSurf TorIso)

/-! ### Parameters and the braid isotopy on the torus -/

theorem bδ : (0 : ℝ) < 1 / 8 := by norm_num
theorem bδ2 : (1 / 8 : ℝ) < 1 / 2 := by norm_num
theorem bεR : (1 / 40 : ℝ) < 1 / 10 := by norm_num
theorem bR : (1 / 10 : ℝ) < 1 / 8 := by norm_num

/-- The torus braid isotopy with `δ = 1/8`, `ε = 1/40`, `R = 1/10`. -/
def braidT : TorIso := TorusCore.braidTor bδ bδ2 bεR bR

theorem braidT_π (t : ℝ) (z : ℂ) :
    (braidT.H t) (π z) = π ((TorusCore.braidIso bδ bδ2 bεR bR).H t z) := TorusCore.braidTor_π _ _ _ _ t z

theorem braidT_fix (t : ℝ) {x : Tor} (hx : x ∈ closedCorner) : braidT.H t x = x := by
  obtain ⟨v, hv, rfl⟩ := hx
  rw [mem_closedBall_zero_iff] at hv
  exact TorusCore.braidTor_fix_corner bδ bδ2 bεR bR (by norm_num) t hv

/-- `T_a = hShear stair`, `T_b = vShear (-stair)`. -/
abbrev Ta : ℂ → ℂ := TorusCore.hShear (TorusCore.stair (1 / 8))
abbrev Tb : ℂ → ℂ := TorusCore.vShear (fun x => -TorusCore.stair (1 / 8) x)

theorem braidT_zero (z : ℂ) : (braidT.H 0) (π z) = π (Ta (Tb (Ta z))) := by
  rw [braidT_π, TorusCore.braidIso_zero]

theorem braidT_one (z : ℂ) : (braidT.H 1) (π z) = π (-I * TorusCore.spiral (TorusCore.spiralAngle (1 / 40) (1 / 10) 1) z) := by
  rw [braidT_π, TorusCore.braidIso_one]

theorem braidT_two (z : ℂ) : (braidT.H 2) (π z) = π (Tb (Ta (Tb z))) := by
  rw [braidT_π, TorusCore.braidIso_two]

/-! ### Descended bijections -/

theorem descend_bijective {f g : ℂ → ℂ} (hf : TorusCore.Compat f) (hg : TorusCore.Compat g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ z, f (g z) = z) : Function.Bijective (TorusCore.descend f) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨TorusCore.descend g, fun p => ?_, fun p => ?_⟩
  · rw [TorusCore.descend_comp hf hg, show (g ∘ f) = id from funext hgf, TorusCore.descend_id]
  · rw [TorusCore.descend_comp hg hf, show (f ∘ g) = id from funext hfg, TorusCore.descend_id]

theorem compat_mul_negI : TorusCore.Compat (fun z : ℂ => -I * z) := by
  intro z m n
  refine ⟨n, -m, ?_⟩
  push_cast
  ring_nf
  rw [I_sq]; ring

theorem compat_mul_I : TorusCore.Compat (fun z : ℂ => I * z) := by
  intro z m n
  refine ⟨-n, m, ?_⟩
  push_cast
  ring_nf
  rw [I_sq]; ring

theorem TorusCore.Compat.comp' {f g : ℂ → ℂ} (hf : TorusCore.Compat f) (hg : TorusCore.Compat g) :
    TorusCore.Compat (fun z => g (f z)) := by
  intro z m n
  obtain ⟨m', n', h'⟩ := hf z m n
  obtain ⟨m'', n'', h''⟩ := hg (f z) m' n'
  exact ⟨m'', n'', by simp only [h', h'']⟩

/-! ### The data -/

/-- A column map with net vertical turn `2`, trivial near the corner column. -/
structure ColData where
  φ : ℝ → ℝ
  g : ℝ → ℝ
  cφ : Continuous φ
  mφ : StrictMono φ
  pφ : ∀ x, φ (x + 1) = φ x + 1
  zφ : ∀ x, |x| ≤ 1 / 8 → φ x = x
  cg : Continuous g
  pg : ∀ x, g (x + 1) = g x + ((2 : ℤ) : ℝ)
  zg : ∀ x, |x| ≤ 1 / 8 → g x = 0

/-- A corner spiral profile: `π/2` on the corner disk, `0` from radius `1/10`. -/
structure SpData where
  β : ℝ → ℝ
  cβ : Continuous β
  zβ : ∀ r, r ≤ 1 / 40 → β r = Real.pi / 2
  fβ : ∀ r, 1 / 10 ≤ r → β r = 0

theorem colTor_fix {φ g : ℝ → ℝ} {k : ℤ} (hφ : ∀ x, φ (x + 1) = φ x + 1) (hg : ∀ x, g (x + 1) = g x + k)
    (hφ0 : ∀ x, |x| ≤ 1 / 40 → φ x = x) (hg0 : ∀ x, |x| ≤ 1 / 40 → g x = 0) {v : ℂ} (hv : ‖v‖ ≤ 1 / 40) :
    colTor φ g (π v) = π v := by
  have hre : |v.re| ≤ 1 / 40 := (Complex.abs_re_le_norm v).trans hv
  rw [colTor_π hφ hg]
  congr 1
  apply Complex.ext
  · show φ v.re = v.re; exact hφ0 _ hre
  · show v.im + g v.re = v.im; rw [hg0 _ hre, add_zero]

theorem spiral_corner {β : ℝ → ℝ} {v : ℂ} (hv : ‖v‖ < 1 / 2) (hβ : β ‖v‖ = Real.pi / 2) :
    TorusCore.spiral β v = v * I := by
  have h := TorusCore.spiral_lat_add β 0 0 hv
  simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at h
  rw [h, hβ]
  unfold TorusCore.rot
  congr 1
  rw [Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; simp


/-! ### The homeomorphisms of the chain -/

theorem ColData.zφ' (D : ColData) (x : ℝ) (hx : |x| ≤ 1 / 40) : D.φ x = x := D.zφ x (by linarith)
theorem ColData.zg' (D : ColData) (x : ℝ) (hx : |x| ≤ 1 / 40) : D.g x = 0 := D.zg x (by linarith)

/-- The column homeomorphism of `D`. -/
def colHom (D : ColData) : Tor ≃ₜ Tor :=
  torHomeo (colTor D.φ D.g) (continuous_colTor D.cφ D.cg D.pφ D.pg) (colTor_bijective D.cφ D.mφ D.pφ D.pg)

theorem colHom_fix (D : ColData) : FixC (colHom D) := by
  rintro x ⟨v, hv, rfl⟩
  rw [mem_closedBall_zero_iff] at hv
  exact colTor_fix D.pφ D.pg D.zφ' D.zg' hv

/-- `T_b^{-2} = vShear (2 stair)` as a column map. -/
def colB2 : ColData where
  φ := id
  g := fun x => 2 * TorusCore.stair (1 / 8) x
  cφ := continuous_id
  mφ := strictMono_id
  pφ := fun _ => rfl
  zφ := fun _ _ => rfl
  cg := continuous_const.mul (TorusCore.continuous_stair bδ bδ2)
  pg := fun x => by
    have := TorusCore.stair_add_int (1 / 8) x 1
    push_cast at this ⊢; rw [this]; ring
  zg := fun x hx => by
    have := TorusCore.stair_of_near bδ bδ2 0 (y := x) (by simpa using hx)
    rw [this]; simp

/-! ### Step 1: spiral profiles -/

/-- The interpolated spiral profile. -/
def βt (P : SpData) (t : unitInterval) (r : ℝ) : ℝ :=
  (1 - (t : ℝ)) * P.β r + (t : ℝ) * TorusCore.spiralAngle (1 / 40) (1 / 10) 1 r

theorem continuous_βt (P : SpData) : Continuous (fun q : unitInterval × ℝ => βt P q.1 q.2) := by
  have h2 : Continuous (fun r : ℝ => TorusCore.spiralAngle (1 / 40) (1 / 10) 1 r) :=
    (TorusCore.continuous_spiralAngle (1 / 40) (1 / 10)).comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun q : unitInterval × ℝ => ((q.1 : ℝ))) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ht).mul (P.cβ.comp continuous_snd)).add (ht.mul (h2.comp continuous_snd))

theorem βt_far (P : SpData) (t : unitInterval) {r : ℝ} (hr : 1 / 10 ≤ r) : βt P t r = 0 := by
  unfold βt; rw [P.fβ r hr, TorusCore.spiralAngle_of_ge bεR 1 hr]; ring

theorem βt_corner (P : SpData) (t : unitInterval) {r : ℝ} (hr : r ≤ 1 / 40) : βt P t r = Real.pi / 2 := by
  unfold βt TorusCore.spiralAngle
  rw [P.zβ r hr, TorusCore.cut_of_le bεR hr, TorusCore.ang_one]; ring

/-- The plane map `−I · spiral (βt t)`. -/
def spM (P : SpData) (t : unitInterval) (z : ℂ) : ℂ := -I * TorusCore.spiral (βt P t) z

def spMinv (P : SpData) (t : unitInterval) (z : ℂ) : ℂ := TorusCore.spiral (fun r => -βt P t r) (I * z)

theorem compat_spM (P : SpData) (t : unitInterval) : TorusCore.Compat (spM P t) := by
  have h := TorusCore.Compat.comp' (f := TorusCore.spiral (βt P t)) (g := fun z => -I * z) (compat_spiral _)
    compat_mul_negI
  exact h

theorem compat_spMinv (P : SpData) (t : unitInterval) : TorusCore.Compat (spMinv P t) := by
  have h := TorusCore.Compat.comp' (f := fun z => I * z) (g := TorusCore.spiral (fun r => -βt P t r)) compat_mul_I
    (compat_spiral _)
  exact h

theorem spMinv_spM (P : SpData) (t : unitInterval) (z : ℂ) : spMinv P t (spM P t z) = z := by
  unfold spMinv spM
  rw [show I * (-I * TorusCore.spiral (βt P t) z) = TorusCore.spiral (βt P t) z by
    rw [← mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I, neg_neg], one_mul]]
  exact TorusCore.spiral_neg_spiral _ (by norm_num : (1 / 10 : ℝ) < 1 / 2) (fun r hr => βt_far P t hr) z

theorem spM_spMinv (P : SpData) (t : unitInterval) (z : ℂ) : spM P t (spMinv P t z) = z := by
  unfold spMinv spM
  have h := TorusCore.spiral_neg_spiral (fun r => -βt P t r) (by norm_num : (1 / 10 : ℝ) < 1 / 2)
    (fun _ hr => by rw [βt_far P t hr, neg_zero]) (I * z)
  simp only [neg_neg] at h
  rw [h, ← mul_assoc, show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_mul]

theorem spM_bijective (P : SpData) (t : unitInterval) : Function.Bijective (TorusCore.descend (spM P t)) :=
  descend_bijective (compat_spM P t) (compat_spMinv P t) (spMinv_spM P t) (spM_spMinv P t)

theorem continuous_spM_family (P : SpData) : Continuous (fun q : unitInterval × ℂ => spM P q.1 q.2) :=
  continuous_const.mul (TorusCore.continuous_spiral_family (β := βt P) (continuous_βt P) bR
    (fun t _ hr => βt_far P t hr))

theorem spM_corner (P : SpData) (t : unitInterval) {v : ℂ} (hv : ‖v‖ ≤ 1 / 40) : spM P t v = v := by
  unfold spM
  rw [spiral_corner (by linarith) (βt_corner P t hv), ← mul_assoc, mul_comm (-I) v, mul_assoc,
    show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], mul_one]

theorem continuous_spM (P : SpData) (t : unitInterval) : Continuous (spM P t) := by
  have h := (continuous_spM_family P).comp (continuous_const.prodMk continuous_id : Continuous fun z : ℂ => (t, z))
  exact h

/-- The corner spiral after the quarter turn, `−I · spiral β`. -/
def spH (P : SpData) : Tor ≃ₜ Tor :=
  torHomeo (TorusCore.descend (spM P 0)) (TorusCore.continuous_descend (compat_spM P 0) (continuous_spM P 0))
    (spM_bijective P 0)

theorem spH_π (P : SpData) (z : ℂ) : spH P (π z) = π (-I * TorusCore.spiral P.β z) := by
  show TorusCore.descend (spM P 0) (π z) = _
  rw [TorusCore.descend_π (compat_spM P 0)]
  unfold spM
  congr 3
  funext r; unfold βt; simp

/-- **Step 1**: the spiral profiles. -/
theorem chainA1 (D : ColData) (P : SpData) : IsoRel ((spH P).trans (colHom D)) ((braidT.H 1).trans (colHom D)) := by
  refine IsoRel.ofFam (fun t x => colTor D.φ D.g (TorusCore.descend (spM P t) x)) ?_ ?_ ?_ ?_ ?_
  · exact (continuous_colTor D.cφ D.cg D.pφ D.pg).comp
      (continuous_descend_family' (compat_spM P) (continuous_spM_family P))
  · exact fun t => (colTor_bijective D.cφ D.mφ D.pφ D.pg).comp (spM_bijective P t)
  · rintro t x ⟨v, hv, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    show colTor D.φ D.g (TorusCore.descend (spM P t) (π v)) = π v
    rw [TorusCore.descend_π (compat_spM P t), spM_corner P t hv, colTor_fix D.pφ D.pg D.zφ' D.zg' hv]
  · intro x; rfl
  · intro x
    obtain ⟨z, rfl⟩ := TorusCore.π_surjective x
    show colTor D.φ D.g (TorusCore.descend (spM P 1) (π z)) = colHom D (braidT.H 1 (π z))
    rw [TorusCore.descend_π (compat_spM P 1), braidT_one]
    show colTor D.φ D.g (π _) = colTor D.φ D.g (π _)
    congr 2
    unfold spM
    congr 2
    funext r; unfold βt; simp

/-! ### Steps 2 and 4: the braid isotopy -/

theorem braid10 : IsoRel (braidT.H 1) (braidT.H 0) :=
  ⟨braidT.reparam (-1) 1, by show braidT.H (-1 * 0 + 1) = _; norm_num,
    by show braidT.H (-1 * 1 + 1) = _; norm_num, fun t x hx => braidT_fix _ hx⟩

theorem braid02 : IsoRel (braidT.H 0) (braidT.H 2) :=
  ⟨braidT.reparam 2 0, by show braidT.H (2 * 0 + 0) = _; norm_num,
    by show braidT.H (2 * 1 + 0) = _; norm_num, fun t x hx => braidT_fix _ hx⟩

/-- **Step 2.** -/
theorem chainA2 (D : ColData) : IsoRel ((braidT.H 1).trans (colHom D)) ((braidT.H 0).trans (colHom D)) :=
  braid10.comp (IsoRel.refl (colHom_fix D))

/-- **Step 4.** -/
theorem chainA4 : IsoRel ((braidT.H 0).trans (colHom colB2)) ((braidT.H 2).trans (colHom colB2)) :=
  braid02.comp (IsoRel.refl (colHom_fix colB2))


/-! ### Step 3: the column family -/

/-- The interpolated column profiles. -/
def φt (D : ColData) (t : unitInterval) (x : ℝ) : ℝ := (1 - (t : ℝ)) * D.φ x + (t : ℝ) * x
def gt (D : ColData) (t : unitInterval) (x : ℝ) : ℝ :=
  (1 - (t : ℝ)) * D.g x + (t : ℝ) * (2 * TorusCore.stair (1 / 8) x)

theorem φt_strictMono (D : ColData) (t : unitInterval) : StrictMono (φt D t) := by
  intro x y hxy
  unfold φt
  have h1 := D.mφ hxy
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hA := mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr h1).le
  rcases eq_or_lt_of_le ht0 with h | h
  · rw [← h]; linarith
  · have hB := mul_pos h (sub_pos.mpr hxy)
    nlinarith

theorem φt_add_one (D : ColData) (t : unitInterval) (x : ℝ) : φt D t (x + 1) = φt D t x + 1 := by
  unfold φt; rw [D.pφ]; ring

theorem gt_add_one (D : ColData) (t : unitInterval) (x : ℝ) : gt D t (x + 1) = gt D t x + ((2 : ℤ) : ℝ) := by
  unfold gt
  have := TorusCore.stair_add_int (1 / 8) x 1
  push_cast at this ⊢
  rw [D.pg, this]; push_cast; ring

theorem continuous_φt (D : ColData) (t : unitInterval) : Continuous (φt D t) := by
  unfold φt; exact (continuous_const.mul D.cφ).add (continuous_const.mul continuous_id)

theorem stair_zero_near {x : ℝ} (hx : |x| ≤ 1 / 8) : TorusCore.stair (1 / 8) x = 0 := by
  have := TorusCore.stair_of_near bδ bδ2 0 (y := x) (by simpa using hx)
  rw [this]; simp

theorem φt_zero (D : ColData) (t : unitInterval) (x : ℝ) (hx : |x| ≤ 1 / 40) : φt D t x = x := by
  unfold φt; rw [D.zφ' x hx]; ring

theorem gt_zero (D : ColData) (t : unitInterval) (x : ℝ) (hx : |x| ≤ 1 / 40) : gt D t x = 0 := by
  unfold gt; rw [D.zg' x hx, stair_zero_near (by linarith)]; ring

theorem continuous_colMap_family (D : ColData) :
    Continuous (fun q : unitInterval × ℂ => colMap (φt D q.1) (gt D q.1) q.2) := by
  have e : (fun q : unitInterval × ℂ => colMap (φt D q.1) (gt D q.1) q.2) = fun q =>
      ((φt D q.1 q.2.re : ℝ) : ℂ) + ((q.2.im + gt D q.1 q.2.re : ℝ) : ℂ) * I :=
    funext fun q => colMap_eq _ _ _
  rw [e]
  have ht : Continuous (fun q : unitInterval × ℂ => ((q.1 : ℝ))) := continuous_subtype_val.comp continuous_fst
  have hre : Continuous (fun q : unitInterval × ℂ => q.2.re) := Complex.continuous_re.comp continuous_snd
  have him : Continuous (fun q : unitInterval × ℂ => q.2.im) := Complex.continuous_im.comp continuous_snd
  have hφ : Continuous (fun q : unitInterval × ℂ => φt D q.1 q.2.re) := by
    unfold φt; exact ((continuous_const.sub ht).mul (D.cφ.comp hre)).add (ht.mul hre)
  have hg : Continuous (fun q : unitInterval × ℂ => gt D q.1 q.2.re) := by
    unfold gt
    exact ((continuous_const.sub ht).mul (D.cg.comp hre)).add
      (ht.mul (continuous_const.mul ((TorusCore.continuous_stair bδ bδ2).comp hre)))
  exact (Complex.continuous_ofReal.comp hφ).add ((Complex.continuous_ofReal.comp (him.add hg)).mul continuous_const)

/-- **Step 3**: the column family `colTor φ g ≃ T_b^{-2}`, after `T_a T_b T_a`. -/
theorem chainA3 (D : ColData) :
    IsoRel ((braidT.H 0).trans (colHom D)) ((braidT.H 0).trans (colHom colB2)) := by
  refine IsoRel.ofFam (fun t x => colTor (φt D t) (gt D t) (braidT.H 0 x)) ?_ ?_ ?_ ?_ ?_
  · have h := continuous_descend_family' (fun t => compat_colMap (φt_add_one D t) (gt_add_one D t))
      (continuous_colMap_family D)
    exact h.comp (continuous_fst.prodMk ((braidT.H 0).continuous.comp continuous_snd))
  · exact fun t => (colTor_bijective (continuous_φt D t) (φt_strictMono D t) (φt_add_one D t)
      (gt_add_one D t)).comp (braidT.H 0).bijective
  · intro t x hx
    show colTor (φt D t) (gt D t) (braidT.H 0 x) = x
    rw [braidT_fix 0 hx]
    obtain ⟨v, hv, rfl⟩ := hx
    rw [mem_closedBall_zero_iff] at hv
    exact colTor_fix (φt_add_one D t) (gt_add_one D t) (φt_zero D t) (gt_zero D t) hv
  · intro x
    show colTor (φt D 0) (gt D 0) (braidT.H 0 x) = colTor D.φ D.g (braidT.H 0 x)
    congr 2 <;> funext y <;> simp [φt, gt]
  · intro x
    show colTor (φt D 1) (gt D 1) (braidT.H 0 x) = colTor colB2.φ colB2.g (braidT.H 0 x)
    congr 2 <;> funext y <;> simp [φt, gt, colB2]

/-! ### The first half of the chain -/

/-- `T_b^{-1} T_a T_b` on the torus. -/
def conjTb : ℂ → ℂ := fun z => TorusCore.vShear (TorusCore.stair (1 / 8)) (Ta (Tb z))

theorem braid2_col (z : ℂ) : (braidT.H 2).trans (colHom colB2) (π z) = π (conjTb z) := by
  show colTor colB2.φ colB2.g (braidT.H 2 (π z)) = _
  rw [braidT_two, colTor_π colB2.pφ colB2.pg]
  congr 1
  apply Complex.ext
  · simp [colMap, colB2, conjTb, TorusCore.vShear]
  · simp [colMap, colB2, conjTb, TorusCore.vShear]; ring

/-- **The first half of the torus chain.** -/
theorem chainA (D : ColData) (P : SpData) :
    IsoRel ((spH P).trans (colHom D)) ((braidT.H 2).trans (colHom colB2)) :=
  ((chainA1 D P).trans (chainA2 D)).trans ((chainA3 D).trans chainA4)

end Poincare4D.ActualBoundaryPsi
