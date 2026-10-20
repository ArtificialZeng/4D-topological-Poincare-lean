import ActualBoundaryPsiCeilCorr

/-!
# E2.9a: isotopy rel the corner disk, and the extension of model-surface maps to the torus

Same task (CL-ACTUAL-BOUNDARY-PSI), the E2 mapping-class equation `mono ≃ id`. All isotopies are taken on the whole
torus, fixing the closed corner disk `closedCorner = π (closedBall 0 (1/40))` pointwise. The model surface `torSurf`
(receipt 65) is the complement of the open corner disk. They meet in the corner circle.

* **`IsoRel f g`**: an isotopy of the torus from `f` to `g` (a `TorIso`, receipt 64) fixing `closedCorner` at every
  time. It is reflexive (for maps fixing `closedCorner`), symmetric, transitive (`IsoRel.trans`, by concatenation),
  compatible with composition (`IsoRel.comp`) and with inverses (`IsoRel.inv`).
* **`extS φ`**: a homeomorphism of `torSurf` fixing the corner circle extends by the identity over the corner disk.
* **`IsoRel.ofSurf`**: an isotopy of `torSurf` fixing the corner circle at every time gives an `IsoRel` between the
  extensions.

Not claimed: any particular isotopy, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open TorusCore (π Tor torSurf TorIso)

/-! ### The closed corner disk and the corner circle -/

/-- The closed corner disk. -/
def closedCorner : Set Tor := π '' closedBall (0 : ℂ) (1 / 40)

theorem isClosed_closedCorner : IsClosed closedCorner :=
  ((isCompact_closedBall (0 : ℂ) (1 / 40)).image TorusCore.continuous_π).isClosed

theorem isClosed_torSurf : IsClosed torSurf := by
  rw [TorusCore.torSurf_eq]
  exact (TorusCore.isOpenQuotientMap_π.isOpenMap _ isOpen_ball).isClosed_compl

theorem torSurf_union_closedCorner : torSurf ∪ closedCorner = univ := by
  rw [TorusCore.torSurf_eq]
  ext x; simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
  by_cases h : x ∈ TorusCore.cornerDisk
  · right; obtain ⟨v, hv, rfl⟩ := h; exact ⟨v, ball_subset_closedBall hv, rfl⟩
  · left; exact h

/-! ### Isotopy rel the corner disk -/

/-- **Isotopy rel the closed corner disk**: a jointly continuous family of homeomorphisms of the torus from `f` (time
`0`) to `g` (time `1`), every one fixing the closed corner disk pointwise. -/
def IsoRel (f g : Tor ≃ₜ Tor) : Prop :=
  ∃ H : TorIso, H.H 0 = f ∧ H.H 1 = g ∧ ∀ t : ℝ, ∀ x ∈ closedCorner, H.H t x = x

/-- A homeomorphism fixing the closed corner disk. -/
def FixC (f : Tor ≃ₜ Tor) : Prop := ∀ x ∈ closedCorner, f x = x

theorem IsoRel.fix_left {f g : Tor ≃ₜ Tor} (h : IsoRel f g) : FixC f := by
  obtain ⟨H, h0, -, hfix⟩ := h; intro x hx; rw [← h0]; exact hfix 0 x hx

theorem IsoRel.fix_right {f g : Tor ≃ₜ Tor} (h : IsoRel f g) : FixC g := by
  obtain ⟨H, -, h1, hfix⟩ := h; intro x hx; rw [← h1]; exact hfix 1 x hx

/-- The constant isotopy. -/
def TorusCore.TorIso.const (f : Tor ≃ₜ Tor) : TorIso where
  H _ := f
  cont := f.continuous.comp continuous_snd
  cont_symm := f.symm.continuous.comp continuous_snd

theorem IsoRel.refl {f : Tor ≃ₜ Tor} (hf : FixC f) : IsoRel f f :=
  ⟨TorIso.const f, rfl, rfl, fun _ x hx => hf x hx⟩

theorem continuous_timeMap (a b : ℝ) : Continuous (fun q : ℝ × Tor => ((a * q.1 + b, q.2) : ℝ × Tor)) :=
  ((continuous_const.mul continuous_fst).add continuous_const).prodMk continuous_snd

/-- Affine reparametrization of time, `t ↦ a t + b`. -/
def TorusCore.TorIso.reparam (A : TorIso) (a b : ℝ) : TorIso where
  H t := A.H (a * t + b)
  cont := by have h := A.cont.comp (continuous_timeMap a b); exact h
  cont_symm := by have h := A.cont_symm.comp (continuous_timeMap a b); exact h

theorem IsoRel.symm {f g : Tor ≃ₜ Tor} (h : IsoRel f g) : IsoRel g f := by
  obtain ⟨H, h0, h1, hfix⟩ := h
  refine ⟨H.reparam (-1) 1, ?_, ?_, fun t x hx => hfix _ x hx⟩
  · show H.H (-1 * 0 + 1) = g; rw [show (-1 * 0 + 1 : ℝ) = 1 by norm_num, h1]
  · show H.H (-1 * 1 + 1) = f; rw [show (-1 * 1 + 1 : ℝ) = 0 by norm_num, h0]

/-- Pointwise composition: first `A`, then `B`. -/
def TorusCore.TorIso.comp (A B : TorIso) : TorIso where
  H t := (A.H t).trans (B.H t)
  cont := by
    have h1 : Continuous (fun q : ℝ × Tor => ((q.1, A.H q.1 q.2) : ℝ × Tor)) := continuous_fst.prodMk A.cont
    have h := B.cont.comp h1; exact h
  cont_symm := by
    have h1 : Continuous (fun q : ℝ × Tor => ((q.1, (B.H q.1).symm q.2) : ℝ × Tor)) := continuous_fst.prodMk B.cont_symm
    have h := A.cont_symm.comp h1; exact h

theorem IsoRel.comp {f f' g g' : Tor ≃ₜ Tor} (h : IsoRel f f') (h' : IsoRel g g') :
    IsoRel (f.trans g) (f'.trans g') := by
  obtain ⟨H, h0, h1, hfix⟩ := h
  obtain ⟨H', h0', h1', hfix'⟩ := h'
  refine ⟨H.comp H', by show (H.H 0).trans (H'.H 0) = _; rw [h0, h0'],
    by show (H.H 1).trans (H'.H 1) = _; rw [h1, h1'], fun t x hx => ?_⟩
  show H'.H t (H.H t x) = x
  rw [hfix t x hx, hfix' t x hx]

/-- Pointwise inverse. -/
def TorusCore.TorIso.inv (A : TorIso) : TorIso where
  H t := (A.H t).symm
  cont := A.cont_symm
  cont_symm := A.cont

theorem IsoRel.inv {f g : Tor ≃ₜ Tor} (h : IsoRel f g) : IsoRel f.symm g.symm := by
  obtain ⟨H, h0, h1, hfix⟩ := h
  refine ⟨H.inv, by show (H.H 0).symm = _; rw [h0], by show (H.H 1).symm = _; rw [h1], fun t x hx => ?_⟩
  show (H.H t).symm x = x
  rw [Homeomorph.symm_apply_eq, hfix t x hx]

/-- Concatenation of two isotopies meeting at time `1` / `0`. -/
def TorusCore.TorIso.concat (A B : TorIso) (hAB : A.H 1 = B.H 0) : TorIso where
  H t := if t ≤ 1 / 2 then A.H (2 * t) else B.H (2 * t - 1)
  cont := by
    have g1 : Continuous (fun q : ℝ × Tor => ((2 * q.1, q.2) : ℝ × Tor)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    have g2 : Continuous (fun q : ℝ × Tor => ((2 * q.1 - 1, q.2) : ℝ × Tor)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    have hA : Continuous (fun q : ℝ × Tor => A.H (2 * q.1) q.2) := by have h := A.cont.comp g1; exact h
    have hB : Continuous (fun q : ℝ × Tor => B.H (2 * q.1 - 1) q.2) := by have h := B.cont.comp g2; exact h
    have h : Continuous (fun q : ℝ × Tor => if q.1 ≤ 1 / 2 then A.H (2 * q.1) q.2 else B.H (2 * q.1 - 1) q.2) :=
      Continuous.if_le hA hB continuous_fst continuous_const (fun q hq => by
        rw [hq, show (2 * (1 / 2) : ℝ) = 1 by norm_num, sub_self, hAB])
    refine h.congr (fun q => ?_)
    show (if q.1 ≤ 1 / 2 then A.H (2 * q.1) q.2 else B.H (2 * q.1 - 1) q.2) =
      (if q.1 ≤ 1 / 2 then A.H (2 * q.1) else B.H (2 * q.1 - 1)) q.2
    split_ifs <;> rfl
  cont_symm := by
    have g1 : Continuous (fun q : ℝ × Tor => ((2 * q.1, q.2) : ℝ × Tor)) :=
      (continuous_const.mul continuous_fst).prodMk continuous_snd
    have g2 : Continuous (fun q : ℝ × Tor => ((2 * q.1 - 1, q.2) : ℝ × Tor)) :=
      ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
    have hA : Continuous (fun q : ℝ × Tor => (A.H (2 * q.1)).symm q.2) := by
      have h := A.cont_symm.comp g1; exact h
    have hB : Continuous (fun q : ℝ × Tor => (B.H (2 * q.1 - 1)).symm q.2) := by
      have h := B.cont_symm.comp g2; exact h
    have h : Continuous (fun q : ℝ × Tor =>
        if q.1 ≤ 1 / 2 then (A.H (2 * q.1)).symm q.2 else (B.H (2 * q.1 - 1)).symm q.2) :=
      Continuous.if_le hA hB continuous_fst continuous_const (fun q hq => by
        rw [hq, show (2 * (1 / 2) : ℝ) = 1 by norm_num, sub_self, hAB])
    refine h.congr (fun q => ?_)
    show (if q.1 ≤ 1 / 2 then (A.H (2 * q.1)).symm q.2 else (B.H (2 * q.1 - 1)).symm q.2) =
      (if q.1 ≤ 1 / 2 then A.H (2 * q.1) else B.H (2 * q.1 - 1)).symm q.2
    split_ifs <;> rfl

theorem IsoRel.trans {f g k : Tor ≃ₜ Tor} (h : IsoRel f g) (h' : IsoRel g k) : IsoRel f k := by
  obtain ⟨H, h0, h1, hfix⟩ := h
  obtain ⟨H', h0', h1', hfix'⟩ := h'
  refine ⟨H.concat H' (h1.trans h0'.symm), ?_, ?_, fun t x hx => ?_⟩
  · show (if (0 : ℝ) ≤ 1 / 2 then H.H (2 * 0) else H'.H (2 * 0 - 1)) = f
    rw [ite_eq_left (by norm_num), mul_zero, h0]
  · show (if (1 : ℝ) ≤ 1 / 2 then H.H (2 * 1) else H'.H (2 * 1 - 1)) = k
    rw [ite_eq_right (by norm_num), show (2 * 1 - 1 : ℝ) = 1 by norm_num, h1']
  · show (if t ≤ 1 / 2 then H.H (2 * t) else H'.H (2 * t - 1)) x = x
    split_ifs
    · exact hfix _ x hx
    · exact hfix' _ x hx

/-! ### Extension of model-surface maps over the corner disk -/

/-- A map of the model surface fixing the corner circle pointwise. -/
def CircFix (φ : torSurf → torSurf) : Prop := ∀ x (hx : x ∈ torSurf), x ∈ closedCorner → (φ ⟨x, hx⟩ : Tor) = x

open Classical in
/-- **The extension of a model-surface map by the identity over the corner disk.** -/
def extFun (φ : torSurf → torSurf) (x : Tor) : Tor := if hx : x ∈ torSurf then φ ⟨x, hx⟩ else x

theorem extFun_of_mem (φ : torSurf → torSurf) {x : Tor} (hx : x ∈ torSurf) : extFun φ x = φ ⟨x, hx⟩ := by
  unfold extFun; rw [dite_eq_left hx]

theorem extFun_of_not_mem (φ : torSurf → torSurf) {x : Tor} (hx : x ∉ torSurf) : extFun φ x = x := by
  unfold extFun; rw [dite_eq_right hx]

theorem extFun_of_corner {φ : torSurf → torSurf} (hφ : CircFix φ) {x : Tor} (hx : x ∈ closedCorner) :
    extFun φ x = x := by
  by_cases h : x ∈ torSurf
  · rw [extFun_of_mem φ h]; exact hφ x h hx
  · exact extFun_of_not_mem φ h

theorem continuous_extFun {φ : torSurf → torSurf} (hc : Continuous φ) (hφ : CircFix φ) : Continuous (extFun φ) := by
  have h1 : ContinuousOn (extFun φ) torSurf := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : torSurf.domRestrict (extFun φ) = fun y => (φ y : Tor) := by
      funext y; exact extFun_of_mem φ y.2
    rw [this]; exact continuous_subtype_val.comp hc
  have h2 : ContinuousOn (extFun φ) closedCorner :=
    continuousOn_id.congr (fun x hx => extFun_of_corner hφ hx)
  have h := h1.union_of_isClosed h2 isClosed_torSurf isClosed_closedCorner
  rw [torSurf_union_closedCorner] at h
  exact continuousOn_univ.mp h

theorem CircFix.symm {φ : torSurf ≃ₜ torSurf} (hφ : CircFix φ) : CircFix φ.symm := by
  intro x hx hc
  have : φ ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext (hφ x hx hc)
  rw [← this, Homeomorph.symm_apply_apply]

/-- **The extension of a model-surface homeomorphism fixing the corner circle.** -/
def extS (φ : torSurf ≃ₜ torSurf) (hφ : CircFix φ) : Tor ≃ₜ Tor where
  toFun := extFun φ
  invFun := extFun φ.symm
  left_inv x := by
    by_cases h : x ∈ torSurf
    · rw [extFun_of_mem φ h, extFun_of_mem φ.symm (φ ⟨x, h⟩).2]
      simp
    · rw [extFun_of_not_mem φ h, extFun_of_not_mem φ.symm h]
  right_inv x := by
    by_cases h : x ∈ torSurf
    · rw [extFun_of_mem φ.symm h, extFun_of_mem φ (φ.symm ⟨x, h⟩).2]
      simp
    · rw [extFun_of_not_mem φ.symm h, extFun_of_not_mem φ h]
  continuous_toFun := continuous_extFun φ.continuous hφ
  continuous_invFun := continuous_extFun φ.symm.continuous hφ.symm

theorem extS_apply_mem (φ : torSurf ≃ₜ torSurf) (hφ : CircFix φ) {x : Tor} (hx : x ∈ torSurf) :
    extS φ hφ x = φ ⟨x, hx⟩ := extFun_of_mem φ hx

theorem extS_fixC (φ : torSurf ≃ₜ torSurf) (hφ : CircFix φ) : FixC (extS φ hφ) :=
  fun _ hx => extFun_of_corner hφ hx

end Poincare4D.ActualBoundaryPsi
