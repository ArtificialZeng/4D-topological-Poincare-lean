import SBaseChildOpen
import Poincare4D.PlumbingRadialWindow

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Metric Topology
namespace Poincare4D.SBase
open SmoothStageLead (H4 childPiece phaseWindow argNear)
open GlobalSelfPlumbing (Ambient)
open PlumbingCorner (Deficit radialWindow)
open BoundaryPhaseCoordinates (AngleWindow)
variable {n : ℕ}

def sheetTarget (δ ε τ θ : ℝ) : Set H4 :=
  {u | u.val 0 < δ ∧ |u.val 1 - τ| < 1 / 4 ∧ 0 < u.val 2 ∧ u.val 2 < ε ∧ |u.val 3 - θ| < Real.pi}

def sheetQ (δ : ℝ) (u : H4) : Ambient :=
  (⟨u.val 1, u.val 2⟩, (δ - u.val 0) • (Circle.exp (u.val 3) : ℂ))

theorem sheetTarget_open (δ ε τ θ : ℝ) : IsOpen (sheetTarget δ ε τ θ) := by
  have hc (i : Fin 4) : Continuous (fun u : H4 => u.val i) := by fun_prop
  exact (isOpen_lt (hc 0) continuous_const).inter
    ((isOpen_lt (((hc 1).sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt continuous_const (hc 2)).inter
    ((isOpen_lt (hc 2) continuous_const).inter
      (isOpen_lt (((hc 3).sub continuous_const).abs) continuous_const))))

theorem sheetTarget_nonempty {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (τ θ : ℝ) :
    Nonempty (sheetTarget δ ε τ θ) := by
  refine ⟨⟨⟨!₂[(0 : ℝ), τ, ε/2, θ], by simp⟩, ?_⟩⟩
  change 0 < δ ∧ |τ-τ| < 1/4 ∧ 0 < ε/2 ∧ ε/2 < ε ∧ |θ-θ| < Real.pi
  exact ⟨hδ, by norm_num, half_pos hε, half_lt_self hε, by simpa using Real.pi_pos⟩

abbrev PhaseWin (τ : ℝ) := {t : ℝ // |t - τ| < 1 / 4}
abbrev DepthWin (ε : ℝ) := Ioo (0 : ℝ) ε

def sheetParams (δ ε τ θ : ℝ) :
    sheetTarget δ ε τ θ ≃ₜ (PhaseWin τ × DepthWin ε) × (Deficit δ × AngleWindow) where
  toFun u := ((⟨u.val.val 1, u.property.2.1⟩, ⟨u.val.val 2, u.property.2.2.1, u.property.2.2.2.1⟩),
    (⟨u.val.val 0, u.val.property, u.property.1⟩,
      ⟨u.val.val 3 - θ, (abs_lt.mp u.property.2.2.2.2).1, (abs_lt.mp u.property.2.2.2.2).2⟩))
  invFun p := ⟨⟨!₂[(p.2.1 : ℝ), p.1.1, p.1.2, θ + (p.2.2 : ℝ)], p.2.1.property.1⟩,
    p.2.1.property.2, p.1.1.property, p.1.2.property.1, p.1.2.property.2,
      by simpa using (abs_lt.mpr p.2.2.property)⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    rcases p with ⟨⟨t,d⟩,h,a⟩
    simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def positiveParams (δ ε τ : ℝ) :
    (PhaseWin τ × DepthWin ε) × closedBall (0 : ℂ) δ ≃ₜ childPositive δ ε τ where
  toFun p := ⟨(⟨p.1.1, p.1.2⟩, p.2),
    ⟨⟨p.1.2.property.1.le, p.1.2.property.2, mem_closedBall_zero_iff.mp p.2.property⟩,
      p.1.2.property.1⟩, p.1.1.property⟩
  invFun q := ((⟨q.val.1.re, q.property.2⟩, ⟨q.val.1.im, q.property.1.2, q.property.1.1.2.1⟩),
    ⟨q.val.2, mem_closedBall_zero_iff.mpr q.property.1.1.2.2⟩)
  left_inv p := by rfl
  right_inv q := by apply Subtype.ext; exact Prod.ext (Complex.ext rfl rfl) rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · have hc : Continuous (fun p : (PhaseWin τ × DepthWin ε) × closedBall (0 : ℂ) δ =>
        ((p.1.1 : ℝ) : ℂ) + ((p.1.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
      convert hc using 1
      funext p
      apply Complex.ext <;> simp
    · fun_prop
  continuous_invFun := by fun_prop

def sheetToPositive (δ ε τ θ : ℝ) : sheetTarget δ ε τ θ → childPositive δ ε τ :=
  (positiveParams δ ε τ) ∘ (Prod.map id (radialWindow δ δ le_rfl θ)) ∘ (sheetParams δ ε τ θ)

theorem sheetToPositive_val (δ ε τ θ : ℝ) (u : sheetTarget δ ε τ θ) :
    (sheetToPositive δ ε τ θ u).val = sheetQ δ u := by
  apply Prod.ext
  · rfl
  · change (δ - u.val.val 0) • (Circle.exp (θ + (u.val.val 3 - θ)) : ℂ) = _
    rw [show θ + (u.val.val 3 - θ) = u.val.val 3 by ring]
    rfl

theorem sheetToPositive_open (δ ε τ θ : ℝ) : IsOpenEmbedding (sheetToPositive δ ε τ θ) :=
  (positiveParams δ ε τ).isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap (PlumbingCorner.isOpenEmbedding_radialWindow δ δ le_rfl θ)).comp
      (sheetParams δ ε τ θ).isOpenEmbedding)

def sheetMap (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) (u : sheetTarget δ ε τ θ) : Block sign :=
  childMap sign hδ hε0 hε (sheetToPositive δ ε τ θ u)

theorem sheetMap_open (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : IsOpenEmbedding (sheetMap sign hδ hε0 hε τ θ) :=
  (childMap_open sign hδ hε0 hε).comp (sheetToPositive_open δ ε τ θ)

/-- An inverse chart with its exact relatively open half-space target. -/
def chartFrom {X : Type*} [TopologicalSpace X] (V : Set H4) (hV : IsOpen V)
    (hne : Nonempty V) (f : V → X) (hf : IsOpenEmbedding f) : OpenPartialHomeomorph X H4 :=
  letI := hne
  (hf.toOpenPartialHomeomorph f).symm.trans
    (hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val)

theorem chartFrom_source {X : Type*} [TopologicalSpace X] (V : Set H4) (hV : IsOpen V)
    (hne : Nonempty V) (f : V → X) (hf : IsOpenEmbedding f) :
    (chartFrom V hV hne f hf).source = range f := by
  haveI := hne
  simp [chartFrom, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem chartFrom_apply {X : Type*} [TopologicalSpace X] (V : Set H4) (hV : IsOpen V)
    (hne : Nonempty V) (f : V → X) (hf : IsOpenEmbedding f) (u : V) :
    chartFrom V hV hne f hf (f u) = u := by
  haveI := hne
  simp only [chartFrom, OpenPartialHomeomorph.trans_apply]
  rw [hf.toOpenPartialHomeomorph_left_inv]
  rfl

theorem chartFrom_target {X : Type*} [TopologicalSpace X] (V : Set H4) (hV : IsOpen V)
    (hne : Nonempty V) (f : V → X) (hf : IsOpenEmbedding f) :
    (chartFrom V hV hne f hf).target = V := by
  haveI := hne
  simp [chartFrom, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]


theorem sheetQ_norm (δ : ℝ) {ε τ θ : ℝ} (u : sheetTarget δ ε τ θ) :
    ‖(sheetQ δ u).2‖ = δ - u.val.val 0 := by
  change ‖(δ - u.val.val 0) • (Circle.exp (u.val.val 3) : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (sub_pos.mpr u.property.1).le]

theorem sheetQ_arg (δ : ℝ) {ε τ θ : ℝ} (u : sheetTarget δ ε τ θ) :
    argNear θ (sheetQ δ u).2 = u.val.val 3 :=
  ThreeStageSmoothAtlas.argAt_polar (sub_pos.mpr u.property.1) u.property.2.2.2.2

theorem sheetQ_piece {δ ε τ θ : ℝ} (hε : 0 < ε) (u : sheetTarget δ ε τ θ) :
    sheetQ δ u ∈ childPiece δ ε θ ∩ phaseWindow τ := by
  have hn := sheetQ_norm δ u
  have hnorm : ‖(sheetQ δ u).2‖ ≤ δ := by rw [hn]; linarith [u.val.property]
  have hr : (sheetQ δ u).2 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact sub_pos.mpr u.property.1)
  have ha := sheetQ_arg δ u
  have harg : Complex.arg ((sheetQ δ u).2 * (Circle.exp (-θ) : ℂ)) < Real.pi := by
    change θ + Complex.arg ((sheetQ δ u).2 * (Circle.exp (-θ) : ℂ)) = u.val.val 3 at ha
    linarith [(abs_lt.mp u.property.2.2.2.2).2]
  have hslit := Complex.mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt harg, mul_ne_zero hr (Circle.coe_ne_zero _)⟩
  refine ⟨⟨⟨?_, lt_of_le_of_lt hnorm (lt_add_of_pos_right δ hε), Or.inr hnorm⟩,
    u.property.2.2.1, hslit⟩, u.property.2.1⟩
  change |u.val.val 2| < ε
  simpa only [abs_of_pos u.property.2.2.1] using u.property.2.2.2.1

def pieceCoords {δ ε τ θ : ℝ} (q : (childPiece δ ε θ ∩ phaseWindow τ : Set Ambient)) : H4 :=
  ⟨!₂[δ - ‖q.val.2‖, q.val.1.re, q.val.1.im, argNear θ q.val.2], by
    exact sub_nonneg.mpr (q.property.1.1.2.2.resolve_left (not_le_of_gt q.property.1.2.1))⟩

theorem pieceCoords_target {δ ε τ θ : ℝ} (q : (childPiece δ ε θ ∩ phaseWindow τ : Set Ambient)) :
    pieceCoords q ∈ sheetTarget δ ε τ θ := by
  have hz : q.val.2 ≠ 0 := fun h => Complex.slitPlane_ne_zero q.property.1.2.2 (by rw [h, zero_mul])
  have ha : Complex.arg (q.val.2 * (Circle.exp (-θ) : ℂ)) < Real.pi :=
    lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi q.property.1.2.2)
  refine ⟨?_, q.property.2, q.property.1.2.1, ?_, ?_⟩
  · change δ - ‖q.val.2‖ < δ
    exact sub_lt_self δ (norm_pos_iff.mpr hz)
  · exact (abs_lt.mp q.property.1.1.1).2
  · change |θ + Complex.arg (q.val.2 * (Circle.exp (-θ) : ℂ)) - θ| < Real.pi
    simpa using abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, ha⟩

theorem sheetQ_pieceCoords {δ ε τ θ : ℝ} (q : (childPiece δ ε θ ∩ phaseWindow τ : Set Ambient)) :
    sheetQ δ (pieceCoords q) = q.val := by
  apply Prod.ext
  · exact Complex.ext rfl rfl
  · change (δ - (δ - ‖q.val.2‖)) • (Circle.exp (argNear θ q.val.2) : ℂ) = q.val.2
    rw [sub_sub_cancel]
    exact ThreeStageSmoothAtlas.norm_smul_argAt θ q.val.2

def childChart (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : Chart sign :=
  chartFrom (sheetTarget δ ε τ θ) (sheetTarget_open δ ε τ θ) (sheetTarget_nonempty hδ hε0 τ θ)
    (sheetMap sign hδ hε0 hε τ θ) (sheetMap_open sign hδ hε0 hε τ θ)

theorem childChart_target (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : (childChart sign hδ hε0 hε τ θ).target = sheetTarget δ ε τ θ :=
  chartFrom_target _ _ _ _ _

theorem childChart_source (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) : (childChart sign hδ hε0 hε τ θ).source =
      childMap sign hδ hε0 hε '' (childPiece δ ε θ ∩ phaseWindow τ) := by
  rw [childChart, chartFrom_source]
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨sheetQ δ u, sheetQ_piece hε0 u, ?_⟩
    change childMap sign hδ hε0 hε (sheetQ δ u) = childMap sign hδ hε0 hε _
    rw [sheetToPositive_val]
  · rintro ⟨q, hq, rfl⟩
    let u : sheetTarget δ ε τ θ := ⟨pieceCoords ⟨q,hq⟩, pieceCoords_target ⟨q,hq⟩⟩
    refine ⟨u, ?_⟩
    change childMap sign hδ hε0 hε (sheetToPositive δ ε τ θ u) = _
    rw [sheetToPositive_val]
    exact congrArg (childMap sign hδ hε0 hε) (sheetQ_pieceCoords ⟨q,hq⟩)

theorem childChart_apply (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) (q : Ambient) (hq : q ∈ childPiece δ ε θ ∩ phaseWindow τ) :
    (childChart sign hδ hε0 hε τ θ (childMap sign hδ hε0 hε q)).val =
      !₂[δ - ‖q.2‖, q.1.re, q.1.im, argNear θ q.2] := by
  let u : sheetTarget δ ε τ θ := ⟨pieceCoords ⟨q,hq⟩, pieceCoords_target ⟨q,hq⟩⟩
  have he : sheetMap sign hδ hε0 hε τ θ u = childMap sign hδ hε0 hε q := by
    change childMap sign hδ hε0 hε (sheetToPositive δ ε τ θ u) = _
    rw [sheetToPositive_val]
    exact congrArg (childMap sign hδ hε0 hε) (sheetQ_pieceCoords ⟨q,hq⟩)
  rw [← he]
  exact congrArg Subtype.val (chartFrom_apply _ _ _ _ _ u)

theorem childChart_symm_apply (sign : Fin n → Bool) {δ ε : ℝ} (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1/16)
    (τ θ : ℝ) (u : H4) (hu : u ∈ sheetTarget δ ε τ θ) :
    (childChart sign hδ hε0 hε τ θ).symm u = childMap sign hδ hε0 hε (sheetQ δ u) := by
  let v : sheetTarget δ ε τ θ := ⟨u,hu⟩
  have hs : sheetMap sign hδ hε0 hε τ θ v ∈ (childChart sign hδ hε0 hε τ θ).source := by
    rw [childChart, chartFrom_source]; exact ⟨v,rfl⟩
  have ha := chartFrom_apply _ (sheetTarget_open δ ε τ θ) (sheetTarget_nonempty hδ hε0 τ θ)
    (sheetMap sign hδ hε0 hε τ θ) (sheetMap_open sign hδ hε0 hε τ θ) v
  have he := (childChart sign hδ hε0 hε τ θ).left_inv hs
  change (childChart sign hδ hε0 hε τ θ) (sheetMap sign hδ hε0 hε τ θ v) = u at ha
  rw [ha] at he
  rw [he]
  exact congrArg (childMap sign hδ hε0 hε) (sheetToPositive_val δ ε τ θ v)

end Poincare4D.SBase

