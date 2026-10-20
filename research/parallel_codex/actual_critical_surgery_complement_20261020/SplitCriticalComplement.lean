import ActualNextAttachingTubeClearance

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualCriticalSurgeryComplement

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def direction (x : E) : E := ‖x‖⁻¹ • x

theorem norm_direction {x : E} (hx : 0 < ‖x‖) : ‖direction x‖ = 1 := by
  simp only [direction,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_of_nonneg (norm_nonneg x),inv_mul_cancel₀ hx.ne']

theorem direction_smul {x : E} (hx : 0 < ‖x‖) {s : ℝ} (hs : 0 < s) :
    direction (s • direction x) = direction x := by
  have hn : ‖s • direction x‖ = s := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,norm_direction hx,mul_one]
  rw [direction,hn,smul_smul,inv_mul_cancel₀ hs.ne',one_smul]

theorem norm_smul_direction {x : E} (hx : 0 < ‖x‖) {s : ℝ} (hs : 0 ≤ s) :
    ‖s • direction x‖ = s := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,norm_direction hx,mul_one]

theorem norm_smul_direction_self {x : E} (hx : 0 < ‖x‖) :
    ‖x‖ • direction x = x := by
  rw [direction,smul_smul,mul_inv_cancel₀ hx.ne',one_smul]

/-- Literal split geometry of the original lower c-h level. -/
def incomingSet (h ρ L : ℝ) : Set (E × F) :=
  {p | ‖p.1‖^2 = 2*h+‖p.2‖^2 ∧ ρ^2 < ‖p.2‖^2 ∧ ‖p.1‖^2+‖p.2‖^2 < L^2}

/-- Literal split geometry of the original upper c+h/2 level. -/
def outgoingSet (h ρ L : ℝ) : Set (E × F) :=
  {p | ‖p.2‖^2 = h+‖p.1‖^2 ∧ ρ^2+h/2 < ‖p.1‖^2 ∧ ‖p.1‖^2+‖p.2‖^2 < L^2}

def forward (h : ℝ) (p : E × F) : E × F :=
  (Real.sqrt (‖p.2‖^2+h/2) • direction p.1,
   Real.sqrt (‖p.2‖^2+3*h/2) • direction p.2)

def backward (h : ℝ) (p : E × F) : E × F :=
  (Real.sqrt (‖p.1‖^2+3*h/2) • direction p.1,
   Real.sqrt (‖p.1‖^2-h/2) • direction p.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem incoming_norms_pos {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ := by
  rcases hp with ⟨hb,hρ,_⟩
  constructor <;> nlinarith [norm_nonneg p.1,norm_nonneg p.2,sq_nonneg ρ]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem outgoing_norms_pos {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ outgoingSet h ρ L) : 0 < ‖p.1‖ ∧ 0 < ‖p.2‖ := by
  rcases hp with ⟨hb,hρ,_⟩
  constructor <;> nlinarith [norm_nonneg p.1,norm_nonneg p.2,sq_nonneg ρ]

theorem forward_norms {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) :
    ‖(forward h p).1‖ = Real.sqrt (‖p.2‖^2+h/2) ∧
    ‖(forward h p).2‖ = Real.sqrt (‖p.2‖^2+3*h/2) := by
  have hpos := incoming_norms_pos hh hp
  exact ⟨norm_smul_direction hpos.1 (Real.sqrt_nonneg _),
    norm_smul_direction hpos.2 (Real.sqrt_nonneg _)⟩

theorem backward_norms {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ outgoingSet h ρ L) :
    ‖(backward h p).1‖ = Real.sqrt (‖p.1‖^2+3*h/2) ∧
    ‖(backward h p).2‖ = Real.sqrt (‖p.1‖^2-h/2) := by
  have hpos := outgoing_norms_pos hh hp
  exact ⟨norm_smul_direction hpos.1 (Real.sqrt_nonneg _),
    norm_smul_direction hpos.2 (Real.sqrt_nonneg _)⟩

theorem forward_mem {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : forward h p ∈ outgoingSet h ρ L := by
  obtain ⟨h₁,h₂⟩ := forward_norms hh hp
  have hs₁ : (Real.sqrt (‖p.2‖^2+h/2))^2 = ‖p.2‖^2+h/2 :=
    Real.sq_sqrt (by positivity)
  have hs₂ : (Real.sqrt (‖p.2‖^2+3*h/2))^2 = ‖p.2‖^2+3*h/2 :=
    Real.sq_sqrt (by positivity)
  change _ = _ ∧ _ < _ ∧ _ < _
  rw [h₁,h₂,hs₁,hs₂]
  rcases hp with ⟨hb,hρ,hL⟩
  constructor
  · ring
  constructor <;> linarith

theorem backward_mem {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ outgoingSet h ρ L) : backward h p ∈ incomingSet h ρ L := by
  obtain ⟨h₁,h₂⟩ := backward_norms hh hp
  have harg : 0 ≤ ‖p.1‖^2-h/2 := by
    have hρ := hp.2.1
    nlinarith [sq_nonneg ρ]
  have hs₁ : (Real.sqrt (‖p.1‖^2+3*h/2))^2 = ‖p.1‖^2+3*h/2 :=
    Real.sq_sqrt (by positivity)
  have hs₂ : (Real.sqrt (‖p.1‖^2-h/2))^2 = ‖p.1‖^2-h/2 := Real.sq_sqrt harg
  change _ = _ ∧ _ < _ ∧ _ < _
  rw [h₁,h₂,hs₁,hs₂]
  rcases hp with ⟨hb,hρ,hL⟩
  constructor
  · ring
  constructor <;> linarith

theorem backward_forward {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : backward h (forward h p) = p := by
  have hpos := incoming_norms_pos hh hp
  have ha : 0 < Real.sqrt (‖p.2‖^2+h/2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (‖p.2‖^2+3*h/2) := Real.sqrt_pos.mpr (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ ‖p.2‖^2+h/2 by positivity)
  have hn := (forward_norms hh hp).1
  have hu : ‖p.2‖^2+h/2+3*h/2 = ‖p.1‖^2 := by linarith [hp.1]
  have hv : ‖p.2‖^2+h/2-h/2 = ‖p.2‖^2 := by ring
  apply Prod.ext
  · change Real.sqrt (‖(forward h p).1‖^2+3*h/2) •
      direction (Real.sqrt (‖p.2‖^2+h/2) • direction p.1) = p.1
    rw [hn,hsq,hu,Real.sqrt_sq (norm_nonneg _),direction_smul hpos.1 ha,
      norm_smul_direction_self hpos.1]
  · change Real.sqrt (‖(forward h p).1‖^2-h/2) •
      direction (Real.sqrt (‖p.2‖^2+3*h/2) • direction p.2) = p.2
    rw [hn,hsq,hv,Real.sqrt_sq (norm_nonneg _),direction_smul hpos.2 hb,
      norm_smul_direction_self hpos.2]

theorem forward_backward {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ outgoingSet h ρ L) : forward h (backward h p) = p := by
  have hpos := outgoing_norms_pos hh hp
  have harg : 0 < ‖p.1‖^2-h/2 := by nlinarith [hp.2.1,sq_nonneg ρ]
  have ha : 0 < Real.sqrt (‖p.1‖^2+3*h/2) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < Real.sqrt (‖p.1‖^2-h/2) := Real.sqrt_pos.mpr harg
  have hsq := Real.sq_sqrt harg.le
  have hn := (backward_norms hh hp).2
  have hu : ‖p.1‖^2-h/2+h/2 = ‖p.1‖^2 := by ring
  have hv : ‖p.1‖^2-h/2+3*h/2 = ‖p.2‖^2 := by linarith [hp.1]
  apply Prod.ext
  · change Real.sqrt (‖(backward h p).2‖^2+h/2) •
      direction (Real.sqrt (‖p.1‖^2+3*h/2) • direction p.1) = p.1
    rw [hn,hsq,hu,Real.sqrt_sq (norm_nonneg _),direction_smul hpos.1 ha,
      norm_smul_direction_self hpos.1]
  · change Real.sqrt (‖(backward h p).2‖^2+3*h/2) •
      direction (Real.sqrt (‖p.1‖^2-h/2) • direction p.2) = p.2
    rw [hn,hsq,hv,Real.sqrt_sq (norm_nonneg _),direction_smul hpos.2 hb,
      norm_smul_direction_self hpos.2]

theorem continuous_forward {h ρ L : ℝ} (hh : 0 < h) :
    Continuous (fun p : incomingSet (E:=E) (F:=F) h ρ L => forward h p.val) := by
  have h₁ : Continuous (fun p : incomingSet (E:=E) (F:=F) h ρ L => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun p : incomingSet (E:=E) (F:=F) h ρ L => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hd₁ := (h₁.norm.inv₀ (fun p => (incoming_norms_pos hh p.property).1.ne')).smul h₁
  have hd₂ := (h₂.norm.inv₀ (fun p => (incoming_norms_pos hh p.property).2.ne')).smul h₂
  exact (((h₂.norm.pow 2).add continuous_const).sqrt.smul hd₁).prodMk
    (((h₂.norm.pow 2).add continuous_const).sqrt.smul hd₂)

theorem continuous_backward {h ρ L : ℝ} (hh : 0 < h) :
    Continuous (fun p : outgoingSet (E:=E) (F:=F) h ρ L => backward h p.val) := by
  have h₁ : Continuous (fun p : outgoingSet (E:=E) (F:=F) h ρ L => p.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have h₂ : Continuous (fun p : outgoingSet (E:=E) (F:=F) h ρ L => p.val.2) :=
    continuous_snd.comp continuous_subtype_val
  have hd₁ := (h₁.norm.inv₀ (fun p => (outgoing_norms_pos hh p.property).1.ne')).smul h₁
  have hd₂ := (h₂.norm.inv₀ (fun p => (outgoing_norms_pos hh p.property).2.ne')).smul h₂
  exact (((h₁.norm.pow 2).add continuous_const).sqrt.smul hd₁).prodMk
    (((h₁.norm.pow 2).sub continuous_const).sqrt.smul hd₂)

/-- True original-energy split complement homeomorphism. The inverse is the
explicit opposite radial map, with no desired map or flow assumed. -/
def splitComplementHomeomorph {h ρ L : ℝ} (hh : 0 < h) :
    incomingSet (E:=E) (F:=F) h ρ L ≃ₜ outgoingSet (E:=E) (F:=F) h ρ L where
  toFun p := ⟨forward h p.val,forward_mem hh p.property⟩
  invFun p := ⟨backward h p.val,backward_mem hh p.property⟩
  left_inv p := Subtype.ext (backward_forward hh p.property)
  right_inv p := Subtype.ext (forward_backward hh p.property)
  continuous_toFun := (continuous_forward hh).subtype_mk _
  continuous_invFun := (continuous_backward hh).subtype_mk _

theorem forward_total_norm_sq {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) :
    ‖(forward h p).1‖^2+‖(forward h p).2‖^2 = ‖p.1‖^2+‖p.2‖^2 := by
  obtain ⟨h₁,h₂⟩ := forward_norms hh hp
  rw [h₁,h₂,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith [hp.1]

end Poincare4D.ActualCriticalSurgeryComplement
