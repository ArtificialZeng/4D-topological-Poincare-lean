import SBaseChild
import JunctionCompat

/-! A4 positive-depth topology with the closed normal sheet included. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SBase
open GlobalSelfPlumbing (Ambient normalRadius)
open SmoothStageLead (phaseWindow childCoord)
open ThreeStageSmoothAtlas (childInvJ childDomJ)
open FiniteKinkPorts (outerRadius bandRadius)
variable {n : ℕ}

def outsideCoords (o : FiniteKinkPorts.Outside n) : Ambient := ((o.1 : ℂ), (o.2 : ℂ))
theorem continuous_outsideCoords : Continuous (outsideCoords (n := n)) := by unfold outsideCoords; fun_prop

def positiveWindow (ε τ : ℝ) : Set Ambient :=
  {q | 0 < q.1.im ∧ q.1.im < ε ∧ |q.1.re - τ| < 1 / 4}

theorem positiveWindow_open (ε τ : ℝ) : IsOpen (positiveWindow ε τ) := by
  exact (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_fst)).inter
    ((isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const).inter
      (isOpen_lt (((Complex.continuous_re.comp continuous_fst).sub continuous_const).abs) continuous_const))

theorem child_R_bound {δ ε : ℝ} (hε : ε < 1 / 16) {q : Ambient} (hq : q ∈ childClosed δ ε) :
    q.1.im < outerRadius n := by
  have hR : (4 : ℝ) ≤ outerRadius n := by
    unfold outerRadius
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith [hq.2.1]

theorem child_window_bound {δ ε τ : ℝ} {q : Ambient} (hq : q ∈ childPositive δ ε τ) :
    |2 * Real.pi * q.1.re - 2 * Real.pi * τ| < Real.pi / 2 := by
  have h : |q.1.re - τ| < (1 / 4 : ℝ) := hq.2
  rw [← mul_sub, abs_mul, abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
  nlinarith [Real.pi_pos]

def childOutsideTarget (tw : ℤ) (δ ε τ : ℝ) : Set (FiniteKinkPorts.Outside n) :=
  outsideCoords ⁻¹' (childDomJ (2 * Real.pi * τ) ∩
    childInvJ n tw δ (2 * Real.pi * τ) ⁻¹' positiveWindow ε τ)

theorem childOutsideTarget_open (tw : ℤ) (δ ε τ : ℝ) : IsOpen (childOutsideTarget (n := n) tw δ ε τ) := by
  exact ((ThreeStageSmoothAtlas.contDiffOn_childInvJ n tw δ (2 * Real.pi * τ)).continuousOn.isOpen_inter_preimage
    (ThreeStageSmoothAtlas.isOpen_childDomJ _) (positiveWindow_open ε τ)).preimage continuous_outsideCoords

theorem childOutside_target (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 16)
    (q : childPositive δ ε τ) : childOutside (n := n) tw hδ hε q q.property.1.1 ∈ childOutsideTarget tw δ ε τ := by
  have hwin := child_window_bound q.property
  have hR : q.val.1.im < outerRadius n := child_R_bound hε q.property.1.1
  have hinv : childInvJ n tw δ (2 * Real.pi * τ) (childCoord n tw δ q) = q :=
    ThreeStageSmoothAtlas.childInvJ_childCoord n tw hδ (hwin.trans (by linarith [Real.pi_pos])) hR
  change childCoord n tw δ q ∈ childDomJ (2 * Real.pi * τ) ∧
    childInvJ n tw δ (2 * Real.pi * τ) (childCoord n tw δ q) ∈ positiveWindow ε τ
  refine ⟨ThreeStageSmoothAtlas.childCoord_mem_domJ n tw δ hwin hR, ?_⟩
  rw [hinv]
  exact ⟨q.property.1.2, q.property.1.1.2.1, q.property.2⟩

theorem childOutside_inv_mem (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ)
    (o : childOutsideTarget (n := n) tw δ ε τ) :
    childInvJ n tw δ (2 * Real.pi * τ) (outsideCoords o.val) ∈ childPositive δ ε τ := by
  let q := childInvJ n tw δ (2 * Real.pi * τ) (outsideCoords o.val)
  have hp : q ∈ positiveWindow ε τ := o.property.2
  have he := ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ (2 * Real.pi * τ) (outsideCoords o.val)
  have hs : 0 < normalRadius / δ := div_pos (by norm_num [normalRadius]) hδ
  have hn : ‖q.2‖ ≤ δ := by
    have he2 : ‖(childCoord n tw δ q).2‖ = ‖(o.val.2 : ℂ)‖ := congrArg (fun z : Ambient => ‖z.2‖) he
    rw [child_normal_norm tw hδ] at he2
    have hn0 := mem_closedBall_zero_iff.mp o.val.2.property
    have hd : normalRadius / δ * δ = normalRadius := div_mul_cancel₀ _ hδ.ne'
    by_contra h
    have hm := mul_lt_mul_of_pos_left (lt_of_not_ge h) hs
    rw [hd, he2] at hm
    exact (not_lt_of_ge hn0) hm
  exact ⟨⟨⟨hp.1.le, hp.2.1, hn⟩, hp.1⟩, hp.2.2⟩

def childOutsideHomeo (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 16) :
    childPositive δ ε τ ≃ₜ childOutsideTarget (n := n) tw δ ε τ where
  toFun q := ⟨childOutside tw hδ hε q q.property.1.1, childOutside_target tw hδ hε q⟩
  invFun o := ⟨childInvJ n tw δ (2 * Real.pi * τ) (outsideCoords o.val), childOutside_inv_mem tw hδ o⟩
  left_inv q := by
    apply Subtype.ext
    exact ThreeStageSmoothAtlas.childInvJ_childCoord n tw hδ
      ((child_window_bound q.property).trans (by linarith [Real.pi_pos])) (child_R_bound hε q.property.1.1)
  right_inv o := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ _ (outsideCoords o.val))
    · exact congrArg Prod.snd (ThreeStageSmoothAtlas.childCoord_childInvJ n tw hδ _ (outsideCoords o.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk
    · exact (continuous_fst.comp ((ThreeStageSmoothAtlas.contDiff_childCoord n tw δ).continuous.comp continuous_subtype_val))
    · exact (continuous_snd.comp ((ThreeStageSmoothAtlas.contDiff_childCoord n tw δ).continuous.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun o : childOutsideTarget (n := n) tw δ ε τ =>
        (⟨outsideCoords o.val, o.property.1⟩ : childDomJ (2 * Real.pi * τ))) :=
      (continuous_outsideCoords.comp continuous_subtype_val).subtype_mk _
    exact ((ThreeStageSmoothAtlas.contDiffOn_childInvJ n tw δ (2 * Real.pi * τ)).continuousOn.domRestrict).comp hc

theorem childOutside_open (tw : ℤ) {δ ε τ : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 16) :
    IsOpenEmbedding (fun q : childPositive δ ε τ => childOutside (n := n) tw hδ hε q q.property.1.1) :=
  (childOutsideTarget_open tw δ ε τ).isOpenEmbedding_subtypeVal.comp
    (childOutsideHomeo tw hδ hε).isOpenEmbedding

/-- Open embeddings remain open after restricting the codomain to a containing subtype. -/
theorem open_codRestrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : IsOpenEmbedding f) (S : Set Y) (hS : ∀ x, f x ∈ S) :
    IsOpenEmbedding (fun x => (⟨f x, hS x⟩ : S)) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact hf.continuous.subtype_mk _
  · intro x y h
    exact hf.injective (congrArg Subtype.val h)
  · intro U hU
    have he : (fun x => (⟨f x, hS x⟩ : S)) '' U = Subtype.val ⁻¹' (f '' U) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, hxy⟩
        exact ⟨x, hx, Subtype.ext hxy⟩
    rw [he]
    exact (hf.isOpenMap U hU).preimage continuous_subtype_val

theorem childOutside_outerOpen (tw : ℤ) {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < 1 / 16)
    (q : Ambient) (hq : q ∈ childClosed δ ε) :
    childOutside (n := n) tw hδ hε q hq ∈ FiniteKinkPlumbing.outerOpen n := by
  have hR : q.1.im < outerRadius n := child_R_bound hε hq
  change bandRadius n < ‖(outerRadius n - q.1.im) • SmoothStageLead.eArg q.1.re‖
  rw [norm_smul, show ‖SmoothStageLead.eArg q.1.re‖ = 1 from Circle.norm_coe _, mul_one,
    Real.norm_of_nonneg (sub_pos.mpr hR).le]
  unfold bandRadius
  linarith [hq.2.1]

/-- The positive-depth open embedding required in A4, for every phase window;
points of the closed normal sheet are retained. -/
theorem childMap_open (sign : Fin n → Bool) {δ ε τ : ℝ}
    (hδ : 0 < δ) (hε0 : 0 < ε) (hε : ε < 1 / 16) :
    IsOpenEmbedding (fun q : childPositive δ ε τ => childMap sign hδ hε0 hε q) := by
  let f := fun q : childPositive δ ε τ => childOutside (n := n) (FiniteCorrectedOuterMark.correction sign) hδ hε q q.property.1.1
  let hf := childOutside_open (n := n) (τ := τ) (FiniteCorrectedOuterMark.correction sign) hδ hε
  have hS : ∀ q, f q ∈ FiniteKinkPlumbing.outerOpen n := fun q => childOutside_outerOpen _ hδ hε q q.property.1.1
  have he := (FiniteKinkPlumbing.isOpenEmbedding_outerOpenMap sign).comp
    (open_codRestrict f hf _ hS)
  have hfun : (fun q : childPositive δ ε τ => childMap sign hδ hε0 hε q) =
      FiniteKinkPlumbing.outerOpenMap sign ∘ (fun q => (⟨f q, hS q⟩ : FiniteKinkPlumbing.outerOpen n)) := by
    funext q
    exact childMap_eq sign hδ hε0 hε q q.property.1.1
  rw [hfun]
  exact he
/-- The exact topological/coordinate conjunction of A4, with the angular-sheet
chart obligation still omitted. No StageBase is manufactured. -/
theorem a4_child_topology (n : ℕ) (sign : Fin n → Bool) (δ : ℝ) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε < 1 / 16 ∧ ∃ Γ : Ambient → Block sign,
      ChildCoordinates sign δ ε Γ ∧
      (∀ τ, IsOpenEmbedding (fun q : childPositive δ ε τ => Γ q)) ∧
      ChildTrace sign δ ε Γ ∧ ChildBoundary sign δ ε Γ := by
  let ε := min (δ / 2) (1 / 32)
  have hp : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hd : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have he : ε < 1 / 16 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact ⟨ε, hp, hd, he, childMap sign hδ hp he, childMap_coordinates sign hδ hp he,
    fun _ => childMap_open sign hδ hp he, childMap_trace sign hδ hp he, childMap_boundary sign hδ hp he⟩
end Poincare4D.SBase
