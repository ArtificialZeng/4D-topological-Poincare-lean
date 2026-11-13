import SSLeafCrossing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4096
open Set Metric Topology
namespace Poincare4D.SSLeafFields
open SmoothStageLead SSLeafCrossing
open FiniteBranchingPlumbingTower (LevelTree)
open GlobalSelfPlumbing (Ambient normalRadius)
open PlacementContractR3 (Stage physicalBoundary)
variable {T : LevelTree} {m : ℕ} {B : StageBase T m} {s : SeamIndex T m}

theorem closedSeam_lift (C : SeamCollar B s) {x : Stage T m} (hx : x ∈ closedSeam T m s) :
    ∃ q ∈ seamModel s.delta C.ε, q ∈ seamModelCore s.delta ∧ C.Γ q = x := by
  obtain ⟨a,rfl⟩ := hx
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  have hn : 0 < normalRadius := by norm_num [normalRadius]
  let D := BoundaryTubeMarking.diskScale normalRadius s.delta hn hδ
  let ζ := D a.2
  obtain ⟨τ,hτ⟩ := QuotientAddGroup.mk_surjective (FiniteOuterCoordinates.circleCoordinate s.count a.1)
  have hz : ‖(ζ : ℂ)‖ ≤ s.delta := mem_closedBall_zero_iff.mp ζ.property
  have hmodel : ((τ : ℂ), (ζ : ℂ)) ∈ seamModel s.delta C.ε :=
    ⟨by simpa using C.ε_pos, by linarith [C.ε_pos], Or.inl (by simp)⟩
  obtain ⟨b,hb1,hb2,hΓ⟩ := C.seam ((τ : ℂ), (ζ : ℂ)) hmodel (by simp) hz
  have he : (normalRadius / s.delta) • (ζ : ℂ) = (a.2 : ℂ) :=
    congrArg Subtype.val (D.symm_apply_apply a.2)
  have hb : b = a := by
    apply Prod.ext
    · simpa only [Complex.ofReal_re, hτ, Homeomorph.symm_apply_apply] using hb1
    · exact Subtype.ext (hb2.trans he)
  refine ⟨((τ : ℂ), (ζ : ℂ)), hmodel, ⟨by simp, hz⟩, ?_⟩
  simpa only [hb] using hΓ

def seamCharts {R : Type} (C : SeamCollar B s)
    (rim : R → OpenPartialHomeomorph (Stage T m) H4) : ℝ ⊕ R → OpenPartialHomeomorph (Stage T m) H4 :=
  Sum.elim (fun τ => (crossingPatch C τ).half) rim

theorem rotate_mem_slitPlane {z : ℂ} (hz : z ≠ 0) :
    z * (Circle.exp (-z.arg) : ℂ) ∈ Complex.slitPlane := by
  have he : z * (Circle.exp (-z.arg) : ℂ) = (‖z‖ : ℂ) := by
    calc
      _ = ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) *
          (Circle.exp (-z.arg) : ℂ) := congrArg (fun w : ℂ => w * (Circle.exp (-z.arg) : ℂ))
            (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by
        rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, mul_assoc,
          mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [he]
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using norm_pos_iff.mpr hz))

theorem chart_base (C : SeamCollar B s) (e : OpenPartialHomeomorph (Stage T m) H4)
    (src : Set Ambient) (hsrc : e.source = C.Γ '' src) (hmodel : src ⊆ seamModel s.delta C.ε)
    (hp : ∀ τ, Compat e (C.parentChart τ))
    (hc : ∀ τ θ, Compat e (C.childChart τ θ))
    (hk : Compat e (canonChart T m (s.d+1) s.hd s.w none)) :
    ∀ j, Compat e (B.chart j) := by
  intro j
  apply compat_of_local
  intro y hy
  have hxE : e.symm y ∈ e.source := e.symm.map_source hy.1
  have hxB : e.symm y ∈ (B.chart j).source := hy.2
  rw [hsrc] at hxE
  obtain ⟨q,hq,hx⟩ := hxE
  have hqM := hmodel hq
  have hoff : C.Γ q ∉ seamLocus T m := by
    intro hs
    exact Set.disjoint_left.mp (B.off_seams j) (hx ▸ hxB) hs
  have hwindow : q ∈ phaseWindow q.1.re := by simp [phaseWindow]
  by_cases hparent : q.1.im < 0 ∨ s.delta < ‖q.2‖
  · refine ⟨C.parentChart q.1.re, ?_, hp _, C.parentChart_base _ j⟩
    rw [← hx, C.parentChart_source]
    exact ⟨q, ⟨⟨hqM,hparent⟩,hwindow⟩,rfl⟩
  · have hi : 0 < q.1.im := by
      by_contra hn
      have hi0 : q.1.im = 0 := le_antisymm (not_lt.mp hn) (not_lt.mp (fun h => hparent (Or.inl h)))
      have hz : ‖q.2‖ ≤ s.delta := not_lt.mp (fun h => hparent (Or.inr h))
      obtain ⟨a,_,_,ha⟩ := C.seam q hqM hi0 hz
      apply hoff
      exact mem_iUnion.mpr ⟨s,a,ha.symm⟩
    by_cases hz : q.2 = 0
    · have hn : ‖q.2‖ < s.delta := by rw [hz,norm_zero]; exact lt_trans C.ε_pos C.ε_lt
      obtain ⟨h,hΓ⟩ := C.child_interior q hqM hi hn
      refine ⟨canonChart T m (s.d+1) s.hd s.w none, ?_, hk, (B.canon j _ _ _ _).symm⟩
      rw [← hx, hΓ, canonChart_source]
      exact ⟨⟨_,h⟩,rfl⟩
    · refine ⟨C.childChart q.1.re q.2.arg, ?_, hc _ _, C.childChart_base _ _ j⟩
      rw [← hx, C.childChart_source]
      exact ⟨q, ⟨⟨hqM,hi,rotate_mem_slitPlane hz⟩,hwindow⟩,rfl⟩

def roundedSeam_of_charts {R : Type} (C : SeamCollar B s)
    (rim : R → OpenPartialHomeomorph (Stage T m) H4) (rimSrc : R → Set Ambient)
    (hmodel : ∀ r, rimSrc r ⊆ seamModel s.delta C.ε)
    (hsource : ∀ r, (rim r).source = C.Γ '' rimSrc r)
    (hcover : ∀ q ∈ seamModel s.delta C.ε, q.1.im = 0 → ‖q.2‖ = s.delta → ∃ r, q ∈ rimSrc r)
    (hheight : ∀ r q, q ∈ rimSrc r → (q ∈ seamModelBoundary s.delta ↔ ((rim r) (C.Γ q)).val 0 = 0))
    (hrr : ∀ r r', Compat (rim r) (rim r'))
    (hcr : ∀ τ r, Compat (crossingPatch C τ).half (rim r))
    (hparent : ∀ i τ, Compat (seamCharts C rim i) (C.parentChart τ))
    (hchild : ∀ i τ θ, Compat (seamCharts C rim i) (C.childChart τ θ))
    (hcanon : ∀ i, Compat (seamCharts C rim i) (canonChart T m (s.d+1) s.hd s.w none)) : RoundedSeam B s where
  ι := ℝ ⊕ R
  chart := seamCharts C rim
  cover := by
    intro x hx
    obtain ⟨q,hq,hcore,rfl⟩ := closedSeam_lift C hx
    rcases lt_or_eq_of_le hcore.2 with hz | hz
    · refine mem_iUnion.mpr ⟨Sum.inl q.1.re, ?_⟩
      rw [show seamCharts C rim (Sum.inl q.1.re) = (crossingPatch C q.1.re).half from rfl, crossing_source]
      exact ⟨q, ⟨hq.1,hz,by simp⟩,rfl⟩
    · obtain ⟨r,hr⟩ := hcover q hq hcore.1 hz
      exact mem_iUnion.mpr ⟨Sum.inr r, by rw [show seamCharts C rim (Sum.inr r) = rim r from rfl, hsource]; exact ⟨q,hr,rfl⟩⟩
  off_others := by
    intro i t ht
    rw [Set.disjoint_left]
    intro x hx hxt
    cases i with
    | inl τ =>
      rw [show seamCharts C rim (Sum.inl τ) = (crossingPatch C τ).half from rfl, crossing_source] at hx
      obtain ⟨q,hq,rfl⟩ := hx
      exact C.off_others q (crossingSrc_model C τ hq).1 t ht hxt
    | inr r =>
      rw [show seamCharts C rim (Sum.inr r) = rim r from rfl, hsource] at hx
      obtain ⟨q,hq,rfl⟩ := hx
      exact C.off_others q (hmodel r hq) t ht hxt
  reads := by
    intro i x hx
    cases i with
    | inl τ =>
      rw [show seamCharts C rim (Sum.inl τ) = (crossingPatch C τ).half from rfl, crossing_source] at hx
      obtain ⟨q,hq,rfl⟩ := hx
      have hn : C.Γ q ∉ physicalBoundary T m := by
        rw [C.boundary q (crossingSrc_model C τ hq).1]
        rintro (h | h) <;> linarith [hq.2.1]
      exact iff_of_false hn (ne_of_gt ((crossingPatch C τ).half_pos _))
    | inr r =>
      rw [show seamCharts C rim (Sum.inr r) = rim r from rfl, hsource] at hx
      obtain ⟨q,hq,rfl⟩ := hx
      exact (C.boundary q (hmodel r hq)).trans (hheight r q hq)
  compat := by
    intro i j
    cases i with
    | inl τ => cases j with
      | inl υ => exact crossing_compat C τ υ
      | inr r => exact hcr τ r
    | inr r => cases j with
      | inl τ => exact (hcr τ r).symm
      | inr r' => exact hrr r r'
  base := by
    intro i j
    cases i with
    | inl τ =>
      exact chart_base C _ (crossingSrc C τ) (crossing_source C τ)
        (fun _ h => (crossingSrc_model C τ h).1) (hparent (Sum.inl τ)) (hchild (Sum.inl τ)) (hcanon (Sum.inl τ)) j
    | inr r => exact chart_base C _ (rimSrc r) (hsource r) (hmodel r) (hparent (Sum.inr r)) (hchild (Sum.inr r)) (hcanon (Sum.inr r)) j
end Poincare4D.SSLeafFields
