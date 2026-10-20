import ActualBoundaryPsiRelIso

/-!
# E2.9b: the Hopf twists of the page, and the profile isotopy `τ ≃ τ_a`

Same task (CL-ACTUAL-BOUNDARY-PSI), source isotopies. Receipt 68 shows that `τ = flow (2π)` is the Hopf twist
`(σ, c) ↦ (σ, e^{i hopfTwist σ} c)` on the library annulus, and the identity elsewhere.

* **`twistBy f`**: the annulus twist `(σ, c) ↦ (σ, e^{i f σ} c)` on the Hopf annulus, the identity elsewhere.
  * The page is the union of two closed pieces, the annulus image and the outside part (`page_cases`). They meet only
    on the two port circles `σ = ±gap` (`annulus_in_outside_end`).
  * So `twistBy f` is continuous as soon as `e^{i f (±gap)} = 1`, also jointly along a continuous family of profiles.
  * It fixes every outside point, in particular the outer page circle.
* `pageTau_eq_twistBy`: `τ = twistBy hopfTwist`.
* **`twIso`**: the profile isotopy `t ↦ twistBy ((1 - t) hopfTwist + t aTw)`. It runs from `τ` to the twist `τ_a`, whose
  profile `aTw` makes one `ε`-turn across `[σ₁, σ₂] ⊂ (ρ, gap/2)`.

Not claimed: the conjugate of `τ_a` by the full chart, the torus chain, E2.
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

variable (s : Bool)

/-! ### Annulus twists -/

/-- The annulus twist by an angle profile `f`. -/
def annTw (f : ℝ → ℝ) (a : Annulus) : Annulus := (a.1, Circle.exp (f a.1) * a.2)

theorem annTw_neg (f : ℝ → ℝ) (a : Annulus) : annTw (fun σ => -f σ) (annTw f a) = a := by
  unfold annTw
  refine Prod.ext rfl ?_
  show Circle.exp (-f a.1) * (Circle.exp (f a.1) * a.2) = a.2
  rw [← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]

/-- A profile is admissible when it is trivial on both port circles. -/
def Adm (f : ℝ → ℝ) : Prop := Circle.exp (f gap) = 1 ∧ Circle.exp (f (-gap)) = 1

theorem Adm.neg {f : ℝ → ℝ} (hf : Adm f) : Adm (fun σ => -f σ) := by
  obtain ⟨h1, h2⟩ := hf
  refine ⟨?_, ?_⟩ <;> simp only [Circle.exp_neg] <;> simp [h1, h2]

theorem annTw_port {f : ℝ → ℝ} (hf : Adm f) {a : Annulus} (ha : (a.1 : ℝ) = gap ∨ (a.1 : ℝ) = -gap) :
    annTw f a = a := by
  unfold annTw
  refine Prod.ext rfl ?_
  show Circle.exp (f a.1) * a.2 = a.2
  rcases ha with h | h
  · rw [h, hf.1, one_mul]
  · rw [h, hf.2, one_mul]

/-! ### The page twist -/

/-- **The page twist** by the profile `f`. -/
def twistBy (f : ℝ → ℝ) : Page s → Page s :=
  Function.extend (annulusPage s) (fun a => annulusPage s (annTw f a)) id

theorem twistBy_annulus (f : ℝ → ℝ) (a : Annulus) : twistBy s f (annulusPage s a) = annulusPage s (annTw f a) :=
  (annulusPage_injective s).extend_apply _ _ a

theorem twistBy_of_not_mem (f : ℝ → ℝ) {p : Page s} (hp : p ∉ range (annulusPage s)) : twistBy s f p = p :=
  Function.extend_apply' _ _ p hp

/-- The outside part of the page. -/
def outPart : Set (Page s) :=
  {p | ((p : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) ∈
    range (GlobalSelfPlumbing.outsideInclusion s)}

theorem isClosed_outPart : IsClosed (outPart s) :=
  (GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion s).isClosed_range.preimage
    (continuous_subtype_val.comp continuous_subtype_val)

theorem isCompact_annImage : IsCompact (range (annulusPage s)) :=
  isCompact_range (continuous_annulusPage s)

theorem annImage_union_outPart : range (annulusPage s) ∪ outPart s = univ := by
  ext p; simp only [mem_union, mem_univ, iff_true]
  rcases page_cases s p with ⟨a, rfl⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inr ⟨q, hq.symm⟩

/-- An admissible twist fixes the outside part. -/
theorem twistBy_outPart {f : ℝ → ℝ} (hf : Adm f) {p : Page s} (hp : p ∈ outPart s) : twistBy s f p = p := by
  by_cases ha : p ∈ range (annulusPage s)
  · obtain ⟨a, rfl⟩ := ha
    rw [twistBy_annulus, annTw_port hf (GeneratorOutsideCutSource.annulus_in_outside_end s a hp)]
  · exact twistBy_of_not_mem s f ha

/-- **Joint continuity of the page twists** along a continuous family of admissible profiles. -/
theorem continuous_twistBy_family {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℝ}
    (hc : Continuous (fun q : T × ℝ => f q.1 q.2)) (hf : ∀ t, Adm (f t)) :
    Continuous (fun q : T × Page s => twistBy s (f q.1) q.2) := by
  have hemb : Topology.IsEmbedding (annulusPage s) :=
    ((continuous_annulusPage s).isClosedEmbedding (annulusPage_injective s)).isEmbedding
  let φ : Annulus ≃ₜ range (annulusPage s) := hemb.toHomeomorph
  have hannTw : Continuous (fun q : T × Annulus => annTw (f q.1) q.2) := by
    have h1 : Continuous (fun q : T × Annulus => f q.1 (q.2.1 : ℝ)) :=
      hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
    have h2 : Continuous (fun q : T × Annulus => Circle.exp (f q.1 (q.2.1 : ℝ)) * q.2.2) :=
      (Circle.exp.continuous.comp h1).mul (continuous_snd.comp continuous_snd)
    exact (continuous_fst.comp continuous_snd).prodMk h2
  have h1 : ContinuousOn (fun q : T × Page s => twistBy s (f q.1) q.2) (univ ×ˢ range (annulusPage s)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (univ ×ˢ range (annulusPage s)).domRestrict (fun q : T × Page s => twistBy s (f q.1) q.2) =
        fun q : ↥((univ : Set T) ×ˢ range (annulusPage s)) =>
          annulusPage s (annTw (f (q : T × Page s).1) (φ.symm ⟨(q : T × Page s).2, q.prop.2⟩)) := by
      funext q
      have ha : annulusPage s (φ.symm ⟨(q : T × Page s).2, q.prop.2⟩) = (q : T × Page s).2 :=
        congrArg Subtype.val (φ.apply_symm_apply ⟨(q : T × Page s).2, q.prop.2⟩)
      show twistBy s (f (q : T × Page s).1) (q : T × Page s).2 = _
      conv_lhs => rw [← ha]
      rw [twistBy_annulus]
    rw [heq]
    have hq : Continuous (fun q : ↥((univ : Set T) ×ˢ range (annulusPage s)) =>
        (((q : T × Page s).1, φ.symm ⟨(q : T × Page s).2, q.prop.2⟩) : T × Annulus)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (φ.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    exact (continuous_annulusPage s).comp (hannTw.comp hq)
  have h2 : ContinuousOn (fun q : T × Page s => twistBy s (f q.1) q.2) (univ ×ˢ outPart s) :=
    continuous_snd.continuousOn.congr (fun q hq => twistBy_outPart s (hf q.1) hq.2)
  have h := h1.union_of_isClosed h2 (isClosed_univ.prod (isCompact_annImage s).isClosed)
    (isClosed_univ.prod (isClosed_outPart s))
  rw [← prod_union, annImage_union_outPart, univ_prod_univ] at h
  exact continuousOn_univ.mp h

theorem continuous_twistBy {f : ℝ → ℝ} (hfc : Continuous f) (hf : Adm f) : Continuous (twistBy s f) := by
  have h := continuous_twistBy_family s (T := Unit) (f := fun _ => f) (hfc.comp continuous_snd) (fun _ => hf)
  have hc : Continuous (fun p : Page s => (((), p) : Unit × Page s)) := continuous_const.prodMk continuous_id
  have h2 := h.comp hc
  exact h2

theorem twistBy_neg_twistBy (f : ℝ → ℝ) (p : Page s) : twistBy s (fun σ => -f σ) (twistBy s f p) = p := by
  by_cases ha : p ∈ range (annulusPage s)
  · obtain ⟨a, rfl⟩ := ha; rw [twistBy_annulus, twistBy_annulus, annTw_neg]
  · rw [twistBy_of_not_mem s f ha, twistBy_of_not_mem s _ ha]

theorem twistBy_twistBy_neg (f : ℝ → ℝ) (p : Page s) : twistBy s f (twistBy s (fun σ => -f σ) p) = p := by
  have h := twistBy_neg_twistBy s (fun σ => -f σ) p
  simp only [neg_neg] at h
  exact h

/-- **The page twist as a homeomorphism.** -/
def twistHomeo {f : ℝ → ℝ} (hfc : Continuous f) (hf : Adm f) : Page s ≃ₜ Page s where
  toFun := twistBy s f
  invFun := twistBy s (fun σ => -f σ)
  left_inv := twistBy_neg_twistBy s f
  right_inv := twistBy_twistBy_neg s f
  continuous_toFun := continuous_twistBy s hfc hf
  continuous_invFun := continuous_twistBy s hfc.neg hf.neg

/-! ### `τ` is the Hopf twist -/

theorem adm_hopfTwist : Adm (hopfTwist s) :=
  ⟨exp_hopfTwist_of_ge s (by linarith [gap_pos]), exp_hopfTwist_of_le s (by linarith [gap_pos])⟩

theorem continuous_hopfTwist : Continuous (hopfTwist s) := by
  unfold hopfTwist weight; fun_prop

theorem pageTau_eq_twistBy (p : Page s) : pageTau s p = twistBy s (hopfTwist s) p := by
  by_cases ha : p ∈ range (annulusPage s)
  · obtain ⟨a, rfl⟩ := ha
    rw [pageTau_annulusPage, twistBy_annulus]; rfl
  · rcases page_cases s p with ⟨a, rfl⟩ | ⟨q, hq⟩
    · exact absurd ⟨a, rfl⟩ ha
    · rw [pageTau_outsidePage s hq, twistBy_of_not_mem s _ ha]

/-! ### The concentrated twist and the profile isotopy -/

/-- The concentrated twist annulus `[σ₁, σ₂] ⊂ (ρ, gap/2)`. -/
def sig1 : ℝ := rho s + (gap / 2 - rho s) / 3
def sig2 : ℝ := rho s + 2 * (gap / 2 - rho s) / 3

theorem rho_lt_half_gap : rho s < gap / 2 := by
  have := rhoTwo_lt_gap s; unfold rhoTwo at this; linarith

theorem sig1_lt_sig2 : sig1 s < sig2 s := by unfold sig1 sig2; linarith [rho_lt_half_gap s]
theorem rho_lt_sig1 : rho s < sig1 s := by unfold sig1; linarith [rho_lt_half_gap s]
theorem sig2_lt_half_gap : sig2 s < gap / 2 := by unfold sig2; linarith [rho_lt_half_gap s]

/-- The concentrated weight: `1` below `σ₁`, `0` above `σ₂`, linear in between. -/
def aW (σ : ℝ) : ℝ := min 1 (max 0 ((sig2 s - σ) / (sig2 s - sig1 s)))

/-- **The concentrated twist profile**: one `ε`-turn across `[σ₁, σ₂]`. -/
def aTw (σ : ℝ) : ℝ := 2 * Real.pi * epsilon s * aW s σ

theorem continuous_aTw : Continuous (aTw s) := by unfold aTw aW; fun_prop

theorem aW_of_ge {σ : ℝ} (h : sig2 s ≤ σ) : aW s σ = 0 := by
  have hd := sig1_lt_sig2 s
  unfold aW
  have : (sig2 s - σ) / (sig2 s - sig1 s) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left this]; simp

theorem aW_of_le {σ : ℝ} (h : σ ≤ sig1 s) : aW s σ = 1 := by
  have hd := sig1_lt_sig2 s
  unfold aW
  have : 1 ≤ (sig2 s - σ) / (sig2 s - sig1 s) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [max_eq_right (by linarith), min_eq_left this]

theorem epsilon_sq : epsilon s = 1 ∨ epsilon s = -1 := by unfold epsilon; cases s <;> simp

theorem exp_two_pi_epsilon : Circle.exp (2 * Real.pi * epsilon s) = 1 := by
  rcases epsilon_sq s with h | h
  · rw [h, mul_one, Circle.exp_two_pi]
  · rw [h, mul_neg_one, Circle.exp_neg, Circle.exp_two_pi, inv_one]

theorem adm_aTw : Adm (aTw s) := by
  have := sig2_lt_half_gap s; have := rho_pos s; have := gap_pos; have := rho_lt_sig1 s
  refine ⟨?_, ?_⟩
  · unfold aTw; rw [aW_of_ge s (by linarith), mul_zero, Circle.exp_zero]
  · unfold aTw; rw [aW_of_le s (by linarith), mul_one, exp_two_pi_epsilon]

/-- The twist profile at time `t`: from `hopfTwist` to `aTw`. -/
def prof (t : unitInterval) (σ : ℝ) : ℝ := (1 - (t : ℝ)) * hopfTwist s σ + (t : ℝ) * aTw s σ

theorem adm_prof (t : unitInterval) : Adm (prof s t) := by
  have hg := gap_pos
  have hA := adm_aTw s
  have h1 : hopfTwist s gap = 0 := by unfold hopfTwist; rw [weight_of_ge (by linarith)]; ring
  have h2 : hopfTwist s (-gap) = 2 * Real.pi * epsilon s := by unfold hopfTwist; rw [weight_of_le (by linarith)]; ring
  have h3 : aTw s gap = 0 := by
    unfold aTw; rw [aW_of_ge s (by linarith [sig2_lt_half_gap s])]; ring
  have h4 : aTw s (-gap) = 2 * Real.pi * epsilon s := by
    unfold aTw; rw [aW_of_le s (by linarith [rho_lt_sig1 s, rho_pos s])]; ring
  refine ⟨?_, ?_⟩
  · unfold prof; rw [h1, h3]; simp
  · unfold prof; rw [h2, h4, show (1 - (t : ℝ)) * (2 * Real.pi * epsilon s) + (t : ℝ) * (2 * Real.pi * epsilon s) =
      2 * Real.pi * epsilon s by ring, exp_two_pi_epsilon]

theorem continuous_prof : Continuous (fun q : unitInterval × ℝ => prof s q.1 q.2) := by
  unfold prof
  have := continuous_hopfTwist s; have := continuous_aTw s
  fun_prop

/-- **The profile isotopy** `τ ≃ τ_a`. -/
def twIso : Iso (Page s) where
  H t := twistHomeo s ((continuous_prof s).comp (continuous_const.prodMk continuous_id)) (adm_prof s t)
  cont := continuous_twistBy_family s (continuous_prof s) (adm_prof s)
  cont_symm := by
    have hc : Continuous (fun q : unitInterval × ℝ => -prof s q.1 q.2) := (continuous_prof s).neg
    exact continuous_twistBy_family s (f := fun t σ => -prof s t σ) hc (fun t => (adm_prof s t).neg)

theorem twIso_apply (t : unitInterval) (p : Page s) : (twIso s).H t p = twistBy s (prof s t) p := rfl

theorem twIso_zero (p : Page s) : (twIso s).H 0 p = pageTau s p := by
  rw [twIso_apply, pageTau_eq_twistBy]
  congr 1
  funext σ; unfold prof; simp

theorem twIso_one (p : Page s) : (twIso s).H 1 p = twistBy s (aTw s) p := by
  rw [twIso_apply]
  congr 1
  funext σ; unfold prof; simp

theorem twIso_outPart (t : unitInterval) {p : Page s} (hp : p ∈ outPart s) : (twIso s).H t p = p :=
  twistBy_outPart s (adm_prof s t) hp

end Poincare4D.ActualBoundaryPsi
