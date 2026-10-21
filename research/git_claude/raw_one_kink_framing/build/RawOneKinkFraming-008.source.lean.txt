import RawOneKinkFramingTarget
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair
import Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment
import Poincare4D.ExplicitPeriodicTube
import Poincare4D.FiniteOuterTorusTwist

/-!
# CL-CASSON-RAW-ONE-KINK-FRAMING: exposed old-tube contract and old/explicit comparison

The frozen target `rawOneKinkFillingMarkedTarget` (`RawOneKinkFramingTarget.lean`) is about the
RAW `FiniteKinkActualChildren.Next`. Its parent leg is `FiniteKinkGeneratorTubes.tube`, which is a
transport and two radius restrictions of
`BoundaryPeriodicTube.tube negative := (exists_closedDisk_tube negative).choose_spec.choose_spec.choose`.
The only further choices on that path (`BoundaryProtectedTube.radius`,
`FiniteKinkGeneratorTubes.radius`) select radii by norm conditions.

## A. Full-parameter ambiguity of the exposed contract (unconditional)

`OldTubeContract` is literally the body of `BoundaryPeriodicTube.exists_closedDisk_tube`
(`exposed_contract` typechecks against it), and `tube_contract` is the chosen tube's spec. The
contract consists of:
- a closed embedding;
- center circle equal to `coreCircle`;
- an open embedding on the open-disk interior.

We prove:
- `OldTubeContract.comp_twist`: the contract is invariant under every integer normal twist
  `productTwist δ hδ m`.
- `OldTubeContract.range_comp_twist`: each twist has exactly the same image.
- `comp_twist_injective`: different integers give different full parametrizations.
- `explicitTube_contract`: the literal explicit periodic tube `ExplicitPeriodicTube.tube` satisfies
  the same contract.

So the exposed contract admits a ℤ-torsor of pairwise distinct witnesses with identical core and
identical image. The explicit tube and each of its integer twists are among them.

## B. The missing primitive and the Core reduction to the frozen target (conditional)

`OldExplicitAmbientComparison sign` asks for a self-homeomorphism Ψ of the actual parent plumbing
such that:
- Ψ fixes the whole corrected outer marking;
- Ψ carries every OLD chosen attaching map onto the explicit one, on all parameters.

`candidateFiniteCancellation_of_comparison` turns it into a homeomorphism of adjunction spaces
`FilledParent sign ≃ₜ ArbitraryFinite.Filled sign`, and composes it with the already proved finite
corrected theorem `ArbitraryFinite.exists_actual_finite_marked_pair`. For zero-kink children only,
the child correction integer is `0`, so `correctedChildMark = childMark` holds literally
(`correctedChildMark_zeroKink`). This is NOT the general child-mark equation.

This is a conditional Core result with the named hypothesis `OldExplicitAmbientComparison`. It is
not a proof of the frozen target, of Freedman's footnote 8, or of any Casson standardness.

## C. Child-sign dependence of the raw effective leg (unconditional)

`raw_effective_legs_ne` concerns one-kink children of opposite sign under the same raw leg
`attachMap parentSign (fun _ => 1) k`. In terms of the corrected child mark, the raw gluing uses
`attachMap ∘ markingTwist childSign`, with corrections `2` and `-2`. These effective legs agree on
the core (`raw_effective_legs_core`) but are different full-parameter maps.

This is a finite source-level fact. It does not prove that any candidate pair is non-standard.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.RawOneKinkFraming

open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open FiniteOuterTorusTwist (productTwist phaseCoordinate productTwist_phase productTwist_normal
  productTwist_center)

/-! ### A. The exposed old-tube contract and its integer-twist ambiguity -/

/-- Literally the body of `BoundaryPeriodicTube.exists_closedDisk_tube`. -/
def OldTubeContract (negative : Bool) (δ : ℝ) (hδ : 0 < δ)
    (G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative)) : Prop :=
  IsClosedEmbedding G ∧
    (∀ z, G (z, ⟨0, by simp [hδ.le]⟩) = BoundaryPeriodicFamily.coreCircle negative z) ∧
    IsOpenEmbedding (fun p : loopCircle × ball (0 : Plane) δ =>
      G (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩))

/-- The existential from which the old tube is chosen is exactly `OldTubeContract`. -/
theorem exposed_contract (negative : Bool) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      ∃ G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative),
        OldTubeContract negative δ hδ G :=
  BoundaryPeriodicTube.exists_closedDisk_tube negative

/-- The actual chosen old tube satisfies the contract, and this is all that is exposed about it. -/
theorem tube_contract (negative : Bool) :
    OldTubeContract negative (BoundaryPeriodicTube.radius negative)
      (BoundaryPeriodicTube.radius_pos negative) (BoundaryPeriodicTube.tube negative) :=
  (BoundaryPeriodicTube.exists_closedDisk_tube negative).choose_spec.choose_spec.choose_spec

/-- The literal explicit periodic tube satisfies the same contract. -/
theorem explicitTube_contract (negative : Bool) :
    OldTubeContract negative (ExplicitPeriodicTube.radius negative)
      (ExplicitPeriodicTube.radius_pos negative) (ExplicitPeriodicTube.tube negative) :=
  ⟨ExplicitPeriodicTube.isClosedEmbedding_tube negative,
    ExplicitPeriodicTube.tube_center negative,
    ExplicitPeriodicTube.isOpenEmbedding_interiorTube negative⟩

theorem norm_twist_mul (z : loopCircle) (m : ℤ) (x : Plane) :
    ‖((phaseCoordinate z ^ m : Circle) : Plane) * x‖ = ‖x‖ := by
  rw [norm_mul, Circle.norm_coe, one_mul]

theorem continuous_twistFactor (m : ℤ) :
    Continuous (fun z : loopCircle => ((phaseCoordinate z ^ m : Circle) : Plane)) :=
  continuous_subtype_val.comp (phaseCoordinate.continuous.zpow m)

/-- The integer normal twist on the OPEN solid torus. -/
def ballTwist (δ : ℝ) (m : ℤ) :
    (loopCircle × ball (0 : Plane) δ) ≃ₜ (loopCircle × ball (0 : Plane) δ) where
  toFun p := (p.1, ⟨((phaseCoordinate p.1 ^ m : Circle) : Plane) * (p.2 : Plane), by
    rw [mem_ball_zero_iff, norm_twist_mul]
    exact mem_ball_zero_iff.mp p.2.2⟩)
  invFun p := (p.1, ⟨((phaseCoordinate p.1 ^ (-m) : Circle) : Plane) * (p.2 : Plane), by
    rw [mem_ball_zero_iff, norm_twist_mul]
    exact mem_ball_zero_iff.mp p.2.2⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ((phaseCoordinate p.1 ^ (-m) : Circle) : Plane) *
      (((phaseCoordinate p.1 ^ m : Circle) : Plane) * (p.2 : Plane)) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  right_inv p := by
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change ((phaseCoordinate p.1 ^ m : Circle) : Plane) *
      (((phaseCoordinate p.1 ^ (-m) : Circle) : Plane) * (p.2 : Plane)) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  continuous_toFun := continuous_fst.prodMk
    (((continuous_twistFactor m).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _)
  continuous_invFun := continuous_fst.prodMk
    (((continuous_twistFactor (-m)).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd) |>.subtype_mk _)

/-- The integer normal twist of the closed solid torus, as a continuous map. -/
abbrev twistMap (δ : ℝ) (hδ : 0 < δ) (m : ℤ) :
    C(loopCircle × closedBall (0 : Plane) δ, loopCircle × closedBall (0 : Plane) δ) :=
  (productTwist δ hδ m :
    C(loopCircle × closedBall (0 : Plane) δ, loopCircle × closedBall (0 : Plane) δ))

theorem twistMap_apply (δ : ℝ) (hδ : 0 < δ) (m : ℤ) (p : loopCircle × closedBall (0 : Plane) δ) :
    twistMap δ hδ m p = productTwist δ hδ m p := rfl

theorem coe_twistMap (δ : ℝ) (hδ : 0 < δ) (m : ℤ) :
    ⇑(twistMap δ hδ m) = ⇑(productTwist δ hδ m) := ContinuousMap.coe_coe _

namespace OldTubeContract

variable {negative : Bool} {δ : ℝ} {hδ : 0 < δ}
  {G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative)}

/-- Every integer normal twist of a contract witness is again a contract witness. -/
theorem comp_twist (hG : OldTubeContract negative δ hδ G) (m : ℤ) :
    OldTubeContract negative δ hδ (G.comp (twistMap δ hδ m)) := by
  refine ⟨?_, fun z => ?_, ?_⟩
  · rw [ContinuousMap.coe_comp, coe_twistMap]
    exact hG.1.comp (productTwist δ hδ m).isClosedEmbedding
  · rw [ContinuousMap.comp_apply, twistMap_apply, productTwist_center]
    exact hG.2.1 z
  · have heq : (fun p : loopCircle × ball (0 : Plane) δ =>
        (G.comp (twistMap δ hδ m)) (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩)) =
        (fun p : loopCircle × ball (0 : Plane) δ =>
          G (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩)) ∘ ballTwist δ m := by
      funext p
      rw [Function.comp_apply, ContinuousMap.comp_apply, twistMap_apply]
      congr 1
      apply Prod.ext
      · exact productTwist_phase _ _ _ _
      · apply Subtype.ext
        rw [productTwist_normal]
        rfl
    rw [heq]
    exact hG.2.2.comp (ballTwist δ m).isOpenEmbedding

/-- The twisted witnesses have exactly the same image. -/
theorem range_comp_twist (m : ℤ) :
    range (G.comp (twistMap δ hδ m)) = range G := by
  rw [ContinuousMap.coe_comp, coe_twistMap]
  exact (productTwist δ hδ m).surjective.range_comp G

end OldTubeContract

/-- A unit complex number that is not killed by a nonzero integer power. -/
theorem exists_zpow_ne_one {d : ℤ} (hd : d ≠ 0) : ∃ c : Circle, c ^ d ≠ 1 := by
  refine ⟨Circle.exp (Real.pi / d), ?_⟩
  rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hd)]
  exact Circle.exp_pi_ne_one

/-- Different integers give different full parametrizations of any injective witness. -/
theorem comp_twist_injective {negative : Bool} {δ : ℝ} (hδ : 0 < δ)
    {G : C(loopCircle × closedBall (0 : Plane) δ, BoundarySpace negative)} (hG : Injective G) :
    Injective (fun m : ℤ => G.comp (twistMap δ hδ m)) := by
  intro m l hml
  by_contra hne
  obtain ⟨c, hc⟩ := exists_zpow_ne_one (sub_ne_zero.mpr hne)
  let x : closedBall (0 : Plane) δ := ⟨(δ : Plane), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hδ.le]⟩
  have h1 : G (productTwist δ hδ m (phaseCoordinate.symm c, x)) =
      G (productTwist δ hδ l (phaseCoordinate.symm c, x)) := by
    have h := DFunLike.congr_fun hml (phaseCoordinate.symm c, x)
    simpa only [ContinuousMap.comp_apply, twistMap_apply] using h
  have hpt := hG h1
  have hnorm : ((productTwist δ hδ m (phaseCoordinate.symm c, x)).2 : Plane) =
      ((productTwist δ hδ l (phaseCoordinate.symm c, x)).2 : Plane) :=
    congrArg (fun p : loopCircle × closedBall (0 : Plane) δ => (p.2 : Plane)) hpt
  rw [productTwist_normal, productTwist_normal, Homeomorph.apply_symm_apply] at hnorm
  have hx : ((δ : ℝ) : Plane) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hcl : ((c ^ m : Circle) : Plane) = ((c ^ l : Circle) : Plane) :=
    mul_right_cancel₀ hx hnorm
  apply hc
  rw [zpow_sub, Subtype.ext hcl, mul_inv_cancel]

/-- Packaged ambiguity for the ACTUAL chosen old tube: all its integer twists satisfy the full
exposed contract, with the same core and image, and they are pairwise distinct. -/
theorem oldTube_full_parameter_ambiguity (negative : Bool) :
    (∀ m : ℤ, OldTubeContract negative (BoundaryPeriodicTube.radius negative)
        (BoundaryPeriodicTube.radius_pos negative)
        ((BoundaryPeriodicTube.tube negative).comp
          (twistMap _ (BoundaryPeriodicTube.radius_pos negative) m)) ∧
      range ((BoundaryPeriodicTube.tube negative).comp
          (twistMap _ (BoundaryPeriodicTube.radius_pos negative) m)) =
        range (BoundaryPeriodicTube.tube negative)) ∧
    Injective (fun m : ℤ => (BoundaryPeriodicTube.tube negative).comp
      (twistMap _ (BoundaryPeriodicTube.radius_pos negative) m)) :=
  ⟨fun m => ⟨(tube_contract negative).comp_twist m, OldTubeContract.range_comp_twist m⟩,
    comp_twist_injective _ (tube_contract negative).1.injective⟩

/-- The same for the literal explicit tube: each integer twist of it is an admissible value of the
old choice, so the exposed contract cannot single out its framing. -/
theorem explicitTube_twists_admissible (negative : Bool) :
    (∀ m : ℤ, OldTubeContract negative (ExplicitPeriodicTube.radius negative)
        (ExplicitPeriodicTube.radius_pos negative)
        ((ExplicitPeriodicTube.tube negative).comp
          (twistMap _ (ExplicitPeriodicTube.radius_pos negative) m))) ∧
    Injective (fun m : ℤ => (ExplicitPeriodicTube.tube negative).comp
      (twistMap _ (ExplicitPeriodicTube.radius_pos negative) m)) :=
  ⟨fun m => (explicitTube_contract negative).comp_twist m,
    comp_twist_injective _ (explicitTube_contract negative).1.injective⟩

/-! ### B. The exact missing comparison primitive and the Core reduction -/

section Comparison

variable {n : ℕ} (sign : Fin n → Bool)

/-- The missing old/explicit framed comparison. It asks for an ambient self-homeomorphism of the
actual parent plumbing such that:
- it fixes every point of the corrected outer marking;
- it carries every OLD chosen attaching map onto the explicit attaching map, on the entire solid
  torus.

This is a precise geometric obligation. It is not assumed anywhere. -/
def OldExplicitAmbientComparison : Prop :=
  ∃ Ψ : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
    (∀ k a, Ψ (FiniteKinkActualChildren.attachMap sign (fun _ => 0) k a) =
      CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a) ∧
    ∀ p, Ψ (FiniteCorrectedOuterMark.correctedMark sign p) =
      FiniteCorrectedOuterMark.correctedMark sign p

/-- For ZERO-kink children the child correction integer is `0`, so the corrected child mark is the
raw child mark. This is not the general (twisted) child-mark equation. -/
theorem correctedChildMark_zeroKink
    (a : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0)) :
    CoreFramedTubeBridge.correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a =
      FiniteKinkMarkedAttachment.childMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a := by
  rcases a with ⟨k, a⟩
  change (⟨k, FiniteKinkPlumbing.outerMark Fin.elim0
      (FiniteOuterTorusTwist.outerTwist 0 (FiniteCorrectedOuterMark.correction
        (Fin.elim0 : Fin 0 → Bool)) a)⟩ :
      FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))) = _
  rw [FiniteCorrectedOuterMark.correction_zero_kinks, FiniteOuterTorusTwist.outerTwist_zero]
  rfl

variable (Ψ : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign)

/-- On the disjoint sum: children unchanged, parent moved by `Ψ`, into the corrected filling. -/
def forwardSum (u : FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) ⊕
    FiniteKinkPlumbing.Space sign) : CassonDesignRealization.ArbitraryFinite.Filled sign :=
  adjunctionMk (CoreFramedTubeBridge.correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark
      (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))) (Sum.map id Ψ u)

/-- On the disjoint sum: children unchanged, parent moved by `Ψ⁻¹`, into the raw filling. -/
def backwardSum (u : FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) ⊕
    FiniteKinkPlumbing.Space sign) : CoreCassonTarget.FilledParent sign :=
  adjunctionMk (FiniteKinkMarkedAttachment.childMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark
      (FiniteKinkActualChildren.attachMap sign (fun _ => 0))) (Sum.map id Ψ.symm u)

variable {sign Ψ}
variable (hattach : ∀ k a, Ψ (FiniteKinkActualChildren.attachMap sign (fun _ => 0) k a) =
  CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a)
include hattach

theorem forwardSum_rel (u v)
    (h : adjunctionRel (FiniteKinkMarkedAttachment.childMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
      (FiniteKinkMarkedAttachment.parentMark (FiniteKinkActualChildren.attachMap sign (fun _ => 0))) u v) :
    forwardSum sign Ψ u = forwardSum sign Ψ v := by
  have key : ∀ a : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0),
      forwardSum sign Ψ (Sum.inl (FiniteKinkMarkedAttachment.childMark
        (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a)) =
      forwardSum sign Ψ (Sum.inr (FiniteKinkMarkedAttachment.parentMark
        (FiniteKinkActualChildren.attachMap sign (fun _ => 0)) a)) := by
    rintro ⟨k, a⟩
    change adjunctionMk _ _ (Sum.inl (FiniteKinkMarkedAttachment.childMark
        (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) ⟨k, a⟩)) =
      adjunctionMk _ _ (Sum.inr (Ψ (FiniteKinkActualChildren.attachMap sign (fun _ => 0) k a)))
    rw [← correctedChildMark_zeroKink, hattach]
    exact adjunction_coherence _ _ (⟨k, a⟩ : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0))
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact key a
  · exact (key a).symm

theorem backwardSum_rel (u v)
    (h : adjunctionRel (CoreFramedTubeBridge.correctedChildMark
        (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
      (FiniteKinkMarkedAttachment.parentMark
        (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0))) u v) :
    backwardSum sign Ψ u = backwardSum sign Ψ v := by
  have key : ∀ a : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0),
      backwardSum sign Ψ (Sum.inl (CoreFramedTubeBridge.correctedChildMark
        (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a)) =
      backwardSum sign Ψ (Sum.inr (FiniteKinkMarkedAttachment.parentMark
        (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0)) a)) := by
    rintro ⟨k, a⟩
    change adjunctionMk _ _ (Sum.inl (CoreFramedTubeBridge.correctedChildMark
        (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) ⟨k, a⟩)) =
      adjunctionMk _ _ (Sum.inr (Ψ.symm (CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a)))
    rw [correctedChildMark_zeroKink, ← hattach, Homeomorph.symm_apply_apply]
    exact adjunction_coherence _ _ (⟨k, a⟩ : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0))
  rcases h with ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact key a
  · exact (key a).symm

/-- The raw filled parent and the corrected filled parent are homeomorphic as soon as the old and
explicit attaching maps are ambiently comparable. Children are fixed; the parent moves by `Ψ`. -/
def comparisonHomeomorph :
    CoreCassonTarget.FilledParent sign ≃ₜ CassonDesignRealization.ArbitraryFinite.Filled sign where
  toFun := Quot.lift (forwardSum sign Ψ) (forwardSum_rel hattach)
  invFun := Quot.lift (backwardSum sign Ψ) (backwardSum_rel hattach)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk u =>
      rcases u with c | q
      · rfl
      · change adjunctionMk _ _ (Sum.inr (Ψ.symm (Ψ q))) = adjunctionMk _ _ (Sum.inr q)
        rw [Homeomorph.symm_apply_apply]
  right_inv := by
    intro x
    induction x using Quot.ind with
    | mk u =>
      rcases u with c | q
      · rfl
      · change adjunctionMk _ _ (Sum.inr (Ψ (Ψ.symm q))) = adjunctionMk _ _ (Sum.inr q)
        rw [Homeomorph.apply_symm_apply]
  continuous_toFun := continuous_adjunction_lift _ _ _
    ((continuous_adjunctionMk _ _).comp (continuous_id.sumMap Ψ.continuous))
  continuous_invFun := continuous_adjunction_lift _ _ _
    ((continuous_adjunctionMk _ _).comp (continuous_id.sumMap Ψ.symm.continuous))

theorem comparisonHomeomorph_parent (q : FiniteKinkPlumbing.Space sign) :
    comparisonHomeomorph hattach
        (FiniteKinkActualChildren.parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0) q) =
      CassonDesignRealization.ArbitraryFinite.parentIn sign (Ψ q) := rfl

omit hattach in
/-- Core reduction: the exact comparison primitive yields the raw marked filling, for any number of
generators, by reusing the already proved corrected finite theorem through `comparisonHomeomorph`. -/
theorem candidateFiniteCancellation_of_comparison (h : OldExplicitAmbientComparison sign) :
    CoreCassonTarget.CandidateFiniteCancellation sign := by
  obtain ⟨Ψ, hatt, hmark⟩ := h
  obtain ⟨H, hH⟩ := CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair sign
  refine ⟨(comparisonHomeomorph hatt).trans H, fun a => ?_⟩
  rw [Homeomorph.trans_apply, comparisonHomeomorph_parent, hmark]
  exact hH a

end Comparison

/-! ### C. Child-sign dependence of the raw effective parent leg (unconditional)

In the raw gluing, a corrected child point `a` is identified with the OLD leg at
`markingTwist childSign a` (`CoreCassonTarget.raw_attachment_on_corrected_mark`). The old leg
`attachMap parentSign count k` does not depend on `childSign`, but `markingTwist` does. For one-kink
children of opposite sign, the corrections are `2` and `-2`. The two raw effective legs agree on the
core and differ on the full solid torus. By contrast, the corrected scheme glues to the
child-sign-independent `explicitAttachMap`. -/

theorem correction_oneKink_true :
    FiniteCorrectedOuterMark.correction (fun _ : Fin 1 => true) = 2 := by
  simp [FiniteCorrectedOuterMark.correction]

theorem correction_oneKink_false :
    FiniteCorrectedOuterMark.correction (fun _ : Fin 1 => false) = -2 := by
  simp [FiniteCorrectedOuterMark.correction]

/-- The raw effective legs for the two one-kink child signs agree on the whole core circle. -/
theorem raw_effective_legs_core {m : ℕ} (parentSign : Fin m → Bool) (k : Fin m)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    FiniteKinkActualChildren.attachMap parentSign (fun _ => 1) k
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => true) (z, GlobalPlumbingCore.normalZero)) =
      FiniteKinkActualChildren.attachMap parentSign (fun _ => 1) k
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => false) (z, GlobalPlumbingCore.normalZero)) := by
  rw [FiniteCorrectedOuterMark.markingTwist_center, FiniteCorrectedOuterMark.markingTwist_center]

/-- ...but differ as full-parameter maps of the outer solid torus. -/
theorem raw_effective_legs_ne {m : ℕ} (parentSign : Fin m → Bool) (k : Fin m) :
    (FiniteKinkActualChildren.attachMap parentSign (fun _ => 1) k) ∘
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => true)) ≠
      (FiniteKinkActualChildren.attachMap parentSign (fun _ => 1) k) ∘
        (FiniteCorrectedOuterMark.markingTwist (fun _ : Fin 1 => false)) := by
  intro h
  obtain ⟨c, hc⟩ := exists_zpow_ne_one (show (4 : ℤ) ≠ 0 by norm_num)
  let w : closedBall (0 : Plane) normalRadius := ⟨(normalRadius : Plane), by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]⟩
  let p : FiniteKinkPorts.OuterTorus 1 :=
    ((FiniteOuterCoordinates.circleCoordinate 1).symm (phaseCoordinate.symm c), w)
  have hp := (FiniteKinkActualChildren.isClosedEmbedding_attachMap parentSign (fun _ => 1) k).injective
    (congrFun h p)
  have hn := congrArg (fun q : FiniteKinkPorts.OuterTorus 1 => (q.2 : Plane)) hp
  simp only [p, FiniteCorrectedOuterMark.markingTwist_normal_parameter, correction_oneKink_true,
    correction_oneKink_false, Homeomorph.apply_symm_apply] at hn
  have hw : ((normalRadius : ℝ) : Plane) ≠ 0 := Complex.ofReal_ne_zero.mpr (by norm_num)
  have hcl : ((c ^ (2 : ℤ) : Circle) : Plane) = ((c ^ (-2 : ℤ) : Circle) : Plane) :=
    mul_right_cancel₀ hw hn
  apply hc
  have h4 : (4 : ℤ) = 2 - (-2) := by norm_num
  rw [h4, zpow_sub, Subtype.ext hcl, mul_inv_cancel]

/-- The frozen target is exactly the `n = 1` candidate finite cancellation. -/
theorem rawOneKinkTarget_iff :
    RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget ↔
      ∀ sign : Fin 1 → Bool, CoreCassonTarget.CandidateFiniteCancellation sign :=
  Iff.rfl

/-- Conditional (Core) form of the frozen target, with the missing primitive named. -/
theorem rawOneKinkFillingMarked_of_comparison
    (h : ∀ sign : Fin 1 → Bool, OldExplicitAmbientComparison sign) :
    RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget :=
  fun sign => candidateFiniteCancellation_of_comparison (h sign)

end Poincare4D.RawOneKinkFraming
