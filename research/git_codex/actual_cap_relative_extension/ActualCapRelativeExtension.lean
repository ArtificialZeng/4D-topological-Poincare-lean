import ActualMultiChildContract
import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps
import DifferentialGeometry.Topology.Attachment.Homeomorph

/-! Relative extension in the original filled finite adjunction. The sole
relative hypothesis fixes the child's complete original attaching solid torus.
The original parent piece is the identity; only one original child is changed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualCapRelativeExtension
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing CoreFramedTubeBridge
open CassonDesignRealization.ArbitraryFinite (CompactHandle Filled finitePair parentIn)
open CassonDesignRealization.ArbitraryTree (capCoordinates cap block)
open CassonMarkedFamily.Arbitrary (traceRescale)
open ActualMultiChildFramed (parentOuterN)

variable {n : ℕ}

/-- All closed normal parameters, including the rim, are fixed. -/
def FixesOuter {m : ℕ} (h : CompactHandle m ≃ₜ CompactHandle m) : Prop :=
  ∀ a : FiniteKinkPorts.OuterTorus m, h (parentOuterN a).val = (parentOuterN a).val

theorem fixesOuter_symm {m : ℕ} (h : CompactHandle m ≃ₜ CompactHandle m)
    (hh : FixesOuter h) : FixesOuter h.symm := by
  intro a
  apply h.injective
  rw [Homeomorph.apply_symm_apply, hh a]

abbrev ZeroChild := FiniteKinkPlumbing.Space (Fin.elim0 : Fin 0 → Bool)
abbrev ZeroChildren (n : ℕ) :=
  FiniteKinkMarkedAttachment.Children (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool))

/-- Conjugation through the original whole-child coordinates. -/
def zeroChildAction (m : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m) :
    ZeroChild ≃ₜ ZeroChild :=
  (capCoordinates m).symm.trans (h.trans (capCoordinates m))

theorem zeroChildAction_coordinates (m : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m)
    (x : CompactHandle m) :
    zeroChildAction m h (capCoordinates m x) = capCoordinates m (h x) := by
  simp [zeroChildAction]

/-- The given entire attaching torus is exactly the original quotient seam. -/
theorem zeroChildAction_mark (m : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m)
    (hh : FixesOuter h) (a : FiniteKinkPorts.OuterTorus 0) :
    zeroChildAction m h (FiniteCorrectedOuterMark.correctedMark Fin.elim0 a) =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 a := by
  let b := (traceRescale m).symm a
  have hb : capCoordinates m (parentOuterN b).val =
      FiniteCorrectedOuterMark.correctedMark Fin.elim0 a := by
    change capCoordinates m (⟨b.1, sphere_subset_closedBall b.1.property⟩, b.2) = _
    rw [ActualSignedRamifiedDesignBridge.capCoordinates_outer]
    simp [b]
  rw [← hb, zeroChildAction_coordinates, hh b]

/-- The actual child-coordinate action at a single original port. -/
def portAction (k : Fin n) (m : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m)
    (l : Fin n) : ZeroChild ≃ₜ ZeroChild :=
  if l = k then zeroChildAction m h else Homeomorph.refl _

def childrenAction (k : Fin n) (m : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m) :
    ZeroChildren n ≃ₜ ZeroChildren n where
  toFun a := ⟨a.1, portAction k m h a.1 a.2⟩
  invFun a := ⟨a.1, (portAction k m h a.1).symm a.2⟩
  left_inv := by
    rintro ⟨l, x⟩
    exact congrArg (Sigma.mk l) ((portAction k m h l).symm_apply_apply x)
  right_inv := by
    rintro ⟨l, x⟩
    exact congrArg (Sigma.mk l) ((portAction k m h l).apply_symm_apply x)
  continuous_toFun := continuous_sigma fun l =>
    continuous_sigmaMk.comp (portAction k m h l).continuous
  continuous_invFun := continuous_sigma fun l =>
    continuous_sigmaMk.comp (portAction k m h l).symm.continuous

theorem childrenAction_mark (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (a : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0)) :
    childrenAction k m h (correctedChildMark
      (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a) =
    correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a := by
  rcases a with ⟨l, a⟩
  change (⟨l, portAction k m h l (FiniteCorrectedOuterMark.correctedMark Fin.elim0 a)⟩ :
    ZeroChildren n) = ⟨l, FiniteCorrectedOuterMark.correctedMark Fin.elim0 a⟩
  apply congrArg (Sigma.mk l)
  by_cases hl : l = k
  · simpa [portAction, hl] using zeroChildAction_mark m h hh a
  · simp [portAction, hl]

/-- Original quotient universal property: parent identity and one child action. -/
def filledExtension (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h) :
    Filled sign ≃ₜ Filled sign :=
  adjunctionHomeomorph
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
    (Equiv.refl _) (childrenAction k m h) (Homeomorph.refl _)
    (childrenAction_mark k m h hh) (fun _ => rfl)

theorem filledExtension_parent (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (p : FiniteKinkPlumbing.Space sign) :
    filledExtension sign k m h hh (parentIn sign p) = parentIn sign p := rfl

theorem filledExtension_child (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (a : ZeroChildren n) :
    filledExtension sign k m h hh
      (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) a) =
    childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
      (childrenAction k m h a) := rfl

/-- Actual ambient extension in the original compact parent handle. -/
def extendCap (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h) :
    CompactHandle n ≃ₜ CompactHandle n :=
  (finitePair sign).symm.trans ((filledExtension sign k m h hh).trans (finitePair sign))

theorem extendCap_cap (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (x : CompactHandle m) :
    extendCap sign k m h hh (cap sign k m x) = cap sign k m (h x) := by
  change finitePair sign (filledExtension sign k m h hh
    ((finitePair sign).symm (finitePair sign
      (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) ⟨k, capCoordinates m x⟩)))) = _
  rw [Homeomorph.symm_apply_apply, filledExtension_child]
  change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, portAction k m h k (capCoordinates m x)⟩) = _
  have hp : portAction k m h k = zeroChildAction m h := by simp [portAction]
  rw [hp, zeroChildAction_coordinates]
  rfl

theorem extendCap_other_cap (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (l : Fin n) (hl : l ≠ k) (j : ℕ) (x : CompactHandle j) :
    extendCap sign k m h hh (cap sign l j x) = cap sign l j x := by
  change finitePair sign (filledExtension sign k m h hh
    ((finitePair sign).symm (finitePair sign
      (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) ⟨l, capCoordinates j x⟩)))) = _
  rw [Homeomorph.symm_apply_apply, filledExtension_child]
  change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨l, portAction k m h l (capCoordinates j x)⟩) = _
  have hp : portAction k m h l = Homeomorph.refl _ := by simp [portAction, hl]
  rw [hp, Homeomorph.refl_apply]
  rfl

theorem extendCap_block (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (p : FiniteKinkPlumbing.Space sign) :
    extendCap sign k m h hh (block sign p) = block sign p := by
  change finitePair sign (filledExtension sign k m h hh
    ((finitePair sign).symm (finitePair sign (parentIn sign p)))) = _
  rw [Homeomorph.symm_apply_apply, filledExtension_parent]
  rfl

theorem extendCap_outer (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (a : FiniteKinkPorts.OuterTorus n) :
    extendCap sign k m h hh (parentOuterN a).val = (parentOuterN a).val := by
  change extendCap sign k m h hh
    (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) = _
  rw [← CassonDesignRealization.ArbitraryTree.block_outer sign a, extendCap_block]
  exact CassonDesignRealization.ArbitraryTree.block_outer sign a

/-- The action has support in the actual entire selected cap, with no frontier input. -/
theorem extendCap_outside (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (x : CompactHandle n) (hx : x ∉ range (cap sign k m)) :
    extendCap sign k m h hh x = x := by
  have hc : x ∈ range (block sign) ∪ ⋃ l, range (cap sign l m) := by
    rw [CassonDesignRealization.ArbitraryTree.block_caps_cover sign (fun _ => m)]
    trivial
  rcases hc with ⟨p, rfl⟩ | hc
  · exact extendCap_block sign k m h hh p
  · obtain ⟨l, y, rfl⟩ := mem_iUnion.mp hc
    by_cases hl : l = k
    · subst l
      exact (hx ⟨y, rfl⟩).elim
    · exact extendCap_other_cap sign k m h hh l hl m y

theorem extendCap_symm_cap (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (x : CompactHandle m) :
    (extendCap sign k m h hh).symm (cap sign k m x) = cap sign k m (h.symm x) := by
  apply (extendCap sign k m h hh).injective
  rw [Homeomorph.apply_symm_apply, extendCap_cap, Homeomorph.apply_symm_apply]

theorem extendCap_symm_outside (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h)
    (x : CompactHandle n) (hx : x ∉ range (cap sign k m)) :
    (extendCap sign k m h hh).symm x = x := by
  apply (extendCap sign k m h hh).injective
  rw [Homeomorph.apply_symm_apply, extendCap_outside sign k m h hh x hx]

/-- The true inverse is precisely the same construction using h.symm. -/
theorem extendCap_symm (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h) :
    (extendCap sign k m h hh).symm =
      extendCap sign k m h.symm (fixesOuter_symm h hh) := by
  apply Homeomorph.ext
  intro x
  by_cases hx : x ∈ range (cap sign k m)
  · obtain ⟨y, rfl⟩ := hx
    rw [extendCap_symm_cap, extendCap_cap]
  · rw [extendCap_symm_outside sign k m h hh x hx,
      extendCap_outside sign k m h.symm (fixesOuter_symm h hh) x hx]

theorem extendCap_range (sign : Fin n → Bool) (k : Fin n) (m : ℕ)
    (h : CompactHandle m ≃ₜ CompactHandle m) (hh : FixesOuter h) :
    extendCap sign k m h hh '' range (cap sign k m) = range (cap sign k m) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨h y, (extendCap_cap sign k m h hh y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨cap sign k m (h.symm y), ⟨h.symm y, rfl⟩, ?_⟩
    rw [extendCap_cap, Homeomorph.apply_symm_apply]

/-- No relative extension at a nonexistent zero-parent port is asserted. -/
theorem no_zero_port (k : Fin 0) : False := Fin.elim0 k

end Poincare4D.ActualCapRelativeExtension
