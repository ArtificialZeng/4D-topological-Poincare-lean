import ActualCapRelativeExtension

/-! Arbitrary simultaneous relative actions on all original finite child caps.
The whole original parent piece remains the identity. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualCapFamilyExtension
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing CoreFramedTubeBridge
open CassonDesignRealization.ArbitraryFinite (CompactHandle Filled finitePair parentIn)
open CassonDesignRealization.ArbitraryTree (capCoordinates cap block)
open ActualMultiChildFramed (parentOuterN)
open ActualCapRelativeExtension (FixesOuter ZeroChildren zeroChildAction
  zeroChildAction_coordinates zeroChildAction_mark fixesOuter_symm extendCap
  extendCap_cap extendCap_other_cap extendCap_block extendCap_outside extendCap_range)

variable {n : ℕ}

def familyChildrenAction (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k)) :
    ZeroChildren n ≃ₜ ZeroChildren n where
  toFun a := ⟨a.1, zeroChildAction (m a.1) (h a.1) a.2⟩
  invFun a := ⟨a.1, (zeroChildAction (m a.1) (h a.1)).symm a.2⟩
  left_inv := by
    rintro ⟨k, x⟩
    exact congrArg (Sigma.mk k) ((zeroChildAction (m k) (h k)).symm_apply_apply x)
  right_inv := by
    rintro ⟨k, x⟩
    exact congrArg (Sigma.mk k) ((zeroChildAction (m k) (h k)).apply_symm_apply x)
  continuous_toFun := continuous_sigma fun k =>
    continuous_sigmaMk.comp (zeroChildAction (m k) (h k)).continuous
  continuous_invFun := continuous_sigma fun k =>
    continuous_sigmaMk.comp (zeroChildAction (m k) (h k)).symm.continuous

theorem familyChildrenAction_mark (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k))
    (a : FiniteKinkMarkedAttachment.Trace (fun _ : Fin n => 0)) :
    familyChildrenAction m h (correctedChildMark
      (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a) =
    correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)) a := by
  rcases a with ⟨k, a⟩
  exact congrArg (Sigma.mk k) (zeroChildAction_mark (m k) (h k) (hh k) a)

def filledFamilyExtension (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) : Filled sign ≃ₜ Filled sign :=
  adjunctionHomeomorph
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
    (correctedChildMark (fun _ : Fin n => (Fin.elim0 : Fin 0 → Bool)))
    (FiniteKinkMarkedAttachment.parentMark (explicitAttachMap sign (fun _ => 0)))
    (Equiv.refl _) (familyChildrenAction m h) (Homeomorph.refl _)
    (familyChildrenAction_mark m h hh) (fun _ => rfl)

theorem filledFamilyExtension_parent (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (p : FiniteKinkPlumbing.Space sign) :
    filledFamilyExtension sign m h hh (parentIn sign p) = parentIn sign p := rfl

theorem filledFamilyExtension_child (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (a : ZeroChildren n) :
    filledFamilyExtension sign m h hh
      (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0) a) =
    childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
      (familyChildrenAction m h a) := rfl

/-- Simultaneous whole-child relative extension in the same original parent. -/
def extendFamily (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) : CompactHandle n ≃ₜ CompactHandle n :=
  (finitePair sign).symm.trans
    ((filledFamilyExtension sign m h hh).trans (finitePair sign))

theorem extendFamily_cap (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (k : Fin n) (x : CompactHandle (m k)) :
    extendFamily sign m h hh (cap sign k (m k) x) = cap sign k (m k) (h k x) := by
  change finitePair sign (filledFamilyExtension sign m h hh
    ((finitePair sign).symm (finitePair sign
      (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
        ⟨k, capCoordinates (m k) x⟩)))) = _
  rw [Homeomorph.symm_apply_apply, filledFamilyExtension_child]
  change finitePair sign (childrenInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    ⟨k, zeroChildAction (m k) (h k) (capCoordinates (m k) x)⟩) = _
  rw [zeroChildAction_coordinates]
  rfl

theorem extendFamily_block (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (p : FiniteKinkPlumbing.Space sign) :
    extendFamily sign m h hh (block sign p) = block sign p := by
  change finitePair sign (filledFamilyExtension sign m h hh
    ((finitePair sign).symm (finitePair sign (parentIn sign p)))) = _
  rw [Homeomorph.symm_apply_apply, filledFamilyExtension_parent]
  rfl

theorem extendFamily_outer (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (a : FiniteKinkPorts.OuterTorus n) :
    extendFamily sign m h hh (parentOuterN a).val = (parentOuterN a).val := by
  change extendFamily sign m h hh
    (⟨a.1, sphere_subset_closedBall a.1.property⟩, a.2) = _
  rw [← CassonDesignRealization.ArbitraryTree.block_outer sign a, extendFamily_block]
  exact CassonDesignRealization.ArbitraryTree.block_outer sign a

theorem extendFamily_outside (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (x : CompactHandle n)
    (hx : x ∉ ⋃ k, range (cap sign k (m k))) :
    extendFamily sign m h hh x = x := by
  have hc : x ∈ range (block sign) ∪ ⋃ k, range (cap sign k (m k)) := by
    rw [CassonDesignRealization.ArbitraryTree.block_caps_cover sign m]
    trivial
  rcases hc with ⟨p, rfl⟩ | hc
  · exact extendFamily_block sign m h hh p
  · exact (hx hc).elim

/-- Original cap/block determination, usable by the finite-depth consumer. -/
theorem homeomorph_ext (sign : Fin n → Bool) (m : Fin n → ℕ)
    (E F : CompactHandle n ≃ₜ CompactHandle n)
    (hB : ∀ p, E (block sign p) = F (block sign p))
    (hC : ∀ k x, E (cap sign k (m k) x) = F (cap sign k (m k) x)) : E = F := by
  apply Homeomorph.ext
  intro x
  have hc : x ∈ range (block sign) ∪ ⋃ k, range (cap sign k (m k)) := by
    rw [CassonDesignRealization.ArbitraryTree.block_caps_cover sign m]
    trivial
  rcases hc with ⟨p, rfl⟩ | hc
  · exact hB p
  · obtain ⟨k, y, rfl⟩ := mem_iUnion.mp hc
    exact hC k y

theorem extendFamily_symm_cap (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (k : Fin n) (x : CompactHandle (m k)) :
    (extendFamily sign m h hh).symm (cap sign k (m k) x) =
      cap sign k (m k) ((h k).symm x) := by
  apply (extendFamily sign m h hh).injective
  rw [Homeomorph.apply_symm_apply, extendFamily_cap, Homeomorph.apply_symm_apply]

theorem extendFamily_symm_block (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (p : FiniteKinkPlumbing.Space sign) :
    (extendFamily sign m h hh).symm (block sign p) = block sign p := by
  apply (extendFamily sign m h hh).injective
  rw [Homeomorph.apply_symm_apply, extendFamily_block]

theorem extendFamily_symm (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) :
    (extendFamily sign m h hh).symm = extendFamily sign m
      (fun k => (h k).symm) (fun k => fixesOuter_symm (h k) (hh k)) := by
  apply homeomorph_ext sign m
  · intro p
    rw [extendFamily_symm_block, extendFamily_block]
  · intro k x
    rw [extendFamily_symm_cap, extendFamily_cap]

theorem fixesOuter_trans {m : ℕ} (h g : CompactHandle m ≃ₜ CompactHandle m)
    (hh : FixesOuter h) (hg : FixesOuter g) : FixesOuter (h.trans g) := by
  intro a
  change g (h (parentOuterN a).val) = _
  rw [hh a, hg a]

/-- The simultaneous extension respects actual pointwise child composition. -/
theorem extendFamily_trans (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h g : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (hg : ∀ k, FixesOuter (g k)) :
    (extendFamily sign m h hh).trans (extendFamily sign m g hg) =
      extendFamily sign m (fun k => (h k).trans (g k))
        (fun k => fixesOuter_trans (h k) (g k) (hh k) (hg k)) := by
  apply homeomorph_ext sign m
  · intro p
    change extendFamily sign m g hg (extendFamily sign m h hh (block sign p)) = _
    rw [extendFamily_block, extendFamily_block, extendFamily_block]
  · intro k x
    change extendFamily sign m g hg
      (extendFamily sign m h hh (cap sign k (m k) x)) = _
    rw [extendFamily_cap, extendFamily_cap, extendFamily_cap]
    rfl

theorem extendFamily_refl (sign : Fin n → Bool) (m : Fin n → ℕ) :
    extendFamily sign m (fun _ => Homeomorph.refl _)
      (fun _ _ => rfl) = Homeomorph.refl _ := by
  apply homeomorph_ext sign m
  · intro p
    exact extendFamily_block sign m _ _ p
  · intro k x
    exact extendFamily_cap sign m _ _ k x

/-- For an empty original port family, every permitted action is identity. -/
theorem extendFamily_zero (sign : Fin 0 → Bool) (m : Fin 0 → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) : extendFamily sign m h hh = Homeomorph.refl _ := by
  apply homeomorph_ext sign m
  · intro p
    exact extendFamily_block sign m h hh p
  · intro k
    exact Fin.elim0 k

/-- Whole original child regions are preserved by their simultaneous action. -/
theorem extendFamily_range (sign : Fin n → Bool) (m : Fin n → ℕ)
    (h : ∀ k, CompactHandle (m k) ≃ₜ CompactHandle (m k))
    (hh : ∀ k, FixesOuter (h k)) (k : Fin n) :
    extendFamily sign m h hh '' range (cap sign k (m k)) = range (cap sign k (m k)) := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨h k y, (extendFamily_cap sign m h hh k y).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨cap sign k (m k) ((h k).symm y), ⟨(h k).symm y, rfl⟩, ?_⟩
    rw [extendFamily_cap, Homeomorph.apply_symm_apply]

/-- Distinct original port actions commute as actual ambient homeomorphisms.
The child counts may differ. The proof uses the old whole-cap and support laws. -/
theorem extendCap_commute (sign : Fin n → Bool) (k l : Fin n) (hkl : k ≠ l)
    (m q : ℕ) (h : CompactHandle m ≃ₜ CompactHandle m)
    (g : CompactHandle q ≃ₜ CompactHandle q) (hh : FixesOuter h) (hg : FixesOuter g) :
    (extendCap sign k m h hh).trans (extendCap sign l q g hg) =
      (extendCap sign l q g hg).trans (extendCap sign k m h hh) := by
  apply Homeomorph.ext
  intro x
  change extendCap sign l q g hg (extendCap sign k m h hh x) =
    extendCap sign k m h hh (extendCap sign l q g hg x)
  by_cases hk : x ∈ range (cap sign k m)
  · obtain ⟨y, rfl⟩ := hk
    rw [extendCap_cap, extendCap_other_cap sign l q g hg k hkl,
      extendCap_other_cap sign l q g hg k hkl, extendCap_cap]
  · by_cases hl : x ∈ range (cap sign l q)
    · obtain ⟨y, rfl⟩ := hl
      rw [extendCap_other_cap sign k m h hh l hkl.symm, extendCap_cap,
        extendCap_other_cap sign k m h hh l hkl.symm]
    · rw [extendCap_outside sign k m h hh x hk,
        extendCap_outside sign l q g hg x hl,
        extendCap_outside sign k m h hh x hk]

end Poincare4D.ActualCapFamilyExtension
