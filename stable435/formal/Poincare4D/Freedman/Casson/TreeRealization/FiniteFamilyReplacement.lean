import Poincare4D.Freedman.Casson.TreeRealization.FinitePairTrace
import DifferentialGeometry.Topology.Attachment.Homeomorph

/-!
Replacement in a genuine ordinary adjunction. The host is fixed pointwise.
Both legs of every full solid-torus trace commute. No standardness or
homeomorphism is hidden in the definition of either quotient.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonGeneralConsumer
open Set Metric Topology
open DifferentialGeometry.Topology
open CassonStandardHandle CassonFiniteStandardPair
universe u v
variable {ι : Type u} {P : Type v} [TopologicalSpace P]

/-- The actual arbitrary-kink filling with one actual zero-kink child per generator.
It is not asserted to be standard. At kink count one it is definitionally the
original FiniteSingleCancellation.Filled object. -/
abbrev ZeroFilled {m : ℕ} (sign : Fin m → Bool) :=
  CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)

def filledOuterInclusion {m : ℕ} (sign : Fin m → Bool)
    (a : FiniteKinkPorts.OuterTorus m) : ZeroFilled sign :=
  CoreFramedTubeBridge.parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
    (FiniteCorrectedOuterMark.correctedMark sign a)

abbrev OriginalFamilyTrace (count : ι → ℕ) := Σ i, FiniteKinkPorts.OuterTorus (count i)
abbrev StandardFamilyTrace (ι : Type u) := Σ _ : ι, StandardTrace
abbrev FilledFamily {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool) := Σ i, ZeroFilled (sign i)
abbrev BidiskFamily (ι : Type u) := Σ _ : ι, Bidisk

def filledFamilyMark {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool) :
    OriginalFamilyTrace count → FilledFamily sign :=
  fun a => ⟨a.1, filledOuterInclusion (sign a.1) a.2⟩

def standardFamilyMark : StandardFamilyTrace ι → BidiskFamily ι :=
  fun a => ⟨a.1, standardAttaching a.2⟩

def familyParentMark {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (f : ∀ i, C(A i, P)) : (Σ i, A i) → P :=
  fun a => f a.1 a.2

/-- An actual family of arbitrary-kink zero-child fillings attached to a host.
Standardness of these blocks is NOT part of this quotient definition. -/
abbrev FamilySource {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P)) :=
  AdjunctionSpace (filledFamilyMark sign) (familyParentMark f)

/-- An actual family of standard compact handles attached along the specified maps. -/
abbrev FamilyTarget (g : ι → C(StandardTrace, P)) :=
  AdjunctionSpace (standardFamilyMark (ι := ι)) (familyParentMark g)

/-- Fiberwise homeomorphisms of the complete blocks, with the actual sigma topology. -/
def blockFamilyHomeomorph {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool)
    (H : ∀ i, ZeroFilled (sign i) ≃ₜ Bidisk) :
    FilledFamily sign ≃ₜ BidiskFamily ι where
  toFun a := ⟨a.1, H a.1 a.2⟩
  invFun a := ⟨a.1, (H a.1).symm a.2⟩
  left_inv := by rintro ⟨i,x⟩; exact congrArg (Sigma.mk i) ((H i).symm_apply_apply x)
  right_inv := by rintro ⟨i,x⟩; exact congrArg (Sigma.mk i) ((H i).apply_symm_apply x)
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (H i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (H i).symm.continuous

/-- The whole trace is changed, not just its central loop. -/
def traceFamilyEquiv {count : ι → ℕ}
    (t : ∀ i, FiniteKinkPorts.OuterTorus (count i) ≃ₜ StandardTrace) :
    OriginalFamilyTrace count ≃ StandardFamilyTrace ι where
  toFun a := ⟨a.1, t a.1 a.2⟩
  invFun a := ⟨a.1, (t a.1).symm a.2⟩
  left_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) ((t i).symm_apply_apply a)
  right_inv := by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) ((t i).apply_symm_apply a)

/-- Full relative marking input required of any replacement producer.
For unchanged prescribed target attachment g, the second equality is a real
obligation. The first equality is on every normal-disk parameter, including its rim. -/
def replacementOfRelativeMarking {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P)) (g : ι → C(StandardTrace, P))
    (H : ∀ i, ZeroFilled (sign i) ≃ₜ Bidisk)
    (t : ∀ i, FiniteKinkPorts.OuterTorus (count i) ≃ₜ StandardTrace)
    (hmark : ∀ i a, H i (filledOuterInclusion (sign i) a) = standardAttaching (t i a))
    (hhost : ∀ i a, f i a = g i (t i a)) :
    FamilySource sign f ≃ₜ FamilyTarget g :=
  adjunctionHomeomorph (filledFamilyMark sign) (familyParentMark f)
    standardFamilyMark (familyParentMark g) (traceFamilyEquiv t)
    (blockFamilyHomeomorph sign H) (Homeomorph.refl P)
    (by rintro ⟨i,a⟩; exact congrArg (Sigma.mk i) (hmark i a))
    (by rintro ⟨i,a⟩; exact hhost i a)

theorem replacementOfRelativeMarking_host {count : ι → ℕ} (sign : ∀ i, Fin (count i) → Bool)
    (f : ∀ i, C(FiniteKinkPorts.OuterTorus (count i), P)) (g : ι → C(StandardTrace, P))
    (H : ∀ i, ZeroFilled (sign i) ≃ₜ Bidisk)
    (t : ∀ i, FiniteKinkPorts.OuterTorus (count i) ≃ₜ StandardTrace)
    (hmark : ∀ i a, H i (filledOuterInclusion (sign i) a) = standardAttaching (t i a))
    (hhost : ∀ i a, f i a = g i (t i a)) (p : P) :
    replacementOfRelativeMarking sign f g H t hmark hhost
      (adjunctionLower (i := filledFamilyMark sign) (familyParentMark f) p) =
      adjunctionLower (i := standardFamilyMark) (familyParentMark g) p := rfl

/-- Setwise standardness changes the host attachment by this exact full-trace map.
There is no claim that it equals an independently prescribed zero-framed map. -/
def transportedAttachment (sign : ι → Fin 1 → Bool)
    (f : ι → C(OriginalTrace, P)) (i : ι) : C(StandardTrace, P) :=
  (f i).comp (finiteTrace (sign i)).symm

/-- The actual finite theorem is consumed simultaneously for the entire family.
No recognition, framing or ambient-homeomorphism hypotheses are added. -/
def finiteFamilyReplacement (sign : ι → Fin 1 → Bool) (f : ι → C(OriginalTrace, P)) :
    FamilySource sign f ≃ₜ FamilyTarget (transportedAttachment sign f) :=
  replacementOfRelativeMarking sign f (transportedAttachment sign f)
    (fun i => finitePair (sign i)) (fun i => finiteTrace (sign i))
    (fun i a => finiteTrace_commutes (sign i) a)
    (fun i a => congrArg (f i) ((finiteTrace (sign i)).symm_apply_apply a).symm)

/-- The entire host, hence any marked subset of it, is fixed pointwise. -/
theorem finiteFamilyReplacement_host (sign : ι → Fin 1 → Bool)
    (f : ι → C(OriginalTrace, P)) (p : P) :
    finiteFamilyReplacement sign f
      (adjunctionLower (i := filledFamilyMark sign) (familyParentMark f) p) =
      adjunctionLower (i := standardFamilyMark)
        (familyParentMark (transportedAttachment sign f)) p := rfl

/-- Each complete actual filled block is replaced by its chosen actual bidisk map. -/
theorem finiteFamilyReplacement_block (sign : ι → Fin 1 → Bool)
    (f : ι → C(OriginalTrace, P)) (i : ι) (x : FiniteSingleCancellation.Filled (sign i)) :
    finiteFamilyReplacement sign f
      (adjunctionCell (filledFamilyMark sign) (familyParentMark f) ⟨i,x⟩) =
      adjunctionCell standardFamilyMark (familyParentMark (transportedAttachment sign f))
        ⟨i,finitePair (sign i) x⟩ := rfl

/-- The replaced full attaching trace lands on exactly its original host point. -/
theorem finiteFamilyReplacement_trace (sign : ι → Fin 1 → Bool)
    (f : ι → C(OriginalTrace, P)) (i : ι) (a : OriginalTrace) :
    finiteFamilyReplacement sign f
      (adjunctionCell (filledFamilyMark sign) (familyParentMark f)
        ⟨i,correctedInclusion (sign i) a⟩) =
      adjunctionLower (i := standardFamilyMark)
        (familyParentMark (transportedAttachment sign f)) (f i a) := by
  rw [show (⟨i,correctedInclusion (sign i) a⟩ : FilledFamily sign) =
      filledFamilyMark sign ⟨i,a⟩ from rfl, adjunction_coherence]
  exact finiteFamilyReplacement_host sign f (f i a)

end Poincare4D.CassonGeneralConsumer
