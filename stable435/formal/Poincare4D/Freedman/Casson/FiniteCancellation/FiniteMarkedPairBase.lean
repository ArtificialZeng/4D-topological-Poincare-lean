import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteMarkedPair

/-! The exact arbitrary-finite marked-pair goal and its genuine zero/one-kink
base cases. No general cancellation theorem or splitting certificate is assumed. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite

open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing

abbrev Filled {n : ℕ} (sign : Fin n → Bool) :=
  CoreFramedTubeBridge.CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)

abbrev CompactHandle (n : ℕ) :=
  closedBall (0 : ℂ) (FiniteKinkPorts.outerRadius n) × closedBall (0 : ℂ) normalRadius

def parentIn {n : ℕ} (sign : Fin n → Bool) :
    C(FiniteKinkPlumbing.Space sign, Filled sign) :=
  CoreFramedTubeBridge.parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)

def outerIn {n : ℕ} (sign : Fin n → Bool) (p : FiniteKinkPorts.OuterTorus n) : Filled sign :=
  parentIn sign (FiniteCorrectedOuterMark.correctedMark sign p)

/-- No child or trace exists when the actual parent has zero generators. -/
theorem surjective_parentIn_zero (sign : Fin 0 → Bool) : Surjective (parentIn sign) := by
  intro x
  refine Quot.inductionOn x ?_
  intro z
  rcases z with c | p
  · exact Fin.elim0 c.1
  · exact ⟨p, rfl⟩

/-- This is the inverse of the actual zero-generator parent inclusion. -/
def zeroFillingCoordinates (sign : Fin 0 → Bool) : Filled sign ≃ₜ FiniteKinkPlumbing.Space sign :=
  ((Equiv.ofBijective (parentIn sign)
    ⟨(CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign (fun _ => 0)
      (fun _ => Fin.elim0)).injective, surjective_parentIn_zero sign⟩).toHomeomorphOfContinuousClosed
    (parentIn sign).continuous
    (CoreFramedTubeBridge.isClosedEmbedding_parentInclusion sign (fun _ => 0)
      (fun _ => Fin.elim0)).isClosedMap).symm

@[simp] theorem zeroFillingCoordinates_parent (sign : Fin 0 → Bool)
    (x : FiniteKinkPlumbing.Space sign) :
    zeroFillingCoordinates sign (parentIn sign x) = x :=
  (zeroFillingCoordinates sign).apply_symm_apply x

/-- The existing zero-plumbing product, with only its literally equal radius normalized. -/
def zeroParentCoordinates (sign : Fin 0 → Bool) : FiniteKinkPlumbing.Space sign ≃ₜ CompactHandle 0 :=
  (FiniteKinkPlumbing.zeroHomeomorph sign).trans
    ((Homeomorph.setCongr (by norm_num [FiniteKinkPorts.outerRadius])).prodCongr
      (Homeomorph.refl _))

theorem zeroParentCoordinates_outer (sign : Fin 0 → Bool)
    (p : FiniteKinkPorts.OuterTorus 0) :
    zeroParentCoordinates sign (FiniteCorrectedOuterMark.correctedMark sign p) =
      (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) := by
  rw [FiniteCorrectedOuterMark.correctedMark_zero_kinks]
  apply Prod.ext
  · apply Subtype.ext
    change ((FiniteKinkPlumbing.zeroHomeomorph sign
      (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark p))).1 : ℂ) = p.1
    rw [FiniteSingleCancellation.zeroHomeomorph_outside]
    rfl
  · change (FiniteKinkPlumbing.zeroHomeomorph sign
      (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark p))).2 = p.2
    rw [FiniteSingleCancellation.zeroHomeomorph_outside]
    rfl

/-- A genuine witness on the exact empty-generator adjunction. -/
theorem exists_marked_pair_zero (sign : Fin 0 → Bool) :
    ∃ H : Filled sign ≃ₜ CompactHandle 0, ∀ p : FiniteKinkPorts.OuterTorus 0,
      H (outerIn sign p) = (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) := by
  refine ⟨(zeroFillingCoordinates sign).trans (zeroParentCoordinates sign), ?_⟩
  intro p
  change zeroParentCoordinates sign (zeroFillingCoordinates sign
    (parentIn sign (FiniteCorrectedOuterMark.correctedMark sign p))) = _
  rw [zeroFillingCoordinates_parent]
  exact zeroParentCoordinates_outer sign p

/-- The already accepted one-kink relative pair has exactly the general target's
n=1 type, including its whole original normal rim and longitude. -/
theorem exists_marked_pair_one (sign : Fin 1 → Bool) :
    ∃ H : Filled sign ≃ₜ CompactHandle 1, ∀ p : FiniteKinkPorts.OuterTorus 1,
      H (outerIn sign p) = (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) :=
  CassonFiniteStandardPair.exists_actual_finite_marked_pair sign

end Poincare4D.CassonDesignRealization.ArbitraryFinite
