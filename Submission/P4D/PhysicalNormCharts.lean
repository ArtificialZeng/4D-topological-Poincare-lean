import Submission.P4D.Port436
import Submission.P4D.AmbientNormChange
import Submission.P4D.PhysicalCoreCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Exact whole-ambient threshold matching for the four real handle models. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace LashofNormChartBridge

abbrev SupFactors (k : ℕ) := (Fin k → ℝ) × (Fin (4-k) → ℝ)
abbrev RoundFactors (k : ℕ) := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (4-k))

def roundProduct (k : ℕ) : SupFactors k ≃ₜ RoundFactors k :=
  (supToEuclidean k).prodCongr (supToEuclidean (4-k))

@[simp] theorem norm_roundProduct_fst (k : ℕ) (x : SupFactors k) :
    ‖(roundProduct k x).1‖ = ‖x.1‖ := norm_supToEuclidean _ _

@[simp] theorem norm_roundProduct_snd (k : ℕ) (x : SupFactors k) :
    ‖(roundProduct k x).2‖ = ‖x.2‖ := norm_supToEuclidean _ _

@[simp] theorem norm_roundProduct_symm_fst (k : ℕ) (x : RoundFactors k) :
    ‖((roundProduct k).symm x).1‖ = ‖x.1‖ := norm_supToEuclidean_symm _ _

@[simp] theorem norm_roundProduct_symm_snd (k : ℕ) (x : RoundFactors k) :
    ‖((roundProduct k).symm x).2‖ = ‖x.2‖ := norm_supToEuclidean_symm _ _

def supCore (k : ℕ) : Set (SupFactors k) := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}
def supAttaching (k : ℕ) : Set (SupFactors k) := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}
def supExpanded (k : ℕ) : Set (SupFactors k) := {x | ‖x.1‖ < 2 ∧ ‖x.2‖ < 2}
def supCollar (k : ℕ) : Set (SupFactors k) :=
  {x | (1/2 : ℝ) < ‖x.1‖ ∧ x ∈ supExpanded k}

def roundCore (k : ℕ) : Set (RoundFactors k) := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}
def roundAttaching (k : ℕ) : Set (RoundFactors k) := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}
def roundExpanded (k : ℕ) : Set (RoundFactors k) := {x | ‖x.1‖ < 2 ∧ ‖x.2‖ < 2}
def roundCollar (k : ℕ) : Set (RoundFactors k) :=
  {x | (1/2 : ℝ) < ‖x.1‖ ∧ x ∈ roundExpanded k}

theorem roundProduct_matching (k : ℕ) :
    (roundProduct k) ⁻¹' roundCore k = supCore k ∧
    (roundProduct k) ⁻¹' roundAttaching k = supAttaching k ∧
    (roundProduct k) ⁻¹' roundExpanded k = supExpanded k ∧
    (roundProduct k) ⁻¹' roundCollar k = supCollar k := by
  simp [roundCore,roundAttaching,roundExpanded,roundCollar,
    supCore,supAttaching,supExpanded,supCollar,preimage_ofPred_eq,
    norm_roundProduct_fst,norm_roundProduct_snd]

theorem roundProduct_image_core (k : ℕ) :
    roundProduct k '' supCore k = roundCore k := by
  rw [← (roundProduct_matching k).1,Set.image_preimage_eq _ (roundProduct k).surjective]

theorem roundProduct_image_attaching (k : ℕ) :
    roundProduct k '' supAttaching k = roundAttaching k := by
  rw [← (roundProduct_matching k).2.1,Set.image_preimage_eq _ (roundProduct k).surjective]

theorem roundProduct_image_expanded (k : ℕ) :
    roundProduct k '' supExpanded k = roundExpanded k := by
  rw [← (roundProduct_matching k).2.2.1,Set.image_preimage_eq _ (roundProduct k).surjective]

theorem roundProduct_image_collar (k : ℕ) :
    roundProduct k '' supCollar k = roundCollar k := by
  rw [← (roundProduct_matching k).2.2.2,Set.image_preimage_eq _ (roundProduct k).surjective]

def ambientZero : SupFactors 0 ≃ₜ LashofZeroHandle.Space := roundProduct 0
def ambientTwo : SupFactors 2 ≃ₜ LashofTwoHandleGeometry.Space := roundProduct 2
def ambientThree : SupFactors 3 ≃ₜ LashofThreeHandleGeometry.Space := roundProduct 3

private def oneSide : (Fin 1 → ℝ) ≃ₜ ℝ :=
  normChange (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))

def ambientOne : SupFactors 1 ≃ₜ Poincare4D.Euclidean4 :=
  (oneSide.prodCongr (supToEuclidean 3)).trans
    LashofPhysicalCoreCompression.oneCoordinates.symm

theorem ambientOne_norms (x : SupFactors 1) :
    |ambientOne x 0| = ‖x.1‖ ∧
      ‖LashofHandleContract.transverse (ambientOne x)‖ = ‖x.2‖ := by
  have he : LashofPhysicalCoreCompression.oneCoordinates (ambientOne x) =
      (oneSide x.1,supToEuclidean 3 x.2) :=
    LashofPhysicalCoreCompression.oneCoordinates.apply_symm_apply _
  constructor
  · change |(LashofPhysicalCoreCompression.oneCoordinates (ambientOne x)).1| = _
    rw [he]
    exact (Real.norm_eq_abs _).symm.trans (norm_normChange _ _)
  · change ‖(LashofPhysicalCoreCompression.oneCoordinates (ambientOne x)).2‖ = _
    rw [he]
    exact norm_supToEuclidean _ _

theorem ambientOne_matching :
    ambientOne ⁻¹' LashofHandleContract.handleCore = supCore 1 ∧
    ambientOne ⁻¹' LashofHandleContract.attaching = supAttaching 1 ∧
    ambientOne ⁻¹' (LashofHandleContract.expanded : Set _) = supExpanded 1 ∧
    ambientOne ⁻¹' (LashofHandleContract.collar : Set _) = supCollar 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    change (|ambientOne x 0| ≤ 1 ∧ ‖LashofHandleContract.transverse (ambientOne x)‖ ≤ 1) ↔ _
    rw [(ambientOne_norms x).1,(ambientOne_norms x).2]
    rfl
  · ext x
    change (|ambientOne x 0| = 1 ∧ ‖LashofHandleContract.transverse (ambientOne x)‖ ≤ 1) ↔ _
    rw [(ambientOne_norms x).1,(ambientOne_norms x).2]
    rfl
  · ext x
    change (|ambientOne x 0| < 2 ∧ ‖LashofHandleContract.transverse (ambientOne x)‖ < 2) ↔ _
    rw [(ambientOne_norms x).1,(ambientOne_norms x).2]
    rfl
  · ext x
    change ((1/2 : ℝ) < |ambientOne x 0| ∧
      |ambientOne x 0| < 2 ∧ ‖LashofHandleContract.transverse (ambientOne x)‖ < 2) ↔ _
    rw [(ambientOne_norms x).1,(ambientOne_norms x).2]
    rfl

theorem ambientZero_matching :
    ambientZero ⁻¹' LashofZeroHandle.core = supCore 0 ∧
    ambientZero ⁻¹' LashofZeroHandle.attaching = supAttaching 0 ∧
    ambientZero ⁻¹' (LashofZeroHandle.expanded : Set _) = supExpanded 0 := by
  exact ⟨(roundProduct_matching 0).1,(roundProduct_matching 0).2.1,
    (roundProduct_matching 0).2.2.1⟩

theorem ambientTwo_matching :
    ambientTwo ⁻¹' LashofTwoHandleGeometry.core = supCore 2 ∧
    ambientTwo ⁻¹' LashofTwoHandleGeometry.attaching = supAttaching 2 ∧
    ambientTwo ⁻¹' (LashofTwoHandleGeometry.expanded : Set _) = supExpanded 2 ∧
    ambientTwo ⁻¹' (LashofTwoHandleGeometry.collar : Set _) = supCollar 2 :=
  roundProduct_matching 2

theorem ambientThree_matching :
    ambientThree ⁻¹' LashofThreeHandleGeometry.core = supCore 3 ∧
    ambientThree ⁻¹' LashofThreeHandleGeometry.attaching = supAttaching 3 ∧
    ambientThree ⁻¹' (LashofThreeHandleGeometry.expanded : Set _) = supExpanded 3 ∧
    ambientThree ⁻¹' (LashofThreeHandleGeometry.collar : Set _) = supCollar 3 :=
  roundProduct_matching 3

/-- The original p1 Euclidean4 coordinates to the actual round-factor chart
domain; this is a real global map, not a dimension-based type identification. -/
def oneToRound : Poincare4D.Euclidean4 ≃ₜ RoundFactors 1 :=
  ambientOne.symm.trans (roundProduct 1)

@[simp] theorem oneToRound_fst_norm (x : Poincare4D.Euclidean4) :
    ‖(oneToRound x).1‖ = |x 0| := by
  have h := (ambientOne_norms (ambientOne.symm x)).1
  rw [ambientOne.apply_symm_apply] at h
  change ‖(roundProduct 1 (ambientOne.symm x)).1‖ = _
  rw [norm_roundProduct_fst]
  exact h.symm

@[simp] theorem oneToRound_snd_norm (x : Poincare4D.Euclidean4) :
    ‖(oneToRound x).2‖ = ‖LashofHandleContract.transverse x‖ := by
  have h := (ambientOne_norms (ambientOne.symm x)).2
  rw [ambientOne.apply_symm_apply] at h
  change ‖(roundProduct 1 (ambientOne.symm x)).2‖ = _
  rw [norm_roundProduct_snd]
  exact h.symm

end LashofNormChartBridge
