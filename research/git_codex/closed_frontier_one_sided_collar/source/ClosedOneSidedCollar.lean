import ClosedFrontierPatch

/-! The same frontier patch has a compact closed one-sided collar in the actual closed side. -/

noncomputable section
open Set Topology

namespace Poincare4D.ClosedFrontierOneSidedCollar

open LocalRelativeCollarPatch

variable {Y W : Type*} [TopologicalSpace Y] [TopologicalSpace W] [T2Space W]
variable {φ : OpenPartialHomeomorph (ℝ × Y) W} {p : Y} {O A : Set W}
variable (b : ControlledBand φ p O)
variable (hcut : ∀ y ∈ φ.source, φ y ∈ A ↔ y.1 ≤ 0)

abbrev CollarDomain := compactPatch b hcut × Icc (0 : ℝ) 1

def normalTime (t : Icc (0 : ℝ) 1) : ℝ := -(b.radius / 2) * (t : ℝ)

theorem normalTime_bounds (t : Icc (0 : ℝ) 1) :
    normalTime b t ∈ Icc (-b.radius) b.radius := by
  dsimp [normalTime]
  constructor <;> nlinarith [b.radius_pos, t.property.1, t.property.2]

theorem normalTime_nonpos (t : Icc (0 : ℝ) 1) : normalTime b t ≤ 0 := by
  dsimp [normalTime]
  nlinarith [b.radius_pos, t.property.1]

theorem normalTime_eq_zero_iff (t : Icc (0 : ℝ) 1) : normalTime b t = 0 ↔ (t : ℝ) = 0 := by
  dsimp [normalTime]
  constructor
  · intro ht
    nlinarith [b.radius_pos]
  · rintro ht
    rw [ht, mul_zero]

def collarCoordinates (z : CollarDomain b hcut) : ℝ × Y :=
  (normalTime b z.2, patchCoordinate b hcut z.1)

theorem collarCoordinates_source (z : CollarDomain b hcut) :
    collarCoordinates b hcut z ∈ φ.source :=
  b.closedBand_source ⟨normalTime_bounds b z.2, (patchCoordinate b hcut z.1).property⟩

theorem collarCoordinates_continuous : Continuous (collarCoordinates b hcut) := by
  exact ((continuous_const.mul (continuous_subtype_val.comp continuous_snd))).prodMk
    (continuous_subtype_val.comp ((patchCoordinate_continuous b hcut).comp continuous_fst))

theorem collarCoordinates_injective : Function.Injective (collarCoordinates b hcut) := by
  intro z z' heq
  have ht : (z.2 : ℝ) = (z'.2 : ℝ) := by
    have h := congrArg Prod.fst heq
    change -(b.radius / 2) * (z.2 : ℝ) = -(b.radius / 2) * (z'.2 : ℝ) at h
    nlinarith [b.radius_pos]
  have hz : z.1 = z'.1 := by
    apply (patchHomeomorph b hcut).symm.injective
    exact Subtype.ext (congrArg Prod.snd heq)
  exact Prod.ext hz (Subtype.ext ht)

/-- A map into the literal A, with its true subspace topology. -/
def oneSidedCollar : C(CollarDomain b hcut, A) where
  toFun z := ⟨φ (collarCoordinates b hcut z),
    (hcut _ (collarCoordinates_source b hcut z)).mpr (normalTime_nonpos b z.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact φ.continuousOn.comp_continuous (collarCoordinates_continuous b hcut)
      (collarCoordinates_source b hcut)

@[simp] theorem oneSidedCollar_apply (z : CollarDomain b hcut) :
    (oneSidedCollar b hcut z : W) = φ (collarCoordinates b hcut z) := rfl

theorem oneSidedCollar_injective : Function.Injective (oneSidedCollar b hcut) := by
  intro z z' heq
  apply collarCoordinates_injective b hcut
  exact φ.injOn (collarCoordinates_source b hcut z) (collarCoordinates_source b hcut z')
    (congrArg Subtype.val heq)

theorem oneSidedCollar_isClosedEmbedding : IsClosedEmbedding (oneSidedCollar b hcut) := by
  haveI : CompactSpace (compactPatch b hcut) :=
    isCompact_iff_compactSpace.mp (compactPatch_isCompact b hcut)
  exact (oneSidedCollar b hcut).continuous.isClosedEmbedding (oneSidedCollar_injective b hcut)

/-- The actual inclusion of the actual frontier in a closed A. -/
def frontierInA (hA : IsClosed A) (w : frontier A) : A :=
  ⟨w, by simpa only [hA.closure_eq] using frontier_subset_closure w.property⟩

@[simp] theorem oneSidedCollar_zero (hA : IsClosed A) (w : compactPatch b hcut) :
    oneSidedCollar b hcut (w, ⟨0, by norm_num, by norm_num⟩) = frontierInA hA w := by
  apply Subtype.ext
  change φ (-(b.radius / 2) * (0 : ℝ), (patchCoordinate b hcut w : Y)) = (w.val : W)
  rw [mul_zero]
  exact congrArg Subtype.val (zeroClosed_patchCoordinate b hcut w)

theorem oneSidedCollar_frontier_iff (z : CollarDomain b hcut) :
    (oneSidedCollar b hcut z : W) ∈ frontier A ↔ (z.2 : ℝ) = 0 :=
  (LocalCutFrontierSlices.mem_frontier_iff φ A hcut
    (collarCoordinates_source b hcut z)).trans (normalTime_eq_zero_iff b z.2)

theorem oneSidedCollar_control (z : CollarDomain b hcut) :
    (oneSidedCollar b hcut z : W) ∈ O :=
  b.closedBand_control ⟨collarCoordinates b hcut z,
    ⟨normalTime_bounds b z.2, (patchCoordinate b hcut z.1).property⟩, rfl⟩

/-- Only the physical subset is kept setwise; its points need not be fixed. -/
theorem oneSidedCollar_physical_iff (E : Set W) (D : Set Y)
    (hphysical : ∀ y ∈ φ.source, φ y ∈ E ↔ y.2 ∈ D) (z : CollarDomain b hcut) :
    (oneSidedCollar b hcut z : W) ∈ E ↔ (z.1.val : W) ∈ E := by
  have h0 := hphysical (0, (patchCoordinate b hcut z.1 : Y))
    (closed_zero_source b (patchCoordinate b hcut z.1))
  have heq : φ (0, (patchCoordinate b hcut z.1 : Y)) = (z.1.val : W) :=
    congrArg Subtype.val (zeroClosed_patchCoordinate b hcut z.1)
  rw [heq] at h0
  exact (hphysical _ (collarCoordinates_source b hcut z)).trans h0.symm

end Poincare4D.ClosedFrontierOneSidedCollar
