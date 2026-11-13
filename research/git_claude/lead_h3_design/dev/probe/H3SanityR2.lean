import H3AssemblyR2
import H3Sanity

/-!
# §10 H3, revision 2 — sanity (LEAD-CL-H3-DESIGN)

Original theorem INCOMPLETE. No instance of `BlueprintR21` exists, so only the
blueprint-free structures have instances.
* Honest instance: the oriented sheet system with no sheets, covered by no towers, in
  the empty level (an `IntersectionAmbient` needs an oriented chart system, which is
  available for the empty level through the standard charts of `ℂ × ℂ`).
* The derived sign is a real computation: on the coordinate planes it is `+1`, not `-1`.
* Rejected variants: sign flip (`resign_rejected`, `flip_rejected` in `H3AssemblyR2`, and
  `sign_flip_rejected_standard` here); towers or shadows meeting sheets.
* R5: the directions of consecutive chunks alternate, so `pushPlus` of chunk `i` and
  `pushMinus` of chunk `i+1` run the same way along the flow.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.Sanity
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
open Thm51Rows34.R2

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The empty level of `W U`. -/
def noLevel (U : Opens P) : Set (W U) := ∅

instance noLevel_isEmpty (U : Opens P) : IsEmpty (noLevel U) := ⟨fun x => x.2⟩

/-- An oriented ambient of the empty level: the standard oriented `ℂ × ℂ`. -/
def emptyAmbient (U : Opens P) : IntersectionAmbient (noLevel U) where
  Space := FourSpace
  topology := inferInstance
  into := ⟨fun x => (IsEmpty.false x).elim,
    continuous_iff_continuousAt.mpr fun x => (IsEmpty.false x).elim⟩
  embedding := ⟨⟨Subsingleton.elim _ _⟩, fun x => (IsEmpty.false x).elim⟩
  charts := standardCharts FourSpace

/-- HONEST INSTANCE (empty handle families), revision 2: oriented, no sign field. -/
def emptyOriented (U : Opens P) :
    OrientedSheets (emptyAmbient U) (noSheets (noLevel U)) (noSheets (noLevel U)) where
  D := fun k => k.elim0
  A := fun k => k.elim0
  D_regular := fun k => k.elim0
  A_regular := fun k => k.elim0
  finite := fun k => k.elim0
  transverse := fun k => k.elim0
  standard := fun k => k.elim0

/-- HONEST INSTANCE: no towers cover the oriented empty system. -/
def emptyCoverageR2 (U : Opens P) :
    TowerCoverage (emptyOriented U).signed (emptyTowers (noLevel U)) where
  pair := fun j => Fin.elim0 j
  coverage := Equiv.equivOfIsEmpty (Fin 0 × Bool)
    (SheetEvent (noSheets (noLevel U)) (noSheets (noLevel U)))
  coverage_eq := fun j => Fin.elim0 j

theorem emptyCoverageR2_nonempty (U : Opens P) :
    Nonempty (TowerCoverage (emptyOriented U).signed (emptyTowers (noLevel U))) :=
  ⟨emptyCoverageR2 U⟩

/-- The derived sign is computed, not chosen: the standard crossing has sign `+1`. -/
theorem standard_sign : intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 = 1 :=
  coordinatePlaneSign

/-- REJECTED VARIANT (sign flip), concrete: the standard crossing cannot be given `-1`. -/
theorem sign_flip_rejected_standard :
    intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 ≠ -1 := by
  rw [coordinatePlaneSign]; decide

/-- REJECTED VARIANT (shadow meeting a sheet): a clean attachment has no interior shadow
point on a sheet. -/
theorem shadow_on_sheet_rejected {R : OriginalRealization U} {S : Set (W U)} {κ ι : Type}
    {d : κ → C(Sphere2,S)} {a : ι → C(Sphere2,S)} {σ : SignedSheets d a} {p : SheetPair σ}
    {Q : LevelTree} {F : ThreadingContract.ActualFramedTower R S Q} {Fam : TowerFamily S}
    (att : CleanAttachment p F Fam) :
    ¬ ∃ (s t : unitInterval) (k : κ), s.val < 1 ∧ att.shadow (s,t) ∈ range (d k) :=
  fun ⟨s, t, k, hs, h⟩ => att.shadow_off_sheets s t hs (Or.inl ⟨k, h⟩)

/-- REJECTED VARIANT (tower meeting a sheet): no such certified B system. -/
theorem tower_on_sheet_rejected {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E} {T : RawMiddle Bc}
    {L : SlabLevelsR2 T} {i : ℕ} (t : Fin (T.Bconstructed i).count)
    (h : ∀ b : BSystemR2 T L i, ∃ x k, ((T.Bconstructed i).tower t).e x ∈ range (b.d k)) :
    IsEmpty (BSystemR2 T L i) :=
  ⟨fun b => by
    obtain ⟨x, k, hx⟩ := h b
    exact b.towers_off_sheets t x (Or.inl ⟨k, hx⟩)⟩

/-- R5. Odd chunks are upright, even chunks upside-down. -/
theorem dir_one : dir 1 = 1 := by simp [dir]
theorem dir_two : dir 2 = -1 := by simp [dir]

/-- R5. Consecutive chunks have opposite directions. -/
theorem dir_succ (i : ℕ) : dir (i+1) = - dir i := by
  unfold dir
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · have : (i+1) % 2 = 1 := by omega
    simp [h, this]
  · have : (i+1) % 2 = 0 := by omega
    simp [h, this]

/-- R5. Hence the upward push out of `B_i` and the downward push out of `B_{i+1}` run in
the SAME flow direction, towards `M¹_i`. -/
theorem push_directions_agree (i : ℕ) (t : ℝ) : 0 < dir i * t ↔ dir (i+1) * t < 0 := by
  rw [dir_succ]
  constructor <;> intro h <;> linarith

end Poincare4D.H3.Sanity
