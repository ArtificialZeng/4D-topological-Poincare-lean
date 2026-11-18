import H1I3CollarAnnulus

noncomputable section
open Set Function Metric Topology
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I3Collar
open I3DiskSource
variable {T : Type*} [TopologicalSpace T] {r : ℝ}

theorem lower_diskRadius (t : unitInterval) : diskRadius (lowerSemicircle t) = 1 := by
  have h : lowerSemicircle t ∈ range lowerSemicircle := ⟨t,rfl⟩
  rw [range_lowerSemicircle] at h
  exact h.1

theorem upper_diskRadius (t : unitInterval) : diskRadius (upperSemicircle t) = 1 := by
  have h : upperSemicircle t ∈ range upperSemicircle := ⟨t,rfl⟩
  rw [range_upperSemicircle] at h
  exact h.1

def lowerOnAnnulus (hr : r ≤ 1) : C(unitInterval,CollarAnnulus r) :=
  ⟨fun t => diskInAnnulus (lowerSemicircle t) (hr.trans (lower_diskRadius t).ge),
    (continuous_subtype_val.comp lowerSemicircle.continuous).subtype_mk _⟩

def upperOnAnnulus (hr : r ≤ 1) : C(unitInterval,CollarAnnulus r) :=
  ⟨fun t => diskInAnnulus (upperSemicircle t) (hr.trans (upper_diskRadius t).ge),
    (continuous_subtype_val.comp upperSemicircle.continuous).subtype_mk _⟩

theorem upperOnAnnulus_zero (hr : r ≤ 1) : upperOnAnnulus hr 0 = lowerOnAnnulus hr 0 := by
  apply Subtype.ext
  have h := (diskQuotient_eq_iff (1,0) (0,0)).mpr ⟨rfl,Or.inr (Or.inl rfl)⟩
  exact congrArg (fun z : ClosedDisk => z.val) h

theorem upperOnAnnulus_one (hr : r ≤ 1) : upperOnAnnulus hr 1 = lowerOnAnnulus hr 1 := by
  apply Subtype.ext
  have h := (diskQuotient_eq_iff (1,1) (0,1)).mpr ⟨rfl,Or.inr (Or.inr rfl)⟩
  exact congrArg (fun z : ClosedDisk => z.val) h

variable (A : C(CollarAnnulus r,T)) (hr : r ≤ 1) {p q : T}
variable (hp : A (lowerOnAnnulus hr 0) = p) (hq : A (lowerOnAnnulus hr 1) = q)

/-- The literal lower read, with the supplied endpoint identifications. -/
def lowerBoundaryPath : Path p q :=
  ⟨A.comp (lowerOnAnnulus hr), hp, hq⟩

/-- The literal upper read has the same endpoints by the original quotient fibers. -/
def upperBoundaryPath : Path p q :=
  ⟨A.comp (upperOnAnnulus hr),
    (congrArg A (upperOnAnnulus_zero hr)).trans hp,
    (congrArg A (upperOnAnnulus_one hr)).trans hq⟩

theorem lowerBoundaryPath_read (t : unitInterval) :
    lowerBoundaryPath A hr hp hq t = A (lowerOnAnnulus hr t) := rfl

theorem upperBoundaryPath_read (t : unitInterval) :
    upperBoundaryPath A hr hp hq t = A (upperOnAnnulus hr t) := rfl

theorem diskDescend_boundary_contact
    (H : (lowerBoundaryPath A hr hp hq).Homotopy (upperBoundaryPath A hr hp hq))
    (z : ClosedDisk) (hz : diskRadius z = 1) :
    diskDescend H z = A (diskInAnnulus z (hr.trans hz.ge)) := by
  by_cases him : (z : ℂ).im ≤ 0
  · have h : z ∈ range lowerSemicircle := by
      rw [range_lowerSemicircle]
      exact ⟨hz,him⟩
    obtain ⟨t,rfl⟩ := h
    exact (diskDescend_lower H t).trans (lowerBoundaryPath_read A hr hp hq t)
  · have h : z ∈ range upperSemicircle := by
      rw [range_upperSemicircle]
      exact ⟨hz,le_of_not_ge him⟩
    obtain ⟨t,rfl⟩ := h
    exact (diskDescend_upper H t).trans (upperBoundaryPath_read A hr hp hq t)

section Splice
variable {p q p' q' a b : T} {γ δ : Path p q} {βL βU : Path p' q'}

/-- The two actual side whiskers are applied to the supplied homotopy. -/
def whiskerHomotopy (lPath : Path p' p) (rPath : Path q q') (Δ : γ.Homotopy δ) :
    ((lPath.trans γ).trans rPath).Homotopy ((lPath.trans δ).trans rPath) :=
  ((Path.Homotopy.refl lPath).hcomp Δ).hcomp (Path.Homotopy.refl rPath)

/-- Splice at the two exact whiskered paths, retaining the original homotopy. -/
def spliceBoundaryHomotopy (lPath : Path p' p) (rPath : Path q q') (Δ : γ.Homotopy δ)
    (ηL : ((lPath.trans γ).trans rPath).Homotopy βL)
    (ηU : ((lPath.trans δ).trans rPath).Homotopy βU) : βL.Homotopy βU :=
  (ηL.symm.trans (whiskerHomotopy lPath rPath Δ)).trans ηU

theorem hcomp_mem {σ₀ σ₁ : Path a b} {τ₀ τ₁ : Path b p} {B : Set T}
    (F : σ₀.Homotopy σ₁) (G : τ₀.Homotopy τ₁)
    (hF : ∀ z, F z ∈ B) (hG : ∀ z, G z ∈ B) (z : Square) :
    F.hcomp G z ∈ B := by
  rw [Path.Homotopy.hcomp_apply]
  split
  · exact hF _
  · exact hG _

theorem trans_mem {σ₀ σ₁ σ₂ : Path a b} {B : Set T} (F : σ₀.Homotopy σ₁)
    (G : σ₁.Homotopy σ₂) (hF : ∀ z, F z ∈ B) (hG : ∀ z, G z ∈ B) (z : Square) :
    F.trans G z ∈ B := by
  rw [Path.Homotopy.trans_apply]
  split
  · exact hF _
  · exact hG _

theorem spliceBoundaryHomotopy_mem (lPath : Path p' p) (rPath : Path q q') (Δ : γ.Homotopy δ)
    (ηL : ((lPath.trans γ).trans rPath).Homotopy βL)
    (ηU : ((lPath.trans δ).trans rPath).Homotopy βU) {B : Set T}
    (hLeft : ∀ t, lPath t ∈ B) (hRight : ∀ t, rPath t ∈ B) (hΔ : ∀ z, Δ z ∈ B)
    (hL : ∀ z, ηL z ∈ B) (hU : ∀ z, ηU z ∈ B) (z : Square) :
    spliceBoundaryHomotopy lPath rPath Δ ηL ηU z ∈ B := by
  apply trans_mem _ _ ?_ hU
  intro w
  apply trans_mem
  · intro t
    exact hL _
  · intro t
    apply hcomp_mem
    · intro w'
      exact hcomp_mem _ _ (fun w'' => hLeft w''.2) hΔ w'
    · intro w'
      exact hRight w'.2

end Splice
end Poincare4D.H1.Handle.I3Collar
