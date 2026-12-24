import Submission.P4D.Port436
import Submission.P4D.Representative

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {X C K : Set M}

/-- The zero-time parameter map. -/
def atZero : C(P, P × unitInterval) :=
  ⟨fun p => (p, 0), continuous_id.prodMk continuous_const⟩

/-- The zero-time parameter map on a product with the spatial domain. -/
def atZeroBase (U : TopologicalSpace.Opens M) : C(P × U, (P × unitInterval) × U) :=
  ⟨fun x => (atZero x.1, x.2),
    (atZero.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- At time zero the moved point is the original one. -/
theorem Jmap_atZero {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (b : P × F.domain) :
    (Jmap hCU hKC hcont hC hfix) (atZeroBase F.domain b) = b := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    show Ht ((0 : unitInterval)) b.2.val = b.2.val
    rw [h0]
    rfl

end DS027
