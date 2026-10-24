import FiniteChartRegularTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteSmoothImageTransportNext
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)

/-- **UNPROVED specification (CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT).** These are the compactness and the finite
smooth transport of the WHOLE current chart image under any `H` with root's `SmoothChartTransport`. They carry
pointwise original marks and the exact image at every time.

NOT claimed: at-most-two closure under composition, target-core clearing, finite composition, DET. -/
def finiteSmoothImageTransportTarget : Prop :=
  ∀ (n : ℕ) (sign : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type) [Finite ι] (c : ι → ChartIndex n) (D : ι → Set E) (f : ι → E → Ambient),
    (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
    ∀ (hfs : ∀ j, f j '' D j ⊆ sourceSet (c j)),
    -- (1) the literal current image is compact
    IsCompact (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∧
    -- (2) one common finite smooth family for the moved image, for ANY H with root's SmoothChartTransport
    ∀ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign, SmoothChartTransport sign H →
      ∃ (c' : ι × Bool → ChartIndex n) (D' : ι × Bool → Set E) (g : ι × Bool → ℝ × E → Ambient)
        (hD' : ∀ jb, D' jb ⊆ D jb.1)
        (hg : ∀ jb (t : ℝ) x, x ∈ D' jb → g jb (t, x) ∈ sourceSet (c' jb)),
        -- compact domains, splitting each original D j EXACTLY
        (∀ jb, IsCompact (D' jb)) ∧ (∀ j, (⋃ b, D' (j, b)) = D j) ∧
        -- jointly smooth in time and source
        (∀ jb, ContDiff ℝ ∞ (g jb)) ∧
        -- pointwise mark at EVERY time: the moved ORIGINAL chart point, no reparametrization
        (∀ jb (t : ℝ) x (hx : x ∈ D' jb),
          chartMap sign (c' jb) ⟨g jb (t, x), hg jb t x hx⟩ =
            H t (chartMap sign (c jb.1) ⟨f jb.1 x, hfs jb.1 (mem_image_of_mem (f jb.1) (hD' jb hx))⟩)) ∧
        -- EXACT image equality at EVERY time
        (∀ t : ℝ, (⋃ jb, chartMap sign (c' jb) '' (Subtype.val ⁻¹' ((fun x => g jb (t, x)) '' D' jb))) =
          H t '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))) ∧
        -- every time slice is globally smooth on a compact domain; the moved image is compact
        (∀ (t : ℝ) jb, ContDiff ℝ ∞ (fun x => g jb (t, x)) ∧ IsCompact (D' jb)) ∧
        (∀ t : ℝ, IsCompact (H t '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))))

end Poincare4D.ActualFiniteSmoothImageTransportNext

#print axioms Poincare4D.ActualFiniteSmoothImageTransportNext.finiteSmoothImageTransportTarget
