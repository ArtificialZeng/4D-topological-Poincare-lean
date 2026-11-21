import H2FFrameR31

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {L : Layout w} {S : SlabLayout L}
  {push : ∀ i, SlabPushR2 S i} {labels : Diagram106Labels}

variable (F : FrameDataR31 L S push labels) (h : VerifiedFrameR31 F)

/-- C2 reads the chosen Y core, and D1 reads that exact slid body and
chosen Q core. The dependent argument types pin both references. -/
def chosenSlidesR31 (i : ℕ) : SlidBody (L.Yplus i) (L.B i) (F.Ynative i).core.canonical := F.B i

def chosenReorderingR31 (i : ℕ) :
    ReorderedBody (X := L.X i) (chosenSlidesR31 F i) (F.Qnative i).core := F.X i

theorem chosen_Bexport_R31 (i : ℕ) :
    ((blueprintR31 F h).Bexport i).canonical = (chosenSlidesR31 F i).core.canonical := rfl

theorem chosen_Xexport_R31 (i : ℕ) :
    ((blueprintR31 F h).Xexport i).canonical = (chosenReorderingR31 F i).core.canonical := rfl

theorem chosen_Y_cut_readout_R31 (i : ℕ) (p : Crit (F.Ystate i)) :
    ((F.toR3 h).Ynative i).cut p = (F.Ynative i).cut p (positive_of_b2_R31 (h.b2Y i) p) := rfl

theorem chosen_Q_cut_readout_R31 (i : ℕ) (p : Crit (F.Qstate i)) :
    ((F.toR3 h).Qnative i).cut p = (F.Qnative i).cut p (positive_of_b2_R31 (h.b2Q i) p) := rfl

section Initial
variable {Z : RelTriad U} {A : RoundedInput Z} {MS : MorseState A.boundaryData}

/-- At the initial stage the named product is realized in the first
regular sublevel of this same canonical height. -/
def ChosenB3PresentationR31.initialSublevelR31 (M : ChosenB3PresentationR31 MS) :=
  M.core.canonical.triad.regular.initial

theorem initial_mark_R31 (M : ChosenB3PresentationR31 MS)
    (x : M.core.canonical.spaces.A) :
    x ∈ M.core.canonical.triad.filtration.initialFaces.upper ↔
      M.core.canonical.triad.regular.height (M.initialSublevelR31 x).val =
        M.core.canonical.triad.regular.cuts 0 :=
  M.core.canonical.triad.regular.initial_upper x

end Initial
end Poincare4D.H2F
