import HMNeatR21Witness

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open HM

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
  {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}

/-- The finite cutoff sum supplies a global regular defining function for the R2.1 tail. -/
def patchedDefining_neat (M : HandleModelR21 X N S O) : NeatFrontier U M.tail where
  ρ := patchedDefining M
  c := 0
  smooth := patchedDefining_smooth M
  eq := patchedDefining_tail_eq M
  regular y hy := by
    rcases patchedDefining_zero_alternative M y hy with ⟨hg,hd⟩ | ⟨γ,d,hγ,hγ1,hside,hder,hne⟩
    · intro hbad
      apply (normalizedNeat N).regular y hg
      change Morse.IsCriticalPointAt nativeModel (oldDefining N) y
      rw [critical_iff_mvfderiv_zero]
      have hb := (critical_iff_mvfderiv_zero nativeModel (patchedDefining M) y).mp hbad
      rwa [hd] at hb
    · have hF : MDifferentiableAt nativeModel 𝓘(ℝ) (patchedDefining M) (γ 1) :=
        (patchedDefining_smooth M).contMDiffAt.mdifferentiableAt (by norm_num)
      have h := not_critical_of_curve nativeModel hF
        (hγ.mdifferentiableAt (by norm_num)) hder hne
      simpa only [hγ1] using h
  bottom_regular p hp := by
    rcases patchedDefining_zero_alternative M (bottom (U : Set P) p) hp with
      ⟨hg,hd⟩ | ⟨γ,d,hγ,hγ1,hside,hder,hne⟩
    · intro hbad
      apply (normalizedNeat N).bottom_regular p hg
      change Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (oldDefining N ∘ bottom (U : Set P)) p
      have hF : MDifferentiableAt nativeModel 𝓘(ℝ) (patchedDefining M) (bottom (U : Set P) p) :=
        (patchedDefining_smooth M).contMDiffAt.mdifferentiableAt (by norm_num)
      have hG : MDifferentiableAt nativeModel 𝓘(ℝ) (oldDefining N) (bottom (U : Set P) p) :=
        (oldDefining_smooth N).contMDiffAt.mdifferentiableAt (by norm_num)
      have he := (bottom_contMDiffAt (U := U) p).mdifferentiableAt (by norm_num)
      have hcomp : mvfderiv 𝓘(ℝ,Euclidean4) (patchedDefining M ∘ bottom (U : Set P)) p =
          mvfderiv 𝓘(ℝ,Euclidean4) (oldDefining N ∘ bottom (U : Set P)) p := by
        rw [mvfderiv_comp p hF he,mvfderiv_comp p hG he,hd]
      rw [critical_iff_mvfderiv_zero]
      change Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (patchedDefining M ∘ bottom (U : Set P)) p at hbad
      have hb := (critical_iff_mvfderiv_zero 𝓘(ℝ,Euclidean4) _ p).mp hbad
      rwa [hcomp] at hb
    · exact bottom_not_critical_of_curve (patchedDefining M) p γ d
        (patchedDefining_smooth M).contMDiffAt hγ hγ1
        (hside .bottom ⟨p,rfl⟩) hder hne
  top_regular u hu := by
    rcases patchedDefining_zero_alternative M (top (U : Set P) u) hu with
      ⟨hg,hd⟩ | ⟨γ,d,hγ,hγ1,hside,hder,hne⟩
    · intro hbad
      apply (normalizedNeat N).top_regular u hg
      change Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (oldDefining N ∘ (fun q : U => top (U : Set P) q)) u
      have hF : MDifferentiableAt nativeModel 𝓘(ℝ) (patchedDefining M) (top (U : Set P) u) :=
        (patchedDefining_smooth M).contMDiffAt.mdifferentiableAt (by norm_num)
      have hG : MDifferentiableAt nativeModel 𝓘(ℝ) (oldDefining N) (top (U : Set P) u) :=
        (oldDefining_smooth N).contMDiffAt.mdifferentiableAt (by norm_num)
      have he := (top_contMDiffAt (U := U) u).mdifferentiableAt (by norm_num)
      have hcomp : mvfderiv 𝓘(ℝ,Euclidean4) (patchedDefining M ∘ (fun q : U => top (U : Set P) q)) u =
          mvfderiv 𝓘(ℝ,Euclidean4) (oldDefining N ∘ (fun q : U => top (U : Set P) q)) u := by
        rw [mvfderiv_comp u hF he,mvfderiv_comp u hG he,hd]
      rw [critical_iff_mvfderiv_zero]
      change Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4) (patchedDefining M ∘ (fun q : U => top (U : Set P) q)) u at hbad
      have hb := (critical_iff_mvfderiv_zero 𝓘(ℝ,Euclidean4) _ u).mp hbad
      rwa [hcomp] at hb
    · exact top_not_critical_of_curve (patchedDefining M) u γ d
        (patchedDefining_smooth M).contMDiffAt hγ hγ1
        (hside .top ⟨u,rfl⟩) hder hne

/-- Exact frozen revision-2.1 HA1, with no added hypotheses. -/
theorem handleNeatModelTargetR21_holds (U : Opens P) : handleNeatModelTargetR21 U := by
  intro X N j S O M
  exact ⟨model_tail_isClosed M.toHandleModel,⟨patchedDefining_neat M⟩⟩

end Poincare4D.H1.Handle
