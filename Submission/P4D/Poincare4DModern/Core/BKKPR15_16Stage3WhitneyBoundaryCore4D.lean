import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SelectedMixedWhitneyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3BoundaryIsolation4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact identification of the full boundary of the framed lens with
the two selected guide arcs. Once the strict interiors avoid *all*
guide arcs, foreign Whitney core images miss the chosen boundaries.
The locally finite isolation lemmas then give simultaneously clean
boundary neighborhoods and compact normal widths without changing
any selected Whitney core. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- The closed parabola lens is the disjoint union of its strict
interior and its two polynomial boundary arcs. At either endpoint
both equations hold. -/
lemma stage3_closedLens_boundary_eq {p : Euc 2} (hp : p ∈ parabLens2D)
    (hnot : p ∉ parabLensInt2D) :
    p 1 = p 0 ^ 2 - 1 ∨ p 1 = 1 - p 0 ^ 2 := by
  by_contra h
  push Not at h
  have hlo := lt_of_le_of_ne hp.2.1 (Ne.symm h.1)
  have hhi := lt_of_le_of_ne hp.2.2 h.2
  have hs : |p 0| < 1 := by
    by_contra hn
    push Not at hn
    have hs2 : p 0 ^ 2 = 1 := by
      rw [← sq_abs,le_antisymm hp.1 hn]
      norm_num
    linarith
  exact hnot ⟨hs,hlo,hhi⟩

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}

namespace Stage3SelectedMixedWhitneyFamily
variable (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- The complete Whitney-core image, including its two intended arcs. -/
def coreCarrier (k : D.κ) : Set M := (T.framed k).Ψ_W '' parabLens4D

theorem coreCarrier_compact (k : D.κ) : IsCompact (T.coreCarrier k) := by
  exact isCompact_parabLens4D.image_of_continuousOn ((T.framed k).contMDiffOn_Ψ.continuousOn.mono
    (Metric.self_subset_thickening (T.framed k).hrW_pos _))

theorem coreCarrier_sub (k : D.κ) : T.coreCarrier k ⊆ T.carrier k :=
  (T.framed k).image_lens_subset_compactCarrier

theorem coreCarrier_locallyFinite : LocallyFinite T.coreCarrier :=
  T.carrier_locallyFinite.subset T.coreCarrier_sub

/-- A point on the boundary of a chosen Whitney disc is on its own
prescribed guiding circle, exactly and not just near it. -/
theorem boundary_core_in_guide (k : D.κ) (p : Euc 2)
    (hp : p ∈ parabLens2D) (hnot : p ∉ parabLensInt2D) :
    (T.framed k).wCore p ∈ D.image k := by
  have hs : p 0 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hp.1
  let u := Stage3MixedWhitneyArcs.stripClock (p 0) hs
  rcases stage3_closedLens_boundary_eq hp hnot with hF | hG
  · have heq : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
      parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)]) := by
      ext j; fin_cases j <;> simp [parabSheetF,hF]
    change (T.framed k).Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∈ D.image k
    rw [heq,(T.framed k).eq_parabSheetF (p 0) 0
      (by linarith [hp.1,(T.framed k).hrtop_pos])
      (by rw [abs_zero]; exact div_pos (T.framed k).hrtop_pos (by norm_num)),
      T.disc_eq k (p 0) 0 (by linarith [hp.1,T.radius_pos k])
      (by rw [abs_zero]; exact div_pos (T.radius_pos k) (by norm_num)),
      D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k (p 0) hs]
    exact Or.inl ⟨u,rfl⟩
  · have heq : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
      parabSheetG (WithLp.toLp 2 ![(0:ℝ),p 0]) := by
      ext j; fin_cases j <;> simp [parabSheetG,hG]
    change (T.framed k).Ψ_W (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0]) ∈ D.image k
    rw [heq,(T.framed k).eq_parabSheetG 0 (p 0)
      (by linarith [hp.1,(T.framed k).hrtop_pos])
      (by rw [abs_zero]; exact div_pos (T.framed k).hrtop_pos (by norm_num)),
      T.sphere_eq k 0 (p 0) (by linarith [hp.1,T.radius_pos k])
      (by rw [abs_zero]; exact div_pos (T.radius_pos k) (by norm_num)),
      D.sphereStripMap_on_arc k (p 0) hs]
    exact Or.inr ⟨u,rfl⟩

/-- Strict Whitney interior avoidance of all guides implies the actual
separation of each guide from every foreign full Whitney core. No
separation of Whitney interiors from one another is needed. -/
theorem guides_disjoint_foreign_coreCarrier
    (hInterior : ∀ k p, p ∈ parabLensInt2D → ∀ l (t : unitInterval),
      (T.framed k).wCore p ≠ D.discArc l t ∧
      (T.framed k).wCore p ≠ D.sphereArc l t)
    {k l : D.κ} (hne : k ≠ l) :
    Disjoint (D.image k) (T.coreCarrier l) := by
  apply Set.disjoint_left.mpr
  intro x hx hxW
  obtain ⟨z,hz,rfl⟩ := hxW
  let p : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
  have hp : p ∈ parabLens2D := hz.2.2
  have heq : (T.framed l).wCore p = (T.framed l).Ψ_W z := by
    unfold FramedWhitneyDiscOnCollar4D.wCore
    congr 1
    ext j; fin_cases j <;> simp [p,hz.1,hz.2.1]
  rw [← heq] at hx
  by_cases hi : p ∈ parabLensInt2D
  · rcases hx with ⟨t,ht⟩ | ⟨t,ht⟩
    · exact (hInterior l p hi k t).1 ht.symm
    · exact (hInterior l p hi k t).2 ht.symm
  · exact Set.disjoint_left.mp (D.image_pairwise_disjoint hne) hx
      (T.boundary_core_in_guide l p hp hi)

/-- Shrink all existing compact collar neighborhoods and then the
Whitney normal widths so that each neighborhood avoids every other
Whitney core and every other narrowed Whitney carrier. The new
carrier is still within the original fixed compact control envelope.
Only the already selected strict-interior guide avoidance is used. -/
theorem exists_isolated_guide_carriers
    (hInterior : ∀ k p, p ∈ parabLensInt2D → ∀ l (t : unitInterval),
      (T.framed k).wCore p ≠ D.discArc l t ∧
      (T.framed k).wCore p ≠ D.sphereArc l t) :
    ∃ (N' : D.κ → Set M) (τ : D.κ → ℝ),
      (∀ k, IsCompact (N' k)) ∧
      (∀ k, D.image k ⊆ interior (N' k)) ∧
      (∀ k, N' k ⊆ interior (T.N k)) ∧
      Pairwise (Disjoint on N') ∧ LocallyFinite N' ∧
      (∀ k, 0 < τ k ∧ τ k < (T.framed k).r_W/2) ∧
      (∀ k, IsCompact ((T.framed k).Ψ_W '' Metric.cthickening (τ k) parabLens4D)) ∧
      (∀ k, T.coreCarrier k ⊆ (T.framed k).Ψ_W '' Metric.cthickening (τ k) parabLens4D) ∧
      (∀ k, (T.framed k).Ψ_W '' Metric.cthickening (τ k) parabLens4D ⊆ T.carrier k) ∧
      (∀ k l, k ≠ l →
        Disjoint ((T.framed k).Ψ_W '' Metric.cthickening (τ k) parabLens4D) (N' l)) := by
  obtain ⟨N',hNc,hNint,hNsub,hNpw,hNlf,hNW⟩ :=
    stage3_exists_isolated_boundary_neighborhoods D.isCompact_image T.N_cpt T.image_sub T.N_pw T.N_lf
      T.coreCarrier_compact T.coreCarrier_locallyFinite
      (fun k l hne => T.guides_disjoint_foreign_coreCarrier hInterior hne)
  have hdisj : ∀ k l, k ≠ l → Disjoint (T.coreCarrier k) (N' l) :=
    fun k l hne => (hNW l k hne.symm).symm
  obtain ⟨τ,hτ,hτlt,hTc,hTcore,hTdisj⟩ :=
    stage3_exists_relative_carrier_thickness isCompact_parabLens4D hNc hNlf
      (fun k => (T.framed k).Ψ_W) (fun k => (T.framed k).r_W / 2)
      (fun k => half_pos (T.framed k).hrW_pos)
      (fun k => (T.framed k).contMDiffOn_Ψ.continuousOn.mono
        (Metric.thickening_mono (half_le_self (T.framed k).hrW_pos.le) _))
      hdisj
  refine ⟨N',τ,hNc,hNint,hNsub,hNpw,hNlf,fun k => ⟨hτ k,hτlt k⟩,
    hTc,hTcore,?_,hTdisj⟩
  intro k
  exact Set.image_mono (Metric.cthickening_mono (hτlt k).le _)

end Stage3SelectedMixedWhitneyFamily

end Actual

#print axioms Stage3SelectedMixedWhitneyFamily.boundary_core_in_guide
#print axioms Stage3SelectedMixedWhitneyFamily.guides_disjoint_foreign_coreCarrier
#print axioms Stage3SelectedMixedWhitneyFamily.exists_isolated_guide_carriers

end Poincare4DModern.Core
