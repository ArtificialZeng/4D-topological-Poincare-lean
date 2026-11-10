import HoleCQuotient

noncomputable section
set_option autoImplicit false
namespace Poincare4D.IdealDesign
open Set Metric
open Poincare4D.BingShrinking.Whitehead (Ambient)
open Poincare4D.BingShrinking.Whitehead.CantorExit (gapCentre)

/-- The quotient parametrization, totalized away from the core by `coreProj`. -/
def holeCParam {X : Type} (q : ↥coreK → X) (e : List Bool) (p : List Step)
    (lam : ℝ) (X₀ : Ambient) : X := q (coreProj (holeRay e p lam X₀))

/-- The compact parameter domain including the apex. -/
def holeCRayDomain (e : List Bool) (r₀ L : ℝ) : Set (ℝ × Ambient) :=
  Icc 0 L ×ˢ {X₀ ∈ faceModel e | ‖X₀.2.2‖ ≤ r₀}

theorem isCompact_holeCRayDomain (e : List Bool) (r₀ L : ℝ) :
    IsCompact (holeCRayDomain e r₀ L) := by
  exact isCompact_Icc.prod ((isCompact_faceModel e).inter_right
    (isClosed_le ((continuous_snd.comp continuous_snd).norm) continuous_const))

theorem holeRay_mem_coreK_nonneg {e : List Bool} {p : List Step} {r₀ lam : ℝ}
    (hr : r₀ ≤ 2) (h0 : 0 ≤ lam) (hlr : lam ≤ 1 + (2 - r₀) / 4) (hl2 : lam ≤ 2)
    {X₀ : Ambient} (hX : X₀ ∈ faceModel e) (hXr : ‖X₀.2.2‖ ≤ r₀) :
    holeRay e p lam X₀ ∈ coreK := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst lam
    exact coreU_subset_coreK (closedHole_subset_coreU e p
      (holeRay_mem_closedHole e p hX.1 (face_height_mem hX) le_rfl (by norm_num)))
  · exact coreU_subset_coreK (holeRay_mem_coreU hr h hlr hl2 hX hXr)

/-- On a set mapped into the core, the totalization of the core projection is continuous. -/
theorem continuousOn_comp_coreProj {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
    {S : Set Z} {f : Z → Ambient} (hf : ContinuousOn f S) (hcore : MapsTo f S coreK)
    {q : ↥coreK → X} (hq : Continuous q) : ContinuousOn (fun z => q (coreProj (f z))) S := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  have heq : S.domRestrict (fun z => q (coreProj (f z))) =
      fun z : ↥S => q ⟨f z, hcore z.2⟩ := by
    funext z
    exact congrArg q (coreProj_of_mem (hcore z.2))
  rw [heq]
  exact hq.comp (Continuous.subtype_mk hf _)

theorem continuousOn_holeRay_window (e : List Bool) (p : List Step) {r₀ L : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4) :
    ContinuousOn (fun z : ℝ × Ambient => holeRay e p z.1 z.2) (holeCRayDomain e r₀ L) := by
  exact (continuousOn_lift4_pathMap p).comp (continuous_holeHom (lastSign p) (gapCentre e)).continuousOn
    (fun z hz => norm_holeHom_le' _ _ hr hz.1.1 (hz.1.2.trans hLr) hz.2.2)

/-- Both quotient parametrizations are uniformly continuous on the same compact ray window. -/
theorem uniformContinuousOn_holeCParam {X : Type} [PseudoMetricSpace X] (q : ↥coreK → X)
    (hq : Continuous q) (e : List Bool) (p : List Step) {r₀ L : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4) (hL2 : L ≤ 2) :
    UniformContinuousOn (fun z : ℝ × Ambient => holeCParam q e p z.1 z.2) (holeCRayDomain e r₀ L) := by
  apply (isCompact_holeCRayDomain e r₀ L).uniformContinuousOn_of_continuous
  exact continuousOn_comp_coreProj (continuousOn_holeRay_window e p hr hLr)
    (fun z hz => holeRay_mem_coreK_nonneg hr hz.1.1 (hz.1.2.trans hLr) (hz.1.2.trans hL2) hz.2.1 hz.2.2) hq

/-- A single modulus controls a change of the ratio at every face point in the compact window. -/
theorem exists_holeCParam_modulus {X : Type} [PseudoMetricSpace X] (q : ↥coreK → X)
    (hq : Continuous q) (e : List Bool) (p : List Step) {r₀ L : ℝ}
    (hr : r₀ ≤ 2) (hLr : L ≤ 1 + (2 - r₀) / 4) (hL2 : L ≤ 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η : ℝ, 0 < η ∧ ∀ lam ∈ Icc 0 L, ∀ lam' ∈ Icc 0 L,
      ∀ X₀ ∈ faceModel e, ‖X₀.2.2‖ ≤ r₀ → |lam - lam'| < η →
        dist (holeCParam q e p lam X₀) (holeCParam q e p lam' X₀) < τ := by
  obtain ⟨η, hη, hh⟩ := Metric.uniformContinuousOn_iff.1
    (uniformContinuousOn_holeCParam q hq e p hr hLr hL2) τ hτ
  refine ⟨η, hη, ?_⟩
  intro lam hl lam' hl' X₀ hX hXr hd
  apply hh (lam, X₀) ⟨hl, hX, hXr⟩ (lam', X₀) ⟨hl', hX, hXr⟩
  simp only [Prod.dist_eq, dist_self, Real.dist_eq]
  rw [max_eq_left (abs_nonneg (lam - lam'))]
  exact hd

end Poincare4D.IdealDesign
