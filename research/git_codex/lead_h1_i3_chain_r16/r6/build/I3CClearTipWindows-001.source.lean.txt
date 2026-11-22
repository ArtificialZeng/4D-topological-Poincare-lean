import I3CPreparedClearTips
import H1I3OriginalFullLowerEmbedding
import H1I3UpperSideProtected

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3Middle I3SmoothMiddle I3NativePeriodic I3UpperSide
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X Z : Set (W U)}
  {N : NeatFrontier U X} {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A}

theorem lower_tips_avoid (D : EmbeddedLowerMiddle T)
    (hL : T.leftSupport ⊆ Zᶜ) (hR : T.rightSupport ⊆ Zᶜ) :
    ∀ t ∈ enlargedTipParameters T 0, D.lower t ∉ Z := by
  intro t ht
  rcases ht with ht | ht
  · have h : (t:ℝ) ≤ 3*T.ε/4 := by simpa using ht
    rw [D.left_tip t h]
    exact hL (T.leftBox.map_write (tipCoord_mem T.leftBox T.left_norm true
      (insertedTipTime_small T.ε_pos (by linarith [T.ε_pos]) true true)))
  · have h : ((unitInterval.symm t : unitInterval):ℝ) ≤ 3*T.ε/4 := by
      rw [reverse_time_depth]
      change 1-3*T.ε/4-0 ≤ (t:ℝ) at ht
      linarith
    have e := D.right_tip (unitInterval.symm t) h
    simp only [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm] at e
    rw [e]
    exact hR (T.rightBox.map_write (tipCoord_mem T.rightBox T.right_norm false
      (insertedTipTime_small T.ε_pos (by linarith [T.ε_pos]) false true)))

/-- A closed obstacle missing the exact tips also misses sufficiently
small enlarged windows of the actual lower read. -/
theorem clear_full_lower_windows (D : EmbeddedLowerMiddle T) (hZ : IsClosed Z)
    (hL : T.leftSupport ⊆ Zᶜ) (hR : T.rightSupport ⊆ Zᶜ) :
    ∃ B : FullLowerWindows D, ∀ t ∈ enlargedTipParameters T B.β, D.lower t ∉ Z := by
  obtain ⟨B⟩ := FullLowerWindows.exists_windows D
  let K : Set (ℝ × unitInterval) := {z | z.2 ∈ enlargedTipParameters T z.1 ∧ D.lower z.2 ∈ Z}
  have hK : IsClosed K := by
    have h₀ : Continuous (fun z : ℝ × unitInterval => 3*T.ε/4+z.1) :=
      continuous_const.add continuous_fst
    have h₁ : Continuous (fun z : ℝ × unitInterval => 1-3*T.ε/4-z.1) :=
      continuous_const.sub continuous_fst
    have hv : Continuous (fun z : ℝ × unitInterval => (z.2:ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((isClosed_le hv h₀).union (isClosed_le h₁ hv)).inter
      (hZ.preimage (D.lower.continuous.comp continuous_snd))
  have hO : IsOpen (Prod.fst '' K)ᶜ := (isClosedMap_fst_of_compactSpace _ hK).isOpen_compl
  have hzero : (0:ℝ) ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨r,t⟩,ht,hr⟩
    change r = 0 at hr
    subst r
    exact lower_tips_avoid D hL hR t ht.1 ht.2
  obtain ⟨ε,hε,hεK⟩ := Metric.isOpen_iff.mp hO 0 hzero
  let β := min B.β (ε/2)
  have hβ : 0 < β := lt_min B.β_pos (by linarith)
  have hβ₀ : β ≤ B.β := min_le_left _ _
  have hβK : β ∈ (Prod.fst '' K)ᶜ := hεK (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hβ]
    exact (min_le_right _ _).trans_lt (by linarith))
  let C : FullLowerWindows D :=
    { B with
      β := β
      β_pos := hβ
      β_small := hβ₀.trans_lt B.β_small
      tip_inj := B.tip_inj.mono (by
        rintro t (ht | ht)
        · left
          change (t:ℝ) ≤ 3*T.ε/4+β at ht
          change (t:ℝ) ≤ 3*T.ε/4+B.β
          linarith
        · right
          change 1-3*T.ε/4-β ≤ (t:ℝ) at ht
          change 1-3*T.ε/4-B.β ≤ (t:ℝ)
          linarith) }
  exact ⟨C,fun t ht h => hβK ⟨(β,t),⟨ht,h⟩,rfl⟩⟩

theorem doubled_lower_envelope_avoids {D : EmbeddedLowerMiddle T} (B : FullLowerWindows D)
    (hClear : ∀ t ∈ enlargedTipParameters T B.β, D.lower t ∉ Z) :
    ∀ θ ∈ B.envelope, (B.doubledCurve θ).val ∉ Z := by
  intro θ hθ
  obtain ⟨v,hv,he⟩ := B.envelope_subset_wide hθ
  obtain ⟨t,_,ht,hr⟩ := B.base_read hv
  rw [← B.doubledCurve_fiber he,hr]
  exact hClear t ht

theorem upper_envelope_avoids
    (hL : T.leftSupport ⊆ Zᶜ) (hR : T.rightSupport ⊆ Zᶜ) :
    ∀ θ ∈ upperEnvelope T, sideIn U s (upperCurve T θ) ∉ Z := by
  intro θ hθ
  obtain ⟨v,hv,he⟩ := upperEnvelope_subset_wide T hθ
  obtain ⟨ht,hr⟩ := upperBase_read T hv
  rw [← upperCurve_fiber T he,hr]
  rcases ht with ht | ht
  · rw [upperExt_left T ht]
    exact hL (sideLine_mem T.leftBox T.left_norm (leftArgument_mem T ht)).2
  · rw [upperExt_right T ht]
    exact hR (sideLine_mem T.rightBox T.right_norm (rightArgument_mem T ht)).2

end Poincare4D.H1.Handle.I3C
