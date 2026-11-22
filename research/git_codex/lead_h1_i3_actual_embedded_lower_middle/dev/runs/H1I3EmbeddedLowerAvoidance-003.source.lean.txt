import H1I3ActualEmbeddedLowerMiddle

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A}

namespace PreparedTipPair

def lowerLeftParameters (T : PreparedTipPair R m b N s L A) : Set I :=
  {t | (t : ℝ) ≤ 3*T.ε/4}

def lowerRightParameters (T : PreparedTipPair R m b N s L A) : Set I :=
  {t | 1-3*T.ε/4 ≤ (t : ℝ)}

def lowerCentralParameters (T : PreparedTipPair R m b N s L A) : Set I :=
  {t | (t:ℝ) ∈ Ioo (3*T.ε/4) (1-3*T.ε/4)}

theorem lowerCentral_subset_middle (T : PreparedTipPair R m b N s L A) :
    T.lowerCentralParameters ⊆ Icc T.a T.d := by
  intro t ht
  change (T.a:ℝ) ≤ (t:ℝ) ∧ (t:ℝ) ≤ (T.d:ℝ)
  rw [T.a_exact,T.d_exact]
  exact ⟨by linarith [ht.1,T.ε_pos],by linarith [ht.2,T.ε_pos]⟩

theorem lower_tip_parameters_or_central (T : PreparedTipPair R m b N s L A) (t : I) :
    t ∈ T.lowerLeftParameters ∪ T.lowerRightParameters ∨ t ∈ T.lowerCentralParameters := by
  by_cases hl : (t:ℝ) ≤ 3*T.ε/4
  · exact Or.inl (Or.inl hl)
  by_cases hr : 1-3*T.ε/4 ≤ (t:ℝ)
  · exact Or.inl (Or.inr hr)
  exact Or.inr ⟨lt_of_not_ge hl,lt_of_not_ge hr⟩

end PreparedTipPair

namespace EmbeddedLowerMiddle
variable (D : EmbeddedLowerMiddle T)

private theorem left_parameter_mem {t : I} (ht : t ∈ T.lowerLeftParameters) :
    (t:ℝ)/(2*T.ε) ∈ Ioo (-2) 2 := by
  have hv : (t:ℝ) ≤ 3*T.ε/4 := ht
  have hε : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  exact ⟨(lt_div_iff₀ hε).mpr (by linarith [t.2.1,T.ε_pos]),
    (div_lt_iff₀ hε).mpr (by linarith [hv,T.ε_pos])⟩

private theorem right_parameter_mem {t : I} (ht : t ∈ T.lowerRightParameters) :
    ((t:ℝ)-1)/(2*T.ε) ∈ Ioo (-2) 2 := by
  have hv : 1-3*T.ε/4 ≤ (t:ℝ) := ht
  have hε : 0 < 2*T.ε := mul_pos (by norm_num) T.ε_pos
  exact ⟨(lt_div_iff₀ hε).mpr (by linarith [hv,T.ε_pos]),
    (div_lt_iff₀ hε).mpr (by linarith [t.2.2,T.ε_pos])⟩

theorem fixed_tip_union_injOn :
    InjOn D.lower (T.lowerLeftParameters ∪ T.lowerRightParameters) := by
  have hε : 2*T.ε ≠ 0 := mul_ne_zero (by norm_num) T.ε_pos.ne'
  have hL : MapsTo D.lower T.lowerLeftParameters T.leftSupport := by
    intro t ht
    rw [T.left_read_of_tip D.lower D.left_tip t ht]
    exact T.leftBox.map_write (tipCoord_mem T.leftBox T.left_norm true
      (abs_lt.mpr (left_parameter_mem ht)))
  have hR : MapsTo D.lower T.lowerRightParameters T.rightSupport := by
    intro t ht
    rw [T.right_read_of_tip D.lower D.right_tip t ht]
    exact T.rightBox.map_write (tipCoord_mem T.rightBox T.right_norm false
      (abs_lt.mpr (right_parameter_mem ht)))
  intro t ht u hu e
  rcases ht with htl | htr <;> rcases hu with hul | hur
  · rw [T.left_read_of_tip D.lower D.left_tip t htl,T.left_read_of_tip D.lower D.left_tip u hul] at e
    have h := T.left_inj (left_parameter_mem htl) (left_parameter_mem hul) e
    exact Subtype.ext ((div_left_inj' hε).mp h)
  · exact False.elim (Set.disjoint_left.mp T.supports_disjoint (hL htl) (e.symm ▸ hR hur))
  · exact False.elim (Set.disjoint_left.mp T.supports_disjoint (hL hul) (e ▸ hR htr))
  · rw [T.right_read_of_tip D.lower D.right_tip t htr,T.right_read_of_tip D.lower D.right_tip u hur] at e
    have h := T.right_inj (right_parameter_mem htr) (right_parameter_mem hur) e
    have h' := (div_left_inj' hε).mp h
    exact Subtype.ext (by linarith)

/-- Full injectivity is equivalent to avoiding the unchanged outer tips
from the central read. All same-piece and overlap collisions are ruled out. -/
theorem full_injective_iff_central_avoids_fixed_outer :
    Injective D.lower ↔
      Disjoint (D.lower '' T.lowerCentralParameters) (T.lower '' (Icc T.a T.d)ᶜ) := by
  constructor
  · intro hi
    apply Set.disjoint_left.mpr
    rintro y ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
    have e : t = u := hi (he.symm.trans (D.fixed_outer hu).symm)
    exact hu (e ▸ T.lowerCentral_subset_middle ht)
  · intro h t u e
    have hOut {v : I} (hv : v ∉ Icc T.a T.d) :
        v ∈ T.lowerLeftParameters ∪ T.lowerRightParameters := by
      rcases T.lower_tip_parameters_or_central v with hh | hh
      · exact hh
      · exact False.elim (hv (T.lowerCentral_subset_middle hh))
    have hCross {v w : I} (hv : v ∈ T.lowerCentralParameters) (hw : w ∉ Icc T.a T.d)
        (he : D.lower v = D.lower w) : False :=
      Set.disjoint_left.mp h ⟨v,hv,rfl⟩ ⟨w,hw,(D.fixed_outer hw).symm.trans he.symm⟩
    by_cases ht : t ∈ Icc T.a T.d
    · by_cases hu : u ∈ Icc T.a T.d
      · exact D.middle_injOn ht hu e
      · rcases T.lower_tip_parameters_or_central t with ht' | ht'
        · exact D.fixed_tip_union_injOn ht' (hOut hu) e
        · exact False.elim (hCross ht' hu e)
    · by_cases hu : u ∈ Icc T.a T.d
      · rcases T.lower_tip_parameters_or_central u with hu' | hu'
        · exact D.fixed_tip_union_injOn (hOut ht) hu' e
        · exact False.elim (hCross hu' ht e.symm)
      · exact D.fixed_tip_union_injOn (hOut ht) (hOut hu) e

/-- Compactness excludes both sufficiently short endpoint arcs from the
entire embedded middle. This leaves only outer parameters away from the tips. -/
theorem compact_middle_avoids_short_outer_tips :
    ∃ δ : ℝ, 0 < δ ∧ δ < T.ε/2 ∧
      Disjoint (D.lower '' Icc T.a T.d)
        (T.lower '' {t : I | (t:ℝ) < δ ∨ 1-δ < (t:ℝ)}) := by
  let C := D.lower '' Icc T.a T.d
  have hC : IsClosed C := (isCompact_Icc.image D.lower.continuous).isClosed
  have hphys : C ⊆ interiorStratum U := by
    rintro _ ⟨t,ht,rfl⟩
    rw [D.middle_read t ht,physical_interior_native]
    exact (D.loop (T.sampleTime t)).property
  have hp : p ∈ sideSet U s := by
    have h : T.upperHom (1,0) = T.upper 0 := T.upperHom.apply_one 0
    rw [show p = T.upper 0 from T.upper.source.symm,← h]
    exact (T.upper_side (1,0)).1
  have hq : q ∈ sideSet U s := by
    have h : T.upperHom (1,1) = T.upper 1 := T.upperHom.apply_one 1
    rw [show q = T.upper 1 from T.upper.target.symm,← h]
    exact (T.upper_side (1,1)).1
  have hp' : p ∉ C := fun h => Set.disjoint_left.mp (interiorStratum_disjoint_side s) (hphys h) hp
  have hq' : q ∉ C := fun h => Set.disjoint_left.mp (interiorStratum_disjoint_side s) (hphys h) hq
  let S := T.lower.extend ⁻¹' Cᶜ
  have hS : IsOpen S := hC.isOpen_compl.preimage T.lower.continuous_extend
  have h0 : (0:ℝ) ∈ S := by simpa [S] using hp'
  have h1 : (1:ℝ) ∈ S := by simpa [S] using hq'
  obtain ⟨r₀,hr₀,hs₀⟩ := Metric.isOpen_iff.mp hS 0 h0
  obtain ⟨r₁,hr₁,hs₁⟩ := Metric.isOpen_iff.mp hS 1 h1
  let δ := min (T.ε/4) (min r₀ r₁)
  have hδ : 0 < δ := lt_min (by linarith [T.ε_pos]) (lt_min hr₀ hr₁)
  refine ⟨δ,hδ,(min_le_left ..).trans_lt (by linarith [T.ε_pos]),?_⟩
  apply Set.disjoint_left.mpr
  rintro w hw ⟨t,ht,rfl⟩
  have hdist : (t:ℝ) ∈ S := by
    rcases ht with ht | ht
    · apply hs₀
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg t.2.1]
      exact ht.trans_le ((min_le_right ..).trans (min_le_left ..))
    · apply hs₁
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr t.2.2)]
      have hδr : δ ≤ r₁ := (min_le_right ..).trans (min_le_right ..)
      linarith
  change T.lower.extend (t:ℝ) ∉ C at hdist
  rw [Path.extend_apply T.lower t.property] at hdist
  exact hdist hw

end EmbeddedLowerMiddle
end Poincare4D.H1.Handle.I3SmoothMiddle
