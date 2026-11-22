import H1I3EmbeddedLowerRange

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

def shortTipParameters (η : ℝ) : Set I :=
  {t | (t:ℝ) ≤ η} ∪ {t | 1-η ≤ (t:ℝ)}

theorem isClosed_shortTipParameters (η : ℝ) : IsClosed (shortTipParameters η) :=
  (isClosed_le continuous_subtype_val continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val)

def enlargedTipParameters (T : PreparedTipPair R m b N s L A) (β : ℝ) : Set I :=
  {t | (t:ℝ) ≤ 3*T.ε/4+β} ∪ {t | 1-3*T.ε/4-β ≤ (t:ℝ)}

namespace EmbeddedLowerMiddle
variable (D : EmbeddedLowerMiddle T)

/-- Extend the injective collars a little past the closed protected seam
parameters. At the original seam markers the compact outer tails are disjoint. -/
theorem exists_enlarged_tip_inj :
    ∃ β : ℝ, 0 < β ∧ β < T.ε/8 ∧ InjOn D.lower (enlargedTipParameters T β) := by
  let tail : Set I := {t | (t:ℝ) ≤ (T.a:ℝ)} ∪ {t | (T.d:ℝ) ≤ (t:ℝ)}
  let F := D.lower '' tail
  have hF : IsClosed F := ((show IsClosed tail from
    (isClosed_le continuous_subtype_val continuous_const).union
      (isClosed_le continuous_const continuous_subtype_val)).isCompact.image D.lower.continuous).isClosed
  let k : I := ⟨3*T.ε/4,⟨by linarith [T.ε_pos],by linarith [T.ε_small]⟩⟩
  let l : I := ⟨1-3*T.ε/4,⟨by linarith [T.ε_small],by linarith [T.ε_pos]⟩⟩
  have hk : k ∉ tail := by
    rintro (h | h)
    · change 3*T.ε/4 ≤ (T.a:ℝ) at h
      linarith [T.a_exact,T.ε_pos]
    · change (T.d:ℝ) ≤ 3*T.ε/4 at h
      linarith [T.d_exact,T.ε_small]
  have hl : l ∉ tail := by
    rintro (h | h)
    · change 1-3*T.ε/4 ≤ (T.a:ℝ) at h
      linarith [T.a_exact,T.ε_small]
    · change (T.d:ℝ) ≤ 1-3*T.ε/4 at h
      linarith [T.d_exact,T.ε_pos]
  have htail : tail ⊆ T.lowerLeftParameters ∪ T.lowerRightParameters := by
    intro t ht
    rcases ht with h | h
    · left
      change (t:ℝ) ≤ 3*T.ε/4
      change (t:ℝ) ≤ (T.a:ℝ) at h
      linarith [T.a_exact,T.ε_pos]
    · right
      change 1-3*T.ε/4 ≤ (t:ℝ)
      change (T.d:ℝ) ≤ (t:ℝ) at h
      linarith [T.d_exact,T.ε_pos]
  have hFk : D.lower k ∉ F := by
    rintro ⟨t,ht,e⟩
    exact hk ((D.fixed_tip_union_injOn (htail ht) (Or.inl (show (k:ℝ) ≤ 3*T.ε/4 from le_rfl)) e) ▸ ht)
  have hFl : D.lower l ∉ F := by
    rintro ⟨t,ht,e⟩
    exact hl ((D.fixed_tip_union_injOn (htail ht) (Or.inr (show 1-3*T.ε/4 ≤ (l:ℝ) from le_rfl)) e) ▸ ht)
  let G := D.lower.extend ⁻¹' Fᶜ
  have hG : IsOpen G := hF.isOpen_compl.preimage D.lower.continuous_extend
  have hkG : (k:ℝ) ∈ G := by
    change D.lower.extend (k:ℝ) ∉ F
    rwa [Path.extend_apply _ k.property]
  have hlG : (l:ℝ) ∈ G := by
    change D.lower.extend (l:ℝ) ∉ F
    rwa [Path.extend_apply _ l.property]
  obtain ⟨r,hr,hrG⟩ := Metric.isOpen_iff.mp hG (k:ℝ) hkG
  obtain ⟨z,hz,hzG⟩ := Metric.isOpen_iff.mp hG (l:ℝ) hlG
  let β := min (T.ε/16) (min (r/2) (z/2))
  have hb : 0 < β := lt_min (by linarith [T.ε_pos]) (lt_min (by linarith) (by linarith))
  have hbr : β < r := (min_le_right ..).trans_lt ((min_le_left ..).trans_lt (by linarith))
  have hbz : β < z := (min_le_right ..).trans_lt ((min_le_right ..).trans_lt (by linarith))
  have hnew {t : I} (ht : t ∈ enlargedTipParameters T β)
      (hc : t ∈ T.lowerCentralParameters) : D.lower t ∉ F := by
    have hcore₁ : 3*T.ε/4 < (t:ℝ) := hc.1
    have hcore₂ : (t:ℝ) < 1-3*T.ε/4 := hc.2
    have hg : (t:ℝ) ∈ G := by
      rcases ht with ht | ht
      · apply hrG
        change (t:ℝ) ≤ 3*T.ε/4+β at ht
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hcore₁.le)]
        change (t:ℝ)-3*T.ε/4 < r
        linarith
      · apply hzG
        change 1-3*T.ε/4-β ≤ (t:ℝ) at ht
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hcore₂.le)]
        change -(↑t-(1-3*T.ε/4)) < z
        linarith
    change D.lower.extend (t:ℝ) ∉ F at hg
    rwa [Path.extend_apply _ t.property] at hg
  refine ⟨β,hb,(min_le_left ..).trans_lt (by linarith [T.ε_pos]),?_⟩
  intro x hx y hy e
  have hinj {x y : I} (hx : x ∈ enlargedTipParameters T β)
      (hc : x ∈ T.lowerCentralParameters) (e : D.lower x = D.lower y) : x = y := by
    apply D.middle_injOn (T.lowerCentral_subset_middle hc) _ e
    have hy' : y ∉ tail := fun h => hnew hx hc ⟨y,h,e.symm⟩
    exact ⟨le_of_not_ge (fun h => hy' (Or.inl h)),le_of_not_ge (fun h => hy' (Or.inr h))⟩
  rcases T.lower_tip_parameters_or_central x with hx' | hx'
  · rcases T.lower_tip_parameters_or_central y with hy' | hy'
    · exact D.fixed_tip_union_injOn hx' hy' e
    · exact (hinj hy hy' e.symm).symm
  · exact hinj hx hx' e

end EmbeddedLowerMiddle

/-- The new window data are obtained from the already-produced lower read. -/
structure FullLowerWindows (D : EmbeddedLowerMiddle T) where
  η : ℝ
  η_pos : 0 < η
  η_small : η < T.ε/4
  β : ℝ
  β_pos : 0 < β
  β_small : β < T.ε/8
  short_clear : Disjoint (D.lower '' Icc T.a T.d) (T.lower '' shortTipParameters η)
  tip_inj : InjOn D.lower (enlargedTipParameters T β)

namespace FullLowerWindows
variable {D : EmbeddedLowerMiddle T}

theorem exists_windows (D : EmbeddedLowerMiddle T) : Nonempty (FullLowerWindows D) := by
  obtain ⟨δ,hδ,hs,hclear⟩ := D.compact_middle_avoids_short_outer_tips
  obtain ⟨β,hβ,hbs,hinj⟩ := D.exists_enlarged_tip_inj
  refine ⟨⟨δ/2,by linarith,by linarith,β,hβ,hbs,?_,hinj⟩⟩
  apply hclear.mono_right
  apply image_mono
  intro t ht
  rcases ht with ht | ht
  · left
    change (t:ℝ) ≤ δ/2 at ht
    linarith
  · right
    change 1-δ/2 ≤ (t:ℝ) at ht
    linarith

def targetGraph (B : FullLowerWindows D) : Set (I × W U) :=
  T.middle.control.domain ∩ Prod.snd ⁻¹' (T.lower '' shortTipParameters B.η)ᶜ

theorem targetGraph_open (B : FullLowerWindows D) : IsOpen B.targetGraph :=
  T.middle.control.open_domain.inter
    ((((isClosed_shortTipParameters B.η).isCompact.image T.lower.continuous).isClosed).isOpen_compl.preimage
      continuous_snd)

theorem actual_graph (B : FullLowerWindows D) {t : I} (ht : t ∈ Icc T.a T.d) :
    (t,D.lower t) ∈ B.targetGraph :=
  ⟨by rw [D.middle_read t ht]; exact D.graph t ht,
    fun h => Set.disjoint_left.mp B.short_clear ⟨t,ht,rfl⟩ h⟩

end FullLowerWindows
end Poincare4D.H1.Handle.I3SmoothMiddle
