import NativeLocalRateTarget
import NativeLocalRateCutoff

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeLocalRateTargets

def rate (D : GradientLikeStrip fiveModel g a b crit) : CappedCylinder (U:Set P)→ℝ :=
  dfV fiveModel g D.V

theorem rate_smooth (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (rate D) := by
  have ht := (hg.contMDiff_tangentMap (m:=∞) (by simp)).comp D.smooth
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ)).comp ht

def otherOpen (D : GradientLikeStrip fiveModel g a b crit) (p q : CappedCylinder (U:Set P)) :
    Set (CappedCylinder (U:Set P)) :=
  {x | ∃ r, ∃ hr : r∈crit, r ≠ p ∧ r ≠ q ∧ x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R'}

def cutoffZone (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit) :
    Set (CappedCylinder (U:Set P)) :=
  ({x | rate D x<0} ∩ (selectedClosed D hp hq)ᶜ) ∩ otherOpen D p q

theorem closed_model_subset (D : GradientLikeStrip fiveModel g a b crit) (r : CappedCylinder (U:Set P))
    (hr : r∈crit) {s : ℝ} (hs : s≤D.rm r hr) :
    (D.chart r hr).χ '' {y | morseNorm 5 y≤ s} ⊆ (D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' :=
  image_mono fun y hy=>(D.chart r hr).mem_ball_of_le (hy.trans (hs.trans (D.hrm r hr).2))

theorem selected_compact (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit) :
    IsCompact (selectedClosed D hp hq) :=
  ((D.chart p hp).isCompact_image_le (D.rm_lt_R' p hp)).union
    ((D.chart q hq).isCompact_image_le (D.rm_lt_R' q hq))

theorem otherOpen_open (D : GradientLikeStrip fiveModel g a b crit) : IsOpen (otherOpen D p q) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨r,hr,hrp,hrq,hx⟩
  exact mem_of_superset ((D.chart r hr).isOpen_image_ball.mem_nhds hx)
    (fun y hy=>⟨r,hr,hrp,hrq,hy⟩)

theorem otherOpen_interior (D : GradientLikeStrip fiveModel g a b crit) {x : CappedCylinder (U:Set P)}
    (hx : x∈otherOpen D p q) : nativeModel.IsInteriorPoint x := by
  obtain ⟨r,hr,_,_,hx⟩ := hx
  exact NormalChartInterior.morseNormalChart_ball_interior (D.chart r hr) hx

theorem zone_open (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : IsOpen (cutoffZone D hp hq) :=
  ((isOpen_lt (rate_smooth D hg).continuous continuous_const).inter
    (selected_compact D hp hq).isClosed.isOpen_compl).inter (otherOpen_open D)

theorem correction_compact (D : GradientLikeStrip fiveModel g a b crit)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) : IsCompact (correctionSet D p q a₁ a₂) := by
  have heq : correctionSet D p q a₁ a₂ = ⋃ r : {r // r∈crit},
      if r.1≠p ∧ r.1≠q then (g ⁻¹' Icc a₁ a₂)∩((D.chart r.1 r.2).χ '' {y | morseNorm 5 y≤(D.chart r.1 r.2).r₀}) else ∅ := by
    ext x
    constructor
    · rintro ⟨hx,r,hr,hrp,hrq,hball⟩
      refine mem_iUnion.mpr ⟨⟨r,hr⟩,?_⟩
      split_ifs with hh
      · exact ⟨hx,hball⟩
      · exact (hh ⟨hrp,hrq⟩).elim
    · intro hx
      obtain ⟨r,hx⟩ := mem_iUnion.mp hx
      by_cases hh : r.1≠p ∧ r.1≠q
      · rw [if_pos hh] at hx
        exact ⟨hx.1,r.1,r.2,hh.1,hh.2,hx.2⟩
      · simpa only [if_neg hh,mem_empty_iff_false] using hx
  rw [heq]
  apply isCompact_iUnion
  intro r
  split_ifs
  · have hc := (D.chart r.1 r.2).isCompact_image_le ((D.r₀_lt_rm r.1 r.2).trans (D.rm_lt_R' r.1 r.2))
    exact hc.of_isClosed_subset ((isClosed_Icc.preimage hg.continuous).inter hc.isClosed) inter_subset_right
  · exact isCompact_empty

variable (D : GradientLikeStrip fiveModel g a b crit) (hp : p∈crit) (hq : q∈crit)
  (ha : a≤a₁) (hb : a₂≤b)
  (hcentre : ∀ r (hr : r∈crit), r ≠ p → r ≠ q → g r∉Icc a₁ a₂)

include D hp hq hcentre in
/-- Critical centres are excluded using ONLY centre separation and actual
old chart disjointness, never other-small-ball clearance. -/
theorem correction_negative {x : CappedCylinder (U:Set P)} (hx : x∈correctionSet D p q a₁ a₂)
    (ha : a≤a₁) (hb : a₂≤b) : rate D x<0 := by
  obtain ⟨hband,r,hr,hrp,hrq,hball⟩ := hx
  apply D.neg x ⟨ha.trans hband.1,hband.2.trans hb⟩
  intro hxc
  have hsel : x=p ∨ x=q := by
    by_cases he : x=p
    · exact Or.inl he
    by_cases he' : x=q
    · exact Or.inr he'
    exact False.elim (hcentre x hxc he he' hband)
  have hxfull := closed_model_subset D r hr (D.r₀_lt_rm r hr).le hball
  rcases hsel with he | he
  · subst x
    exact Set.disjoint_left.mp (D.disjoint r hr p hp hrp) hxfull (D.chart p hp).p_mem_image_ball
  · subst x
    exact Set.disjoint_left.mp (D.disjoint r hr q hq hrq) hxfull (D.chart q hq).p_mem_image_ball

include D hp hq in
theorem correction_not_selected {x : CappedCylinder (U:Set P)} (hx : x∈correctionSet D p q a₁ a₂) :
    x∉selectedClosed D hp hq := by
  obtain ⟨_,r,hr,hrp,hrq,hball⟩ := hx
  have hxfull := closed_model_subset D r hr (D.r₀_lt_rm r hr).le hball
  rintro (hx | hx)
  · exact Set.disjoint_left.mp (D.disjoint r hr p hp hrp) hxfull (closed_model_subset D p hp le_rfl hx)
  · exact Set.disjoint_left.mp (D.disjoint r hr q hq hrq) hxfull (closed_model_subset D q hq le_rfl hx)

include D hp hq ha hb hcentre in
theorem correction_subset_zone : correctionSet D p q a₁ a₂⊆cutoffZone D hp hq := by
  intro x hx
  refine ⟨⟨correction_negative D hp hq hcentre hx ha hb,correction_not_selected D hp hq hx⟩,?_⟩
  obtain ⟨_,r,hr,hrp,hrq,hball⟩ := hx
  exact ⟨r,hr,hrp,hrq,closed_model_subset D r hr (D.r₀_lt_rm r hr).le hball⟩

include D hp hq ha hb hcentre in
/-- Actual compact smooth cutoff producer on the exact K and open safe zone. -/
theorem exists_rate_cutoff (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) :
    ∃ phi : CappedCylinder (U:Set P)→ℝ,
      ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ phi ∧ (∀ x,phi x∈Icc 0 1) ∧
      (∀ x∈correctionSet D p q a₁ a₂,phi x=1) ∧
      IsCompact (tsupport phi) ∧ tsupport phi⊆cutoffZone D hp hq :=
  NativeLocalRateCutoff.exists_compact_cutoff fiveModel (correctionSet D p q a₁ a₂) (cutoffZone D hp hq)
    (correction_compact D hg) (zone_open D hp hq hg) (correction_subset_zone D hp hq ha hb hcentre)

end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateGeometry
