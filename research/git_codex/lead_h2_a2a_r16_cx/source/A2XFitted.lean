import A2XWindowPatches
import A2XBand

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Fit the product patches and the shell isotopy to the same normal depth
on both ends. -/
structure FittedPatches (w : Windows O) (i : ℕ) extends WindowPatches w i where
  b : ℝ
  b_pos : 0 < b
  b_le : b ≤ 1/4
  fit : 4 * b < upperClearance
  upperCut : ∀ x ∈ w.whole i, x.val.1 ∉ U → level U x ≤ 1 - b

theorem fittedPatches_nonempty (w : Windows O) (i : ℕ)
    (hfm : w.first i < w.middle i) (hmf : w.middle i < w.finish i) :
    Nonempty (FittedPatches w i) := by
  obtain ⟨D⟩ := windowPatches_nonempty w i hfm hmf
  obtain ⟨c,_,hc,hcut⟩ := exists_upperCut
    (tail_shell_compact O (w.first i) (w.finish i))
  let b := min (1/4 : ℝ) (min (D.upperClearance/8) (1-c))
  have hp := D.upperClearance_pos
  have hb : 0 < b := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hfit : b ≤ D.upperClearance/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hcut' : b ≤ 1-c := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨⟨D,b,hb,min_le_left _ _,by linarith,fun x hx hU => (hcut x hx hU).trans
    (by linarith)⟩⟩

namespace FittedPatches

variable (D : FittedPatches w i)

def depth : WidthTwo :=
  ⟨4 * D.b, by constructor <;> linarith [D.b_pos,D.b_le]⟩

theorem depth_pos : collarZero < D.depth := by
  change (0 : ℝ) < 4 * D.b
  linarith [D.b_pos]

def triad (B : Set (P ⊕ U)) (hc : IsCompact B) : RelTriad U :=
  footprintTriad (boundaryCollar U) B hc collarZero D.depth D.depth_pos

def carved (B : Set (P ⊕ U)) (hc : IsCompact B) : CarvedSlab (boundaryCollar U) (D.triad B hc) :=
  carveFootprint (boundaryCollar U) B hc collarZero D.depth D.depth_pos

def Yslabs : SlabPair (boundaryCollar U) :=
  ⟨D.triad D.yAway D.yAway_compact, D.triad D.yToward D.yToward_compact,
    D.carved D.yAway D.yAway_compact, D.carved D.yToward D.yToward_compact⟩

def Qslabs : SlabPair (boundaryCollar U) :=
  ⟨D.triad D.qAway D.qAway_compact, D.triad D.qToward D.qToward_compact,
    D.carved D.qAway D.qAway_compact, D.carved D.qToward D.qToward_compact⟩

theorem footprint_on {B : Set (P ⊕ U)} {hc : IsCompact B}
    {s : Side} (hB : B ⊆ endBases U s) :
    SlabOn (D.carved B hc) (sideSet U s) := by
  intro m hm
  change foot U m ∈ sideSet U s
  rw [← foot_image_endBases]
  exact mem_image_of_mem _ (hB hm)

theorem yToward_in_Q : D.Yslabs.toward.carrier ⊆ w.Q i := by
  rintro _ ⟨⟨p,a⟩,⟨hp,ha⟩,rfl⟩
  have hle : (a : ℝ) ≤ 4 * D.b := ha.2
  exact D.upper_contained p (Or.inl (Or.inl hp)) a (hle.trans_lt D.fit)

theorem yAway_adds (hn : 0 < w.first i) :
    (D.Yslabs.away.carrier \ w.Y i).Nonempty := by
  obtain ⟨m,hm,he⟩ := D.yAway_extends hn
  refine ⟨foot U m, ?_, he⟩
  exact ⟨(m,collarZero), ⟨hm,le_rfl,D.depth_pos.le⟩, rfl⟩

theorem cutoff_lo : 3/4 ≤ 1 - D.b := by linarith [D.b_le]
theorem cutoff_lt : 1 - D.b < 1 := by linarith [D.b_pos]

def track : C(unitInterval × w.whole i, W U) :=
  compactTrack D.b_pos D.b_le D.cutoff_lo D.cutoff_lt

def push {L : Layout w} (S : SlabLayout L) (hK : S.collar = boundaryCollar U)
    (hfm : w.first i ≤ w.middle i) (hmf : w.middle i ≤ w.finish i) :
    SlabPushR2 S i :=
  slabPushOfCut S hK i hfm hmf D.b_pos D.b_le D.cutoff_lo D.cutoff_lt D.upperCut

theorem track_one_band :
    range (fun x : w.whole i => D.track (1,x)) ⊆
      (level U) ⁻¹' Icc (D.b/2) (1-D.b/2) := by
  rintro _ ⟨x,rfl⟩
  have h := level_compactTrack_one D.b_pos D.b_le D.cutoff_lo D.cutoff_lt x
  exact ⟨h.1, h.2.trans (by linarith)⟩

theorem slab_outer_band {B : Set (P ⊕ U)} {hc : IsCompact B}
    {s : Side} (hp : B ⊆ endBases U s) :
    (D.triad B hc).carrier ⊆ (level U) ⁻¹' (Iic (D.b/2) ∪ Ici (1-D.b/2)) := by
  rintro _ ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩
  change level U ((boundaryCollar U).map (m,a)) ∈ Iic (D.b/2) ∪ Ici (1-D.b/2)
  rw [level_of_footprint (hp hm)]
  have hle : (a : ℝ) ≤ 4 * D.b := ha.2
  cases s
  · exact Or.inl (by change (a : ℝ)/8 ≤ D.b/2; linarith)
  · exact Or.inr (by change 1-D.b/2 ≤ 1-(a : ℝ)/8; linarith)

theorem avoids_slab_interiors :
    Disjoint (range (fun x : w.whole i => D.track (1,x)))
      (interior (D.Yslabs.carrier ∪ D.Qslabs.carrier)) := by
  have hb0 : 0 ≤ D.b/2 := by linarith [D.b_pos]
  have hbh : D.b/2 < 1-D.b/2 := by linarith [D.b_le]
  have hb1 : 1-D.b/2 < 1 := by linarith [D.b_pos]
  apply (band_disjoint_interior hb0 hbh hb1 ?_).mono_left D.track_one_band
  exact union_subset
    (union_subset (D.slab_outer_band (hc := D.yAway_compact) D.yAway_side) (D.slab_outer_band (hc := D.yToward_compact) D.yToward_side))
    (union_subset (D.slab_outer_band (hc := D.qAway_compact) D.qAway_side) (D.slab_outer_band (hc := D.qToward_compact) D.qToward_side))

/-- The time-one map sends the physical base of a fitted slab to its
inner face on the very same collar line. -/
theorem track_at_foot {m : P ⊕ U} (hm : foot U m ∈ w.whole i) :
    D.track (1,⟨foot U m,hm⟩) = (boundaryCollar U).map (m,D.depth) := by
  apply Subtype.ext
  apply Prod.ext
  · cases m <;> rfl
  · apply Subtype.ext
    change level U (D.track (1,⟨foot U m,hm⟩)) = level U ((boundaryCollar U).map (m,D.depth))
    rw [show D.track = compactTrack D.b_pos D.b_le D.cutoff_lo D.cutoff_lt from rfl,
      compactTrack_level]
    cases m with
    | inl p =>
      have h0 : level U (foot U (Sum.inl p)) = 0 := by
        change (0 : ℝ)/8 = 0
        norm_num
      rw [h0]
      change (1-(1:ℝ))*0 + 1*squeeze D.b (1-D.b) 0 = 4*D.b/8
      rw [squeeze_zero D.b_pos.le (by linarith [D.b_le])]
      ring
    | inr u =>
      have h1 : level U (foot U (Sum.inr u)) = 1 := by
        change 1 - (0 : ℝ)/8 = 1
        norm_num
      rw [h1]
      change (1-(1:ℝ))*1 + 1*squeeze D.b (1-D.b) 1 = 1-4*D.b/8
      rw [squeeze_one (by linarith [D.b_le]) (by linarith [D.b_pos])]
      ring

end FittedPatches
end Poincare4D.A2X
