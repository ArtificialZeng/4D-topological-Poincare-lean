import I3CProjectedBoundaries
import I3CPreparedClearTips
import H1I3StrictLowerPaths

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3UpperSide I3StrictLower I3Middle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

private theorem move_on_side_into_dense_base (s : Side) {D : Set P} (hD : Dense D)
    {G : Set (W U)} (hG : IsOpen G) {w : W U} (hw : w ∈ G) (hs : w ∈ sideSet U s) :
    ∃ v ∈ G, haPi U v ∈ D ∧ JoinedIn (G ∩ sideSet U s) w v := by
  let a := sideRead w hs
  have ha : sideIn U s a = w := sideIn_read w hs
  let e := chartAt Euclidean4 a
  have hae : a ∈ e.source := mem_chart_source Euclidean4 a
  let O := e.target ∩ e.symm ⁻¹' (sideIn U s ⁻¹' G)
  have hO : IsOpen O :=
    e.symm.continuousOn.isOpen_inter_preimage e.open_target (hG.preimage (sideIn_continuous U s))
  have hea : e a ∈ O := by
    refine ⟨e.map_source hae,?_⟩
    change sideIn U s (e.symm (e a)) ∈ G
    rw [e.left_inv hae,ha]
    exact hw
  obtain ⟨r,hr,hrO⟩ := Metric.isOpen_iff.mp hO _ hea
  let V := e.source ∩ e ⁻¹' ball (e a) r
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source isOpen_ball
  have haV : a ∈ V := ⟨hae,mem_ball_self hr⟩
  have hOpenImage : IsOpen ((Subtype.val : sideBase U s → P) '' V) :=
    (sideBase U s).isOpenEmbedding'.isOpenMap _ hV
  obtain ⟨y,⟨b,hb,rfl⟩,hy⟩ := hD.inter_open_nonempty _ hOpenImage
    ⟨a.val,a,haV,rfl⟩
  have hGv : sideIn U s b ∈ G := by
    have h := (hrO hb.2).2
    change sideIn U s (e.symm (e b)) ∈ G at h
    rwa [e.left_inv hb.1] at h
  refine ⟨sideIn U s b,hGv,by simpa only [sideIn_base] using hy,?_⟩
  have hj := ((convex_ball (e a) r).isPathConnected ⟨e a,mem_ball_self hr⟩).joinedIn
    (e a) (mem_ball_self hr) (e b) hb.2
  have hj' := hj.map ((sideIn_continuous U s).comp_continuousOn
    (e.symm.continuousOn.mono (fun _ ht => (hrO ht).1)))
  change JoinedIn _ (sideIn U s (e.symm (e a))) (sideIn U s (e.symm (e b))) at hj'
  rw [e.left_inv hae,e.left_inv hb.1,ha] at hj'
  apply hj'.mono
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨(hrO hv).2,sideIn_mem U s _⟩

/-- Fresh actual feet and side whiskers. Their supported choice can avoid
all old projected boundary reads while preserving the original path class. -/
theorem fresh_strict_feet_outside_projection {X B : Set (W U)}
    (N : NeatFrontier U X) (hB : IsOpen B) (s : Side) {p q : W U}
    (hp : p ∈ X ∩ (B ∩ sideSet U s)) (hq : q ∈ X ∩ (B ∩ sideSet U s))
    {Z : Set P} (hZ : Dense Zᶜ) :
    ∃ p' q' : W U, p' ≠ q' ∧ haPi U p' ∉ Z ∧ haPi U q' ∉ Z ∧
      N.c < N.ρ p' ∧ N.c < N.ρ q' ∧
      ∃ left : Path p' p, ∃ right : Path q q',
        (∀ t, left t ∈ X ∩ sideSet U s ∩ B) ∧
        (∀ t, right t ∈ X ∩ sideSet U s ∩ B) := by
  obtain ⟨F⟩ := finite_tagged_strict_feet N hB s (fun _ : Unit => p)
    (fun _ : Unit => q) (fun _ => hp) (fun _ => hq)
  let u := F.foot ((),false)
  let v := F.foot ((),true)
  have huv : u ≠ v := fun h => Bool.false_ne_true (congrArg Prod.snd (F.inj h))
  obtain ⟨H₀,H₁,hH₀,hH₁,hu,hv,hsep⟩ := t2_separation huv
  let G := {w | N.c < N.ρ w} ∩ B
  have hG : IsOpen G := (isOpen_lt continuous_const N.smooth.continuous).inter hB
  have hu' : u ∈ X ∩ (B ∩ sideSet U s) := by
    dsimp [u]
    rw [← (F.left ()).source]
    exact F.left_mem () 0
  have hv' : v ∈ X ∩ (B ∩ sideSet U s) := by
    dsimp [v]
    rw [← (F.right ()).target]
    exact F.right_mem () 1
  obtain ⟨p',hp',hpZ,hup⟩ := move_on_side_into_dense_base s hZ (hG.inter hH₀)
    (show u ∈ G ∩ H₀ from ⟨⟨F.strict ((),false),hu'.2.1⟩,hu⟩) hu'.2.2
  obtain ⟨q',hq',hqZ,hvq⟩ := move_on_side_into_dense_base s hZ (hG.inter hH₁)
    (show v ∈ G ∩ H₁ from ⟨⟨F.strict ((),true),hv'.2.1⟩,hv⟩) hv'.2.2
  have hleft := hup.symm.mono (show (G ∩ H₀) ∩ sideSet U s ⊆ X ∩ sideSet U s ∩ B from
    fun w hw => ⟨⟨(Set.ext_iff.mp N.eq w).mpr (show N.c ≤ N.ρ w from (show N.c < N.ρ w from hw.1.1.1).le),hw.2⟩,hw.1.1.2⟩)
  have hright := hvq.mono (show (G ∩ H₁) ∩ sideSet U s ⊆ X ∩ sideSet U s ∩ B from
    fun w hw => ⟨⟨(Set.ext_iff.mp N.eq w).mpr (show N.c ≤ N.ρ w from (show N.c < N.ρ w from hw.1.1.1).le),hw.2⟩,hw.1.1.2⟩)
  refine ⟨p',q',fun h => disjoint_left.mp hsep hp'.2 (h ▸ hq'.2),hpZ,hqZ,
    hp'.1.1,hq'.1.1,hleft.somePath.trans (F.left ()),(F.right ()).trans hright.somePath,?_,?_⟩
  · apply range_subset_iff.mp
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr hleft.somePath_mem)
      (range_subset_iff.mpr fun t => ⟨⟨(F.left_mem () t).1,(F.left_mem () t).2.2⟩,(F.left_mem () t).2.1⟩)
  · apply range_subset_iff.mp
    rw [Path.trans_range]
    exact union_subset
      (range_subset_iff.mpr fun t => ⟨⟨(F.right_mem () t).1,(F.right_mem () t).2.2⟩,(F.right_mem () t).2.1⟩)
      (range_subset_iff.mpr hright.somePath_mem)

end Poincare4D.H1.Handle.I3C
