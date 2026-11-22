import I3CArcRegularize
import I3CActualDiskPreparation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open scoped unitInterval

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open I3DiskSource I3Middle I3StrictLower I3SmoothMiddle I3UpperSide I3AttachingCircle
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
variable {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}

def UpperFrontierRegular (K : FullUpperEmbedding T) : Prop :=
  ∀ t ∈ Icc 0 1, N.ρ (K.real_read t) = N.c → deriv (N.ρ ∘ K.real_read) t ≠ 0

theorem upper_left_tip_strict (K : FullUpperEmbedding T) (t : unitInterval)
    (ht : (t : ℝ) ≤ 3*T.ε/4) : N.c < N.ρ (K.upper t) := by
  rw [K.left_tip t ht]
  exact (T.left_strict (T.leftBox.map_write
    (tipCoord_mem T.leftBox T.left_norm true
      (insertedTipTime_small T.ε_pos (by linarith [T.ε_pos]) true false)))).1

theorem upper_right_tip_strict (K : FullUpperEmbedding T) (t : unitInterval)
    (ht : (t : ℝ) ≤ 3*T.ε/4) : N.c < N.ρ (K.upper.symm t) := by
  rw [K.right_tip t ht]
  exact (T.right_strict (T.rightBox.map_write
    (tipCoord_mem T.rightBox T.right_norm false
      (insertedTipTime_small T.ε_pos (by linarith [T.ε_pos]) false false)))).1

/-- Regularize the actual upper read in place, keeping the two original
tip germs, based class on the side, and controlled lower data. -/
theorem regular_upper_embedding (K : FullUpperEmbedding T) :
    ∃ K' : FullUpperEmbedding T, UpperFrontierRegular K' ∧
      EqOn K'.upper K.upper (Icc T.a T.d)ᶜ := by
  let J := Ioo (3*T.ε/4) (1-3*T.ε/4)
  have hInj : InjOn K.real_read (Icc 0 1) := by
    intro x hx y hy h
    let x' : unitInterval := ⟨x,hx⟩
    let y' : unitInterval := ⟨y,hy⟩
    have he : K.upper x' = K.upper y' := (K.real_path x').symm.trans (h.trans (K.real_path y'))
    exact congrArg Subtype.val (K.embedded.injective he)
  have hJ : J ⊆ Ioo (0 : ℝ) 1 := by
    intro x hx
    exact ⟨by linarith [T.ε_pos,hx.1],by linarith [T.ε_pos,hx.2]⟩
  have hB : IsOpen (H1.band R m b) :=
    (isOpen_lt continuous_const R.data.smooth.continuous).inter
      (isOpen_lt R.data.smooth.continuous continuous_const)
  have hKf : MapsTo K.real_read (Icc 0 1) (H1.band R m b ∩ sideSet U s) := by
    intro t ht
    have h := K.upper_side_band ⟨t,ht⟩
    rw [show K.real_read t = K.upper ⟨t,ht⟩ from K.real_path ⟨t,ht⟩]
    exact ⟨h.2,h.1⟩
  have hHits : ∀ t ∈ Icc 0 1, N.ρ (K.real_read t) = N.c → t ∈ J := by
    intro t ht hz
    let w : unitInterval := ⟨t,ht⟩
    have hLevel : N.ρ (K.upper w) = N.c := (congrArg N.ρ (K.real_path w)).symm.trans hz
    constructor
    · by_contra! hn
      exact (upper_left_tip_strict K w hn).ne hLevel.symm
    · by_contra! hn
      have ht' : ((unitInterval.symm w) : ℝ) ≤ 3*T.ε/4 := by change 1 - t ≤ _; linarith
      have hh : N.c < N.ρ (K.upper w) := by
        have h := upper_right_tip_strict K (unitInterval.symm w) ht'
        simpa using h
      exact hh.ne hLevel.symm
  obtain ⟨g,H,hg,hi,hr,hΓ,H₀,H₁,hTrack,hFix,hGFix⟩ :=
    regularize_marked_side_arc N s hB K.real_read K.smooth hInj K.regular hKf
      isOpen_Ioo (hJ.trans Ioo_subset_Icc_self) hHits
  have hEnds (t : unitInterval) (ht : t = 0 ∨ t = 1) : t.val ∉ J := by
    intro hj
    rcases ht with rfl | rfl
    · exact lt_irrefl _ (hJ hj).1
    · exact lt_irrefl _ (hJ hj).2
  let upper : Path p q :=
    ⟨⟨fun t => g t.val,hg.continuous.comp continuous_subtype_val⟩,
      (hGFix (hEnds 0 (Or.inl rfl))).trans ((K.real_path 0).trans K.upper.source),
      (hGFix (hEnds 1 (Or.inr rfl))).trans ((K.real_path 1).trans K.upper.target)⟩
  let movement : K.upper.Homotopy upper :=
    { toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun t => (H₀ t).trans (K.real_path t)
      map_one_left := H₁
      prop' := fun u t ht => (hFix u t (hEnds t (by simpa using ht))).trans (K.real_path t) }
  have hOutside (t : unitInterval) (ht : t ∉ Ioo T.a T.d) : t.val ∉ J := by
    intro hj
    apply ht
    constructor
    · change (T.a:ℝ) < (t:ℝ)
      rw [T.a_exact]; linarith [T.ε_pos,hj.1]
    · change (t:ℝ) < (T.d:ℝ)
      rw [T.d_exact]; linarith [T.ε_pos,hj.2]
  let H' := K.homotopy.trans movement
  let hK' : FullUpperEmbedding T := {
    upper := upper
    homotopy := H'
    track := by
      intro z
      change H' z ∈ _
      rw [Path.Homotopy.trans_apply]
      split_ifs
      · exact K.track _
      · exact ⟨(hTrack _).2,(hTrack _).1⟩
    fixed_track := by
      intro u t ht
      change H' (u,t) = _
      rw [Path.Homotopy.trans_apply]
      split_ifs
      · exact K.fixed_track _ _ ht
      · exact (hFix _ t (hOutside t ht)).trans ((K.real_path t).trans
          ((K.homotopy.map_one_left t).symm.trans (K.fixed_track 1 t ht)))
    fixed_outer := fun t ht => (hGFix (hOutside t (fun h => ht (Ioo_subset_Icc_self h)))).trans ((K.real_path t).trans (K.fixed_outer ht))
    left_tip := by
      intro t ht
      change g (t:ℝ) = _
      rw [hGFix (show (t:ℝ) ∉ J from fun hj => (not_lt_of_ge ht) hj.1),K.real_path]
      exact K.left_tip t ht
    right_tip := by
      intro t ht
      change g ((unitInterval.symm t) : ℝ) = _
      have hOut : ((unitInterval.symm t) : ℝ) ∉ J := by
        intro hj
        have h : 1 - (t:ℝ) < 1 - 3*T.ε/4 := hj.2
        linarith
      exact (hGFix hOut).trans ((K.real_path (unitInterval.symm t)).trans (K.right_tip t ht))
    embedded := (Continuous.isClosedEmbedding upper.continuous
      (fun x y hz => Subtype.ext (hi x.property y.property hz))).isEmbedding
    real_read := g
    real_path := fun _ => rfl
    smooth := hg
    regular := hr }
  exact ⟨hK',hΓ,fun t ht => (hGFix (hOutside t (fun h => ht (Ioo_subset_Icc_self h)))).trans (K.real_path t)⟩

end Poincare4D.H1.Handle.I3C
