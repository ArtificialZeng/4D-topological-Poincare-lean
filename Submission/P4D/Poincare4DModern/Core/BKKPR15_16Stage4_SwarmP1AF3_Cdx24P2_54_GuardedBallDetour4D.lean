import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

/-- Detour an arbitrary existing path around one closed round disk
without leaving its original allowed region. The larger disk supplies
the room for the circular detour; no straightness of the input path is
required. -/
theorem cdx24P2_joinedIn_remove_ball
    {U : Set (Euc 2)} {x y c : Euc 2} {r R₀ : ℝ}
    (hpath : JoinedIn U x y) (hr : 0 ≤ r) (hR : r < R₀)
    (hB : Metric.closedBall c R₀ ⊆ U)
    (hx : x ∉ Metric.closedBall c r) (hy : y ∉ Metric.closedBall c r) :
    JoinedIn (U \ Metric.closedBall c r) x y := by
  obtain ⟨γ,hγ⟩ := hpath
  have hx' : r < dist x c := lt_of_not_ge hx
  have hy' : r < dist y c := lt_of_not_ge hy
  let R := (r + min R₀ (min (dist x c) (dist y c))) / 2
  have hminR : r < min R₀ (min (dist x c) (dist y c)) := lt_min hR (lt_min hx' hy')
  have hRlo : r < R := by dsimp [R]; linarith
  have hRhi : R < min R₀ (min (dist x c) (dist y c)) := by dsimp [R]; linarith
  have hRx : R < dist x c := hRhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hRy : R < dist y c := hRhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let d : ℝ → ℝ := fun t => dist (γ.extend t) c
  have hd : Continuous d := γ.continuous_extend.dist continuous_const
  let A : Set ℝ := Icc 0 1 ∩ {t | d t ≤ R}
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hd continuous_const)
  by_cases hn : A.Nonempty
  · obtain ⟨s,hs,hmin⟩ := hA.exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨t,ht,hmax⟩ := hA.exists_isMaxOn hn continuous_id.continuousOn
    have h0 : R < d 0 := by simpa only [d,Path.extend_zero] using hRx
    have h1 : R < d 1 := by simpa only [d,Path.extend_one] using hRy
    have hsR : d s = R := by
      obtain ⟨z,hz,hzR⟩ := intermediate_value_Icc' hs.1.1 hd.continuousOn
        (show R ∈ Icc (d s) (d 0) from ⟨hs.2,h0.le⟩)
      have hzA : z ∈ A := ⟨⟨hz.1,hz.2.trans hs.1.2⟩,hzR.le⟩
      have he : z = s := le_antisymm hz.2 (hmin hzA)
      rwa [← he]
    have htR : d t = R := by
      obtain ⟨z,hz,hzR⟩ := intermediate_value_Icc ht.1.2 hd.continuousOn
        (show R ∈ Icc (d t) (d 1) from ⟨ht.2,h1.le⟩)
      have hzA : z ∈ A := ⟨⟨ht.1.1.trans hz.1,hz.2⟩,hzR.le⟩
      have he : z = t := le_antisymm (hmax hzA) hz.1
      rwa [← he]
    have hPast (z : ℝ) (hz0 : 0 ≤ z) (hzs : z ≤ s) : R ≤ d z := by
      by_contra! hlt
      have hzA : z ∈ A := ⟨⟨hz0,hzs.trans hs.1.2⟩,hlt.le⟩
      have he : z = s := le_antisymm hzs (hmin hzA)
      rw [he,hsR] at hlt
      exact (lt_irrefl _ hlt)
    have hFuture (z : ℝ) (hzt : t ≤ z) (hz1 : z ≤ 1) : R ≤ d z := by
      by_contra! hlt
      have hzA : z ∈ A := ⟨⟨ht.1.1.trans hzt,hz1⟩,hlt.le⟩
      have he : z = t := le_antisymm (hmax hzA) hzt
      rw [he,htR] at hlt
      exact (lt_irrefl _ hlt)
    have hExt (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : γ.extend z ∈ U := by
      rw [Path.extend_apply γ hz]
      exact hγ ⟨z,hz⟩
    let p₀ : Path x (γ.extend s) :=
      ⟨⟨fun z => γ.extend (z.1 * s),
        γ.continuous_extend.comp (continuous_subtype_val.mul continuous_const)⟩,
        by simp,by simp⟩
    let p₁ : Path (γ.extend t) y :=
      ⟨⟨fun z => γ.extend (t + z.1 * (1-t)),
        γ.continuous_extend.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))⟩,
        by simp,by simp⟩
    have hP₀ : JoinedIn (U \ Metric.closedBall c r) x (γ.extend s) := by
      refine ⟨p₀,fun z => ?_⟩
      have hz0 : 0 ≤ (z : ℝ) * s := mul_nonneg z.2.1 hs.1.1
      have hzs : (z : ℝ) * s ≤ s := mul_le_of_le_one_left (hs.1.1) z.2.2
      refine ⟨hExt _ ⟨hz0,hzs.trans hs.1.2⟩,?_⟩
      exact not_le_of_gt (hRlo.trans_le (hPast _ hz0 hzs))
    have hP₁ : JoinedIn (U \ Metric.closedBall c r) (γ.extend t) y := by
      refine ⟨p₁,fun z => ?_⟩
      have hzT : t ≤ t + (z : ℝ) * (1-t) := by
        have h := mul_nonneg z.2.1 (sub_nonneg.mpr ht.1.2)
        linarith
      have hz1 : t + (z : ℝ) * (1-t) ≤ 1 := by
        have h := mul_le_of_le_one_left (sub_nonneg.mpr ht.1.2) z.2.2
        linarith
      refine ⟨hExt _ ⟨ht.1.1.trans hzT,hz1⟩,?_⟩
      exact not_le_of_gt (hRlo.trans_le (hFuture _ hzT hz1))
    have hRank : 1 < Module.rank ℝ (Euc 2) := by
      rw [← Module.finrank_eq_rank (R := ℝ) (M := Euc 2),finrank_euclideanSpace_fin]
      norm_num
    have hMid := (isPathConnected_sphere hRank c (hr.trans hRlo.le)).joinedIn
      (γ.extend s) (Metric.mem_sphere.mpr hsR) (γ.extend t) (Metric.mem_sphere.mpr htR)
    have hMid' : JoinedIn (U \ Metric.closedBall c r) (γ.extend s) (γ.extend t) :=
      hMid.mono fun z hz =>
        ⟨hB (Metric.mem_closedBall.mpr ((Metric.mem_sphere.mp hz).le.trans
          (hRhi.le.trans (min_le_left _ _)))),
          not_le_of_gt (hRlo.trans_eq (Metric.mem_sphere.mp hz).symm)⟩
    exact (hP₀.trans hMid').trans hP₁
  · refine ⟨γ,fun z => ⟨hγ z,?_⟩⟩
    intro hz
    have h := Metric.mem_closedBall.mp hz
    apply hn
    refine ⟨z.1,z.2,?_⟩
    change dist (γ.extend z.1) c ≤ R
    rw [Path.extend_apply γ z.2]
    exact h.trans hRlo.le

/-- Finite disjoint disk removal preserving any initial allowed region.
Punctures inside a protected guard can be omitted; exterior punctures
only need pairwise disjoint enlarged rooms in the guard complement. -/
theorem cdx24P2_joinedIn_remove_finset_balls
    {ι : Type} (s : Finset ι) {U : Set (Euc 2)} {x y : Euc 2}
    (c : ι → Euc 2) (r R : ι → ℝ)
    (hρ : ∀ i, 0 ≤ r i) (hR : ∀ i, r i < R i)
    (hRoom : ∀ i, Metric.closedBall (c i) (R i) ⊆ U)
    (hsep : ∀ i j, i ≠ j →
      Disjoint (Metric.closedBall (c i) (R i)) (Metric.closedBall (c j) (r j)))
    (hpath : JoinedIn U x y)
    (hx : ∀ i, x ∉ Metric.closedBall (c i) (r i))
    (hy : ∀ i, y ∉ Metric.closedBall (c i) (r i)) :
    JoinedIn (U \ ⋃ i ∈ s, Metric.closedBall (c i) (r i)) x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hpath
  | @insert i s hi ih =>
    have hU' : Metric.closedBall (c i) (R i) ⊆ U \ ⋃ j ∈ s, Metric.closedBall (c j) (r j) := by
      intro z hz
      refine ⟨hRoom i hz,?_⟩
      intro h
      obtain ⟨j,hj,hzj⟩ := Set.mem_iUnion₂.mp h
      exact Set.disjoint_left.mp (hsep i j (fun he => hi (he ▸ hj))) hz hzj
    have h := cdx24P2_joinedIn_remove_ball ih (hρ i) (hR i) hU' (hx i) (hy i)
    apply h.mono
    intro z hz
    refine ⟨hz.1.1,?_⟩
    intro h'
    obtain ⟨j,hj,hzj⟩ := Set.mem_iUnion₂.mp h'
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz.2 hzj
    · exact hz.1.2 (Set.mem_iUnion₂.mpr ⟨j,hj,hzj⟩)

#print axioms cdx24P2_joinedIn_remove_ball
#print axioms cdx24P2_joinedIn_remove_finset_balls
end Poincare4DModern.Core
