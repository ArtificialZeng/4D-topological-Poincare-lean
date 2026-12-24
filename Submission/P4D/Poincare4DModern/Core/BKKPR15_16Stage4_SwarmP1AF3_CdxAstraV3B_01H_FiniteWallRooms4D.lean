import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01A_LocalBaseSlides4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local complements in crossing charts can be glued even when a starting
point is inside the disk that contains a wall patch. Each chart supplies its
own clear path to the surrounding annulus. -/

noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Classical

theorem cdxAstraV3B_joinedIn_off_local_walls
    {U : Set (Euc 2)} (hU : ∀ x ∈ U, ∀ y ∈ U, JoinedIn U x y)
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ) (W : Fin n → Set (Euc 2))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ U)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hwall : ∀ i, W i ⊆ closedBall (c i) (d i))
    (hlocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
      JoinedIn (ball (c i) (D i) \ W i) x y)
    {x y : Euc 2} (hx : x ∈ U \ ⋃ i, W i) (hy : y ∈ U \ ⋃ i, W i) :
    JoinedIn (U \ ⋃ i, W i) x y := by
  classical
  have escape (z : Euc 2) (hz : z ∈ U \ ⋃ i, W i) :
      ∃ z' ∈ U, (∀ i, z' ∉ closedBall (c i) (d i)) ∧ JoinedIn (U \ ⋃ i, W i) z z' := by
    by_cases ho : ∀ i, z ∉ closedBall (c i) (d i)
    · exact ⟨z,hz.1,ho,JoinedIn.refl hz⟩
    push Not at ho
    obtain ⟨i, hi⟩ := ho
    let r := (d i + D i) / 2
    let b := c i + r • s32cOrthoS1.1
    have h₁ : d i < r := by dsimp [r]; linarith [hD i]
    have h₂ : r < D i := by dsimp [r]; linarith [hD i]
    have hdist : dist b (c i) = r := by
      rw [dist_eq_norm, show b - c i = r • s32cOrthoS1.1 by dsimp [b]; abel,
        norm_smul, Real.norm_of_nonneg ((hd i).trans h₁.le), norm_eq_one_of_boundaryS1, mul_one]
    have hb : b ∈ ball (c i) (D i) := mem_ball.mpr (hdist.trans_lt h₂)
    have hout : ∀ j, b ∉ closedBall (c j) (d j) := by
      intro j; by_cases hij : i = j
      · subst j; exact (not_le_of_gt (h₁.trans_eq hdist.symm)) ∘ mem_closedBall.mp
      · exact Set.disjoint_left.mp (hsep i j hij) (ball_subset_closedBall hb)
    have hsub : ball (c i) (D i) \ W i ⊆ U \ ⋃ j, W j := by
      rintro a ⟨ha, haw⟩
      refine ⟨hRoom i (ball_subset_closedBall ha), ?_⟩
      intro h; obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases hij : i = j
      · subst j; exact haw hj
      · exact Set.disjoint_left.mp (hsep i j hij) (ball_subset_closedBall ha) (hwall j hj)
    refine ⟨b,hRoom i (ball_subset_closedBall hb),hout, (hlocal i z ?_ b ?_).mono hsub⟩
    · exact ⟨mem_ball.mpr ((mem_closedBall.mp hi).trans_lt (hD i)), fun h => hz.2 (mem_iUnion.mpr ⟨i,h⟩)⟩
    · exact ⟨hb, fun h => hout i (hwall i h)⟩
  obtain ⟨a,ha,ha',hxa⟩ := escape x hx
  obtain ⟨b,hb,hb',hyb⟩ := escape y hy
  have p := cdx24P2_joinedIn_remove_finset_balls Finset.univ c d D hd hD hRoom hsep (hU a ha b hb) ha' hb'
  exact (hxa.trans (p.mono (by
    rintro z ⟨hz, hz'⟩
    exact ⟨hz, fun h => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hz' (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, hwall i hi⟩)⟩))).trans hyb.symm

#print axioms cdxAstraV3B_joinedIn_off_local_walls

end Poincare4DModern.Core
