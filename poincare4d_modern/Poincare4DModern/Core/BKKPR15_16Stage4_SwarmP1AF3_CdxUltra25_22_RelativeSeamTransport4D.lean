import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D

/-! Relative replacement of a compact shell, preserving the exact base seam
and its local openness. The changed portion must avoid the retained base,
but there is no requirement that the original and replacement shells have
the same global image. This isolates the relative gluing obligations from
the clearance and regularity of the replacement. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Topology

section RelativeSeam
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {F G : X → Y} {S N : Set X}

omit [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] in
/-- A compact old shell can be cut into an unchanged open neighborhood and a
changed closed complement. If the new far image misses the retained base,
the old base intersection is retained exactly. -/
theorem cdxUltra25_relative_shell_inter_eq
    {Base Seam : Set Y}
    (hEq : Set.EqOn F G (S ∩ N))
    (hOld : Base ∩ F '' S = Seam)
    (hSeam : Seam ⊆ F '' (S ∩ N))
    (hFar : Disjoint Base (G '' (S \ N))) :
    Base ∩ G '' S = Seam := by
  ext y
  constructor
  · rintro ⟨hyB, z, hz, rfl⟩
    by_cases hn : z ∈ N
    · rw [← hEq ⟨hz,hn⟩] at hyB ⊢
      rw [← hOld]
      exact ⟨hyB, ⟨z,hz,rfl⟩⟩
    · exact (Set.disjoint_left.mp hFar hyB ⟨z,⟨hz,hn⟩,rfl⟩).elim
  · intro hy
    have hyB := (show y ∈ Base ∩ F '' S by rw [hOld]; exact hy).1
    obtain ⟨z,hz,rfl⟩ := hSeam hy
    exact ⟨hyB, ⟨z,hz.1,(hEq hz).symm⟩⟩

/-- If the unchanged neighborhood includes a seam preimage, there is a genuine
ambient neighborhood of its seam value on which all preimages in the old
compact shell lie in the unchanged neighborhood. This uses global injection
of the original shell, not injection of an arbitrary extension. -/
theorem cdxUltra25_relative_shell_exclude_old_far
    (hS : IsCompact S) (hN : IsOpen N)
    (hF : ContinuousOn F S) (hInj : Set.InjOn F S)
    {z : X} (hz : z ∈ S ∩ N) :
    ∃ W : Set Y, IsOpen W ∧ F z ∈ W ∧
      ∀ q ∈ S, F q ∈ W → q ∈ N := by
  have hc : IsCompact (S \ N) := hS.diff hN
  have hcl : IsClosed (F '' (S \ N)) :=
    (hc.image_of_continuousOn (hF.mono sdiff_subset)).isClosed
  refine ⟨(F '' (S \ N))ᶜ,hcl.isOpen_compl,?_,?_⟩
  · rintro ⟨q,hq,heq⟩
    exact hq.2 (hInj hq.1 hz.1 heq ▸ hz.2)
  · intro q hq hW
    by_contra hn
    exact hW ⟨q,⟨hq,hn⟩,rfl⟩

/-- Local seam openness persists after replacement by any chart agreeing on
the unchanged neighborhood. No inverse derivative or global isotopy
hypothesis is required for this local conclusion. -/
theorem cdxUltra25_relative_shell_seam_open
    {IntBase SeamFace : Set Y} {IntShell : Set X}
    (hS : IsCompact S) (hN : IsOpen N)
    (hF : ContinuousOn F S) (hInj : Set.InjOn F S)
    (hEq : Set.EqOn F G (S ∩ N))
    (hInt : IntShell ⊆ S)
    {z : X} (hz : z ∈ S ∩ N)
    (hOld : ∃ W : Set Y, IsOpen W ∧ F z ∈ W ∧
      W ⊆ IntBase ∪ (F '' IntShell) ∪ SeamFace) :
    ∃ W : Set Y, IsOpen W ∧ G z ∈ W ∧
      W ⊆ IntBase ∪ (G '' IntShell) ∪ SeamFace := by
  obtain ⟨W,hW,hzW,hSub⟩ := hOld
  obtain ⟨U,hU,hzU,hUsub⟩ := cdxUltra25_relative_shell_exclude_old_far hS hN hF hInj hz
  refine ⟨W ∩ U,hW.inter hU,?_,?_⟩
  · rw [← hEq hz]; exact ⟨hzW,hzU⟩
  · intro y hy
    rcases hSub hy.1 with (hB | hSh) | hSeam
    · exact Or.inl (Or.inl hB)
    · obtain ⟨q,hq,rfl⟩ := hSh
      exact Or.inl (Or.inr ⟨q,hq,(hEq ⟨hInt hq,hUsub q (hInt hq) hy.2⟩).symm⟩)
    · exact Or.inr hSeam

end RelativeSeam

#print axioms cdxUltra25_relative_shell_inter_eq
#print axioms cdxUltra25_relative_shell_exclude_old_far
#print axioms cdxUltra25_relative_shell_seam_open

end Poincare4DModern.Core
