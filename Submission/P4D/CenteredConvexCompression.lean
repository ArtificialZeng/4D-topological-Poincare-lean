import Submission.P4D.Port436
import Submission.P4D.CompactConvexCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Recenter the actual compact-convex comparison by a real ambient translation
and transport the produced regular families back to the original carrier.
The output retains the original point p, open sets, families and point germs. -/
noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofSourceTransport

namespace LashofCompactConvexCompression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_compact_convex_comparison_at
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K) (p : E) (hpK : p ∈ K)
    {A B Q : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (V U : TopologicalSpace.Opens E) (hKV : K ⊆ V)
    (F : RegularFamily A V Q) (H : RegularFamily B U Q)
    (r : C(A,B)) (hagree : AgreeNear ({p}:Set E) F.eval (H.along r)) :
    ∃ (N : TopologicalSpace.Opens E) (_hKN : K ⊆ N)
      (hNV : N ≤ V) (e : E ≃ₜ E) (heN : MapsTo e N U)
      (G : RegularFamily B N Q) (J : RegularFamily (A × unitInterval) N Q),
      (∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
      (∀ a (x:N), J.eval ((a,0),x) = F.eval (a,⟨x.val,hNV x.property⟩)) ∧
      (∀ a (x:N), J.eval ((a,1),x) = G.eval (r a,x)) ∧
      AgreeNear ({p}:Set E) J.eval
        (F.along (ContinuousMap.fst : C(A × unitInterval,A))) ∧
      AgreeNear ({p}:Set E) G.eval H.eval := by
  let T : E ≃ₜ E := Homeomorph.addLeft p
  have hT0 : T 0 = p := by simp [T]
  have hTp : T.symm p = 0 := by rw [← hT0,T.symm_apply_apply]
  let K0 : Set E := T ⁻¹' K
  let V0 : TopologicalSpace.Opens E := ⟨T ⁻¹' V,V.isOpen.preimage T.continuous⟩
  let U0 : TopologicalSpace.Opens E := ⟨T ⁻¹' U,U.isOpen.preimage T.continuous⟩
  let F0 := pullOpen T V0 V (fun _ hx => hx) F
  let H0 := pullOpen T U0 U (fun _ hx => hx) H
  have hK0 : IsCompact K0 := T.isCompact_preimage.mpr hK
  have hconv0 : Convex ℝ K0 := hconv.translate_preimage_right p
  have hzero : (0:E) ∈ K0 := by change T 0 ∈ K; rwa [hT0]
  have hK0V0 : K0 ⊆ V0 := fun _ hx => hKV hx
  have hagree0 : AgreeNear ({0}:Set E) F0.eval (H0.along r) := by
    obtain ⟨O,hpO,hOV,hOU,he⟩ := hagree
    let O0 : TopologicalSpace.Opens E := ⟨T ⁻¹' O,O.isOpen.preimage T.continuous⟩
    refine ⟨O0,?_,fun _ hx => hOV hx,fun _ hx => hOU hx,?_⟩
    · intro x hx
      rw [mem_singleton_iff.mp hx]
      change T 0 ∈ O
      rw [hT0]
      exact hpO (mem_singleton _)
    · intro a x
      exact he a ⟨T x.val,x.property⟩
  obtain ⟨N0,hK0N0,hN0V0,e0,he0,G0,J0,hG0,hJ00,hJ01,hJF0,hGH0⟩ :=
    exists_compact_convex_point_comparison K0 hK0 hconv0 hzero V0 U0 hK0V0 F0 H0 r hagree0
  let N : TopologicalSpace.Opens E := ⟨T.symm ⁻¹' N0,N0.isOpen.preimage T.symm.continuous⟩
  have hKN : K ⊆ N := by
    intro x hx
    apply hK0N0
    change T (T.symm x) ∈ K
    rwa [T.apply_symm_apply]
  have hNV : N ≤ V := by
    intro x hx
    have h := hN0V0 hx
    change T (T.symm x) ∈ V at h
    rwa [T.apply_symm_apply] at h
  let e : E ≃ₜ E := T.symm.trans (e0.trans T)
  have heN : MapsTo e N U := fun _ hx => he0 hx
  let G := pullOpen T.symm N N0 (fun _ hx => hx) G0
  let J := pullOpen T.symm N N0 (fun _ hx => hx) J0
  refine ⟨N,hKN,hNV,e,heN,G,J,?_,?_,?_,?_,?_⟩
  · intro b x
    exact hG0 b ⟨T.symm x.val,x.property⟩
  · intro a x
    change J0.eval ((a,0),⟨T.symm x.val,x.property⟩) = _
    rw [hJ00]
    change F.eval (a,⟨T (T.symm x.val),_⟩) = F.eval (a,⟨x.val,_⟩)
    apply congrArg (fun y : V => F.eval (a,y))
    exact Subtype.ext (T.apply_symm_apply x.val)
  · intro a x
    exact hJ01 a ⟨T.symm x.val,x.property⟩
  · obtain ⟨W0,h0W0,hW0N0,hW0V0,he⟩ := hJF0
    let W : TopologicalSpace.Opens E := ⟨T.symm ⁻¹' W0,W0.isOpen.preimage T.symm.continuous⟩
    have hpW : ({p}:Set E) ⊆ W := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      change T.symm p ∈ W0
      rw [hTp]
      exact h0W0 (mem_singleton _)
    have hWV : W ≤ V := by
      intro x hx
      have h := hW0V0 hx
      change T (T.symm x) ∈ V at h
      rwa [T.apply_symm_apply] at h
    refine ⟨W,hpW,fun _ hx => hW0N0 hx,hWV,?_⟩
    intro a x
    change J0.eval (a,⟨T.symm x.val,_⟩) = _
    rw [he a ⟨T.symm x.val,x.property⟩]
    change F.eval (a.1,⟨T (T.symm x.val),_⟩) = F.eval (a.1,⟨x.val,_⟩)
    apply congrArg (fun y : V => F.eval (a.1,y))
    exact Subtype.ext (T.apply_symm_apply x.val)
  · obtain ⟨W0,h0W0,hW0N0,hW0U0,he⟩ := hGH0
    let W : TopologicalSpace.Opens E := ⟨T.symm ⁻¹' W0,W0.isOpen.preimage T.symm.continuous⟩
    have hpW : ({p}:Set E) ⊆ W := by
      intro x hx
      rw [mem_singleton_iff.mp hx]
      change T.symm p ∈ W0
      rw [hTp]
      exact h0W0 (mem_singleton _)
    have hWU : W ≤ U := by
      intro x hx
      have h := hW0U0 hx
      change T (T.symm x) ∈ U at h
      rwa [T.apply_symm_apply] at h
    refine ⟨W,hpW,fun _ hx => hW0N0 hx,hWU,?_⟩
    intro b x
    change G0.eval (b,⟨T.symm x.val,_⟩) = _
    rw [he b ⟨T.symm x.val,x.property⟩]
    change H.eval (b,⟨T (T.symm x.val),_⟩) = H.eval (b,⟨x.val,_⟩)
    apply congrArg (fun y : U => H.eval (b,y))
    exact Subtype.ext (T.apply_symm_apply x.val)

end LashofCompactConvexCompression
#print axioms LashofCompactConvexCompression.exists_compact_convex_comparison_at
