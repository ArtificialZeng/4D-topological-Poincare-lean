import Submission.P4D.Port436
import Submission.P4D.DiskPointCompression
import Mathlib.Analysis.Convex.Basic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open DifferentialGeometry.Topology LashofDiskPointCompression

namespace LashofCompactConvexCompression
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing ambient compression preserves the original convex carrier,
including carriers with empty interior. -/
theorem compression_preserves_convex {K : Set E} (hK : Convex ℝ K) (h0 : (0:E) ∈ K)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hc1 : c ≤ 1) (t : unitInterval) :
    MapsTo (compression δ c hδ hc hc1 t) K K := by
  intro x hx
  change radialStretch δ (1 - (t:ℝ) + (t:ℝ)*c) x ∈ K
  have hq0 : 0 ≤ 1 - (t:ℝ) + (t:ℝ)*c :=
    add_nonneg (sub_nonneg.mpr t.property.2) (mul_nonneg t.property.1 hc.le)
  have hq1 : 1 - (t:ℝ) + (t:ℝ)*c ≤ 1 := by
    nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr hc1)]
  have hd : 0 < max δ ‖x‖ := hδ.trans_le (le_max_left _ _)
  have hs : 0 ≤ max δ ‖x‖ - δ := sub_nonneg.mpr (le_max_left _ _)
  unfold radialStretch
  apply hK.smul_mem_of_zero_mem h0 hx
  constructor
  · exact div_nonneg (add_nonneg hδ.le (mul_nonneg hq0 hs)) hd.le
  · apply (div_le_one hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right hq1 hs]

/-- Actual regular point comparison for the original compact convex K. The
constructed stationary neighborhood is intersected with N; it is never assumed
that a lower-dimensional carrier contains a ball about its center. -/
theorem exists_compact_convex_point_comparison
    (K : Set E) (hK : IsCompact K) (hconv : Convex ℝ K) (h0K : (0:E) ∈ K)
    {A B Q : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace Q]
    (V U : TopologicalSpace.Opens E) (hKV : K ⊆ V)
    (F : RegularFamily A V Q) (H : RegularFamily B U Q)
    (r : C(A,B)) (hagree : AgreeNear ({0}:Set E) F.eval (H.along r)) :
    ∃ (N : TopologicalSpace.Opens E) (_hKN : K ⊆ N)
      (hNV : N ≤ V) (e : E ≃ₜ E) (heN : MapsTo e N U)
      (G : RegularFamily B N Q) (J : RegularFamily (A × unitInterval) N Q),
      (∀ b (x:N), G.eval (b,x) = H.eval (b,⟨e x.val,heN x.property⟩)) ∧
      (∀ a (x:N), J.eval ((a,0),x) = F.eval (a,⟨x.val,hNV x.property⟩)) ∧
      (∀ a (x:N), J.eval ((a,1),x) = G.eval (r a,x)) ∧
      AgreeNear ({0}:Set E) J.eval
        (F.along (ContinuousMap.fst : C(A × unitInterval,A))) ∧
      AgreeNear ({0}:Set E) G.eval H.eval := by
  obtain ⟨O,h0O,hOV,hOU,hagreeO⟩ := hagree
  obtain ⟨ρ,hρ,hρO⟩ := Metric.isOpen_iff.mp O.isOpen 0 (h0O (mem_singleton _))
  obtain ⟨R,hR,hKR⟩ := hK.isBounded.subset_closedBall_lt 1 0
  let ε : ℝ := min (ρ/2) (1/2)
  have hε : 0 < ε := lt_min (half_pos hρ) (by norm_num)
  have hερ : ε < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let δ := ε/2
  let c := δ/(R+1)
  have hδ : 0 < δ := half_pos hε
  have hR1 : 0 < R+1 := by linarith
  have hc : 0 < c := div_pos hδ hR1
  have hcR : c*(R+1) = δ := div_mul_cancel₀ _ hR1.ne'
  have hc1 : c ≤ 1 := by
    dsimp [c]
    apply (div_le_one hR1).mpr
    dsimp [δ]
    linarith
  let e := compression (E := E) δ c hδ hc hc1 1
  have hεO : ball (0:E) ε ⊆ O := (ball_subset_ball hερ.le).trans hρO
  have hlast : MapsTo e K O := by
    intro x hx
    apply hεO
    rw [mem_ball_zero_iff]
    by_cases hxδ : ‖x‖ ≤ δ
    · rw [show e x = x from compression_fixed δ c hδ hc hc1 1 hxδ]
      exact hxδ.trans_lt (by dsimp [δ]; linarith)
    · change ‖radialStretch δ (1-(1:ℝ)+(1:ℝ)*c) x‖ < ε
      simp only [sub_self,zero_add,one_mul]
      rw [norm_radialStretch_of_le_norm hδ hc (le_of_not_ge hxδ)]
      have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hKR hx)
      have hm := mul_le_mul_of_nonneg_left (sub_le_sub_right hxR δ) hc.le
      have hp := mul_nonneg hc.le hδ.le
      dsimp [δ] at hcR ⊢
      nlinarith
  have hopen : IsOpen {z : unitInterval × E |
      compression δ c hδ hc hc1 z.1 z.2 ∈ V ∧ e z.2 ∈ O} :=
    (V.isOpen.preimage (continuous_compression δ c hδ hc hc1)).inter
      (O.isOpen.preimage (e.continuous.comp continuous_snd))
  have hwhole : (univ : Set unitInterval) ×ˢ K ⊆
      {z | compression δ c hδ hc hc1 z.1 z.2 ∈ V ∧ e z.2 ∈ O} := by
    rintro ⟨t,x⟩ ⟨_,hx⟩
    exact ⟨hKV (compression_preserves_convex hconv h0K hδ hc hc1 t hx),hlast hx⟩
  obtain ⟨I,S,_hI,hS,hII,hKS,hIS⟩ := generalized_tube_lemma isCompact_univ hK hopen hwhole
  let N : TopologicalSpace.Opens E := ⟨S,hS⟩ ⊓ V
  have hKN : K ⊆ N := fun x hx => ⟨hKS hx,hKV hx⟩
  have hNV : N ≤ V := inf_le_right
  have hpath (t : unitInterval) (x : N) : compression δ c hδ hc hc1 t x.val ∈ V :=
    (hIS (show (t,x.val) ∈ I ×ˢ S from ⟨hII (mem_univ t),x.property.1⟩)).1
  have heO : MapsTo e N O := by
    intro x hx
    exact (hIS (show ((0:unitInterval),x) ∈ I ×ˢ S from
      ⟨hII (mem_univ _),hx.1⟩)).2
  have heN : MapsTo e N U := fun _ hx => hOU (heO hx)
  let G := LashofSourceTransport.pullOpen e N U heN H
  let j : (A × unitInterval) × N → (A × unitInterval) × V :=
    fun z => (z.1,⟨compression δ c hδ hc hc1 z.1.2 z.2.val,hpath z.1.2 z.2⟩)
  have hj : IsOpenEmbedding j := by
    apply IsOpenEmbedding.of_comp j
      (IsOpenEmbedding.id.prodMap V.isOpen.isOpenEmbedding_subtypeVal)
    exact (sourceHomeomorph (A := A) δ c hδ hc hc1).isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap N.isOpen.isOpenEmbedding_subtypeVal)
  let Ft := F.reparam (ContinuousMap.fst : C(A × unitInterval,A))
  let J : RegularFamily (A × unitInterval) N Q :=
    { eval := Ft.eval.comp ⟨j,hj.continuous⟩
      regular := Ft.regular.comp hj.isLocalHomeomorph }
  have hJ (a : A) (t : unitInterval) (x : N) :
      J.eval ((a,t),x) = F.eval (a,⟨compression δ c hδ hc hc1 t x.val,hpath t x⟩) := rfl
  let W : TopologicalSpace.Opens E := ⟨ball 0 δ,isOpen_ball⟩ ⊓ N ⊓ U
  have hWN : W ≤ N := fun _ hx => hx.1.2
  have hWU : W ≤ U := inf_le_right
  have h0W : ({0}:Set E) ⊆ W := by
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact ⟨⟨mem_ball_self hδ,hKN h0K⟩,hOU (h0O (mem_singleton _))⟩
  have hWδ (x : W) : ‖x.val‖ ≤ δ := (mem_ball_zero_iff.mp x.property.1.1).le
  refine ⟨N,hKN,hNV,e,heN,G,J,(fun _ _ => rfl),?_,?_,?_,?_⟩
  · intro a x
    rw [hJ]
    apply congrArg (fun y : V => F.eval (a,y))
    exact Subtype.ext (compression_zero δ c hδ hc hc1 x.val)
  · intro a x
    rw [hJ]
    exact hagreeO a ⟨e x.val,heO x.property⟩
  · refine ⟨W,h0W,hWN,hWN.trans hNV,?_⟩
    intro p x
    rw [hJ]
    apply congrArg (fun y : V => F.eval (p.1,y))
    exact Subtype.ext (compression_fixed δ c hδ hc hc1 p.2 (hWδ x))
  · refine ⟨W,h0W,hWN,hWU,?_⟩
    intro b x
    change H.eval (b,⟨e x.val,heN (hWN x.property)⟩) = _
    apply congrArg (fun y : U => H.eval (b,y))
    exact Subtype.ext (compression_fixed δ c hδ hc hc1 1 (hWδ x))

end LashofCompactConvexCompression
#print axioms LashofCompactConvexCompression.compression_preserves_convex
#print axioms LashofCompactConvexCompression.exists_compact_convex_point_comparison
