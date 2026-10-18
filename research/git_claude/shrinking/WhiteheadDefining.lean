import WhiteheadStages
import DefiningSequence

/-!
# The defining sequence of the standard Whitehead continuum (CL-003-WHDEFINING)

Freedman 1982, printed pp. 423–424 (Theorem 7.4, Addenda A, B, D): the nondegenerate element of the decomposition is
"the component of `⋂ T_i`". Here `T_i = wStage i` are the actual stages of `WhiteheadStages` (`d0fbb996`) and
`whiteheadContinuum = ⋂ k, wStage k`. For any continuous `π : Ambient → Y` whose fibres are exactly the points and
the continuum (`hfib`), all three fields of `DefiningSequenceData π wStage` are proved from the actual stages
(compact, connected, nested): the smallness field by a compactness argument inside the compact first stage, with no
assumption on the diameters of the stages in `Ambient`. With `shrinksInside_rel_wStage` this gives
`ShrinkableRel π relPlane`.

Not done here: the construction or metrization of the quotient, the general design, Theorem 8.1.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Filter Function

/-! ### Nested compact connected sets -/

/-- In a metric space, the intersection of a nested sequence of compact preconnected sets is preconnected. -/
theorem isPreconnected_iInter_of_nested {X : Type*} [MetricSpace X] {T : ℕ → Set X}
    (hTc : ∀ k, IsCompact (T k)) (hTp : ∀ k, IsPreconnected (T k)) (hT : ∀ k, T (k + 1) ⊆ T k) :
    IsPreconnected (⋂ k, T k) := by
  have hcl : ∀ k, IsClosed (T k) := fun k => (hTc k).isClosed
  have hWc : IsCompact (⋂ k, T k) := (hTc 0).of_isClosed_subset (isClosed_iInter hcl) (iInter_subset _ 0)
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv hsub hdisj
  by_cases hA : (⋂ k, T k) ∩ v = ∅
  · left
    intro x hx
    rcases hsub hx with h | h
    · exact h
    · exact absurd (show x ∈ (⋂ k, T k) ∩ v from ⟨hx, h⟩) (by rw [hA]; exact notMem_empty x)
  by_cases hB : (⋂ k, T k) ∩ u = ∅
  · right
    intro x hx
    rcases hsub hx with h | h
    · exact absurd (show x ∈ (⋂ k, T k) ∩ u from ⟨hx, h⟩) (by rw [hB]; exact notMem_empty x)
    · exact h
  exfalso
  have hcu : IsCompact ((⋂ k, T k) ∩ u) := hWc.inter_right hu
  have hcv : IsCompact ((⋂ k, T k) ∩ v) := hWc.inter_right hv
  have hd : Disjoint ((⋂ k, T k) ∩ u) ((⋂ k, T k) ∩ v) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hx, hxu⟩, -, hxv⟩
    have : x ∈ (⋂ k, T k) ∩ (u ∩ v) := ⟨hx, hxu, hxv⟩
    rw [hdisj] at this
    exact this
  obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hcu hcv hd
  have hWUV : (⋂ k, T k) ⊆ U ∪ V := by
    intro x hx
    rcases hsub hx with h | h
    · exact Or.inl (hAU ⟨hx, h⟩)
    · exact Or.inr (hBV ⟨hx, h⟩)
  -- some stage lies in `U ∪ V`
  have hk : ∃ k, T k ⊆ U ∪ V := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ k, (T k \ (U ∪ V)).Nonempty := fun k => by
      obtain ⟨x, hx, hxn⟩ := not_subset.1 (hcon k)
      exact ⟨x, hx, hxn⟩
    have hint := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => T k \ (U ∪ V))
      (fun k => sdiff_subset_sdiff_left (hT k)) hne ((hTc 0).diff (hUo.union hVo))
      (fun k => (hcl k).sdiff (hUo.union hVo))
    obtain ⟨x, hx⟩ := hint
    have hxW : x ∈ ⋂ k, T k := mem_iInter.2 fun k => (mem_iInter.1 hx k).1
    exact (mem_iInter.1 hx 0).2 (hWUV hxW)
  obtain ⟨k, hkUV⟩ := hk
  obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.2 hB
  obtain ⟨b, hb⟩ := Set.nonempty_iff_ne_empty.2 hA
  have hTk : ∀ x ∈ ⋂ k, T k, x ∈ T k := fun x hx => mem_iInter.1 hx k
  rcases (hTp k).subset_or_subset hUo hVo hUV hkUV with h | h
  · exact Set.disjoint_left.1 hUV (h (hTk b hb.1)) (hBV hb)
  · exact Set.disjoint_left.1 hUV (hAU ha) (h (hTk a ha.1))

/-! ### The stages and the continuum -/

/-- **The standard Whitehead continuum**: the intersection of the actual stages. -/
def whiteheadContinuum : Set Ambient := ⋂ k, wStage k

theorem isCompact_wStage (k : ℕ) : IsCompact (wStage k) :=
  (isCompact_solidTorus 2).image_of_continuousOn
    ((stageChart k).continuousOn.mono (solidTorus_subset_stageChart_source k))

theorem isConnected_wStage (k : ℕ) : IsConnected (wStage k) :=
  (isConnected_solidTorus (by norm_num)).image _
    ((stageChart k).continuousOn.mono (solidTorus_subset_stageChart_source k))

theorem isClosed_wStage (k : ℕ) : IsClosed (wStage k) := (isCompact_wStage k).isClosed

theorem whiteheadContinuum_subset (k : ℕ) : whiteheadContinuum ⊆ wStage k := iInter_subset _ k

theorem whiteheadContinuum_nonempty : whiteheadContinuum.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed wStage wStage_succ_subset
    (fun k => (isConnected_wStage k).nonempty) (isCompact_wStage 0) isClosed_wStage

theorem isCompact_whiteheadContinuum : IsCompact whiteheadContinuum :=
  (isCompact_wStage 0).of_isClosed_subset (isClosed_iInter isClosed_wStage) (whiteheadContinuum_subset 0)

theorem isConnected_whiteheadContinuum : IsConnected whiteheadContinuum :=
  ⟨whiteheadContinuum_nonempty, isPreconnected_iInter_of_nested isCompact_wStage
    (fun k => (isConnected_wStage k).isPreconnected) wStage_succ_subset⟩

theorem connectedComponentIn_wStage {k : ℕ} {x : Ambient} (hx : x ∈ wStage k) :
    connectedComponentIn (wStage k) x = wStage k :=
  (isConnected_wStage k).isPreconnected.connectedComponentIn hx

theorem wStage_antitone {i j : ℕ} (hij : i ≤ j) : wStage j ⊆ wStage i :=
  antitone_nat_of_succ_le wStage_succ_subset hij

/-! ### The defining-sequence data -/

/-- **The defining-sequence data of the standard Whitehead continuum**, for the exact collapse `hfib`. -/
theorem definingSequenceData_wStage {Y : Type*} [MetricSpace Y]
    (π : Ambient → Y) (hπ : Continuous π)
    (hfib : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ whiteheadContinuum ∧ y ∈ whiteheadContinuum)) :
    Poincare4D.BingShrinking.DefiningSequenceData π wStage := by
  refine ⟨?_, ?_, ?_⟩
  · -- a fibre meeting a stage lies in it (stages are connected)
    intro i x hx y hy
    rw [connectedComponentIn_wStage hx]
    rcases (hfib y x).1 hy with rfl | ⟨hyW, -⟩
    · exact hx
    · exact whiteheadContinuum_subset i hyW
  · -- fibres not contained in a stage are points
    intro i x hx x' hx'
    rcases (hfib x' x).1 hx' with h | ⟨-, hxW⟩
    · exact h
    · exact absurd (whiteheadContinuum_subset i hxW) hx
  · -- the π-images of the stages become small
    intro ε hε
    obtain ⟨w₀, hw₀⟩ := whiteheadContinuum_nonempty
    have hclose : ∃ i, ∀ x ∈ wStage i, dist (π x) (π w₀) < ε / 2 := by
      by_contra hcon
      push Not at hcon
      choose x hxT hxd using hcon
      obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_wStage 0).tendsto_subseq
        (x := x) (fun n => wStage_antitone (Nat.zero_le n) (hxT n))
      have haW : a ∈ whiteheadContinuum := by
        refine mem_iInter.2 fun i => (isClosed_wStage i).mem_of_tendsto hlim ?_
        filter_upwards [eventually_ge_atTop i] with n hn
        exact wStage_antitone (hn.trans (hφ.id_le n)) (hxT (φ n))
      have hπa : π a = π w₀ := (hfib a w₀).2 (Or.inr ⟨haW, hw₀⟩)
      have hd : Tendsto (fun n => dist (π (x (φ n))) (π w₀)) atTop (𝓝 (dist (π a) (π w₀))) :=
        ((hπ.tendsto a).comp hlim).dist tendsto_const_nhds
      rw [hπa, dist_self] at hd
      have hge : ε / 2 ≤ 0 := ge_of_tendsto hd (Eventually.of_forall fun n => hxd (φ n))
      linarith
    obtain ⟨i, hi⟩ := hclose
    refine ⟨i, fun x hx x' hx' => ?_⟩
    rw [connectedComponentIn_wStage hx] at hx'
    calc dist (π x) (π x') ≤ dist (π x) (π w₀) + dist (π w₀) (π x') := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm (π w₀)]
          exact add_lt_add (hi x hx) (hi x' hx')
      _ = ε := by ring

/-- **Relative shrinkability of the standard Whitehead decomposition** (fixing the plane `relPlane`), for the exact
collapse `hfib`. -/
theorem shrinkableRel_wStage {Y : Type*} [MetricSpace Y]
    (π : Ambient → Y) (hπ : Continuous π)
    (hfib : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ whiteheadContinuum ∧ y ∈ whiteheadContinuum)) :
    Poincare4D.BingShrinking.ShrinkableRel π relPlane :=
  Poincare4D.BingShrinking.shrinkableRel_of_definingSequence (definingSequenceData_wStage π hπ hfib)
    shrinksInside_rel_wStage

#print axioms Poincare4D.BingShrinking.Whitehead.definingSequenceData_wStage
#print axioms Poincare4D.BingShrinking.Whitehead.shrinkableRel_wStage

end Poincare4D.BingShrinking.Whitehead
