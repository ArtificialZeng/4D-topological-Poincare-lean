import H3MiddleRoomsRaw

noncomputable section
open Set Function Filter Topology

namespace Poincare4D.H3.OriginalMiddleEdge

/-- The connected component of the admissible open parameter set is the
largest open interval in that set containing the entire closed trim. -/
theorem maximal_trim_interval {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1/2)
    {O : Set ℝ} (hO : IsOpen O) (hK : trim δ ⊆ O)
    (hbound : O ⊆ Ioo (δ/2) (1-δ/2)) :
    ∃ l u : ℝ, 0 < l ∧ l < δ ∧ 1-δ < u ∧ u < 1 ∧
      trim δ ⊆ Ioo l u ∧ Ioo l u ⊆ O ∧
      ∀ a b, trim δ ⊆ Ioo a b → Ioo a b ⊆ O → Ioo a b ⊆ Ioo l u := by
  let m := (1/2 : ℝ)
  have hm : m ∈ trim δ := ⟨hhalf.le, by dsimp [m]; linarith⟩
  let J := connectedComponentIn O m
  have hJ : J ⊆ O := connectedComponentIn_subset O m
  have hKJ : trim δ ⊆ J := isPreconnected_Icc.subset_connectedComponentIn hm hK
  have ho : IsOpen J := hO.connectedComponentIn
  have hp : IsPreconnected J := isPreconnected_connectedComponentIn
  have hn : J.Nonempty := ⟨m, hKJ hm⟩
  have hbelow : BddBelow J := ⟨δ/2, fun _ hz => (hbound (hJ hz)).1.le⟩
  have habove : BddAbove J := ⟨1-δ/2, fun _ hz => (hbound (hJ hz)).2.le⟩
  let l := sInf J
  let u := sSup J
  have heq : J = Ioo l u := by
    apply subset_antisymm
    · intro z hz
      obtain ⟨x,y,hxz,hxy⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hz)
      obtain ⟨a,hxa,haz⟩ := exists_between hxz.1
      obtain ⟨b,hzb,hby⟩ := exists_between hxz.2
      exact ⟨(csInf_le hbelow (hxy ⟨hxa,haz.trans hxz.2⟩)).trans_lt haz,
        hzb.trans_le (le_csSup habove (hxy ⟨hxz.1.trans hzb,hby⟩))⟩
    · intro z hz
      obtain ⟨a,ha,haz⟩ := exists_lt_of_csInf_lt hn hz.1
      obtain ⟨b,hb,hzb⟩ := exists_lt_of_lt_csSup hn hz.2
      exact hp.ordConnected.out ha hb ⟨haz.le,hzb.le⟩
  have hl : δ/2 ≤ l := le_csInf hn fun _ hz => (hbound (hJ hz)).1.le
  have hu : u ≤ 1-δ/2 := csSup_le hn fun _ hz => (hbound (hJ hz)).2.le
  rw [heq] at hKJ hJ
  have h₀ : δ ∈ trim δ := ⟨le_rfl, by linarith⟩
  have h₁ : 1-δ ∈ trim δ := ⟨by linarith, le_rfl⟩
  refine ⟨l,u,by linarith,(hKJ h₀).1,(hKJ h₁).2,by linarith,hKJ,hJ,?_⟩
  intro a b hab hsub
  rw [← heq]
  exact isPreconnected_Ioo.subset_connectedComponentIn (hab hm) hsub

end Poincare4D.H3.OriginalMiddleEdge
