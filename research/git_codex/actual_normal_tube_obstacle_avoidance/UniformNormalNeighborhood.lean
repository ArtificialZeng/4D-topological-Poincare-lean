import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Group.Basic

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualNormalTubeObstacleAvoidance

/-- Compactness of the actual zero-section parameter gives ONE genuine normal
radius. Closed normal subballs are protected, not only individual directions. -/
theorem exists_uniform_normal_radius
    {E S Z : Type*} [NormedAddCommGroup E] [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace Z] {r : ℝ} (hr : 0<r)
    (T : ({x : E // ‖x‖<r} × S)→Z) (hT : Continuous T)
    (K : Set Z) (hK : IsClosed K)
    (hzero : ∀s : S, T (⟨0,by simpa using hr⟩,s)∉K) :
    ∃epsilon : ℝ, 0<epsilon ∧ epsilon≤r ∧
      ∀x : {x : E // ‖x‖<r}, ‖x.val‖≤epsilon → ∀s : S, T (x,s)∉K := by
  let z : {x : E // ‖x‖<r} := ⟨0,by simpa using hr⟩
  have hz : ({z} : Set {x : E // ‖x‖<r}) ×ˢ (univ : Set S) ⊆ T ⁻¹' Kᶜ := by
    rintro ⟨x,s⟩ ⟨hx,_⟩
    have hxe : x=z := hx
    subst x
    exact hzero s
  obtain ⟨A,B,hA,_hB,hzA,hSB,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hK.isOpen_compl.preimage hT) hz
  obtain ⟨delta,hdelta,hdeltaA⟩ := Metric.isOpen_iff.mp hA z (hzA (by simp))
  let epsilon := min (r/2) (delta/2)
  have heps : 0<epsilon := lt_min (half_pos hr) (half_pos hdelta)
  have hepsr : epsilon≤r := (min_le_left _ _).trans (half_le_self hr.le)
  refine ⟨epsilon,heps,hepsr,?_⟩
  intro x hx s
  apply hAB
  refine ⟨hdeltaA ?_,hSB (mem_univ s)⟩
  rw [Metric.mem_ball,Subtype.dist_eq]
  change dist x.val 0<delta
  rw [dist_zero_right]
  exact hx.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hdelta))

end Poincare4D.ActualNormalTubeObstacleAvoidance
