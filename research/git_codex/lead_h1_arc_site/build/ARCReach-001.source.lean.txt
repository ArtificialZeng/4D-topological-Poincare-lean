import ARCMoves
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
namespace ARC

/-- A locally constant membership predicate propagates over a preconnected set. -/
theorem propagate {E : Type*} [PseudoMetricSpace E] {S R : Set E}
    (hS : IsPreconnected S)
    (hloc : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ,
      y ∈ S → (x ∈ R ↔ y ∈ R))
    {z : E} (hz : z ∈ S) (hzR : z ∈ R) : S ⊆ R := by
  let U := interior (R ∪ Sᶜ)
  let V := interior (Rᶜ ∪ Sᶜ)
  have hU : ∀ x ∈ S, x ∈ R → x ∈ U := by
    intro x hx hxR
    obtain ⟨δ, hδ, hδloc⟩ := hloc x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ball_mem_nhds x hδ] with y hy
    by_cases hyS : y ∈ S
    · exact Or.inl ((hδloc y hy hyS).mp hxR)
    · exact Or.inr hyS
  have hV : ∀ x ∈ S, x ∉ R → x ∈ V := by
    intro x hx hxR
    obtain ⟨δ, hδ, hδloc⟩ := hloc x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [ball_mem_nhds x hδ] with y hy
    by_cases hyS : y ∈ S
    · exact Or.inl (fun hyR => hxR ((hδloc y hy hyS).mpr hyR))
    · exact Or.inr hyS
  intro y hy
  by_contra hyR
  have hcover : S ⊆ U ∪ V := by
    intro x hx
    by_cases hxR : x ∈ R
    · exact Or.inl (hU x hx hxR)
    · exact Or.inr (hV x hx hxR)
  obtain ⟨x, hxS, hxU, hxV⟩ := hS U V isOpen_interior isOpen_interior hcover
    ⟨z, hz, hU z hz hzR⟩ ⟨y, hy, hV y hy hyR⟩
  have hxR := (interior_subset hxU).resolve_right (notMem_compl_iff.mpr hxS)
  have hxnR := (interior_subset hxV).resolve_right (notMem_compl_iff.mpr hxS)
  exact hxnR hxR

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Nontrivial E] [FiniteDimensional ℝ E]

/-- The core clopen argument is independent of any particular curve. -/
theorem reach_preconnected {O S : Set E} (hO : IsOpen O) (p z : E)
    (hS : IsPreconnected S) (hSO : S ⊆ O \ {p}) (hz : z ∈ S) :
    S ⊆ reachable O p z := by
  apply propagate hS _ hz
  · exact ⟨AmbientMove.refl O p, rfl⟩
  · intro x hx
    obtain ⟨δ, hδ, hloc⟩ := reachable_local hO p z x (hSO hx).1 (hSO hx).2
    exact ⟨δ, hδ, fun y hy _ => hloc y hy⟩

/-- Punctured balls are connected in dimension at least two. This is the local
fact that fails on a line and is needed at the initial endpoint. -/
theorem punctured_ball_preconnected (hdim : 1 < Module.rank ℝ E)
    (p : E) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball p r \ {p}) := by
  let h := OpenPartialHomeomorph.univBall (E := E) p r
  have himage : h '' ({0}ᶜ : Set E) = ball p r \ {p} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxs : x ∈ h.source := by simp [h]
      refine ⟨?_, ?_⟩
      · have hh := h.map_source hxs
        simpa only [h, OpenPartialHomeomorph.univBall_target p hr] using hh
      · intro heq
        have hzero : x = 0 := by
          have heq' : h x = h 0 := by simpa [h] using heq
          exact h.injOn hxs (by simp [h]) heq'
        exact hx hzero
    · rintro ⟨hyball, hyne⟩
      have hyt : y ∈ h.target := by
        simpa only [h, OpenPartialHomeomorph.univBall_target p hr] using hyball
      refine ⟨h.symm y, ?_, h.right_inv hyt⟩
      intro hz
      have hh := h.right_inv hyt
      rw [hz] at hh
      exact hyne (by simpa [h] using hh.symm)
  rw [← himage]
  exact (isConnected_compl_singleton_of_one_lt_rank hdim (0 : E)).isPreconnected.image _
    (OpenPartialHomeomorph.continuous_univBall p r).continuousOn

/-- Every point joined to p is reached by a supported smooth ambient map fixing
some neighbourhood of p, once a nonzero seed endpoint is placed in an initial ball.
This is the reach argument; it does not yet prescribe a terminal tangent. -/
theorem reach_joined (hdim : 1 < Module.rank ℝ E) {O : Set E} (hO : IsOpen O)
    (p z q : E) {r : ℝ} (hr : 0 < r) (hrO : ball p r ⊆ O)
    (hz : z ∈ ball p r) (hzp : z ≠ p) (hq : q ≠ p) (hjoin : JoinedIn O p q) :
    q ∈ reachable O p z := by
  let R := reachable O p z ∪ {p}
  have hnear : ball p r ⊆ R := by
    have hb := reach_preconnected hO p z (punctured_ball_preconnected hdim p hr)
      (show ball p r \ {p} ⊆ O \ {p} from fun x hx => ⟨hrO hx.1, hx.2⟩)
      ⟨hz, hzp⟩
    intro x hx
    by_cases hxp : x = p
    · exact Or.inr hxp
    · exact Or.inl (hb ⟨hx, hxp⟩)
  have hlocal : ∀ x ∈ O, ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ ball x δ,
      y ∈ O → (x ∈ R ↔ y ∈ R) := by
    intro x hx
    by_cases hxp : x = p
    · subst x
      refine ⟨r, hr, ?_⟩
      intro y hy _
      exact ⟨fun _ => hnear hy, fun _ => Or.inr rfl⟩
    · obtain ⟨δ, hδ, hloc⟩ := reachable_local hO p z x hx hxp
      refine ⟨min δ (dist x p), lt_min hδ (dist_pos.mpr hxp), ?_⟩
      intro y hy _
      have hyp : y ≠ p := by
        intro heq
        subst y
        have hh := (mem_ball.mp hy).trans_le (min_le_right δ (dist x p))
        rw [dist_comm] at hh
        exact (lt_irrefl _ hh)
      have heq := hloc y (ball_subset_ball (min_le_left _ _) hy)
      simpa only [R, mem_union, mem_singleton_iff, hxp, hyp, or_false] using heq
  obtain ⟨γ, hγ⟩ := hjoin
  have hγrange : range γ ⊆ O := by
    rintro x ⟨t, rfl⟩
    exact hγ t
  have hpath : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hsub : range γ ⊆ R := by
    apply propagate hpath _ (show p ∈ range γ from ⟨0, γ.source⟩)
      (show p ∈ R from Or.inr rfl)
    intro x hx
    obtain ⟨δ, hδ, hloc⟩ := hlocal x (hγrange hx)
    exact ⟨δ, hδ, fun y hy hyγ => hloc y hy (hγrange hyγ)⟩
  exact (hsub ⟨1, γ.target⟩).resolve_right hq
end ARC
