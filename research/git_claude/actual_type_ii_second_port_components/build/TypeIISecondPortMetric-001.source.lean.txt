import TypeIISecondPortSlice

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: the two complete second components

The input is abstract:
- a continuous injective first map `G : B₂ → ℝ × ℝ`;
- an injective `J`;
- second normal coordinates `Z₂ c η`, injective up to `compW c η`;
- a piece `K ⊆ range G`, with forward/backward classification by `ξ = J (Z₂ c η)`.

The maps `G₂ c η = G ⟨J (Z₂ c η), _⟩` then have the following properties.
- **The whole piece.** `K = range G₂ false ∪ range G₂ true`.
- **Each range.** It is nonempty, compact and connected, and each map is a closed embedding.
- **Disjointness.** The two ranges are disjoint, because the two complex disks `±lq + wtr B₂` are.
- **Components.** Each range is the connected component in `K` of each of its points. The proof is the
  preconnected-in-two-disjoint-closed-sets argument, with no local connectivity.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead (wtr wtr_pos lq norm_lq)
open Poincare4D.ActualTypeIIComponentDescendant (compW)

theorem compW_inj (c c' : Bool) (η η' : closedBall (0 : ℂ) 2) (he : compW c η = compW c' η') :
    c = c' ∧ η = η' := by
  have hwne : (wtr : ℂ) ≠ 0 := by exact_mod_cast wtr_pos.ne'
  cases c <;> cases c'
  · exact ⟨rfl, Subtype.ext (mul_left_cancel₀ hwne (add_left_cancel he))⟩
  · exfalso
    unfold compW at he
    simp only [↓reduceIte, Bool.false_eq_true] at he
    have h2 : (2 : ℂ) * lq = (wtr : ℂ) * ((η' : ℂ) - η) := by linear_combination he
    have hn2 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_lq, Complex.norm_real, Real.norm_of_nonneg wtr_pos.le] at hn2
    have hb : ‖(η' : ℂ) - η‖ ≤ 4 := (_root_.norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.1 η.2, mem_closedBall_zero_iff.1 η'.2])
    norm_num at hn2
    unfold wtr at hn2
    nlinarith
  · exfalso
    unfold compW at he
    simp only [↓reduceIte, Bool.false_eq_true] at he
    have h2 : (2 : ℂ) * lq = (wtr : ℂ) * ((η : ℂ) - η') := by linear_combination -he
    have hn2 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_lq, Complex.norm_real, Real.norm_of_nonneg wtr_pos.le] at hn2
    have hb : ‖(η : ℂ) - η'‖ ≤ 4 := (_root_.norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.1 η.2, mem_closedBall_zero_iff.1 η'.2])
    norm_num at hn2
    unfold wtr at hn2
    nlinarith
  · exact ⟨rfl, Subtype.ext (mul_left_cancel₀ hwne (add_left_cancel he))⟩

/-- **The two complete second components**, for abstract classified data. -/
theorem second_components_generic (G : closedBall (0 : ℂ) 2 → ℝ × ℝ) (hGi : Function.Injective G)
    (J : ℂ → ℂ) (hJi : Function.Injective J) (Z₂ : Bool → closedBall (0 : ℂ) 2 → ℂ)
    (hZ₂ : ∀ (c c' : Bool) (η η' : closedBall (0 : ℂ) 2), Z₂ c η = Z₂ c' η' → compW c η = compW c' η')
    (hball : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2), ‖J (Z₂ c η)‖ ≤ 2)
    (K : Set (ℝ × ℝ)) (hKsub : K ⊆ range G)
    (hfwd : ∀ ξ : closedBall (0 : ℂ) 2, G ξ ∈ K →
      ∃ (c : Bool) (η : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η))
    (hbwd : ∀ (c : Bool) (η ξ : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η) → G ξ ∈ K)
    (G₂ : Bool → closedBall (0 : ℂ) 2 → ℝ × ℝ)
    (hG₂ : ∀ (c : Bool) (η ξ : closedBall (0 : ℂ) 2), (ξ : ℂ) = J (Z₂ c η) → G₂ c η = G ξ)
    (hG₂c : ∀ c : Bool, Continuous (G₂ c)) :
    K = range (G₂ false) ∪ range (G₂ true) ∧
    (range (G₂ false)).Nonempty ∧ (range (G₂ true)).Nonempty ∧
    IsCompact (range (G₂ false)) ∧ IsCompact (range (G₂ true)) ∧
    IsConnected (range (G₂ false)) ∧ IsConnected (range (G₂ true)) ∧
    Disjoint (range (G₂ false)) (range (G₂ true)) ∧
    IsClosedEmbedding (G₂ false) ∧ IsClosedEmbedding (G₂ true) ∧
    (∀ c : Bool, ∀ x ∈ range (G₂ c), connectedComponentIn K x = range (G₂ c)) := by
  have : CompactSpace (closedBall (0 : ℂ) 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 2)
  have : Nonempty (closedBall (0 : ℂ) 2) := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 2) :=
    isConnected_iff_connectedSpace.mp ((convex_closedBall (0 : ℂ) 2).isConnected ⟨0, mem_closedBall_self (by norm_num)⟩)
  let pt : Bool → closedBall (0 : ℂ) 2 → closedBall (0 : ℂ) 2 := fun c η =>
    ⟨J (Z₂ c η), mem_closedBall_zero_iff.2 (hball c η)⟩
  have hpt : ∀ (c : Bool) (η : closedBall (0 : ℂ) 2), G₂ c η = G (pt c η) := fun c η => hG₂ c η (pt c η) rfl
  -- G₂ c η = G₂ c' η' forces the same tag and parameter
  have hcore : ∀ (c c' : Bool) (η η' : closedBall (0 : ℂ) 2), G₂ c η = G₂ c' η' → c = c' ∧ η = η' := by
    intro c c' η η' he
    rw [hpt, hpt] at he
    have e1 := congrArg Subtype.val (hGi he)
    exact compW_inj c c' η η' (hZ₂ c c' η η' (hJi e1))
  have hKeq : K = range (G₂ false) ∪ range (G₂ true) := by
    ext p
    constructor
    · intro hp
      obtain ⟨ξ, rfl⟩ := hKsub hp
      obtain ⟨c, η, hξ⟩ := hfwd ξ hp
      have e : G₂ c η = G ξ := hG₂ c η ξ hξ
      cases c
      · exact Or.inl ⟨η, e⟩
      · exact Or.inr ⟨η, e⟩
    · rintro (⟨η, rfl⟩ | ⟨η, rfl⟩)
      · rw [hpt]; exact hbwd false η (pt false η) rfl
      · rw [hpt]; exact hbwd true η (pt true η) rfl
  have hinj : ∀ c : Bool, Function.Injective (G₂ c) := fun c η η' he => (hcore c c η η' he).2
  have hemb : ∀ c : Bool, IsClosedEmbedding (G₂ c) := fun c => (hG₂c c).isClosedEmbedding (hinj c)
  have hdisj : Disjoint (range (G₂ false)) (range (G₂ true)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨η, rfl⟩ ⟨η', he⟩
    exact absurd (hcore true false η' η he).1 (by decide)
  have hclosed : ∀ c : Bool, IsClosed (range (G₂ c)) := fun c => (isCompact_range (hG₂c c)).isClosed
  have hcomp : ∀ c c' : Bool, Disjoint (range (G₂ c)) (range (G₂ c')) → K = range (G₂ c) ∪ range (G₂ c') →
      ∀ p ∈ range (G₂ c), connectedComponentIn K p = range (G₂ c) := by
    intro c c' hd hK' p hp
    have hpK : p ∈ K := hK' ▸ Or.inl hp
    apply Subset.antisymm
    · have hpre := isPreconnected_connectedComponentIn (F := K) (x := p)
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre (range (G₂ c)) (range (G₂ c')) (hclosed c)
          (hclosed c') (hK' ▸ connectedComponentIn_subset K p)
          (by rw [Set.disjoint_iff_inter_eq_empty.1 hd, inter_empty]) with h1 | h1
      · exact h1
      · exact absurd (h1 (mem_connectedComponentIn hpK)) (Set.disjoint_left.1 hd hp)
    · exact (isConnected_range (hG₂c c)).isPreconnected.subset_connectedComponentIn hp
        (hK' ▸ subset_union_left)
  have hKeq' : K = range (G₂ true) ∪ range (G₂ false) := by rw [hKeq, union_comm]
  refine ⟨hKeq, range_nonempty _, range_nonempty _, isCompact_range (hG₂c false), isCompact_range (hG₂c true),
    isConnected_range (hG₂c false), isConnected_range (hG₂c true), hdisj, hemb false, hemb true, ?_⟩
  intro c
  cases c
  · exact hcomp false true hdisj hKeq
  · exact hcomp true false hdisj.symm hKeq'

end Poincare4D.ActualTypeIISecondPort
