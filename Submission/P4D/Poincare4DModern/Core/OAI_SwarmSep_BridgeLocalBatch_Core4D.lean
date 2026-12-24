import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Bridge Local Batch (Part 1) — Algebraic Sign-Sum Additivity, Self-Disjoint Exterior Dual Contraction,
& Balanced Localized Exterior Crossing Elimination (`OAI_SwarmSep_BridgeLocalBatch_Core4D`)

Bridges the hot compiled `.olean`s `OAI_SwarmSep_ExteriorSphere4D` (16.8M),
`OAI_SwarmSep_V2Assembly_ExteriorCaps4D` (5.9M), `OAI_SwarmSep_ExteriorTorus4D` (13M),
`OAI_SwarmSep_ExteriorCollar4D` (7.3M), and `OAI_SwarmSep_AsymBalance4D` (2.2M):

1. **Part 1 — Algebraic Sign-Sum Additivity & Single-Pair Shift**:
   - `bridge_orderedDPSet4D_sum_even`: proves `2 ∣ ∑ p ∈ hfin.toFinset, sign p`.
   - `bridge_discSelfInterSignSum_eq_add_of_equiv_sum`: exact additivity under a
     sign-preserving bijection `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ≃ orderedDPSet4D D'`.
   - `bridge_discSelfInterSignSum_eq_add_pair_of_equiv_sum`: exact `±1` shift under a
     sign-preserving bijection `(orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂) ⊕ Bool ≃ orderedDPSet4D D'`.
2. **Part 2 — Self-Disjoint Exterior Dual Contraction (`exists_v3_exterior_dual_contraction_disjSelf_ST`)**:
   Upgrades `exists_v3_exterior_dual_contraction_ST` whenever `D_self` and `D_dual` have disjoint
   cores so that `D_contr` is ALSO 100% disjoint from `range D_self_std.disc.core`, and `u_hit`
   lies strictly in the injective standardized outer collar (`1 - δ_s < ‖u_hit‖`), hence is
   guaranteed to be a simple point of `D_self_std`.
3. **Part 3 — Balanced Single-Crossing Elimination & `U_amb`-Localized Ball Tubing**:
   - `bridge_exterior_eliminate_crossing_ST`: complete balanced single-crossing elimination on top
     of `disc_tube_along_guiding_arc_into_cap_4d`, preserving `U_room`, `C_avoid`, outer collar,
     `cap_sign`, `cap_finite`, `cap_no_triple`, and exact `discSelfInterSignSum`.
   - `bridge_exterior_eliminate_crossing_inBall_ST`: `U_amb`-localized tubing inside an arbitrarily
     small embedded interior ball `closedBall y_D δ₀` via `SmoothCap4D.replaceDiscAlongSeam`,
     fixing every parameter `p` with `D.framing p ∉ U_amb` identically and keeping every modified
     value inside `U_amb \ C_avoid`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Algebraic Sign-Sum Evenness, Additivity, & Single-Pair Shift -/

section BridgeSignSumAlgebra

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The ordered double-point sign sum of any finite-DP 2D core map in a 4-manifold is even,
by the fixed-point-free sign-preserving swap involution `(u, v) ↔ (v, u)`. -/
lemma bridge_orderedDPSet4D_sum_even
    (orient : SmoothOrientation4D M) (core : Euc2 → M)
    (hfin : (orderedDPSet4D core).Finite) :
    2 ∣ ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D orient core core p.1 p.2 := by
  classical
  let S : Finset (Euc2 × Euc2) := hfin.toFinset
  let T : Finset Euc2 := S.image Prod.fst ∪ S.image Prod.snd
  let eT := Fintype.equivFin {x : Euc2 // x ∈ T}
  let rank (x : Euc2) : ℕ := if h : x ∈ T then (eT ⟨x, h⟩).1 else 0
  have hrank_inj : ∀ {x y : Euc2}, x ∈ T → y ∈ T → rank x = rank y → x = y := by
    intro x y hx hy hEq
    dsimp only [rank] at hEq
    rw [dite_eq_left hx, dite_eq_left hy] at hEq
    exact congrArg Subtype.val (eT.injective (Fin.ext hEq))
  let S₁ : Finset (Euc2 × Euc2) := S.filter (fun p => rank p.1 < rank p.2)
  let S₂ : Finset (Euc2 × Euc2) := S.filter (fun p => rank p.2 < rank p.1)
  have hDisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    omega
  have hUnion : S₁ ∪ S₂ = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hp_mem : p ∈ orderedDPSet4D core := (hfin.mem_toFinset).mp hp
      have hp1 : p.1 ∈ T := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp2 : p.2 ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hne_rk : rank p.1 ≠ rank p.2 := fun h => hp_mem.2.2.1 (hrank_inj hp1 hp2 h)
      rcases lt_or_gt_of_ne hne_rk with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hSwap_sum :
      (∑ p ∈ S₂, manifoldTransverseSign4D orient core core p.1 p.2) =
      (∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      have hm : p ∈ orderedDPSet4D core := (hfin.mem_toFinset).mp hpS
      refine Finset.mem_filter.mpr ⟨(hfin.mem_toFinset).mpr ⟨hm.2.1, hm.1, hm.2.2.1.symm, hm.2.2.2.symm⟩, hlt⟩
    · intro a _ b _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hlt⟩
      have hm : q ∈ orderedDPSet4D core := (hfin.mem_toFinset).mp hqS
      refine ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨(hfin.mem_toFinset).mpr ⟨hm.2.1, hm.1, hm.2.2.1.symm, hm.2.2.2.symm⟩, hlt⟩,
        Prod.ext rfl rfl⟩
    · intro p hp
      have hm : p ∈ orderedDPSet4D core := (hfin.mem_toFinset).mp (Finset.mem_filter.mp hp).1
      exact (manifoldTransverseSign4D_symm orient core core p.1 p.2 hm.2.2.2).symm
  refine ⟨∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2, ?_⟩
  change ∑ p ∈ S, manifoldTransverseSign4D orient core core p.1 p.2 = _
  rw [← hUnion, Finset.sum_union hDisj, hSwap_sum, two_mul]

/-- **Disjoint-Sum Additivity of `discSelfInterSignSum`**:
Under a sign-preserving bijection `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ≃ orderedDPSet4D D'`,
`discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂`. -/
theorem bridge_discSelfInterSignSum_eq_add_of_equiv_sum
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂) ≃
      orderedDPSet4D (discCoreMap4D D'))
    (hsign₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl p)).1.1 (e (Sum.inl p)).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hsign₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr p)).1.1 (e (Sum.inr p)).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ := by
  classical
  have hdef : ∀ {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
      (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
      discSelfInterSignSum orient D₀ =
        (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := by
    intro b₀ D₀ h₀
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
      dite_eq_left_of_eq_true (eq_true h₀)]
  rw [hdef D' hf', hdef D₁ hf₁, hdef D₂ hf₂]
  let A₁ : Finset (Euc2 × Euc2) :=
    hf₁.toFinset.attach.image (fun p => (e (Sum.inl ⟨p.1, (hf₁.mem_toFinset).mp p.2⟩)).1)
  let A₂ : Finset (Euc2 × Euc2) :=
    hf₂.toFinset.attach.image (fun p => (e (Sum.inr ⟨p.1, (hf₂.mem_toFinset).mp p.2⟩)).1)
  have hDisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q, _, hEq⟩
    have hSum := e.injective (Subtype.ext hEq.symm)
    cases hSum
  have hUnion : A₁ ∪ A₂ = hf'.toFinset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      A₁, A₂, hf'.mem_toFinset]
    constructor
    · rintro (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact (e (Sum.inl ⟨p, (hf₁.mem_toFinset).mp hp⟩)).2
      · exact (e (Sum.inr ⟨q, (hf₂.mem_toFinset).mp hq⟩)).2
    · intro hx
      cases hpre : e.symm ⟨x, hx⟩ with
      | inl p =>
        left
        refine ⟨p.1, (hf₁.mem_toFinset).mpr p.2, ?_⟩
        have h1 : e (Sum.inl p) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
        exact congrArg Subtype.val h1
      | inr q =>
        right
        refine ⟨q.1, (hf₂.mem_toFinset).mpr q.2, ?_⟩
        have h1 : e (Sum.inr q) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
        exact congrArg Subtype.val h1
  have hSum₁ :
      (∑ p ∈ A₁, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₁.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) := by
    symm
    refine Finset.sum_bij
      (fun a ha => (e (Sum.inl ⟨a, (hf₁.mem_toFinset).mp ha⟩)).1)
      (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have hS := e.injective (Subtype.ext h)
        cases hS
        rfl)
      (fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a, ha⟩, _, rfl⟩
        exact ⟨a, ha, rfl⟩)
      (fun a ha => (hsign₁ ⟨a, (hf₁.mem_toFinset).mp ha⟩).symm)
  have hSum₂ :
      (∑ p ∈ A₂, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₂.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) := by
    symm
    refine Finset.sum_bij
      (fun a ha => (e (Sum.inr ⟨a, (hf₂.mem_toFinset).mp ha⟩)).1)
      (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have hS := e.injective (Subtype.ext h)
        cases hS
        rfl)
      (fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a, ha⟩, _, rfl⟩
        exact ⟨a, ha, rfl⟩)
      (fun a ha => (hsign₂ ⟨a, (hf₂.mem_toFinset).mp ha⟩).symm)
  have hTotal :
      (∑ p ∈ hf'.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₁.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) +
      (∑ p ∈ hf₂.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) := by
    rw [← hUnion, Finset.sum_union hDisj, hSum₁, hSum₂]
  obtain ⟨m₁, hm₁⟩ := bridge_orderedDPSet4D_sum_even orient (discCoreMap4D D₁) hf₁
  obtain ⟨m₂, hm₂⟩ := bridge_orderedDPSet4D_sum_even orient (discCoreMap4D D₂) hf₂
  rw [hTotal, hm₁, hm₂]
  omega

/-- **Exact Single-Pair Sign-Sum Shift (`bridge_discSelfInterSignSum_eq_add_pair_of_equiv_sum`)**:
Under a sign-preserving bijection `(orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂) ⊕ Bool ≃ orderedDPSet4D D'`
where the two new ordered points (`Sum.inr false` and `Sum.inr true`) both have sign `ε : ℤ`,
`discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + ε`. -/
theorem bridge_discSelfInterSignSum_eq_add_pair_of_equiv_sum
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (ε : ℤ)
    (e : (orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕ Bool ≃
      orderedDPSet4D (discCoreMap4D D'))
    (hsign₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hsign₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2)
    (hsign_pair : ∀ b : Bool,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr b)).1.1 (e (Sum.inr b)).1.2 = ε) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + ε := by
  classical
  have hdef : ∀ {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
      (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
      discSelfInterSignSum orient D₀ =
        (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := by
    intro b₀ D₀ h₀
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
      dite_eq_left_of_eq_true (eq_true h₀)]
  rw [hdef D' hf', hdef D₁ hf₁, hdef D₂ hf₂]
  let A₁ : Finset (Euc2 × Euc2) :=
    hf₁.toFinset.attach.image (fun p => (e (Sum.inl (Sum.inl ⟨p.1, (hf₁.mem_toFinset).mp p.2⟩))).1)
  let A₂ : Finset (Euc2 × Euc2) :=
    hf₂.toFinset.attach.image (fun p => (e (Sum.inl (Sum.inr ⟨p.1, (hf₂.mem_toFinset).mp p.2⟩))).1)
  let A₃ : Finset (Euc2 × Euc2) := {(e (Sum.inr false)).1, (e (Sum.inr true)).1}
  have hDisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨q, _, hEq⟩
    have hS := e.injective (Subtype.ext hEq.symm)
    cases hS
  have hDisj12_3 : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]
    intro x hx12 hx3
    have hx3' : x = (e (Sum.inr false)).1 ∨ x = (e (Sum.inr true)).1 := by
      simpa [A₃] using hx3
    rcases Finset.mem_union.mp hx12 with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨p, _, rfl⟩
      rcases hx3' with hEq | hEq <;> (have hS := e.injective (Subtype.ext hEq); cases hS)
    · rcases Finset.mem_image.mp hx2 with ⟨q, _, rfl⟩
      rcases hx3' with hEq | hEq <;> (have hS := e.injective (Subtype.ext hEq); cases hS)
  have hUnion : (A₁ ∪ A₂) ∪ A₃ = hf'.toFinset := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_insert, Finset.mem_singleton, A₁, A₂, A₃, hf'.mem_toFinset]
    constructor
    · rintro ((⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩) | (rfl | rfl))
      · exact (e (Sum.inl (Sum.inl ⟨p, (hf₁.mem_toFinset).mp hp⟩))).2
      · exact (e (Sum.inl (Sum.inr ⟨q, (hf₂.mem_toFinset).mp hq⟩))).2
      · exact (e (Sum.inr false)).2
      · exact (e (Sum.inr true)).2
    · intro hx
      cases hpre : e.symm ⟨x, hx⟩ with
      | inl s =>
        cases s with
        | inl p =>
          left; left
          refine ⟨p.1, (hf₁.mem_toFinset).mpr p.2, ?_⟩
          have h1 : e (Sum.inl (Sum.inl p)) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
          exact congrArg Subtype.val h1
        | inr q =>
          left; right
          refine ⟨q.1, (hf₂.mem_toFinset).mpr q.2, ?_⟩
          have h1 : e (Sum.inl (Sum.inr q)) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
          exact congrArg Subtype.val h1
      | inr b =>
        right
        cases b
        · left
          have h1 : e (Sum.inr false) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
          exact (congrArg Subtype.val h1).symm
        · right
          have h1 : e (Sum.inr true) = ⟨x, hx⟩ := by rw [← hpre, e.apply_symm_apply]
          exact (congrArg Subtype.val h1).symm
  have hSum₁ :
      (∑ p ∈ A₁, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₁.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) := by
    symm
    refine Finset.sum_bij
      (fun a ha => (e (Sum.inl (Sum.inl ⟨a, (hf₁.mem_toFinset).mp ha⟩))).1)
      (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have hS := e.injective (Subtype.ext h); cases hS; rfl)
      (fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a, ha⟩, _, rfl⟩; exact ⟨a, ha, rfl⟩)
      (fun a ha => (hsign₁ ⟨a, (hf₁.mem_toFinset).mp ha⟩).symm)
  have hSum₂ :
      (∑ p ∈ A₂, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₂.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) := by
    symm
    refine Finset.sum_bij
      (fun a ha => (e (Sum.inl (Sum.inr ⟨a, (hf₂.mem_toFinset).mp ha⟩))).1)
      (fun a ha => Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      (fun a₁ ha₁ a₂ ha₂ h => by
        have hS := e.injective (Subtype.ext h); cases hS; rfl)
      (fun b hb => by
        rcases Finset.mem_image.mp hb with ⟨⟨a, ha⟩, _, rfl⟩; exact ⟨a, ha, rfl⟩)
      (fun a ha => (hsign₂ ⟨a, (hf₂.mem_toFinset).mp ha⟩).symm)
  have hne3 : (e (Sum.inr false)).1 ≠ (e (Sum.inr true)).1 := by
    intro hEq
    have hS := e.injective (Subtype.ext hEq)
    cases hS
  have hSum₃ :
      (∑ p ∈ A₃, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      2 * ε := by
    change ∑ p ∈ ({(e (Sum.inr false)).1, (e (Sum.inr true)).1} : Finset (Euc2 × Euc2)), _ = 2 * ε
    rw [Finset.sum_pair hne3, hsign_pair false, hsign_pair true, two_mul]
  have hTotal :
      (∑ p ∈ hf'.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      (∑ p ∈ hf₁.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1 p.2) +
      (∑ p ∈ hf₂.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1 p.2) +
      2 * ε := by
    rw [← hUnion, Finset.sum_union hDisj12_3, Finset.sum_union hDisj12, hSum₁, hSum₂, hSum₃]
  obtain ⟨m₁, hm₁⟩ := bridge_orderedDPSet4D_sum_even orient (discCoreMap4D D₁) hf₁
  obtain ⟨m₂, hm₂⟩ := bridge_orderedDPSet4D_sum_even orient (discCoreMap4D D₂) hf₂
  rw [hTotal, hm₁, hm₂]
  omega

end BridgeSignSumAlgebra

/-! ## Part 2 — Self-Disjoint Exterior Dual Contraction (`exists_v3_exterior_dual_contraction_disjSelf_ST`) -/

section SelfDisjointExteriorDualContraction

set_option maxHeartbeats 800000 in
/-- **Self-Disjoint V3 Exterior Linking Torus + Balanced Dual Contraction
(`exists_v3_exterior_dual_contraction_disjSelf_ST`)**:
Upgrades `exists_v3_exterior_dual_contraction_ST` whenever `D_self` and `D_dual` have disjoint
cores:
1. `D_self_std` and `D_dual_std` preserve core disjointness (`Disjoint (range D_self_std.core) (range D_dual_std.core)`),
2. `D_contr` is **100% disjoint from `range D_self_std.disc.core`**,
3. `u_hit` lies strictly in the injective standardized collar (`1 - δ_s < ‖u_hit‖`), hence is
   guaranteed to be a simple point of `D_self_std` (`∀ x, x ≠ u_hit → D_self_std.core x ≠ D_self_std.core u_hit`),
4. All double-point signs of `D_self_std` agree identically with `D_self`. -/
theorem exists_v3_exterior_dual_contraction_disjSelf_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_disj_dual : Disjoint (range D_self.disc.core) (range D_dual.disc.core))
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (U_amb : Set M) (hUamb_open : IsOpen U_amb)
    (hUamb_core : extCoreBody (G_W k) ⊆ U_amb)
    (hUamb_K : Disjoint U_amb OG.obstacleW)
    (hUamb_foreign : ∀ l, l ≠ k → Disjoint U_amb (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (hDual_open_U : D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb)
    (Z_avoid : Set M) (hZ_closed : IsClosed Z_avoid)
    (hZ_tor : Disjoint Z_avoid
      ((height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i) '' modelPuncturedTorus4D))
    (hZ_dual : Disjoint Z_avoid (range D_dual.disc.framing))
    (A_self : Set M) (hAs_closed : IsClosed A_self)
    (hAs_disj : Disjoint A_self (range (height2CapBoundary (G_W k) i).map)) :
    ∃ (D_self_std : SmoothCap4D (height2CapBoundary (G_W k) i))
      (D_dual_std : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
      (δ_s δ_d : ℝ)
      (b_merid : FramedDiskBoundary M OG.obstacleW)
      (P₂ : SmoothModelSurfaceStage4D b_merid)
      (D_merid : SmoothCap4D b_merid)
      (D_contr : SmoothCap4D b_merid),
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧ 0 < δ_d ∧ δ_d ≤ 1 / 8 ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ_s → D_self_std.disc.framing p = D_self.disc.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 1 - δ_d → D_dual_std.disc.framing p = D_dual.disc.framing p) ∧
      D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      D_dual_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_self_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l, Disjoint (D_dual_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (D_self_std.disc.framing '' {p : StandardHandle | 1 - δ_s ≤ ‖(p.1 : Euc2)‖}) A_self ∧
      Disjoint (D_dual_std.disc.framing '' {p : StandardHandle | 1 - δ_d ≤ ‖(p.1 : Euc2)‖}) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → (D_self_std.disc.core x = D_self_std.disc.core y ↔ D_self.disc.core x = D_self.disc.core y)) ∧
      (∀ x y : ClosedD2, x ≠ y → D_self_std.disc.core x = D_self_std.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_self_std.disc) x.1 y.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1) ∧
      discSelfInterSignSum P.orient D_self_std.disc = discSelfInterSignSum P.orient D_self.disc ∧
      discSelfInterSignSum P.orient D_dual_std.disc = discSelfInterSignSum P.orient D_dual.disc ∧
      P₂.toThickened.thickening ⊆ U_amb ∧
      (∀ l, Disjoint P₂.toThickened.thickening (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint P₂.toThickened.thickening Z_avoid ∧
      range D_merid.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_merid.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_merid.disc.framing) Z_avoid ∧
      Injective D_merid.disc.framing ∧
      range D_contr.disc.framing ⊆ U_amb ∧
      (∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_contr.disc.framing) Z_avoid ∧
      Disjoint (range D_contr.disc.framing) (range D_self_std.disc.core) ∧
      Disjoint (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      Disjoint P₂.toThickened.thickening (range D_self_std.disc.core) ∧
      (∃ u_hit : ClosedD2, (u_hit : Euc2) ∈ OpenD2 ∧
        (∀ x : ClosedD2, x ≠ u_hit → D_self_std.disc.core x ≠ D_self_std.disc.core u_hit) ∧
        (∀ u q : ClosedD2, D_self_std.disc.core u = D_merid.disc.core q ↔
          u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0 ∧
        |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_merid.disc) u_hit.1 0| = 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z) ∧
      discSelfInterSignSum P.orient D_contr.disc = 0 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let S := height2BranchStage (G_W k) i.1
  let h := height2CapHandle (G_W k) i
  let side := height2CapSide (G_W k) i
  let i_dual := height2CapDualIndex (G_W k) i
  have hTorSubS : S.torusMap h '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) h).trans subset_union_right
  have hBdyDual_sub_tor : range (height2CapBoundary (G_W k) i_dual).map ⊆
      S.torusMap h '' modelPuncturedTorus4D := by
    rcases i with ⟨br, a⟩
    cases a with
    | inl l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
    | inr l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
  have hDualCore_disj_bdySelf : Disjoint (range D_dual.disc.core) (range (height2CapBoundary (G_W k) i).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hbi
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hDual_body k) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        (height2CapBoundary_subset_body (G_W k) i hbi)
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k) (height2CapDualIndex_ne (G_W k) i))
        ⟨q, (D_dual.disc.agrees_boundary q).symm⟩ hbi
  -- Step 1: Standardize `D_self` avoiding `A_self ∪ range D_dual.disc.core`.
  have hDualCore_closed : IsClosed (range D_dual.disc.core) :=
    (isCompact_range D_dual.disc.core.continuous).isClosed
  obtain ⟨D_self_std, δ_s, Λ_s, hδs0, hδs8, hΛs0, hΛs1, hSeIn, hSeCol, _, hSeOpenU, hSeBody,
      hSeAv_all, hSeDisjIn, hSeInjCol, hSeDP, hSeSignEq, hSeSum⟩ :=
    exists_v3_standardized_extCollar_cap k i D_self hSelf_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hSelf_open_U (A_self ∪ range D_dual.disc.core)
      (hAs_closed.union hDualCore_closed) (hAs_disj.union_left hDualCore_disj_bdySelf)
  have hSeAv : Disjoint (D_self_std.disc.framing '' {p : StandardHandle | 1 - δ_s ≤ ‖(p.1 : Euc2)‖}) A_self :=
    hSeAv_all.mono_right subset_union_left
  have hSelfStd_disj_dualCore : Disjoint (range D_self_std.disc.core) (range D_dual.disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hdu
    by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_s
    · have hEq : D_self_std.disc.core u = D_self.disc.core u :=
        hSeIn (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
      rw [hEq] at hdu
      exact Set.disjoint_left.mp hSelf_disj_dual ⟨u, rfl⟩ hdu
    · exact Set.disjoint_left.mp hSeAv_all
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), le_of_not_ge hu, rfl⟩ (Or.inr hdu)
  have hSelfStdCore_closed : IsClosed (range D_self_std.disc.core) :=
    (isCompact_range D_self_std.disc.core.continuous).isClosed
  have hSelfStdCore_disj_bdyDual :
      Disjoint (range D_self_std.disc.core) (range (height2CapBoundary (G_W k) i_dual).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hbd
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hSeBody k) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        (height2CapBoundary_subset_body (G_W k) i_dual hbd)
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (height2CapBoundaries_pairwise (G_W k) (height2CapDualIndex_ne (G_W k) i).symm)
        ⟨q, (D_self_std.disc.agrees_boundary q).symm⟩ hbd
  -- Step 2: Standardize `D_dual` avoiding `Z_avoid ∪ range D_self_std.disc.core`, then thin off `range D_self_std.disc.core`!
  obtain ⟨D_dual_std0, δ_d0, Λ_d, hδd0_pos, hδd0_8, hΛd0, hΛd1, hDu0In, hDu0Col, _, hDu0OpenU, hDu0Body,
      hDu0Av_all, _, _, hDu0DP, hDu0SignEq, hDu0Sum⟩ :=
    exists_v3_standardized_extCollar_cap k i_dual D_dual hDual_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hDual_open_U (Z_avoid ∪ range D_self_std.disc.core)
      (hZ_closed.union hSelfStdCore_closed)
      ((hZ_tor.mono_right hBdyDual_sub_tor).union_left hSelfStdCore_disj_bdyDual)
  have hDualStd0_core_disj_self : Disjoint (range D_dual_std0.disc.core) (range D_self_std.disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hse
    by_cases hu : ‖(u : Euc2)‖ ≤ 1 - δ_d0
    · have hEq : D_dual_std0.disc.core u = D_dual.disc.core u :=
        hDu0In (u, ⟨0, mem_closedBall_self zero_le_one⟩) hu
      rw [hEq] at hse
      exact Set.disjoint_left.mp hSelfStd_disj_dualCore hse ⟨u, rfl⟩
    · exact Set.disjoint_left.mp hDu0Av_all
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), le_of_not_ge hu, rfl⟩ (Or.inr hse)
  have hDu0_thin_sub : range D_dual_std0.disc.core ∪ range (height2CapBoundary (G_W k) i_dual).map ⊆
      (range D_self_std.disc.core)ᶜ :=
    union_subset (fun _ hx hs => Set.disjoint_left.mp hDualStd0_core_disj_self hx hs)
      (fun _ hx hs => Set.disjoint_left.mp hSelfStdCore_disj_bdyDual hs hx)
  obtain ⟨D_dual_std, hDu_disj_self_compl, hDu_sub_du0, hDu_open_du0, hDu_coreMap, hDu_coreEq,
      r_th, hr_th_lt, hDu_th_col⟩ :=
    D_dual_std0.exists_thinning_into_open hSelfStdCore_closed.isOpen_compl hDu0_thin_sub
  -- Note: `D_dual_std` agrees with `D_dual_std0` for `r_th ≤ ‖p.1‖`, so pick `δ_d` with `1 - δ_d/4 ≥ max (1 - δ_d0/4) r_th`
  -- and keep `D_dual_std0` for the exterior torus? Better: use `D_dual_std` directly for `exists_exterior_torus_stage_ST`
  -- with `δ_d_eff := min δ_d0 (1 - r_th)`!
  let δ_d_eff : ℝ := min δ_d0 (1 - r_th)
  have hδde_pos : 0 < δ_d_eff := lt_min hδd0_pos (sub_pos.mpr hr_th_lt)
  have hδde_8 : δ_d_eff ≤ 1 / 8 := (min_le_left _ _).trans hδd0_8
  have hDuCol' : ∀ p : StandardHandle, 1 - δ_d_eff / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual_std.disc.framing p = S.torusMap h (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))) := by
    intro p hp
    have hge_r : r_th ≤ ‖(p.1 : Euc2)‖ := by
      have : δ_d_eff ≤ 1 - r_th := min_le_right _ _
      linarith
    have hge_d0 : 1 - δ_d0 / 4 ≤ ‖(p.1 : Euc2)‖ := by
      have : δ_d_eff ≤ δ_d0 := min_le_left _ _
      linarith
    rw [hDu_th_col p hge_r]
    have h1 := hDu0Col p hge_d0
    have hEqH : height2CapHandle (G_W k) i_dual = h := height2CapHandle_dual (G_W k) i
    have hEqS : height2CapSide (G_W k) i_dual = !side := height2CapSide_dual (G_W k) i
    change D_dual_std0.disc.framing p =
      S.torusMap (height2CapHandle (G_W k) i_dual)
        (extBasisModel4D (height2CapSide (G_W k) i_dual) (collarLinMap Λ_d (handleToEuc4 p))) at h1
    rwa [hEqH, hEqS] at h1
  have hDualStd_disj_Z : Disjoint (range D_dual_std.disc.framing) Z_avoid := by
    refine Disjoint.mono_left hDu_sub_du0 ?_
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hz
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ_d0
    · rw [hDu0In p hp] at hz
      exact Set.disjoint_left.mp hZ_dual hz ⟨p, rfl⟩
    · exact Set.disjoint_left.mp hDu0Av_all ⟨p, le_of_not_ge hp, rfl⟩ (Or.inl hz)
  have hDualStd_disj_self : Disjoint (range D_dual_std.disc.framing) (range D_self_std.disc.core) :=
    Set.disjoint_left.mpr fun _ hx hs => hDu_disj_self_compl hx hs
  have hDualStd_sign : ∀ x y : ClosedD2, x ≠ y → D_dual_std.disc.core x = D_dual_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual_std.disc) (discCoreMap4D D_dual_std.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rw [hDu_coreMap]
    rw [hDu_coreEq x, hDu_coreEq y] at hEq
    rw [hDu0SignEq P.orient x y hxy hEq]
    exact hDual_sign x y hxy ((hDu0DP x y hxy).mp hEq)
  have hDualStd_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual_std.disc.core p.1 = D_dual_std.disc.core p.2}.Finite := by
    refine hDual_fin.subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    rw [hDu_coreEq x, hDu_coreEq y] at hEq
    exact ⟨hxy, (hDu0DP x y hxy).mp hEq⟩
  have hDualStd_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual_std.disc.core x = D_dual_std.disc.core y → D_dual_std.disc.core x ≠ D_dual_std.disc.core z := by
    intro x y z hxy hxz hyz hEq hEq2
    rw [hDu_coreEq x, hDu_coreEq y] at hEq
    rw [hDu_coreEq x, hDu_coreEq z] at hEq2
    exact hDual_nt x y z hxy hxz hyz ((hDu0DP x y hxy).mp hEq) ((hDu0DP x z hxz).mp hEq2)
  -- Step 3: Open room `V_ext` around `S.torusMap h '' modelPuncturedTorus4D` ALSO avoiding `K_self_in`!
  let K_self_in : Set M := D_self.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - δ_s}
  have hKselfIn_closed : IsClosed K_self_in :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_self.disc.core.continuous).isClosed
  have hKselfIn_disj_tor : Disjoint K_self_in (S.torusMap h '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hT
    have hu' : ‖(u : Euc2)‖ ≤ 1 - δ_s := hu
    have hu_open : (u : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith [hu', hδs0])
    exact Set.disjoint_left.mp (hSelf_body k) ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩
      (sepHeight2_branch_subset_body (G_W k) i.1 (hTorSubS hT))
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  have hRest_closed : IsClosed RestBody := isClosed_rest_of_body (G_W k) i.1
  let V_ext : Set M := U_amb ∩ RestBodyᶜ ∩ Z_avoidᶜ ∩ K_self_inᶜ
  have hVext_open : IsOpen V_ext :=
    ((hUamb_open.inter hRest_closed.isOpen_compl).inter hZ_closed.isOpen_compl).inter hKselfIn_closed.isOpen_compl
  have hVext_tor : S.torusMap h '' modelPuncturedTorus4D ⊆ V_ext := fun x hx =>
    ⟨⟨⟨hUamb_core (by
        rcases i with ⟨br, _⟩
        cases br with
        | inl j => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩))
        | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩)),
      fun hr => Set.disjoint_left.mp (stage2_torus_disjoint_rest_of_body (G_W k) i.1 h) hx hr⟩,
      fun hz => Set.disjoint_left.mp hZ_tor hz hx⟩,
      fun hk => Set.disjoint_left.mp hKselfIn_disj_tor hk hx⟩
  have hVext_K : Disjoint V_ext OG.obstacleW :=
    hUamb_K.mono_left ((inter_subset_left.trans inter_subset_left).trans inter_subset_left)
  have hVext_sdiff_body : ∀ l, Disjoint (V_ext \ S.toThickened.thickening) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (bodyCarrier_subset_branch_union_rest (G_W l) i.1)
      exact disjoint_compl_left.mono_left
        (sdiff_subset.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_right)))
    · exact (hUamb_foreign l hlk).mono_left
        (sdiff_subset.trans ((inter_subset_left.trans inter_subset_left).trans inter_subset_left))
  -- Step 4: Build exterior torus stage `P₂`, embedded `D_merid0`, and `K_A` via `exists_exterior_torus_stage_ST`.
  obtain ⟨b_merid, P₂, D_merid0, K_A, ε, η, _hP2g, _hε0, _hη0, _hηε, _hεhi, _hP2img, _hP2bB,
      hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA,
      hKA_rng_sub, hKA_open_sub, hKA_disj_P2, hHit0, hKA_sign, hKA_fin, hKA_nt⟩ :=
    exists_exterior_torus_stage_ST S h side D_self_std D_dual_std
      hδs0 hδs8 hΛs0 hΛs1 hδde_pos hδde_8 hΛd0 hΛd1
      hSeCol hDuCol'
      ((hSeBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      (((hDu0Body k).mono_left hDu_open_du0).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      V_ext hVext_open hVext_tor hVext_K
  have hKA_open_body : ∀ l, Disjoint (K_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (hDu0Body l).mono_left (hKA_open_sub.trans hDu_open_du0)
  have hKA_bdy_sub_P2 : range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆ P₂.toThickened.thickening :=
    P₂.toThickened.basisA_subset ⟨0, P₂.genus_pos⟩
  have hKA_full_body : ∀ l, Disjoint (range K_A.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    ((hKA_open_body l).union_left ((hVext_sdiff_body l).mono_left (hKA_bdy_sub_P2.trans hP2_sub))).mono_left
      (sepCap_range_subset_open_union_boundary K_A)
  have hKA_full_U : range K_A.disc.framing ⊆ U_amb :=
    (sepCap_range_subset_open_union_boundary K_A).trans
      (union_subset (hKA_open_sub.trans (hDu_open_du0.trans hDu0OpenU))
        (hKA_bdy_sub_P2.trans (hP2_sub.trans (sdiff_subset.trans
          ((inter_subset_left.trans inter_subset_left).trans inter_subset_left)))))
  have hKA_full_Z : Disjoint (range K_A.disc.framing) Z_avoid :=
    hDualStd_disj_Z.mono_left hKA_rng_sub
  have hKA_full_self : Disjoint (range K_A.disc.framing) (range D_self_std.disc.core) :=
    hDualStd_disj_self.mono_left hKA_rng_sub
  -- Step 5: Thin `K_A` off `range D_merid0.disc.core` (and it already avoids `range D_self_std.disc.core`!).
  have hM0_core_closed : IsClosed (range D_merid0.disc.core) :=
    (isCompact_range D_merid0.disc.core.continuous).isClosed
  have hP2_tor_disj_M0core : Disjoint (P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D)
      (range D_merid0.disc.core) := by
    rw [Set.disjoint_left]
    rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · have hMemP2 : D_merid0.disc.core u ∈ P₂.toThickened.thickening := by
        rw [P₂.thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hxT⟩)
      exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hMemP2
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩) hxT
        ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
  have hKA_coreBdy_sub : range K_A.disc.core ∪ range (P₂.toThickened.basisA ⟨0, P₂.genus_pos⟩).map ⊆
      (range D_merid0.disc.core)ᶜ := by
    refine union_subset (fun x hx hM => Set.disjoint_left.mp hM0_disj_KA hM hx) ?_
    exact fun x hx hM => Set.disjoint_left.mp hP2_tor_disj_M0core
      ((P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hx).1) hM
  obtain ⟨K_A', hKA'_M0, hKA'_rng, hKA'_open, hKA'_coreMap, hKA'_coreEq, _⟩ :=
    K_A.exists_thinning_into_open hM0_core_closed.isOpen_compl hKA_coreBdy_sub
  -- Step 6: Balanced asymmetric contraction of `P₂` in `V_P2` ALSO avoiding `range D_self_std.disc.core`!
  have hS_closed : IsClosed S.toThickened.thickening := S.toThickened.isCompact_thickening.isClosed
  let V_P2 : Set M := (V_ext ∩ S.toThickened.thickeningᶜ) ∩ (range D_merid0.disc.core)ᶜ ∩ (range D_self_std.disc.core)ᶜ
  have hVP2_open : IsOpen V_P2 :=
    ((hVext_open.inter hS_closed.isOpen_compl).inter hM0_core_closed.isOpen_compl).inter
      hSelfStdCore_closed.isOpen_compl
  have hVP2_tor : ∀ j : Fin P₂.toThickened.genus, P₂.torusMap j '' modelPuncturedTorus4D ⊆ V_P2 := by
    intro j x hx
    have hj0 : j = ⟨0, P₂.genus_pos⟩ := Fin.ext (by omega)
    subst hj0
    have hMemP2 : x ∈ P₂.toThickened.thickening := by
      rw [P₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hx⟩)
    exact ⟨⟨hP2_sub hMemP2, fun hM => Set.disjoint_left.mp hP2_tor_disj_M0core hx hM⟩,
      fun hs => Set.disjoint_left.mp hP2_disj_self hMemP2 hs⟩
  have hVP2_K : Disjoint V_P2 OG.obstacleW :=
    hVext_K.mono_left (((inter_subset_left.trans inter_subset_left).trans inter_subset_left))
  let CA_fam : ∀ j : Fin P₂.toThickened.genus, SmoothCap4D (P₂.toThickened.basisA j) := fun j =>
    (show (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j from Fin.ext (by omega)) ▸ K_A'
  have hCA_eq : ∀ j : Fin P₂.toThickened.genus,
      range (CA_fam j).disc.framing = range K_A'.disc.framing ∧
      (CA_fam j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        K_A'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, (CA_fam j).disc.core u = K_A'.disc.core u) ∧
      discCoreMap4D (CA_fam j).disc = discCoreMap4D K_A'.disc := by
    intro j
    have hj0 : (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j := Fin.ext (by omega)
    subst hj0
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  obtain ⟨D_contr, r_col, hr_col, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩ :=
    asymmetricContractSurfaceStageA_balanced P.orient P₂ CA_fam
      (fun j => by rw [(hCA_eq j).2.1]; exact hKA_disj_P2.mono_left hKA'_open)
      (fun j₁ j₂ hne => absurd (Fin.ext (by omega)) hne)
      (fun j x y hxy hEq => by
        rw [(hCA_eq j).2.2.2, hKA'_coreMap]
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact hKA_sign P.orient x y hxy hEq hDualStd_sign)
      (fun j => by
        have hF : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ K_A.disc.core p.1 = K_A.disc.core p.2}.Finite :=
          hKA_fin hDualStd_fin
        refine hF.subset ?_
        rintro ⟨x, y⟩ ⟨hxy, hEq⟩
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact ⟨hxy, hEq⟩)
      (fun j x y z hxy hxz hyz hEq hEq2 => by
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 z, hKA'_coreEq x, hKA'_coreEq z] at hEq2
        exact hKA_nt hDualStd_nt x y z hxy hxz hyz hEq hEq2)
      V_P2 hVP2_open hVP2_tor hVP2_K
  have hContr_U : range D_contr.disc.framing ⊆ U_amb :=
    hContr_rng.trans (union_subset
      (union_subset (hP2_sub.trans (sdiff_subset.trans
          ((inter_subset_left.trans inter_subset_left).trans inter_subset_left)))
        (iUnion_subset fun j => by rw [(hCA_eq j).1]; exact hKA'_rng.trans hKA_full_U))
      ((inter_subset_left.trans inter_subset_left).trans
        (inter_subset_left.trans ((inter_subset_left.trans inter_subset_left).trans inter_subset_left))))
  have hContr_body : ∀ l, Disjoint (range D_contr.disc.framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (Disjoint.union_left
      (Disjoint.union_left ((hVext_sdiff_body l).mono_left hP2_sub)
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact (hKA_full_body l).mono_left hKA'_rng))
      ((hVext_sdiff_body l).mono_left (inter_subset_left.trans inter_subset_left))).mono_left hContr_rng
  have hContr_Z : Disjoint (range D_contr.disc.framing) Z_avoid :=
    (Disjoint.union_left
      (Disjoint.union_left
        (disjoint_compl_left.mono_left (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_right))))
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact hKA_full_Z.mono_left hKA'_rng))
      (disjoint_compl_left.mono_left
        (((inter_subset_left.trans inter_subset_left).trans inter_subset_left).trans
          (inter_subset_left.trans inter_subset_right)))).mono_left hContr_rng
  have hContr_self : Disjoint (range D_contr.disc.framing) (range D_self_std.disc.core) :=
    (Disjoint.union_left
      (Disjoint.union_left hP2_disj_self
        (disjoint_iUnion_left.mpr fun j => by rw [(hCA_eq j).1]; exact hKA_full_self.mono_left hKA'_rng))
      (disjoint_compl_left.mono_left inter_subset_right)).mono_left hContr_rng
  -- Step 7: Thin `D_merid0` via `thinNormal` off `D_contr`'s compact interior `{‖p.1‖ ≤ max (1/2) r_col}`.
  let r_cut : ℝ := max (1 / 2) r_col
  have hr_cut_lt : r_cut < 1 := max_lt (by norm_num) hr_col
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_closed : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_sub_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hr_cut_lt), rfl⟩
  have hContrOpen_disj_M0core : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range D_merid0.disc.core) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left hContr_open
    · rw [Set.disjoint_left]
      rintro x ⟨hxP2, hxNb⟩ ⟨u, rfl⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hxP2
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt fun hlt => hu (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hxNb ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
    · exact disjoint_iUnion_left.mpr fun j => by
        rw [(hCA_eq j).2.1]
        exact disjoint_compl_left.mono_left ((image_subset_range _ _).trans hKA'_M0)
    · exact disjoint_compl_left.mono_left (inter_subset_left.trans inter_subset_right)
  have hBdy_sub_pre : {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1} ⊆ D_merid0.disc.framing ⁻¹' K_cinᶜ := by
    intro p hp
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    change D_merid0.disc.framing p ∉ K_cin
    rw [D_merid0.disc.agrees_boundary q]
    exact fun hK => Set.disjoint_left.mp D_contr.open_disj_bdy (hKcin_sub_open hK) ⟨q, rfl⟩
  let S_att_H : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att_H :=
    (isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const).isCompact
  have hPre_open : IsOpen (D_merid0.disc.framing ⁻¹' K_cinᶜ) :=
    hKcin_closed.isOpen_compl.preimage D_merid0.disc.framing.continuous
  obtain ⟨η_b, hηb_pos, hηb_sub⟩ := hSatt_cpt.exists_thickening_subset_open hPre_open hBdy_sub_pre
  let R_m : ℝ := max (1 / 2) (1 - η_b / 2)
  have hRm0 : 0 < R_m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRm1 : R_m < 1 := max_lt (by norm_num) (by linarith)
  have hCol_avoid : ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → D_merid0.disc.framing p ∉ K_cin := by
    intro p hp
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith [hRm0]
    let u₁ : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu₁ : ‖u₁‖ = 1 := by
      dsimp only [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, p.2)
    have hdist : dist p q < η_b := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, dist_eq_norm]
      have hsub : (p.1 : Euc2) - u₁ = (‖(p.1 : Euc2)‖ - 1) • u₁ := by
        dsimp only [u₁]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, hu₁, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have : 1 - η_b / 2 ≤ R_m := le_max_right _ _
      linarith
    exact hηb_sub (Metric.mem_thickening_iff.mpr ⟨q, hu₁, hdist⟩)
  let L_m : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R_m ×ˢ {(0 : Euc2)})
  have hLm_cpt : IsCompact L_m :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLm_sub : L_m ⊆ D_merid0.disc.extMap ⁻¹' K_cinᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    have hnorm : ‖u‖ ≤ R_m := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hnorm.trans hRm1.le)⟩
    change D_merid0.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ K_cin
    rw [D_merid0.disc.extMap_eq]
    exact fun hK => Set.disjoint_left.mp hContrOpen_disj_M0core (hKcin_sub_open hK) ⟨a, rfl⟩
  obtain ⟨η_m, hηm_pos, hηm_sub⟩ := hLm_cpt.exists_thickening_subset_open
    (hKcin_closed.isOpen_compl.preimage D_merid0.disc.contMDiff_extMap.continuous) hLm_sub
  let ρ_m : ℝ := min 1 (η_m / 2)
  have hρm0 : 0 < ρ_m := lt_min zero_lt_one (by positivity)
  have hρm1 : ρ_m ≤ 1 := min_le_left _ _
  let D_merid : SmoothCap4D b_merid := D_merid0.thinNormal hρm0 hρm1 hRm0 hRm1
  have hM_rng : range D_merid.disc.framing ⊆ range D_merid0.disc.framing :=
    D_merid0.thinNormal_range_subset hρm0 hρm1 hRm0 hRm1
  have hM_open : D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_merid0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    D_merid0.thinNormal_open_subset hρm0 hρm1 hRm0 hRm1
  have hM_coreEq : ∀ u : ClosedD2, D_merid.disc.core u = D_merid0.disc.core u :=
    D_merid0.thinNormal_core_eq hρm0 hρm1 hRm0 hRm1
  have hM_coreMap : discCoreMap4D D_merid.disc = discCoreMap4D D_merid0.disc := by
    funext u
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  have hM_inj : Injective D_merid.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D_merid.disc.extMap (handleToEuc4 p₁) = D_merid.disc.extMap (handleToEuc4 p₂) := by
      rw [D_merid.disc.extMap_eq, D_merid.disc.extMap_eq, hEq]
    change D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₁)) =
      D_merid0.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₂)) at h1
    let mkH : StandardHandle → StandardHandle := fun p =>
      let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      (p.1, ⟨s • p.2.1, by
        have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ_m R_m (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
      simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, D_merid0.disc.extMap_eq, D_merid0.disc.extMap_eq] at h1
    have hmkEq := hM0_inj h1
    have hT := (hmk p₁).trans ((congrArg handleToEuc4 hmkEq).trans (hmk p₂).symm)
    have hinv := congrArg (thinNormalInv4D ρ_m R_m) hT
    rw [thinNormalMap4D_leftInv hρm0 hρm1, thinNormalMap4D_leftInv hρm0 hρm1] at hinv
    exact isEmbedding_handleToEuc4.injective hinv
  have hM_disj_Kcin : Disjoint (range D_merid.disc.framing) K_cin := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hK
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
    · rw [D_merid0.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm1 p hpr] at hK
      have hth : scaleV4D ρ_m (handleToEuc4 p) ∈ Metric.thickening η_m L_m := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]
        unfold scaleV4D handleToEuc4
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_m • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0] at hle
        have hρle : ρ_m ≤ η_m / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact hηm_sub hth hK
    · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      exact hCol_avoid q (le_of_not_ge hpr) hK
  have hM_open_disj_Contr_open : Disjoint
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]
    rintro x hxM ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
    · exact Set.disjoint_left.mp hM_disj_Kcin (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
    · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
      have hEqP2 : D_contr.disc.framing p = P₂.baseMap (handleToEuc4 p) :=
        hContr_col p ((le_max_right _ _).trans hp_gt.le)
      have hp_punc : p ∈ puncturedDiscBase P₂.toThickened.genus P₂.genus_pos := by
        intro j
        by_contra hlt
        have hlt14 := punctureBall_norm_lt_quarter P₂.genus_pos j (le_of_not_ge hlt)
        have hge12 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := (le_max_left _ _).trans hp_gt.le
        linarith
      have hMemP2 : D_contr.disc.framing p ∈ P₂.toThickened.thickening := by
        rw [hEqP2, P₂.thickening_eq]
        exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hM0_disj_P2 (hM_open hxM) hMemP2
  obtain ⟨u_hit, hu_open, hu_iff, hu_tr, hu_sign⟩ := hHit0
  -- Prove `u_hit` lies strictly in `{1 - δ_s < ‖u‖}` and hence is a simple point of `D_self_std`!
  have hu_gt_col : 1 - δ_s < ‖(u_hit : Euc2)‖ := by
    by_contra hle
    push Not at hle
    have hEq0 : D_self_std.disc.core u_hit = D_merid0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ :=
      (hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩
    have hInK : D_merid0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ K_self_in := by
      rw [← hEq0]
      exact ⟨u_hit, hle, (hSeIn (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hle).symm⟩
    have hInV : D_merid0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ V_ext :=
      (hM0_sub (D_merid0.disc.range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, rfl⟩)).1
    exact hInV.2 hInK
  have hu_simple : ∀ x : ClosedD2, x ≠ u_hit → D_self_std.disc.core x ≠ D_self_std.disc.core u_hit := by
    intro x hxne hEq
    by_cases hx : 1 - δ_s ≤ ‖(x : Euc2)‖
    · let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      let pu : StandardHandle := (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEq_fr : D_self_std.disc.framing px = D_self_std.disc.framing pu := hEq
      have hpx_mem : px ∈ {p : StandardHandle | 1 - δ_s ≤ ‖(p.1 : Euc2)‖} := hx
      have hpu_mem : pu ∈ {p : StandardHandle | 1 - δ_s ≤ ‖(p.1 : Euc2)‖} := hu_gt_col.le
      have hpair : px = pu := hSeInjCol hpx_mem hpu_mem hEq_fr
      exact hxne (Prod.mk.inj hpair).1
    · push Not at hx
      have hxEq : D_self_std.disc.core x = D_self.disc.core x :=
        hSeIn (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx.le
      rw [hxEq] at hEq
      exact Set.disjoint_left.mp hSeDisjIn
        ⟨(u_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hu_gt_col.le, hEq.symm⟩
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx, rfl⟩
  have hDu0Av_Z : Disjoint (D_dual_std0.disc.framing '' {p : StandardHandle | 1 - δ_d0 ≤ ‖(p.1 : Euc2)‖}) Z_avoid :=
    hDu0Av_all.mono_right subset_union_left
  have hDu0_sum_eq : discSelfInterSignSum P.orient D_dual_std0.disc = discSelfInterSignSum P.orient D_dual.disc :=
    hDu0Sum P.orient
  refine ⟨D_self_std, D_dual_std0, δ_s, δ_d0, b_merid, P₂, D_merid, D_contr,
    hδs0, hδs8, hδd0_pos, hδd0_8, hSeIn, hDu0In, hSeOpenU, hDu0OpenU, hSeBody, hDu0Body,
    hSeAv, hDu0Av_Z, hSeDP, hSeSignEq P.orient, hSeSum P.orient, hDu0_sum_eq,
    hP2_sub.trans (sdiff_subset.trans ((inter_subset_left.trans inter_subset_left).trans inter_subset_left)),
    fun l => (hVext_sdiff_body l).mono_left hP2_sub,
    disjoint_compl_left.mono_left (hP2_sub.trans (sdiff_subset.trans (inter_subset_left.trans inter_subset_right))),
    hM_rng.trans (hM0_sub.trans (sdiff_subset.trans
      ((inter_subset_left.trans inter_subset_left).trans inter_subset_left))),
    fun l => (hVext_sdiff_body l).mono_left (hM_rng.trans hM0_sub),
    disjoint_compl_left.mono_left (hM_rng.trans (hM0_sub.trans (sdiff_subset.trans
      (inter_subset_left.trans inter_subset_right)))),
    hM_inj, hContr_U, hContr_body, hContr_Z, hContr_self, hM_open_disj_Contr_open, hP2_disj_self,
    ⟨u_hit, hu_open, hu_simple,
      fun u q => (Iff.of_eq (congrArg (D_self_std.disc.core u = ·) (hM_coreEq q))).trans (hu_iff u q),
      by
        have hEqTr : IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc)
            (discCoreMap4D D_merid.disc) u_hit.1 0 =
            IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0 :=
          congrArg (fun f => IsManifoldTransverseAt 4 (discCoreMap4D D_self_std.disc) f u_hit.1 0)
            hM_coreMap
        exact hEqTr.mpr hu_tr,
      by
        have hEqSign : |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
            (discCoreMap4D D_merid.disc) u_hit.1 0| =
            |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc)
              (discCoreMap4D D_merid0.disc) u_hit.1 0| :=
          congrArg (fun f => |manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) f u_hit.1 0|)
            hM_coreMap
        exact hEqSign.trans (hu_sign P.orient)⟩,
    hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩

end SelfDisjointExteriorDualContraction

/-! ## Part 3 — Balanced Single-Crossing Elimination & `U_amb`-Localized Ball Tubing -/

section BridgeExteriorTubing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma bridge_cap_dp_in_openD2
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {x y : ClosedD2} (hne : x ≠ y) (heq : D.disc.core x = D.disc.core y) :
    (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → (a : Euc2) ∈ OpenD2 from
    ⟨h x y hne heq, h y x hne.symm heq.symm⟩
  intro a c hne' heq'
  rw [mem_ball_zero_iff]
  by_contra hge
  have ha : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
  have hh : D.zeroSheetPush a.1 = D.zeroSheetPush c.1 :=
    (D.zeroSheetPush_eq_core a).trans (heq'.trans (D.zeroSheetPush_eq_core c).symm)
  exact hne' (Subtype.ext (D.zeroSheetPush_boundary_unique ha c.2 hh).symm)

lemma bridge_core_eq_discCoreMap4D
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

set_option maxHeartbeats 1600000 in
/-- **Balanced Exterior Single-Crossing Elimination (`bridge_exterior_eliminate_crossing_ST`)**:
Upgrades `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d` into a complete
balanced `SmoothCap4D b_D` surgery theorem preserving:
1. Open room confinement `D_out.disc.framing '' {p | p.1 ∈ OpenD2} ⊆ U_room` and compact
   obstacle avoidance `C_avoid`,
2. Exact outer collar agreement (`R_col ≤ ‖p.1‖ → D_out.framing p = D.framing p`) and exact core
   agreement outside `ball y_D ρ₀`,
3. Self-transversality (`cap_sign`), finiteness (`cap_finite`), triple-freeness (`cap_no_triple`),
   and **exact algebraic balance preservation** `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc`,
4. Elimination of the crossing `(y_D, x_start)` with `F`. -/
theorem bridge_exterior_eliminate_crossing_ST
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hD_yD_simple : ∀ x : ClosedD2, (x : Euc2) ≠ y_D →
      D.disc.core x ≠ D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩)
    (hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0)
    (hM_only_all : ∀ w u : ClosedD2, D_merid.disc.core w = F.core u → (w : Euc2) = 0)
    (hM_col_avoid_arc : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D F '' (OpenD2 \ Z)))
    (hM_col_avoid_F : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range F.core))
    (hC_avoid_arc : Disjoint (range D_contr.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hBdy_avoid_arc : Disjoint (range b_merid.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    (hVseam_avoid_F : Disjoint V_seam (range F.core))
    (hD_disj_contr : Disjoint (range D.disc.core) (range D_contr.disc.core))
    (hD_disj_merid : Disjoint (range D.disc.core) (range D_merid.disc.framing))
    (hD_disj_Vseam : Disjoint (range D.disc.core) V_seam)
    (hbD_disj_contr : Disjoint (range b_D.map) (range D_contr.disc.framing))
    (hbD_disj_merid : Disjoint (range b_D.map) (range D_merid.disc.framing))
    (hbD_disj_Vseam : Disjoint (range b_D.map) V_seam)
    (hbD_disj_arc : Disjoint (range b_D.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room)
    (hD_open_U : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    (hVseam_U : V_seam ⊆ U_room)
    (hFarc_U : discCoreMap4D F '' (OpenD2 \ Z) ⊆ U_room) :
    ∃ (D_out : SmoothCap4D b_D) (ρ₀ : ℝ),
      0 < ρ₀ ∧ Metric.closedBall y_D ρ₀ ⊆ OpenD2 ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          (U_room \ C_avoid) ∧
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < ρ₀ →
        D_out.disc.core x ∈ (U_room \ C_avoid) ∪ range D_contr.disc.core ∪ range D_merid.disc.framing) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc ∧
      (∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
        D_out.disc.core x ∉ range D_contr.disc.core →
        D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let C_room : Set M := range F.framing \ U_room
  have hCroom_cpt : IsCompact C_room := (isCompact_range F.framing.continuous).diff hU_open
  have hCroom_disj_arc : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_room :=
    Set.disjoint_left.mpr fun _ hx hcr => hcr.2 (hFarc_U hx)
  have hBdy_disj_Croom : Disjoint (range b_merid.map) C_room :=
    Set.disjoint_left.mpr fun _ hb hcr => hcr.2 (hVseam_U (hVseam_bdy hb))
  have hbD_cpt : IsCompact (range b_D.map) := isCompact_range b_D.isEmbedding.continuous
  let C_ext : Set M := C_avoid ∪ C_room ∪ range b_D.map
  have hCext_cpt : IsCompact C_ext := (hC_cpt.union hCroom_cpt).union hbD_cpt
  have hCext_disj_arc : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_ext :=
    (hC_disj.union_right hCroom_disj_arc).union_right hbD_disj_arc.symm
  have hBdy_disj_Cext : Disjoint (range b_merid.map) C_ext :=
    (hBdy_avoid_C.union_right hBdy_disj_Croom).union_right
      (hbD_disj_Vseam.symm.mono_left hVseam_bdy)
  -- Pick `ρ_cap > 0` separating `y_D` from all double points of `D`!
  let S_dpD : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  have hSdpD_fin : S_dpD.Finite := hD_fin.image _
  have hyD_not_dp : y_D ∉ S_dpD := by
    rintro ⟨⟨a, c⟩, ⟨hne, hEq⟩, rfl⟩
    exact hD_yD_simple c (fun hc => hne (Subtype.ext hc.symm)) hEq.symm
  have hSdpD_closed : IsClosed S_dpD := hSdpD_fin.isClosed
  obtain ⟨r_dp, hr_dp_pos, hr_dp_sub⟩ :=
    Metric.isOpen_iff.mp hSdpD_closed.isOpen_compl y_D hyD_not_dp
  let ρ_cap : ℝ := min (1 / 4) (r_dp / 2)
  have hρcap_pos : 0 < ρ_cap := lt_min (by norm_num) (half_pos hr_dp_pos)
  obtain ⟨D', flip_b, D_cz, F_cap, ρ₀, δ_s, r_in, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hball_open, hδs_pos, hδs_le, hr_in_pos, hr_in_lt, hr_out_le,
      hKarc_cpt, hKarc_sub, _, _, hUtube_sub, hPipe_disj_Cext,
      hVs0_open, hVs0_sub_Vseam, _, hVs0_disj_Cext, hUtube_disj_Vs0,
      _, hDcz_rng, hDcz_core_rng, hDcz_dp, hDcz_fin, hDcz_nt, hDcz_bal,
      hD'_bij, hD'_out_core, hD'_out_ev, _,
      hD'_cz_core, hD'_cz_ev, hD'_vs0, hD'_mcol, hD'_mcore, _,
      hD'_mid_inj, hD'_cz_disj_mid, hD'_tube_inj, hD'_tube_in,
      hD'_tube_disj_out, hD'_tube_disj_in, hD'_tube_disj_F,
      hD'_rng, hD'_int, hR_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient F hF_bij D D_merid hM_inj D_contr
      hC_disj_M hC_transv hC_fin hC_nt hC_bal
      hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D
      hDF_eq hDF_transv hMF_eq hMF_transv
      hF_arc_inj hF_no_self hD_avoid_arc hM_only hM_col_avoid_arc hC_avoid_arc
      V_seam hVseam_open hVseam_bdy hVseam_K hBdy_avoid_arc
      hCext_cpt hCext_disj_arc hBdy_disj_Cext
      (show (0 : ℝ) < 1 by norm_num) hρcap_pos
  have hUtube_sub_F : U_tube ⊆ range F.framing := by
    intro y hy
    rcases hUtube_sub hy with ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩
    have hxD : x ∈ ClosedD2 := ball_subset_closedBall (hKarc_sub hx).1
    have hwD : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans (hr_out_le.trans (min_le_left _ _)))
    exact ⟨(⟨x, hxD⟩, ⟨w, hwD⟩), (F.extMap_eq _).symm⟩
  have hUtube_U_C : U_tube ⊆ U_room \ C_avoid := by
    intro y hy
    have hnot : y ∉ C_ext := Set.disjoint_left.mp hPipe_disj_Cext (hUtube_sub hy)
    refine ⟨?_, fun hc => hnot (Or.inl (Or.inl hc))⟩
    by_contra hnotU
    exact hnot (Or.inl (Or.inr ⟨hUtube_sub_F hy, hnotU⟩))
  have hVs0_U_C : V_s0 ⊆ U_room \ C_avoid := fun y hy =>
    ⟨hVseam_U (hVs0_sub_Vseam hy), fun hc => Set.disjoint_left.mp hVs0_disj_Cext hy (Or.inl (Or.inl hc))⟩
  have hD'_open_disj_bD : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_D.map) := by
    refine (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_left D.open_disj_bdy ?_) ?_) ?_) ?_).mono_left hD'_int
    · exact Set.disjoint_left.mpr fun _ hy hb =>
        Set.disjoint_left.mp hPipe_disj_Cext (hUtube_sub hy) (Or.inr hb)
    · exact hbD_disj_contr.symm
    · exact hbD_disj_merid.symm
    · exact hbD_disj_Vseam.symm.mono_left hVs0_sub_Vseam
  let D_out : SmoothCap4D b_D := ⟨D', hD'_bij, hD'_open_disj_bD⟩
  have hDout_open_U : D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room :=
    hD'_int.trans (union_subset (union_subset (union_subset (union_subset hD_open_U
      (hUtube_U_C.trans sdiff_subset)) hContr_U) hMerid_U) (hVs0_U_C.trans sdiff_subset))
  have hDout_rng : range D_out.disc.framing ⊆
      range D.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪ (U_room \ C_avoid) :=
    hD'_rng.trans (union_subset (union_subset (union_subset (union_subset
      (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (hUtube_U_C.trans subset_union_right))
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (subset_union_right.trans subset_union_left))
      (hVs0_U_C.trans subset_union_right))
  -- Inner-zone core containment & separation from outer zone:
  have hcz_rad_lt : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have hρ2 : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    nlinarith only [hδs_le, hρ2]
  have hcz_rad_lt_half : (1 / 2 : ℝ) * ρ₀ ^ 2 < (5 / 8 : ℝ) * ρ₀ ^ 2 := by
    have hρ2 : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  have h58_lt_half : (5 / 8 : ℝ) * ρ₀ ^ 2 < 1 / 2 * ρ₀ := by
    have hρ4 : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
    nlinarith only [hρ₀_pos, hρ4]
  have hD'_in_disj_out : ∀ x₁ x₂ : ClosedD2, ‖(x₁ : Euc2) - y_D‖ < 1 / 2 * ρ₀ →
      ρ₀ ≤ ‖(x₂ : Euc2) - y_D‖ → D'.core x₁ ≠ D'.core x₂ := by
    intro x₁ x₂ hx₁ hx₂ hEq
    rw [hD'_out_core x₂ hx₂] at hEq
    have hx2_inD : D'.core x₁ ∈ range D.disc.core := ⟨x₂, hEq.symm⟩
    by_cases h1 : ‖(x₁ : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · rw [hD'_cz_core x₁ h1] at hx2_inD
      set w : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x₁ : Euc2) - y_D))
      have hw_norm : ‖w‖ ≤ 1 - δ_s := by
        dsimp only [w]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
          abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
        have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ = (1 / 2 * ρ₀ ^ 2)⁻¹ := by field_simp [hρ₀_pos.ne']
        rw [← mul_assoc, hmul, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        exact h1
      have hw_mem : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
      have hInC : discCoreMap4D D_cz.disc w ∈ range D_contr.disc.core := by
        rw [← hDcz_core_rng]
        exact ⟨⟨w, hw_mem⟩, bridge_core_eq_discCoreMap4D D_cz.disc ⟨w, hw_mem⟩⟩
      exact Set.disjoint_left.mp hD_disj_contr hx2_inD hInC
    · push Not at h1
      by_cases h2 : ‖(x₁ : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · exact Set.disjoint_left.mp hD_disj_Vseam hx2_inD (hVs0_sub_Vseam (hD'_vs0 x₁ h1.le h2))
      · push Not at h2
        by_cases h3 : ‖(x₁ : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · exact Set.disjoint_left.mp hD_disj_merid hx2_inD
            ((image_subset_range _ _) (hD'_mcol x₁ h2.le h3))
        · push Not at h3
          rw [hD'_mcore x₁ h3.le hx₁] at hx2_inD
          set u : Euc2 := (ρ₀ / 2)⁻¹ • ((x₁ : Euc2) - y_D)
          have hu_pos : 0 < ‖u‖ := by
            dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos)]
            have : (0 : ℝ) < ‖(x₁ : Euc2) - y_D‖ := lt_trans (by positivity) h3
            positivity
          have hu_ge : (5 / 4 : ℝ) * ρ₀ ≤ ‖u‖ := by
            dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos),
              inv_mul_eq_div, le_div_iff₀ (half_pos hρ₀_pos)]
            linarith only [h3]
          set q : Euc2 := flipEuc2 flip_b (ρ₀ • circleInv2D u)
          have hq_le1 : ‖q‖ ≤ 1 := by
            dsimp only [q]
            rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
              circleInv2D_norm (norm_ne_zero_iff.mp hu_pos.ne'), ← div_eq_mul_inv, div_le_one hu_pos]
            linarith only [hu_ge, hρ₀_pos]
          have hInM : discCoreMap4D D_merid.disc q ∈ range D_merid.disc.framing :=
            D_merid.disc.range_core_subset ⟨⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩,
              bridge_core_eq_discCoreMap4D D_merid.disc ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩⟩
          exact Set.disjoint_left.mp hD_disj_merid hx2_inD hInM
  have hD'_in_core_sub : ∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < ρ₀ →
      D'.core x ∈ (U_room \ C_avoid) ∪ range D_contr.disc.core ∪ range D_merid.disc.framing := by
    intro x hx
    by_cases ht : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖
    · exact Or.inl (Or.inl (hUtube_U_C (hD'_tube_in x ht hx)))
    · push Not at ht
      by_cases h1 : ‖(x : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
      · rw [hD'_cz_core x h1]
        set w : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D))
        have hw_norm : ‖w‖ ≤ 1 - δ_s := by
          dsimp only [w]
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
            abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
          have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ = (1 / 2 * ρ₀ ^ 2)⁻¹ := by field_simp [hρ₀_pos.ne']
          rw [← mul_assoc, hmul, inv_mul_eq_div, div_le_iff₀ (by positivity)]
          exact h1
        refine Or.inl (Or.inr ?_)
        rw [← hDcz_core_rng]
        exact ⟨⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          bridge_core_eq_discCoreMap4D D_cz.disc ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩⟩
      · push Not at h1
        by_cases h2 : ‖(x : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
        · exact Or.inl (Or.inl (hVs0_U_C (hD'_vs0 x h1.le h2)))
        · push Not at h2
          by_cases h3 : ‖(x : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
          · exact Or.inr ((image_subset_range _ _) (hD'_mcol x h2.le h3))
          · push Not at h3
            rw [hD'_mcore x h3.le ht]
            set u : Euc2 := (ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D)
            have hu_pos : 0 < ‖u‖ := by
              dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos)]
              have : (0 : ℝ) < ‖(x : Euc2) - y_D‖ := lt_trans (by positivity) h3
              positivity
            have hu_ge : (5 / 4 : ℝ) * ρ₀ ≤ ‖u‖ := by
              dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos),
                inv_mul_eq_div, le_div_iff₀ (half_pos hρ₀_pos)]
              linarith only [h3]
            set q : Euc2 := flipEuc2 flip_b (ρ₀ • circleInv2D u)
            have hq_le1 : ‖q‖ ≤ 1 := by
              dsimp only [q]
              rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                circleInv2D_norm (norm_ne_zero_iff.mp hu_pos.ne'), ← div_eq_mul_inv, div_le_one hu_pos]
              linarith only [hu_ge, hρ₀_pos]
            exact Or.inr (D_merid.disc.range_core_subset ⟨⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩,
              bridge_core_eq_discCoreMap4D D_merid.disc ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩⟩)
  -- Exact affine scaling `ψ_cz` between `D_cz` core and `D'` core on `{‖x - y_D‖ < 1/4 * ρ₀^2}`:
  let c_sc : ℝ := 1 / 2 * ρ₀ ^ 2
  have hc_sc_pos : 0 < c_sc := by positivity
  let ψ_cz : Euc2 → Euc2 := fun x => c_sc⁻¹ • (x - y_D)
  let ψ_cz_inv : Euc2 → Euc2 := fun w => y_D + c_sc • w
  have hψ_eq : ∀ x : Euc2, ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D)) = ψ_cz x := fun x => by
    dsimp only [ψ_cz, c_sc]; rw [smul_smul]; congr 1; field_simp [hρ₀_pos.ne']
  have hψ_norm : ∀ x : Euc2, ‖ψ_cz x‖ = ‖x - y_D‖ / c_sc := fun x => by
    dsimp only [ψ_cz]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_sc_pos, inv_mul_eq_div]
  have hψ_left : ∀ x : Euc2, ψ_cz_inv (ψ_cz x) = x := fun x => by
    dsimp only [ψ_cz, ψ_cz_inv]; rw [smul_smul, mul_inv_cancel₀ hc_sc_pos.ne', one_smul, add_sub_cancel]
  have hψ_right : ∀ w : Euc2, ψ_cz (ψ_cz_inv w) = w := fun w => by
    dsimp only [ψ_cz, ψ_cz_inv]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_sc_pos.ne', one_smul]
  -- Exact classification of EVERY double point `(x, y)` of `D_out`!
  have hD'_dp_class : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
      (ρ₀ < ‖(x : Euc2) - y_D‖ ∧ ρ₀ < ‖(y : Euc2) - y_D‖ ∧ D.disc.core x = D.disc.core y) ∨
      (‖(x : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧
        ∃ hx : ψ_cz x.1 ∈ ClosedD2, ∃ hy : ψ_cz y.1 ∈ ClosedD2,
          (⟨ψ_cz x.1, hx⟩ : ClosedD2) ≠ ⟨ψ_cz y.1, hy⟩ ∧
          D_cz.disc.core ⟨ψ_cz x.1, hx⟩ = D_cz.disc.core ⟨ψ_cz y.1, hy⟩) := by
    intro x y hxy hEq
    by_cases hx_out : ρ₀ ≤ ‖(x : Euc2) - y_D‖
    · by_cases hy_out : ρ₀ ≤ ‖(y : Euc2) - y_D‖
      · rw [hD'_out_core x hx_out, hD'_out_core y hy_out] at hEq
        have hx_gt : ρ₀ < ‖(x : Euc2) - y_D‖ := by
          have hx_in : (x : Euc2) ∈ S_dpD := ⟨(x, y), ⟨hxy, hEq⟩, rfl⟩
          have hge : r_dp ≤ dist (x : Euc2) y_D := by
            by_contra hlt; push Not at hlt; exact hr_dp_sub hlt hx_in
          rw [dist_eq_norm] at hge
          have hρ_le : ρ₀ ≤ r_dp / 2 := hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith only [hge, hρ_le, hr_dp_pos]
        have hy_gt : ρ₀ < ‖(y : Euc2) - y_D‖ := by
          have hy_in : (y : Euc2) ∈ S_dpD := ⟨(y, x), ⟨hxy.symm, hEq.symm⟩, rfl⟩
          have hge : r_dp ≤ dist (y : Euc2) y_D := by
            by_contra hlt; push Not at hlt; exact hr_dp_sub hlt hy_in
          rw [dist_eq_norm] at hge
          have hρ_le : ρ₀ ≤ r_dp / 2 := hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
          linarith only [hge, hρ_le, hr_dp_pos]
        exact Or.inl ⟨hx_gt, hy_gt, hEq⟩
      · push Not at hy_out
        by_cases hy_t : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · rw [hD'_out_core x hx_out] at hEq
          exact absurd hEq.symm (hD'_tube_disj_out y x hy_t hy_out hx_out)
        · exact absurd hEq.symm (hD'_in_disj_out y x (lt_of_not_ge hy_t) hx_out)
    · push Not at hx_out
      by_cases hx_t : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖
      · by_cases hy_out : ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · rw [hD'_out_core y hy_out] at hEq
          exact absurd hEq (hD'_tube_disj_out x y hx_t hx_out hy_out)
        · push Not at hy_out
          by_cases hy_t : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
          · exact absurd (hD'_tube_inj ⟨hx_t, hx_out⟩ ⟨hy_t, hy_out⟩ hEq) hxy
          · exact absurd hEq (hD'_tube_disj_in x y hx_t hx_out (lt_of_not_ge hy_t))
      · push Not at hx_t
        by_cases hy_out : ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · exact absurd hEq (hD'_in_disj_out x y hx_t hy_out)
        · push Not at hy_out
          by_cases hy_t : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
          · exact absurd hEq.symm (hD'_tube_disj_in y x hy_t hy_out hx_t)
          · push Not at hy_t
            by_cases hx_cz : ‖(x : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
            · by_cases hy_cz : ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · have hx_le := hx_cz.le.trans hcz_rad_lt.le
                have hy_le := hy_cz.le.trans hcz_rad_lt.le
                rw [hD'_cz_core x hx_le, hD'_cz_core y hy_le, hψ_eq, hψ_eq] at hEq
                have hx_m : ψ_cz x.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
                  rw [hψ_norm, div_le_iff₀ hc_sc_pos]; dsimp only [c_sc]; linarith
                have hy_m : ψ_cz y.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
                  rw [hψ_norm, div_le_iff₀ hc_sc_pos]; dsimp only [c_sc]; linarith
                refine Or.inr ⟨hx_cz, hy_cz, hx_m, hy_m, ?_, ?_⟩
                · intro hsame
                  have hval : ψ_cz x.1 = ψ_cz y.1 := congrArg Subtype.val hsame
                  have := congrArg ψ_cz_inv hval
                  rw [hψ_left, hψ_left] at this
                  exact hxy (Subtype.ext this)
                · rw [bridge_core_eq_discCoreMap4D D_cz.disc, bridge_core_eq_discCoreMap4D D_cz.disc]
                  exact hEq
              · exact (Set.disjoint_left.mp hD'_cz_disj_mid ⟨x, hx_cz, rfl⟩
                  ⟨y, ⟨le_of_not_gt hy_cz, hy_t⟩, hEq.symm⟩).elim
            · by_cases hy_cz : ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · exact (Set.disjoint_left.mp hD'_cz_disj_mid ⟨y, hy_cz, rfl⟩
                  ⟨x, ⟨le_of_not_gt hx_cz, hx_t⟩, hEq⟩).elim
              · exact absurd (hD'_mid_inj ⟨le_of_not_gt hx_cz, hx_t⟩ ⟨le_of_not_gt hy_cz, hy_t⟩ hEq) hxy
  -- Sign preservation in both regions:
  have hD_diff_core : ∀ u : Euc2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_cz.disc u) ∘ discCoreMap4D D_cz.disc) u := fun u => by
    have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_cz.disc) :=
      D_cz.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    let c := chartAt Euc4 (discCoreMap4D D_cz.disc u)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp u hsm.contMDiffAt)).differentiableAt (by simp)
  have hsign_out : ∀ x y : Euc2, x ∈ OpenD2 → y ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → ρ₀ < ‖y - y_D‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x y =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x y :=
    fun x y hx hy hxρ hyρ =>
      manifoldTransverseSign4D_congr_nhds orient (hD'_out_ev x hx hxρ) (hD'_out_ev y hy hyρ)
  have hsign_cz : ∀ x y : Euc2, ‖x - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖y - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
      discCoreMap4D D_cz.disc (ψ_cz x) = discCoreMap4D D_cz.disc (ψ_cz y) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x y =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) (ψ_cz x) (ψ_cz y) := by
    intro x y hx hy hEq
    have hx' : ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := hx.trans hcz_rad_lt
    have hy' : ‖y - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := hy.trans hcz_rad_lt
    have hev_x : discCoreMap4D D' =ᶠ[𝓝 x] (discCoreMap4D D_cz.disc ∘ ψ_cz) := by
      filter_upwards [hD'_cz_ev x hx'] with q hq
      exact hq.trans (congrArg (discCoreMap4D D_cz.disc) (hψ_eq q))
    have hev_y : discCoreMap4D D' =ᶠ[𝓝 y] (discCoreMap4D D_cz.disc ∘ ψ_cz) := by
      filter_upwards [hD'_cz_ev y hy'] with q hq
      exact hq.trans (congrArg (discCoreMap4D D_cz.disc) (hψ_eq q))
    rw [manifoldTransverseSign4D_congr_nhds orient hev_x hev_y]
    have hψ_diff : ∀ q : Euc2, DifferentiableAt ℝ ψ_cz q := fun q =>
      ((differentiableAt_id.sub (differentiableAt_const y_D)).const_smul c_sc⁻¹)
    have hdet_pos : ∀ q : Euc2, 0 < LinearMap.det (fderiv ℝ ψ_cz q).toLinearMap :=
      det_fderiv_affInv2D_pos y_D hc_sc_pos
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hD_diff_core (ψ_cz x)) (hψ_diff x) (hdet_pos x).ne']
    rw [ite_eq_left (hdet_pos x), one_mul]
    have hdiff_r : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_cz.disc (ψ_cz x)) ∘ discCoreMap4D D_cz.disc) (ψ_cz y) := by
      rw [hEq]; exact hD_diff_core (ψ_cz y)
    rw [manifoldTransverseSign4D_comp_diffeo_right orient hdiff_r (hψ_diff y) (hdet_pos y).ne']
    rw [ite_eq_left (hdet_pos y), one_mul]
  -- Self-transversality of `D_out`:
  have hDout_sign : ∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    rcases hD'_dp_class x y hxy hEq with ⟨hxρ, hyρ, hDEq⟩ | ⟨hxcz, hycz, hxm, hym, hne, hCzEq⟩
    · obtain ⟨hxo, hyo⟩ := bridge_cap_dp_in_openD2 D hxy hDEq
      rw [hsign_out x.1 y.1 hxo hyo hxρ hyρ]
      exact hD_sign x y hxy hDEq
    · have hCzEq' : discCoreMap4D D_cz.disc (ψ_cz x.1) = discCoreMap4D D_cz.disc (ψ_cz y.1) := by
        rw [← bridge_core_eq_discCoreMap4D D_cz.disc ⟨ψ_cz x.1, hxm⟩,
          ← bridge_core_eq_discCoreMap4D D_cz.disc ⟨ψ_cz y.1, hym⟩]
        exact hCzEq
      rw [hsign_cz x.1 y.1 hxcz hycz hCzEq']
      exact (hDcz_dp ⟨ψ_cz x.1, hxm⟩ ⟨ψ_cz y.1, hym⟩ hne hCzEq).2.2
  -- Finiteness of double points of `D_out`:
  have hDout_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite := by
    let g_cz : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨if h : ψ_cz_inv p.1.1 ∈ ClosedD2 then ψ_cz_inv p.1.1 else 0, by split_ifs with h <;> [exact h; exact mem_closedBall_self zero_le_one]⟩,
       ⟨if h : ψ_cz_inv p.2.1 ∈ ClosedD2 then ψ_cz_inv p.2.1 else 0, by split_ifs with h <;> [exact h; exact mem_closedBall_self zero_le_one]⟩)
    refine (hD_fin.union (hDcz_fin.image g_cz)).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    rcases hD'_dp_class x y hxy hEq with ⟨_, _, hDEq⟩ | ⟨_, _, hxm, hym, hne, hCzEq⟩
    · exact Or.inl ⟨hxy, hDEq⟩
    · right
      refine ⟨(⟨ψ_cz x.1, hxm⟩, ⟨ψ_cz y.1, hym⟩), ⟨hne, hCzEq⟩, ?_⟩
      ext <;> simp only [g_cz, hψ_left, x.2, y.2, ↓reduceDIte]
  -- Triple-freeness of `D_out`:
  have hDout_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z := by
    intro x y z hxy hxz hyz hEq1 hEq2
    rcases hD'_dp_class x y hxy hEq1 with ⟨hxρ, _, hDEq1⟩ | ⟨hxcz, _, hxm, hym, hne1, hCzEq1⟩
    · rcases hD'_dp_class x z hxz hEq2 with ⟨_, _, hDEq2⟩ | ⟨hxcz, _, _⟩
      · exact hD_nt x y z hxy hxz hyz hDEq1 hDEq2
      · linarith only [hxρ, hxcz, hcz_rad_lt, hcz_rad_lt_half, h58_lt_half, hρ₀_pos]
    · rcases hD'_dp_class x z hxz hEq2 with ⟨hxρ, _, _⟩ | ⟨_, _, hxm', hzm, hne2, hCzEq2⟩
      · linarith only [hxρ, hxcz, hcz_rad_lt, hcz_rad_lt_half, h58_lt_half, hρ₀_pos]
      · have hyz' : (⟨ψ_cz y.1, hym⟩ : ClosedD2) ≠ ⟨ψ_cz z.1, hzm⟩ := by
          intro hs
          have hval : ψ_cz y.1 = ψ_cz z.1 := congrArg Subtype.val hs
          have := congrArg ψ_cz_inv hval
          rw [hψ_left, hψ_left] at this
          exact hyz (Subtype.ext this)
        exact hDcz_nt ⟨ψ_cz x.1, hxm⟩ ⟨ψ_cz y.1, hym⟩ ⟨ψ_cz z.1, hzm⟩ hne1 hne2 hyz' hCzEq1 hCzEq2
  -- Exact sign-sum preservation via `bridge_discSelfInterSignSum_eq_add_of_equiv_sum`:
  have hfin_ord_D : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := by
    refine (hD_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨a, c⟩ ⟨ha, hc, hne, hEq⟩
    refine ⟨(⟨a, ha⟩, ⟨c, hc⟩), ⟨fun h => hne (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [bridge_core_eq_discCoreMap4D D.disc, bridge_core_eq_discCoreMap4D D.disc]; exact hEq
  have hfin_ord_cz : (orderedDPSet4D (discCoreMap4D D_cz.disc)).Finite := by
    refine (hDcz_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨a, c⟩ ⟨ha, hc, hne, hEq⟩
    refine ⟨(⟨a, ha⟩, ⟨c, hc⟩), ⟨fun h => hne (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [bridge_core_eq_discCoreMap4D D_cz.disc, bridge_core_eq_discCoreMap4D D_cz.disc]; exact hEq
  have hfin_ord_out : (orderedDPSet4D (discCoreMap4D D_out.disc)).Finite := by
    refine (hDout_fin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
    rintro ⟨a, c⟩ ⟨ha, hc, hne, hEq⟩
    refine ⟨(⟨a, ha⟩, ⟨c, hc⟩), ⟨fun h => hne (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [bridge_core_eq_discCoreMap4D D_out.disc, bridge_core_eq_discCoreMap4D D_out.disc]; exact hEq
  have hD_dp_gt_ρ₀ : ∀ p : orderedDPSet4D (discCoreMap4D D.disc), ρ₀ < ‖p.1.1 - y_D‖ ∧ ρ₀ < ‖p.1.2 - y_D‖ := by
    rintro ⟨⟨a, c⟩, ⟨ha, hc, hne, hEq⟩⟩
    have hEq' : D.disc.core ⟨a, ha⟩ = D.disc.core ⟨c, hc⟩ := by
      rw [bridge_core_eq_discCoreMap4D D.disc, bridge_core_eq_discCoreMap4D D.disc]; exact hEq
    have hρ_le : ρ₀ ≤ r_dp / 2 := hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
    constructor
    · have ha_in : a ∈ S_dpD := ⟨(⟨a, ha⟩, ⟨c, hc⟩),
        ⟨fun h => hne (congrArg Subtype.val h), hEq'⟩, rfl⟩
      have hge : r_dp ≤ dist a y_D := by by_contra hlt; push Not at hlt; exact hr_dp_sub hlt ha_in
      rw [dist_eq_norm] at hge; linarith only [hge, hρ_le, hr_dp_pos]
    · have hc_in : c ∈ S_dpD := ⟨(⟨c, hc⟩, ⟨a, ha⟩),
        ⟨fun h => hne (congrArg Subtype.val h).symm, hEq'.symm⟩, rfl⟩
      have hge : r_dp ≤ dist c y_D := by by_contra hlt; push Not at hlt; exact hr_dp_sub hlt hc_in
      rw [dist_eq_norm] at hge; linarith only [hge, hρ_le, hr_dp_pos]
  have hCz_dp_lt_half : ∀ p : orderedDPSet4D (discCoreMap4D D_cz.disc), ‖p.1.1‖ < 1 / 2 ∧ ‖p.1.2‖ < 1 / 2 := by
    rintro ⟨⟨a, c⟩, ⟨ha, hc, hne, hEq⟩⟩
    have hEq' : D_cz.disc.core ⟨a, ha⟩ = D_cz.disc.core ⟨c, hc⟩ := by
      rw [bridge_core_eq_discCoreMap4D D_cz.disc, bridge_core_eq_discCoreMap4D D_cz.disc]; exact hEq
    have h := hDcz_dp ⟨a, ha⟩ ⟨c, hc⟩ (fun h => hne (congrArg Subtype.val h)) hEq'
    exact ⟨h.1, h.2.1⟩
  have hCz_inv_in_open : ∀ w : Euc2, ‖w‖ < 1 / 2 → ‖ψ_cz_inv w - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ψ_cz_inv w ∈ OpenD2 := by
    intro w hw
    have hdist : ‖ψ_cz_inv w - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
      dsimp only [ψ_cz_inv]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_sc_pos]
      dsimp only [c_sc]; nlinarith only [hw, sq_pos_of_pos hρ₀_pos]
    refine ⟨hdist, hball_open (mem_closedBall_iff_norm.mpr ?_)⟩
    linarith only [hdist, hcz_rad_lt, hcz_rad_lt_half, h58_lt_half, hρ₀_pos]
  let toFun : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) →
      orderedDPSet4D (discCoreMap4D D_out.disc) := fun s =>
    match s with
    | Sum.inl p =>
      ⟨p.1, ⟨p.2.1, p.2.2.1, p.2.2.2.1, by
        have hgt := hD_dp_gt_ρ₀ p
        have h1 : D'.core ⟨p.1.1, p.2.1⟩ = D.disc.core ⟨p.1.1, p.2.1⟩ := hD'_out_core ⟨p.1.1, p.2.1⟩ hgt.1.le
        have h2 : D'.core ⟨p.1.2, p.2.2.1⟩ = D.disc.core ⟨p.1.2, p.2.2.1⟩ := hD'_out_core ⟨p.1.2, p.2.2.1⟩ hgt.2.le
        calc discCoreMap4D D_out.disc p.1.1
            = D'.core ⟨p.1.1, p.2.1⟩ := (bridge_core_eq_discCoreMap4D D' ⟨p.1.1, p.2.1⟩).symm
          _ = D.disc.core ⟨p.1.1, p.2.1⟩ := h1
          _ = discCoreMap4D D.disc p.1.1 := bridge_core_eq_discCoreMap4D D.disc ⟨p.1.1, p.2.1⟩
          _ = discCoreMap4D D.disc p.1.2 := p.2.2.2.2
          _ = D.disc.core ⟨p.1.2, p.2.2.1⟩ := (bridge_core_eq_discCoreMap4D D.disc ⟨p.1.2, p.2.2.1⟩).symm
          _ = D'.core ⟨p.1.2, p.2.2.1⟩ := h2.symm
          _ = discCoreMap4D D_out.disc p.1.2 := bridge_core_eq_discCoreMap4D D' ⟨p.1.2, p.2.2.1⟩⟩⟩
    | Sum.inr p =>
      ⟨(ψ_cz_inv p.1.1, ψ_cz_inv p.1.2),
        ⟨ball_subset_closedBall (hCz_inv_in_open p.1.1 (hCz_dp_lt_half p).1).2,
         ball_subset_closedBall (hCz_inv_in_open p.1.2 (hCz_dp_lt_half p).2).2,
         fun h => p.2.2.2.1 (by have := congrArg ψ_cz h; rwa [hψ_right, hψ_right] at this),
         by
           have h1 := hCz_inv_in_open p.1.1 (hCz_dp_lt_half p).1
           have h2 := hCz_inv_in_open p.1.2 (hCz_dp_lt_half p).2
           let q1 : ClosedD2 := ⟨ψ_cz_inv p.1.1, ball_subset_closedBall h1.2⟩
           let q2 : ClosedD2 := ⟨ψ_cz_inv p.1.2, ball_subset_closedBall h2.2⟩
           have he1 : D'.core q1 = discCoreMap4D D_cz.disc p.1.1 := by
             rw [hD'_cz_core q1 (h1.1.le.trans hcz_rad_lt.le), hψ_eq, hψ_right]
           have he2 : D'.core q2 = discCoreMap4D D_cz.disc p.1.2 := by
             rw [hD'_cz_core q2 (h2.1.le.trans hcz_rad_lt.le), hψ_eq, hψ_right]
           calc discCoreMap4D D_out.disc (ψ_cz_inv p.1.1)
               = D'.core q1 := (bridge_core_eq_discCoreMap4D D' q1).symm
             _ = discCoreMap4D D_cz.disc p.1.1 := he1
             _ = discCoreMap4D D_cz.disc p.1.2 := p.2.2.2.2
             _ = D'.core q2 := he2.symm
             _ = discCoreMap4D D_out.disc (ψ_cz_inv p.1.2) := bridge_core_eq_discCoreMap4D D' q2⟩⟩
  let invFun : orderedDPSet4D (discCoreMap4D D_out.disc) →
      orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) := fun q =>
    if h : ρ₀ < ‖q.1.1 - y_D‖ then
      Sum.inl ⟨q.1, ⟨q.2.1, q.2.2.1, q.2.2.2.1, by
        have hEq' : D'.core ⟨q.1.1, q.2.1⟩ = D'.core ⟨q.1.2, q.2.2.1⟩ := by
          rw [bridge_core_eq_discCoreMap4D D', bridge_core_eq_discCoreMap4D D']; exact q.2.2.2.2
        rcases hD'_dp_class _ _ (fun hs => q.2.2.2.1 (congrArg Subtype.val hs)) hEq' with ⟨_, _, hDEq⟩ | ⟨hxcz, _⟩
        · rw [← bridge_core_eq_discCoreMap4D D.disc ⟨q.1.1, q.2.1⟩,
            ← bridge_core_eq_discCoreMap4D D.disc ⟨q.1.2, q.2.2.1⟩]; exact hDEq
        · exfalso; linarith only [h, hxcz, hcz_rad_lt, hcz_rad_lt_half, h58_lt_half, hρ₀_pos]⟩⟩
    else
      Sum.inr ⟨(ψ_cz q.1.1, ψ_cz q.1.2), by
        have hEq' : D'.core ⟨q.1.1, q.2.1⟩ = D'.core ⟨q.1.2, q.2.2.1⟩ := by
          rw [bridge_core_eq_discCoreMap4D D', bridge_core_eq_discCoreMap4D D']; exact q.2.2.2.2
        rcases hD'_dp_class _ _ (fun hs => q.2.2.2.1 (congrArg Subtype.val hs)) hEq' with ⟨hxρ, _⟩ | ⟨hxcz, hycz, hxm, hym, hne, hCzEq⟩
        · exact absurd hxρ h
        · refine ⟨hxm, hym, fun hs => hne (Subtype.ext hs), ?_⟩
          rw [← bridge_core_eq_discCoreMap4D D_cz.disc ⟨ψ_cz q.1.1, hxm⟩,
            ← bridge_core_eq_discCoreMap4D D_cz.disc ⟨ψ_cz q.1.2, hym⟩]; exact hCzEq⟩
  let e_dp : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) ≃
      orderedDPSet4D (discCoreMap4D D_out.disc) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun s => by
        cases s with
        | inl p =>
          dsimp only [toFun, invFun]; rw [dite_eq_left (hD_dp_gt_ρ₀ p).1]
        | inr p =>
          dsimp only [toFun, invFun]
          have h1 := (hCz_inv_in_open p.1.1 (hCz_dp_lt_half p).1).1
          rw [dite_eq_right (by linarith only [h1, hcz_rad_lt, hcz_rad_lt_half, h58_lt_half, hρ₀_pos])]
          congr 1; apply Subtype.ext; exact Prod.ext (hψ_right p.1.1) (hψ_right p.1.2)
      right_inv := fun q => by
        dsimp only [toFun, invFun]
        by_cases h : ρ₀ < ‖q.1.1 - y_D‖
        · rw [dite_eq_left h]
        · rw [dite_eq_right h]; apply Subtype.ext; exact Prod.ext (hψ_left q.1.1) (hψ_left q.1.2) }
  have hDout_sum : discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc := by
    have hadd := bridge_discSelfInterSignSum_eq_add_of_equiv_sum orient hfin_ord_D hfin_ord_cz hfin_ord_out e_dp
      (fun p => by
        have hgt := hD_dp_gt_ρ₀ p
        have hEqD : D.disc.core ⟨p.1.1, p.2.1⟩ = D.disc.core ⟨p.1.2, p.2.2.1⟩ := by
          rw [bridge_core_eq_discCoreMap4D D.disc, bridge_core_eq_discCoreMap4D D.disc]; exact p.2.2.2.2
        obtain ⟨ho1, ho2⟩ := bridge_cap_dp_in_openD2 D (fun h => p.2.2.2.1 (congrArg Subtype.val h)) hEqD
        exact hsign_out p.1.1 p.1.2 ho1 ho2 hgt.1 hgt.2)
      (fun p => by
        have h1 := (hCz_inv_in_open p.1.1 (hCz_dp_lt_half p).1).1
        have h2 := (hCz_inv_in_open p.1.2 (hCz_dp_lt_half p).2).1
        have hEq' : discCoreMap4D D_cz.disc (ψ_cz (ψ_cz_inv p.1.1)) = discCoreMap4D D_cz.disc (ψ_cz (ψ_cz_inv p.1.2)) := by
          rw [hψ_right, hψ_right]; exact p.2.2.2.2
        have hs := hsign_cz (ψ_cz_inv p.1.1) (ψ_cz_inv p.1.2) h1 h2 hEq'
        change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
            (ψ_cz_inv p.1.1) (ψ_cz_inv p.1.2) = _
        simpa only [hψ_right] using hs)
    rw [hadd, hDcz_bal, add_zero]
  -- Crossing elimination with `F`:
  have hDout_elim : ∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
      D_out.disc.core x ∉ range D_contr.disc.core →
      D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D := by
    rintro x ⟨u, hu⟩ hnotC
    by_cases hx_out : ρ₀ ≤ ‖(x : Euc2) - y_D‖
    · rw [hD'_out_core x hx_out] at hu
      refine ⟨⟨u, hu⟩, fun hEq => ?_⟩
      rw [hEq, sub_self, norm_zero] at hx_out
      linarith only [hρ₀_pos, hx_out]
    · push Not at hx_out
      exfalso
      by_cases hx_t : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖
      · exact hD'_tube_disj_F x u hx_t hx_out hu.symm
      · push Not at hx_t
        by_cases h1 : ‖(x : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
        · apply hnotC
          rw [← hDcz_core_rng, hD'_cz_core x h1, hψ_eq]
          have hxm : ψ_cz x.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr <| by
            rw [hψ_norm, div_le_iff₀ hc_sc_pos]; dsimp only [c_sc]; nlinarith only [h1, hδs_pos, sq_pos_of_pos hρ₀_pos]
          exact ⟨⟨ψ_cz x.1, hxm⟩, bridge_core_eq_discCoreMap4D D_cz.disc ⟨ψ_cz x.1, hxm⟩⟩
        · push Not at h1
          by_cases h2 : ‖(x : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
          · exact Set.disjoint_left.mp hVseam_avoid_F (hVs0_sub_Vseam (hD'_vs0 x h1.le h2)) ⟨u, hu⟩
          · push Not at h2
            by_cases h3 : ‖(x : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
            · exact Set.disjoint_left.mp hM_col_avoid_F (hD'_mcol x h2.le h3) ⟨u, hu⟩
            · push Not at h3
              have hEqM := hD'_mcore x h3.le hx_t
              set w : Euc2 := (ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D)
              have hw_lt1 : ‖w‖ < 1 := by
                dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos),
                  inv_mul_eq_div, div_lt_one (half_pos hρ₀_pos)]; linarith only [hx_t]
              have hw_ge : (5 / 4 : ℝ) * ρ₀ ≤ ‖w‖ := by
                dsimp only [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos),
                  inv_mul_eq_div, le_div_iff₀ (half_pos hρ₀_pos)]; linarith only [h3]
              have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hw_ge
              set q : Euc2 := flipEuc2 flip_b (ρ₀ • circleInv2D w)
              have hq_norm : ‖q‖ = ρ₀ / ‖w‖ := by
                dsimp only [q]
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                  circleInv2D_norm (norm_ne_zero_iff.mp hw_pos.ne'), ← div_eq_mul_inv]
              have hq_le1 : ‖q‖ ≤ 1 := by rw [hq_norm, div_le_one hw_pos]; linarith only [hw_ge, hρ₀_pos]
              have hq_pos : 0 < ‖q‖ := by rw [hq_norm]; positivity
              have hqEq : D_merid.disc.core ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩ = F.core u := by
                rw [bridge_core_eq_discCoreMap4D D_merid.disc, ← hEqM]; exact hu.symm
              have hq0 : q = 0 := hM_only_all ⟨q, mem_closedBall_zero_iff.mpr hq_le1⟩ u hqEq
              rw [hq0, norm_zero] at hq_pos
              exact lt_irrefl 0 hq_pos
  exact ⟨D_out, ρ₀, hρ₀_pos, hball_open, hDout_open_U, hDout_rng, hD'_out_core, hD'_in_core_sub,
    hR_col, hDout_sign, hDout_fin, hDout_nt, hDout_sum, hDout_elim⟩

/-- **Local Normal-Fiber Ball Shrink on `SmoothCap4D b`**:
Shrinks the normal fiber of `D : SmoothCap4D b` to radius `ρ ∈ (0, 1]` on `closedBall u₀ (3/2 * δ₀)`
while fixing `D.disc.framing` **identically** outside `ball u₀ (2 * δ₀)` and preserving the
entire core map `discCoreMap4D D.disc` identically! -/
private theorem bridge_local_normalShrink_ball
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {u₀ : Euc2} {δ₀ ρ : ℝ} (hδ₀ : 0 < δ₀) (hu₀ : ‖u₀‖ + 2 * δ₀ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ D_s : SmoothCap4D b,
      (∀ p : StandardHandle, 2 * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ → D_s.disc.framing p = D.disc.framing p) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ 3 / 2 * δ₀ →
        D_s.disc.extMap z = D.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2))) ∧
      discCoreMap4D D_s.disc = discCoreMap4D D.disc ∧
      (∀ x : ClosedD2, D_s.disc.core x = D.disc.core x) ∧
      range D_s.disc.framing ⊆ range D.disc.framing ∧
      D_s.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2) - u₀‖ < 2 * δ₀ →
        ∃ w : ClosedD2, D_s.disc.framing p = D.disc.framing (p.1, w)) := by
  let scaleU : Euc2 → ℝ := fun u =>
    ρ + (1 - ρ) * Real.smoothTransition ((‖u - u₀‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
  have hden_pos : 0 < (2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2 := by nlinarith
  have hscale_cd : ContDiff ℝ ∞ scaleU := by
    have hnsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - u₀‖ ^ 2) :=
      (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)))
  have hscale_bounds : ∀ u : Euc2, ρ ≤ scaleU u ∧ scaleU u ≤ 1 := fun u => by
    have ht0 := Real.smoothTransition.nonneg ((‖u - u₀‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
    have ht1 := Real.smoothTransition.le_one ((‖u - u₀‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
    dsimp only [scaleU]; constructor <;> nlinarith
  have hscale_eq_rho : ∀ u : Euc2, ‖u - u₀‖ ≤ 3 / 2 * δ₀ → scaleU u = ρ := fun u hu => by
    dsimp only [scaleU]
    have hle : (‖u - u₀‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - u₀)]) hden_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hscale_eq_one : ∀ u : Euc2, 2 * δ₀ ≤ ‖u - u₀‖ → scaleU u = 1 := fun u hu => by
    dsimp only [scaleU]
    have hge : 1 ≤ (‖u - u₀‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2) := by
      rw [one_le_div hden_pos]; nlinarith [norm_nonneg (u - u₀)]
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  let Φ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, scaleU (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Φ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (scaleU (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΦ_cd : ContDiff ℝ ∞ Φ :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      ((hscale_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hΦinv_cd : ContDiff ℝ ∞ Φ_inv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hscale_cd.comp euc4FstCLM.contDiff).inv fun z => (lt_of_lt_of_le hρ0 (hscale_bounds _).1).ne').smul euc4SndCLM.contDiff))
  have hΦ_linv : ∀ z, Φ_inv (Φ z) = z := fun z => by
    dsimp only [Φ, Φ_inv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      inv_mul_cancel₀ (lt_of_lt_of_le hρ0 (hscale_bounds _).1).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hΦ_bij : ∀ z, Function.Bijective (fderiv ℝ Φ z) := fun z => by
    have hc := fderiv_comp z (hΦinv_cd.differentiable (by simp) _) (hΦ_cd.differentiable (by simp) _)
    rw [show Φ_inv ∘ Φ = id from funext hΦ_linv, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Φ z).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have hv' : fderiv ℝ Φ z v₁ = fderiv ℝ Φ z v₂ := hv
      rw [h1, h2, hv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let mkH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨scaleU p.1.1 • p.2.1, by
      have hb := hscale_bounds p.1.1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hρ0 hb.1)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
  have hΦ_mkH : ∀ p : StandardHandle, Φ (handleToEuc4 p) = handleToEuc4 (mkH p) := fun p => by
    simp [Φ, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hbij_s : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((D.disc.extMap ∘ Φ) (handleToEuc4 p)) ∘ (D.disc.extMap ∘ Φ)) (handleToEuc4 p)) := fun p => by
    have hcomp : chartAt Euc4 ((D.disc.extMap ∘ Φ) (handleToEuc4 p)) ∘ (D.disc.extMap ∘ Φ) =
        (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mkH p))) ∘ D.disc.extMap) ∘ Φ := by
      funext z; change chartAt Euc4 (D.disc.extMap (Φ (handleToEuc4 p))) _ = _; rw [hΦ_mkH]; rfl
    rw [hcomp]
    have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mkH p))) ∘ D.disc.extMap)
        (Φ (handleToEuc4 p)) := by
      rw [hΦ_mkH]
      let c := chartAt Euc4 (D.disc.extMap (handleToEuc4 (mkH p)))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 (mkH p))
            D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [fderiv_comp _ hD_diff (hΦ_cd.differentiable (by simp) _), hΦ_mkH]
    exact (D.bij_fderiv (mkH p)).comp (hΦ_bij (handleToEuc4 p))
  have hExt_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.disc.extMap ∘ Φ) :=
    D.disc.contMDiff_extMap.comp hΦ_cd.contMDiff
  let disc_s : CInfFramedDisc b :=
    { framing := ⟨fun p => D.disc.framing (mkH p), D.disc.framing.continuous.comp
        (continuous_fst.prodMk (Continuous.subtype_mk ((hscale_cd.continuous.comp
          (continuous_subtype_val.comp continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)) _))⟩
      agrees_boundary := fun p => by
        have hge : 2 * δ₀ ≤ ‖(p.1.1 : Euc2) - u₀‖ := by
          have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have htri := norm_sub_norm_le (p.1.1 : Euc2) u₀
          linarith [le_abs_self (‖(p.1.1 : Euc2)‖ - ‖u₀‖)]
        have hmk : mkH p.1 = p.1 := by
          apply Prod.ext
          · rfl
          · apply Subtype.ext
            change scaleU p.1.1.1 • p.1.2.1 = p.1.2.1
            rw [hscale_eq_one _ hge, one_smul]
        change D.disc.framing (mkH p.1) = b.map p
        rw [hmk, D.disc.agrees_boundary p]
      disjoint_K := D.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨mkH p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hExt_sm.contMDiffAt (hbij_s p)
        refine ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hU_inj hp₁ hp₂ ?_)⟩
        change D.disc.extMap (Φ (handleToEuc4 p₁)) = D.disc.extMap (Φ (handleToEuc4 p₂))
        rw [hΦ_mkH, hΦ_mkH, D.disc.extMap_eq, D.disc.extMap_eq]
        exact hEq
      extMap := D.disc.extMap ∘ Φ
      contMDiff_extMap := hExt_sm
      extMap_eq := fun p => by
        change D.disc.extMap (Φ (handleToEuc4 p)) = D.disc.framing (mkH p)
        rw [hΦ_mkH, D.disc.extMap_eq] }
  have hopen_s : disc_s.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨mkH p, hp, rfl⟩
  let D_s : SmoothCap4D b := ⟨disc_s, hbij_s, D.open_disj_bdy.mono_left hopen_s⟩
  refine ⟨D_s, fun p hp => ?_, fun z hz => ?_, ?_, fun x => ?_, ?_, hopen_s, fun p _ => ⟨(mkH p).2, rfl⟩⟩
  · have hmk : mkH p = p := by
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change scaleU p.1.1 • p.2.1 = p.2.1
        rw [hscale_eq_one _ hp, one_smul]
    change D.disc.framing (mkH p) = D.disc.framing p; rw [hmk]
  · change D.disc.extMap (Φ z) = _; dsimp only [Φ]; rw [hscale_eq_rho _ hz]
  · funext u
    change D.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
      scaleU _ • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) = _
    simp [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  · change D.disc.framing (mkH (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.disc.core x
    have hmk : mkH (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext; rfl; simp [mkH]
    rw [hmk]; rfl
  · rintro _ ⟨p, rfl⟩; exact ⟨mkH p, rfl⟩

set_option maxHeartbeats 2400000 in
/-- **`U_amb`-Localized Exterior Single-Crossing Elimination (`bridge_exterior_eliminate_crossing_inBall_ST`)**:
For ANY `SmoothCap4D b_D` (even a neighbor cap `k ∉ E` whose framing leaves `U_room`!), eliminates
a single simple transverse crossing `(y_D, x_start)` with `F` (`D.disc.core y_D ∈ U_room`) by
tubing ONLY inside a tiny embedded interior ball `closedBall y_D δ₀` via `bridge_local_normalShrink_ball`,
`bridge_exterior_eliminate_crossing_ST`, and direct smooth `s_half`-clamped collar pasting:
- Fixes `D.disc.framing p` **identically** outside `ball y_D (2 * δ₀)` and fixes `D.disc.core x`
  **identically** outside `ball y_D δ₀`,
- Satisfies exact **core-only** localization: `D_out.disc.core x ≠ D.disc.core x → D_out.disc.core x ∈ U_room`,
- Satisfies exact **set-level** framing localization: `range D_out.disc.framing ⊆ range D.disc.framing ∪ U_room`
  and `D_out.openInt ⊆ D.openInt ∪ U_room`,
- Preserves self-transversality (`cap_sign`) and eliminates `(y_D, x_start)` with `F`! -/
theorem bridge_exterior_eliminate_crossing_inBall_ST
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    {x_start x_end : Euc 2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set (Euc 2)} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc 2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc 2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hD_yD_simple : ∀ x : ClosedD2, (x : Euc2) ≠ y_D →
      D.disc.core x ≠ D.disc.core ⟨y_D, ball_subset_closedBall hy_D⟩)
    (hM_only : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0)
    (hM_only_all : ∀ w u : ClosedD2, D_merid.disc.core w = F.core u → (w : Euc2) = 0)
    (hM_col_avoid_arc : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (discCoreMap4D F '' (OpenD2 \ Z)))
    (hM_col_avoid_F : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range F.core))
    (hC_avoid_arc : Disjoint (range D_contr.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    (hBdy_avoid_arc : Disjoint (range b_merid.map) (discCoreMap4D F '' (OpenD2 \ Z)))
    (hVseam_avoid_F : Disjoint V_seam (range F.core))
    (hD_disj_contr : Disjoint (range D.disc.core) (range D_contr.disc.framing))
    (hD_disj_merid : Disjoint (range D.disc.core) (range D_merid.disc.framing))
    (hD_disj_Vseam : Disjoint (range D.disc.core) V_seam)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    (hDyD_notC : discCoreMap4D D.disc y_D ∉ C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room) (hU_K : Disjoint U_room K)
    (hU_bD : Disjoint U_room (range b_D.map))
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    (hVseam_U : V_seam ⊆ U_room)
    (hFarc_U : discCoreMap4D F '' (OpenD2 \ Z) ⊆ U_room) :
    ∃ (D_out : SmoothCap4D b_D) (δ₀ : ℝ),
      0 < δ₀ ∧ ‖y_D‖ + 2 * δ₀ < 1 ∧
      (∀ p : StandardHandle, 2 * δ₀ ≤ ‖(p.1 : Euc2) - y_D‖ → D_out.disc.framing p = D.disc.framing p) ∧
      (∀ x : ClosedD2, δ₀ ≤ ‖(x : Euc2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
      (∀ x : ClosedD2, D_out.disc.core x ≠ D.disc.core x → D_out.disc.core x ∈ U_room) ∧
      range D_out.disc.framing ⊆ range D.disc.framing ∪ U_room ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ U_room ∧
      (∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < δ₀ →
        D_out.disc.core x ∈ (D.disc.core '' Metric.ball ⟨y_D, ball_subset_closedBall hy_D⟩ δ₀) ∪
          (U_room \ C_avoid) ∪ range D_contr.disc.core ∪ range D_merid.disc.framing) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      (∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
        D_out.disc.core x ∉ range D_contr.disc.core →
        D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Local injective chart around `(y_D, 0)` and clean open room `W_loc` avoiding obstacles & `K_far`!
  obtain ⟨r_inj, e_D, hr_inj_pos, _, _, _, _, _, heD_inv⟩ :=
    disc_local_core_chart_4d D.disc D.bij_fderiv hy_D
  have hD_inj_ball : InjOn D.disc.extMap (euc2ProdToEuc4 '' (Metric.ball y_D r_inj ×ˢ Metric.ball (0 : Euc2) r_inj)) := by
    rintro _ ⟨⟨u₁, w₁⟩, ⟨hu₁, hw₁⟩, rfl⟩ _ ⟨⟨u₂, w₂⟩, ⟨hu₂, hw₂⟩, rfl⟩ hEq
    have h1 := (heD_inv u₁ w₁ (by rwa [Metric.mem_ball, dist_eq_norm] at hu₁) (by rwa [Metric.mem_ball, dist_zero_right] at hw₁)).2
    have h2 := (heD_inv u₂ w₂ (by rwa [Metric.mem_ball, dist_eq_norm] at hu₂) (by rwa [Metric.mem_ball, dist_zero_right] at hw₂)).2
    have he := congrArg e_D hEq
    rw [h1, h2] at he
    exact he
  have hDyD_U : discCoreMap4D D.disc y_D ∈ U_room :=
    hFarc_U ⟨x_start, ⟨hx_start, hx_start_Z⟩, hDF_eq.symm⟩
  have hDyD_not_bD : discCoreMap4D D.disc y_D ∉ range b_D.map := fun hb =>
    Set.disjoint_left.mp D.open_disj_bdy ⟨(⟨y_D, ball_subset_closedBall hy_D⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      hy_D, bridge_core_eq_discCoreMap4D D.disc ⟨y_D, ball_subset_closedBall hy_D⟩⟩ hb
  have hDyD_not_contr : discCoreMap4D D.disc y_D ∉ range D_contr.disc.framing := fun hc =>
    Set.disjoint_left.mp hD_disj_contr ⟨⟨y_D, ball_subset_closedBall hy_D⟩,
      bridge_core_eq_discCoreMap4D D.disc ⟨y_D, ball_subset_closedBall hy_D⟩⟩ hc
  have hDyD_not_merid : discCoreMap4D D.disc y_D ∉ range D_merid.disc.framing := fun hm =>
    Set.disjoint_left.mp hD_disj_merid ⟨⟨y_D, ball_subset_closedBall hy_D⟩,
      bridge_core_eq_discCoreMap4D D.disc ⟨y_D, ball_subset_closedBall hy_D⟩⟩ hm
  have hDyD_not_bMerid : discCoreMap4D D.disc y_D ∉ range b_merid.map := fun hb =>
    Set.disjoint_left.mp hD_disj_Vseam ⟨⟨y_D, ball_subset_closedBall hy_D⟩,
      bridge_core_eq_discCoreMap4D D.disc ⟨y_D, ball_subset_closedBall hy_D⟩⟩ (hVseam_bdy hb)
  let K_far : Set M := D.disc.core '' {x : ClosedD2 | r_inj / 2 ≤ ‖(x : Euc2) - y_D‖}
  have hKfar_closed : IsClosed K_far :=
    ((isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      D.disc.core.continuous).isClosed
  have hDyD_not_Kfar : discCoreMap4D D.disc y_D ∉ K_far := by
    rintro ⟨x, hx, hEq⟩
    have hx' : r_inj / 2 ≤ ‖(x : Euc2) - y_D‖ := hx
    have hxne : (x : Euc2) ≠ y_D := fun h => by rw [h, sub_self, norm_zero] at hx'; linarith
    exact hD_yD_simple x hxne (hEq.trans (bridge_core_eq_discCoreMap4D D.disc ⟨y_D, ball_subset_closedBall hy_D⟩).symm)
  let B_F : Set M := F.core '' {u : ClosedD2 | (u : Euc2) ∈ Z ∨ ‖(u : Euc2)‖ = 1}
  have hBF_closed : IsClosed B_F := by
    have hZ_cl : IsClosed {u : ClosedD2 | (u : Euc2) ∈ Z} :=
      hZ_fin.isClosed.preimage continuous_subtype_val
    have hS_cl : IsClosed {u : ClosedD2 | ‖(u : Euc2)‖ = 1} :=
      isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const
    exact ((hZ_cl.union hS_cl).isCompact.image F.core.continuous).isClosed
  have hDyD_not_BF : discCoreMap4D D.disc y_D ∉ B_F := by
    rintro ⟨u, hu, hEq⟩
    rw [hDF_eq] at hEq
    have hu_eq : u.1 = x_start := hF_no_self x_start ⟨hx_start, hx_start_Z⟩ u hEq
    rcases hu with huZ | hu1
    · exact hx_start_Z (hu_eq ▸ huZ)
    · rw [hu_eq] at hu1; linarith [mem_ball_zero_iff.mp hx_start]
  have hbD_closed : IsClosed (range b_D.map) := (isCompact_range b_D.isEmbedding.continuous).isClosed
  have hbM_closed : IsClosed (range b_merid.map) := (isCompact_range b_merid.isEmbedding.continuous).isClosed
  have hContr_closed : IsClosed (range D_contr.disc.framing) := (isCompact_range D_contr.disc.framing.continuous).isClosed
  have hMerid_closed : IsClosed (range D_merid.disc.framing) := (isCompact_range D_merid.disc.framing.continuous).isClosed
  let W_loc : Set M := U_room ∩ (range b_D.map)ᶜ ∩ C_avoidᶜ ∩ (range D_contr.disc.framing)ᶜ ∩
    (range D_merid.disc.framing)ᶜ ∩ (range b_merid.map)ᶜ ∩ K_farᶜ ∩ B_Fᶜ
  have hWloc_open : IsOpen W_loc :=
    ((((((hU_open.inter hbD_closed.isOpen_compl).inter hC_cpt.isClosed.isOpen_compl).inter
      hContr_closed.isOpen_compl).inter hMerid_closed.isOpen_compl).inter
      hbM_closed.isOpen_compl).inter hKfar_closed.isOpen_compl).inter hBF_closed.isOpen_compl
  have hDyD_Wloc : D.disc.extMap (euc2ProdToEuc4 (y_D, 0)) ∈ W_loc :=
    ⟨⟨⟨⟨⟨⟨⟨hDyD_U, hDyD_not_bD⟩, hDyD_notC⟩, hDyD_not_contr⟩, hDyD_not_merid⟩, hDyD_not_bMerid⟩,
      hDyD_not_Kfar⟩, hDyD_not_BF⟩
  obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := Metric.isOpen_iff.mp
    (hWloc_open.preimage D.disc.contMDiff_extMap.continuous) (euc2ProdToEuc4 (y_D, 0)) hDyD_Wloc
  let δ₀ : ℝ := min (min ((1 - ‖y_D‖) / 4) (r_inj / 8)) (r_w / 8)
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < 1 - ‖y_D‖ := sub_pos.mpr (mem_ball_zero_iff.mp hy_D)
    dsimp only [δ₀]; positivity
  have hδ₀_bdy : ‖y_D‖ + 2 * δ₀ < 1 := by
    have hle : δ₀ ≤ (1 - ‖y_D‖) / 4 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [mem_ball_zero_iff.mp hy_D]
  have hδ₀_inj : 2 * δ₀ < r_inj / 2 := by
    have hle : δ₀ ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hδ₀_w : 2 * δ₀ < r_w / 2 := by
    have hle : δ₀ ≤ r_w / 8 := min_le_right _ _
    linarith
  let ρ_w : ℝ := min 1 (min (r_inj / 4) (r_w / 4))
  have hρw_pos : 0 < ρ_w := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hρw_le1 : ρ_w ≤ 1 := min_le_left _ _
  have hρw_inj : ρ_w < r_inj := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hρw_w : ρ_w < r_w / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hBox_in_Wloc : ∀ (u w : Euc2), ‖u - y_D‖ ≤ 3 / 2 * δ₀ → ‖w‖ ≤ ρ_w →
      D.disc.extMap (euc2ProdToEuc4 (u, w)) ∈ W_loc := fun u w hu hw => by
    apply hr_w_sub
    rw [Metric.mem_ball, dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u w y_D 0
    rw [sub_zero] at hle
    linarith
  -- Step 2: Compact avoidance set `C_sub := C_avoid ∪ (D.disc.core '' {x | δ₀ ≤ ‖x.1 - y_D‖})`!
  let K_Dout : Set M := D.disc.core '' {x : ClosedD2 | δ₀ ≤ ‖(x : Euc2) - y_D‖}
  have hKDout_cpt : IsCompact K_Dout :=
    (isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)).isCompact.image
      D.disc.core.continuous
  have hKDout_disj_arc : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) K_Dout := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨x, hxδ, hEq⟩
    have hxy := hD_avoid_arc x (hEq.symm ▸ hx)
    have hxδ' : δ₀ ≤ ‖(x : Euc2) - y_D‖ := hxδ
    rw [hxy, sub_self, norm_zero] at hxδ'
    linarith
  have hBdyM_disj_KDout : Disjoint (range b_merid.map) K_Dout :=
    hD_disj_Vseam.symm.mono hVseam_bdy (image_subset_range _ _)
  let C_sub : Set M := C_avoid ∪ K_Dout
  have hCsub_cpt : IsCompact C_sub := hC_cpt.union hKDout_cpt
  -- Step 3: Pick `ρ_sub ∈ (0, ρ_w]` so `b_sub1` avoids `range F.core`, then build `D_s1` and embedded `D_sub1`!
  have hBdyCore_disj_F : Disjoint (D.disc.core '' {x : ClosedD2 | ‖(x : Euc2) - y_D‖ = δ₀}) (range F.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxδ, rfl⟩ ⟨u, hu⟩
    have hxδ' : ‖(x : Euc2) - y_D‖ = δ₀ := hxδ
    by_cases huOZ : (u : Euc2) ∈ OpenD2 \ Z
    · have hxy := hD_avoid_arc x ⟨u.1, huOZ, (bridge_core_eq_discCoreMap4D F u).symm.trans hu⟩
      rw [hxy, sub_self, norm_zero] at hxδ'; linarith
    · have huBF : F.core u ∈ B_F := by
        refine ⟨u, ?_, rfl⟩
        by_contra hnot
        rcases not_or.mp hnot with ⟨hnotZ, hnot1⟩
        exact huOZ ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hnot1), hnotZ⟩
      have hxW : D.disc.core x ∈ W_loc := by
        rw [bridge_core_eq_discCoreMap4D D.disc]
        exact hBox_in_Wloc x.1 0 (by linarith) (by simp [hρw_pos.le])
      exact hxW.2 (hu ▸ huBF)
  have hFcore_closed : IsClosed (range F.core) := (isCompact_range F.core.continuous).isClosed
  let S_ring : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | ‖u - y_D‖ = δ₀} ×ˢ {(0 : Euc2)})
  have hSring_cpt : IsCompact S_ring := by
    have hsp : IsCompact {u : Euc2 | ‖u - y_D‖ = δ₀} := by
      have : {u : Euc2 | ‖u - y_D‖ = δ₀} = Metric.sphere y_D δ₀ := by
        ext u; rw [Metric.mem_sphere, dist_eq_norm]; rfl
      rw [this]; exact isCompact_sphere _ _
    exact (hsp.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hSring_sub : S_ring ⊆ D.disc.extMap ⁻¹' (range F.core)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    have hu' : ‖u - y_D‖ = δ₀ := hu
    have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      have htri := norm_sub_norm_le u y_D
      linarith [hδ₀_bdy, hu', htri])
    change discCoreMap4D D.disc u ∉ range F.core
    rw [← bridge_core_eq_discCoreMap4D D.disc ⟨u, hu_in⟩]
    exact Set.disjoint_left.mp hBdyCore_disj_F ⟨⟨u, hu_in⟩, hu', rfl⟩
  obtain ⟨η_ring, hηr_pos, hηr_sub⟩ := hSring_cpt.exists_thickening_subset_open
    (hFcore_closed.isOpen_compl.preimage D.disc.contMDiff_extMap.continuous) hSring_sub
  let ρ_sub : ℝ := min ρ_w (η_ring / 2)
  have hρsub_pos : 0 < ρ_sub := lt_min hρw_pos (half_pos hηr_pos)
  have hρsub_le_w : ρ_sub ≤ ρ_w := min_le_left _ _
  have hρsub_le1 : ρ_sub ≤ 1 := hρsub_le_w.trans hρw_le1
  obtain ⟨D_s1, hDs1_out, hDs1_in, hDs1_coreMap, hDs1_coreEq, hDs1_rng, hDs1_open, _⟩ :=
    bridge_local_normalShrink_ball D hδ₀_pos hδ₀_bdy hρsub_pos hρsub_le1
  have hSub1_in_Wloc : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_s1.disc.extMap (affDisc4D y_D δ₀ z) ∈ W_loc := fun z hz1 hz2 => by
    have h1 : ‖(euc4ToEuc2Prod (affDisc4D y_D δ₀ z)).1 - y_D‖ ≤ 3 / 2 * δ₀ := by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]; nlinarith
    rw [hDs1_in _ h1]
    apply hBox_in_Wloc _ _ h1
    simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos hρsub_pos]
    nlinarith [hρsub_le_w]
  have hSub1_inj : InjOn (D_s1.disc.extMap ∘ affDisc4D y_D δ₀)
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    have h1 : ‖(euc4ToEuc2Prod (affDisc4D y_D δ₀ z₁)).1 - y_D‖ ≤ 3 / 2 * δ₀ := by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]; nlinarith [hz₁.1]
    have h2 : ‖(euc4ToEuc2Prod (affDisc4D y_D δ₀ z₂)).1 - y_D‖ ≤ 3 / 2 * δ₀ := by
      simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]; nlinarith [hz₂.1]
    change D_s1.disc.extMap (affDisc4D y_D δ₀ z₁) = D_s1.disc.extMap (affDisc4D y_D δ₀ z₂) at hEq
    rw [hDs1_in _ h1, hDs1_in _ h2] at hEq
    have hm1 : euc2ProdToEuc4 ((euc4ToEuc2Prod (affDisc4D y_D δ₀ z₁)).1,
        ρ_sub • (euc4ToEuc2Prod (affDisc4D y_D δ₀ z₁)).2) ∈
        euc2ProdToEuc4 '' (Metric.ball y_D r_inj ×ˢ Metric.ball (0 : Euc2) r_inj) :=
      ⟨_, ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith),
        Metric.mem_ball.mpr (by
          rw [dist_zero_right, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos hρsub_pos]; nlinarith [hz₁.2, hρsub_le_w, hρw_inj])⟩, rfl⟩
    have hm2 : euc2ProdToEuc4 ((euc4ToEuc2Prod (affDisc4D y_D δ₀ z₂)).1,
        ρ_sub • (euc4ToEuc2Prod (affDisc4D y_D δ₀ z₂)).2) ∈
        euc2ProdToEuc4 '' (Metric.ball y_D r_inj ×ˢ Metric.ball (0 : Euc2) r_inj) :=
      ⟨_, ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith),
        Metric.mem_ball.mpr (by
          rw [dist_zero_right, affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos hρsub_pos]; nlinarith [hz₂.2, hρsub_le_w, hρw_inj])⟩, rfl⟩
    have he := hD_inj_ball hm1 hm2 hEq
    have he' := congrArg euc4ToEuc2Prod he
    simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at he'
    have huEq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 :=
      smul_right_injective Euc2 hδ₀_pos.ne' (add_left_cancel he'.1)
    have hwEq : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 :=
      smul_right_injective Euc2 hρsub_pos.ne' he'.2
    have hp : euc4ToEuc2Prod z₁ = euc4ToEuc2Prod z₂ := Prod.ext huEq hwEq
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, hp]
  have hHandle_in_box : ∀ p : StandardHandle,
      handleToEuc4 p ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun p =>
    ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
     by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  let b_sub1_map : attachingRegion → M := fun q => D_s1.disc.extMap (affDisc4D y_D δ₀ (handleToEuc4 q.1))
  have hb1_cont : Continuous b_sub1_map :=
    D_s1.disc.contMDiff_extMap.continuous.comp ((contDiff_affDisc4D y_D δ₀).continuous.comp
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
  have hb1_inj : Injective b_sub1_map := fun q₁ q₂ hEq =>
    Subtype.ext (isEmbedding_handleToEuc4.injective (hSub1_inj (hHandle_in_box q₁.1) (hHandle_in_box q₂.1) hEq))
  let b_sub1 : FramedDiskBoundary M K :=
    { map := b_sub1_map
      isEmbedding := (hb1_cont.isClosedEmbedding hb1_inj).isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨q, hq⟩ => hq ▸ Set.disjoint_left.mp hU_K
        (hSub1_in_Wloc (handleToEuc4 q.1) (hHandle_in_box q.1).1 (hHandle_in_box q.1).2).1.1.1.1.1.1.1 }
  let disc_sub1 : CInfFramedDisc b_sub1 :=
    { framing := ⟨fun p => D_s1.disc.extMap (affDisc4D y_D δ₀ (handleToEuc4 p)),
        D_s1.disc.contMDiff_extMap.continuous.comp ((contDiff_affDisc4D y_D δ₀).continuous.comp
          isEmbedding_handleToEuc4.continuous)⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ => hp ▸ Set.disjoint_left.mp hU_K
        (hSub1_in_Wloc (handleToEuc4 p) (hHandle_in_box p).1 (hHandle_in_box p).2).1.1.1.1.1.1.1
      locally_injective := fun _ => ⟨univ, Filter.univ_mem, fun p₁ _ p₂ _ hEq =>
        isEmbedding_handleToEuc4.injective (hSub1_inj (hHandle_in_box p₁) (hHandle_in_box p₂) hEq)⟩
      extMap := D_s1.disc.extMap ∘ affDisc4D y_D δ₀
      contMDiff_extMap := D_s1.disc.contMDiff_extMap.comp (contDiff_affDisc4D y_D δ₀).contMDiff
      extMap_eq := fun _ => rfl }
  have hdisc_sub1_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (disc_sub1.extMap (handleToEuc4 p)) ∘ disc_sub1.extMap) (handleToEuc4 p)) := fun p => by
    let p_in : StandardHandle :=
      (⟨y_D + δ₀ • p.1.1, mem_closedBall_zero_iff.mpr (by
        calc ‖y_D + δ₀ • p.1.1‖ ≤ ‖y_D‖ + ‖δ₀ • p.1.1‖ := norm_add_le _ _
          _ = ‖y_D‖ + δ₀ * ‖p.1.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
          _ ≤ ‖y_D‖ + δ₀ := by nlinarith [mem_closedBall_zero_iff.mp p.1.2]
          _ ≤ 1 := by linarith)⟩, p.2)
    have haff_eq : affDisc4D y_D δ₀ (handleToEuc4 p) = handleToEuc4 p_in := by
      simp [affDisc4D, handleToEuc4, p_in, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcomp : chartAt Euc4 (disc_sub1.extMap (handleToEuc4 p)) ∘ disc_sub1.extMap =
        (chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 p_in)) ∘ D_s1.disc.extMap) ∘ affDisc4D y_D δ₀ := by
      funext z; change chartAt Euc4 (D_s1.disc.extMap (affDisc4D y_D δ₀ (handleToEuc4 p))) _ = _; rw [haff_eq]; rfl
    rw [hcomp]
    have hDs1_diff : DifferentiableAt ℝ (chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 p_in)) ∘ D_s1.disc.extMap)
        (affDisc4D y_D δ₀ (handleToEuc4 p)) := by
      rw [haff_eq]
      let c := chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 p_in))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 p_in)
            D_s1.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    rw [fderiv_comp _ hDs1_diff ((contDiff_affDisc4D y_D δ₀).differentiable (by simp) _), haff_eq]
    exact (D_s1.bij_fderiv p_in).comp (affDisc4D_bijective_fderiv y_D hδ₀_pos.ne' (handleToEuc4 p))
  have hdisc_sub1_open_disj_b : Disjoint (disc_sub1.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_sub1.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have heq := isEmbedding_handleToEuc4.injective (hSub1_inj (hHandle_in_box p) (hHandle_in_box q.1) hq.symm)
    have hnorm : ‖(p.1 : Euc2)‖ = 1 := by rw [heq]; exact mem_sphere_zero_iff_norm.mp q.2
    linarith [mem_ball_zero_iff.mp hp]
  let D_sub1 : SmoothCap4D b_sub1 := ⟨disc_sub1, hdisc_sub1_bij, hdisc_sub1_open_disj_b⟩
  have hDsub1_inj : Injective D_sub1.disc.framing := fun p₁ p₂ hEq =>
    isEmbedding_handleToEuc4.injective (hSub1_inj (hHandle_in_box p₁) (hHandle_in_box p₂) hEq)
  have hDsub1_core_eq : ∀ u : Euc2, discCoreMap4D D_sub1.disc u = discCoreMap4D D.disc (y_D + δ₀ • u) := fun u => by
    change D_s1.disc.extMap (affDisc4D y_D δ₀ (euc2ProdToEuc4 (u, 0))) = _
    simp only [affDisc4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact congrFun hDs1_coreMap (y_D + δ₀ • u)
  have hDsub1_rng_Wloc : range D_sub1.disc.framing ⊆ W_loc := by
    rintro _ ⟨p, rfl⟩
    exact hSub1_in_Wloc (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
  have hb1_disj_F : Disjoint (range b_sub1.map) (range F.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hF
    have h1 : ‖(euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).1 - y_D‖ = δ₀ := by
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos, mem_sphere_zero_iff_norm.mp q.2, mul_one]
    change D_s1.disc.extMap (affDisc4D y_D δ₀ (handleToEuc4 q.1)) ∈ range F.core at hF
    rw [hDs1_in _ (by linarith)] at hF
    have hmem : euc2ProdToEuc4 ((euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).1,
        ρ_sub • (euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).2) ∈ Metric.thickening η_ring S_ring := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).1, 0),
        ⟨(_, 0), ⟨h1, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le (euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).1
        (ρ_sub • (euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).2)
        (euc4ToEuc2Prod (affDisc4D y_D δ₀ (handleToEuc4 q.1))).1 0
      simp only [sub_self, norm_zero, zero_add, sub_zero, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        norm_smul, Real.norm_eq_abs, abs_of_pos hρsub_pos] at hle
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hρ_lt : ρ_sub ≤ η_ring / 2 := min_le_right _ _
      have hq2_le1 : ‖(q.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2.2
      nlinarith [hle, hρ_lt, hq2_le1, hρsub_pos, hηr_pos]
    exact hηr_sub hmem hF
  have hDsub1_cpt : IsCompact (range D_sub1.disc.framing) := isCompact_range D_sub1.disc.framing.continuous
  let V_seam1 : Set M := V_seam ∩ (range D_sub1.disc.framing)ᶜ
  have hVseam1_open : IsOpen V_seam1 := hVseam_open.inter hDsub1_cpt.isClosed.isOpen_compl
  have hVseam1_bdy : range b_merid.map ⊆ V_seam1 := fun y hy =>
    ⟨hVseam_bdy hy, fun hd => (hDsub1_rng_Wloc hd).1.1.2 hy⟩
  have hVseam1_K : Disjoint V_seam1 K := hVseam_K.mono_left inter_subset_left
  -- Step 5: Apply `bridge_exterior_eliminate_crossing_ST` to `D_sub1` at `y_sub = 0`!
  have hDsub1_DF_eq : discCoreMap4D D_sub1.disc 0 = discCoreMap4D F x_start := by
    rw [hDsub1_core_eq, smul_zero, add_zero]; exact hDF_eq
  have hDsub1_DF_tr : manifoldTransverseSign4D orient (discCoreMap4D D_sub1.disc) (discCoreMap4D F) 0 x_start ≠ 0 := by
    have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D.disc) :=
      D.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    let ψ_aff : Euc2 → Euc2 := fun u => y_D + δ₀ • u
    have hD_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D.disc (ψ_aff 0)) ∘ discCoreMap4D D.disc)
        (ψ_aff 0) := by
      let c := chartAt Euc4 (discCoreMap4D D.disc (ψ_aff 0))
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ hsm.contMDiffAt)).differentiableAt (by simp)
    have haff_diff : DifferentiableAt ℝ ψ_aff 0 :=
      (differentiableAt_const y_D).add (differentiableAt_id.const_smul δ₀)
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ ψ_aff 0).toLinearMap := by
      have hfd : fderiv ℝ ψ_aff 0 = δ₀ • ContinuousLinearMap.id ℝ Euc2 :=
        ((hasFDerivAt_const y_D (0 : Euc2)).add ((hasFDerivAt_id (0 : Euc2)).const_smul δ₀)).fderiv.trans (by simp)
      rw [hfd, det_euc2_clm_eq]; simp [stdE0_2D, stdE1_2D]; positivity
    have hcomp_eq : discCoreMap4D D_sub1.disc = discCoreMap4D D.disc ∘ ψ_aff :=
      funext hDsub1_core_eq
    rw [hcomp_eq, manifoldTransverseSign4D_comp_diffeo_left orient hD_diff haff_diff hdet_pos.ne',
      ite_eq_left hdet_pos, one_mul]
    simpa only [ψ_aff, smul_zero, add_zero] using hDF_transv
  have hDsub1_avoid_arc : ∀ x : ClosedD2, D_sub1.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = 0 := by
    intro x hx
    let x' : ClosedD2 := ⟨y_D + δ₀ • x.1, mem_closedBall_zero_iff.mpr (by
      calc ‖y_D + δ₀ • x.1‖ ≤ ‖y_D‖ + ‖δ₀ • x.1‖ := norm_add_le _ _
        _ = ‖y_D‖ + δ₀ * ‖x.1‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₀_pos]
        _ ≤ ‖y_D‖ + δ₀ := by nlinarith [mem_closedBall_zero_iff.mp x.2]
        _ ≤ 1 := by linarith)⟩
    have hEq : D_sub1.disc.core x = D.disc.core x' := by
      rw [bridge_core_eq_discCoreMap4D D_sub1.disc, bridge_core_eq_discCoreMap4D D.disc, hDsub1_core_eq]
    have hxy := hD_avoid_arc x' (hEq ▸ hx)
    change y_D + δ₀ • x.1 = y_D at hxy
    have h0 : δ₀ • x.1 = 0 := by simpa using congrArg (· - y_D) hxy
    exact (smul_eq_zero.mp h0).resolve_left hδ₀_pos.ne'
  obtain ⟨D_sub_out, ρ_s, hρs_pos, hρs_ball, hDso_open_U, hDso_rng, hDso_out_core, hDso_in_core,
      ⟨R_col, hRcol_lt, hRcol_eq⟩, hDso_sign, _, _, _, hDso_elim⟩ :=
    bridge_exterior_eliminate_crossing_ST orient F hF_bij D_sub1
      (fun x y hxy hEq => absurd (Prod.mk.inj (hDsub1_inj hEq)).1 hxy)
      (finite_empty.subset fun p hp => absurd (Prod.mk.inj (hDsub1_inj hp.2)).1 hp.1)
      (fun x y _ hxy _ _ hEq => absurd (Prod.mk.inj (hDsub1_inj hEq)).1 hxy)
      D_merid hM_inj D_contr hC_disj_M hC_transv hC_fin hC_nt hC_bal
      hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z (Metric.mem_ball_self zero_lt_one)
      hDsub1_DF_eq hDsub1_DF_tr hMF_eq hMF_transv hF_arc_inj hF_no_self hDsub1_avoid_arc
      (fun x hx hEq => hx (congrArg Subtype.val (Prod.mk.inj (hDsub1_inj hEq)).1))
      hM_only hM_only_all hM_col_avoid_arc hM_col_avoid_F hC_avoid_arc
      V_seam1 hVseam1_open hVseam1_bdy hVseam1_K hBdy_avoid_arc
      (hVseam_avoid_F.mono_left inter_subset_left)
      (Set.disjoint_left.mpr fun _ hx hc => (hDsub1_rng_Wloc (D_sub1.disc.range_core_subset hx)).1.1.1.1.2 (D_contr.disc.range_core_subset hc))
      (Set.disjoint_left.mpr fun _ hx hm => (hDsub1_rng_Wloc (D_sub1.disc.range_core_subset hx)).1.1.1.2 hm)
      (Set.disjoint_left.mpr fun _ hx hv => hv.2 (D_sub1.disc.range_core_subset hx))
      (by rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hc; exact (hDsub1_rng_Wloc ⟨q.1, rfl⟩).1.1.1.1.2 hc)
      (by rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hm; exact (hDsub1_rng_Wloc ⟨q.1, rfl⟩).1.1.1.2 hm)
      (by rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ hv; exact hv.2 ⟨q.1, rfl⟩)
      (hb1_disj_F.mono_right (by rintro _ ⟨u, hu, rfl⟩; exact ⟨⟨u, ball_subset_closedBall hu.1⟩, bridge_core_eq_discCoreMap4D F ⟨u, ball_subset_closedBall hu.1⟩⟩))
      hCsub_cpt (hC_disj.union_right hKDout_disj_arc) (hBdy_avoid_C.union_right hBdyM_disj_KDout)
      hU_open (fun _ hx => (hDsub1_rng_Wloc (image_subset_range _ _ hx)).1.1.1.1.1.1.1)
      hContr_U hMerid_U (inter_subset_left.trans hVseam_U) hFarc_U
  -- Step 6: Direct `s_half + wSq15` smooth pasting of `D_sub_out` into `D_s1`!
  let R_c : ℝ := max (1 / 2) R_col
  have hRc_pos : 0 < R_c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hRc_lt1 : R_c < 1 := max_lt (by norm_num) hRcol_lt
  let r_mid : ℝ := ((1 + R_c) / 2) * δ₀
  let s_half : Euc2 → ℝ := fun u =>
    1 / 2 + (1 / 2 : ℝ) * Real.smoothTransition ((‖u - y_D‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
  have hden_pos : 0 < (2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2 := by nlinarith
  have hshalf_cd : ContDiff ℝ ∞ s_half := by
    have hnsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - y_D‖ ^ 2) := (contDiff_id.sub contDiff_const).norm_sq ℝ
    exact contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)))
  have hshalf_bounds : ∀ u : Euc2, 1 / 2 ≤ s_half u ∧ s_half u ≤ 1 := fun u => by
    have ht0 := Real.smoothTransition.nonneg ((‖u - y_D‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
    have ht1 := Real.smoothTransition.le_one ((‖u - y_D‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2))
    dsimp only [s_half]; constructor <;> nlinarith
  have hshalf_half : ∀ u : Euc2, ‖u - y_D‖ ≤ 3 / 2 * δ₀ → s_half u = 1 / 2 := fun u hu => by
    dsimp only [s_half]
    have hle : (‖u - y_D‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - y_D)]) hden_pos.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hshalf_one : ∀ u : Euc2, 2 * δ₀ ≤ ‖u - y_D‖ → s_half u = 1 := fun u hu => by
    dsimp only [s_half]
    have hge : 1 ≤ (‖u - y_D‖ ^ 2 - (3 / 2 * δ₀) ^ 2) / ((2 * δ₀) ^ 2 - (3 / 2 * δ₀) ^ 2) := by
      rw [one_le_div hden_pos]; nlinarith [norm_nonneg (u - y_D)]
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; norm_num
  have hw_half_le1 : ∀ w : Euc2, ‖(1 / 2 : ℝ) • wSq15 w‖ ≤ 1 := fun w => by
    have h2 : ‖wSq15 w‖ ^ 2 ≤ 2 := wSq15_norm_sq_le_two w
    have hlt2 : ‖wSq15 w‖ ≤ 3 / 2 := by nlinarith [norm_nonneg (wSq15 w)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
  let rawIn : Euc4 → M := fun z =>
    D_sub_out.disc.extMap (affDisc4DInv y_D δ₀ (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod z).2)))
  let rawOut : Euc4 → M := fun z =>
    D_s1.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s_half (euc4ToEuc2Prod z).1 • wSq15 (euc4ToEuc2Prod z).2))
  let F_out : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - y_D‖ < r_mid then rawIn z else rawOut z
  have hmatch_ann : ∀ z : Euc4, R_c * δ₀ < ‖(euc4ToEuc2Prod z).1 - y_D‖ →
      ‖(euc4ToEuc2Prod z).1 - y_D‖ < δ₀ → rawIn z = rawOut z := fun z hlo hhi => by
    let u' : Euc2 := δ₀⁻¹ • ((euc4ToEuc2Prod z).1 - y_D)
    have hu'_norm : ‖u'‖ = ‖(euc4ToEuc2Prod z).1 - y_D‖ / δ₀ := by
      dsimp only [u']; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div]
    have hu'_ge : R_col ≤ ‖u'‖ := by
      rw [hu'_norm, le_div_iff₀ hδ₀_pos]
      have : R_col ≤ R_c := le_max_right _ _; nlinarith
    have hu'_le1 : ‖u'‖ ≤ 1 := by rw [hu'_norm, div_le_one hδ₀_pos]; exact hhi.le
    let p : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'_le1⟩,
      ⟨(1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hw_half_le1 _)⟩)
    have haff_inv : affDisc4DInv y_D δ₀ (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod z).2)) =
        handleToEuc4 p := by
      simp [affDisc4DInv, handleToEuc4, p, u', euc4ToEuc2Prod_euc2ProdToEuc4]
    have haff_fwd : affDisc4D y_D δ₀ (handleToEuc4 p) =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • wSq15 (euc4ToEuc2Prod z).2) := by
      rw [← haff_inv]; exact affDisc4D_rightInv y_D hδ₀_pos.ne' _
    dsimp only [rawIn, rawOut]
    rw [haff_inv, D_sub_out.disc.extMap_eq, hRcol_eq p hu'_ge, ← D_sub1.disc.extMap_eq]
    change D_s1.disc.extMap (affDisc4D y_D δ₀ (handleToEuc4 p)) = _
    rw [haff_fwd, hshalf_half _ (by linarith)]
  have hev_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - y_D‖ < δ₀ → F_out =ᶠ[𝓝 z] rawIn := fun z hz => by
    have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1 - y_D‖ < δ₀} :=
      isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
    filter_upwards [hO.mem_nhds hz] with q hq
    dsimp only [F_out]; split_ifs with h1
    · rfl
    · push Not at h1
      exact (hmatch_ann q (by dsimp only [r_mid] at h1; nlinarith) hq).symm
  have hev_out : ∀ z : Euc4, R_c * δ₀ < ‖(euc4ToEuc2Prod z).1 - y_D‖ → F_out =ᶠ[𝓝 z] rawOut := fun z hz => by
    have hO : IsOpen {q : Euc4 | R_c * δ₀ < ‖(euc4ToEuc2Prod q).1 - y_D‖} :=
      isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
    filter_upwards [hO.mem_nhds hz] with q hq
    dsimp only [F_out]; split_ifs with h1
    · exact hmatch_ann q hq (by dsimp only [r_mid] at h1; nlinarith)
    · rfl
  have hrawIn_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawIn :=
    D_sub_out.disc.contMDiff_extMap.comp
      ((contDiff_affDisc4DInv y_D δ₀).comp
        (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
          ((wSq15_contDiff.comp euc4SndCLM.contDiff).const_smul (1 / 2 : ℝ))))).contMDiff
  have hrawOut_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ rawOut :=
    D_s1.disc.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
        ((hshalf_cd.comp euc4FstCLM.contDiff).smul (wSq15_contDiff.comp euc4SndCLM.contDiff)))).contMDiff
  have hFout_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out := fun z => by
    by_cases hz : ‖(euc4ToEuc2Prod z).1 - y_D‖ < δ₀
    · exact (hrawIn_cd z).congr_of_eventuallyEq (hev_in z hz)
    · exact (hrawOut_cd z).congr_of_eventuallyEq (hev_out z (by nlinarith [not_lt.mp hz]))
  have hHE1 : ∀ p : StandardHandle, (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := fun p =>
    congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (p.1.1, p.2.1))
  have hHE2 : ∀ p : StandardHandle, (euc4ToEuc2Prod (handleToEuc4 p)).2 = p.2.1 := fun p =>
    congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (p.1.1, p.2.1))
  have hFout_eq_D_out : ∀ p : StandardHandle, 2 * δ₀ ≤ ‖(p.1 : Euc2) - y_D‖ →
      F_out (handleToEuc4 p) = D.disc.framing p := fun p hp => by
    have hge : r_mid ≤ ‖(p.1 : Euc2) - y_D‖ := by dsimp only [r_mid]; nlinarith
    have hw1 : wSq15 (p.2 : Euc2) = (p.2 : Euc2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc2)])
    dsimp only [F_out, rawOut]
    rw [hHE1 p, hHE2 p, ite_eq_right (not_lt.mpr hge), hshalf_one _ hp, one_smul, hw1]
    exact (D_s1.disc.extMap_eq p).trans (hDs1_out p hp)
  have hFout_avoids_K : ∀ p : StandardHandle, F_out (handleToEuc4 p) ∉ K := fun p => by
    have hw1 : wSq15 (p.2 : Euc2) = (p.2 : Euc2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc2)])
    by_cases h1 : ‖(p.1 : Euc2) - y_D‖ < r_mid
    · dsimp only [F_out, rawIn]
      rw [hHE1 p, hHE2 p, ite_eq_left h1, hw1]
      let q : StandardHandle :=
        (⟨δ₀⁻¹ • (p.1.1 - y_D), mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]
          dsimp only [r_mid] at h1; nlinarith)⟩,
         ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      have hq : affDisc4DInv y_D δ₀ (euc2ProdToEuc4 (p.1.1, (1 / 2 : ℝ) • p.2.1)) = handleToEuc4 q := by
        simp [affDisc4DInv, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hq, D_sub_out.disc.extMap_eq]
      exact Set.disjoint_left.mp D_sub_out.disc.disjoint_K ⟨q, rfl⟩
    · dsimp only [F_out, rawOut]
      rw [hHE1 p, hHE2 p, ite_eq_right h1, hw1]
      let q : StandardHandle := (p.1, ⟨s_half p.1.1 • p.2.1, by
        have hb := hshalf_bounds p.1.1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      have hq : euc2ProdToEuc4 (p.1.1, s_half p.1.1 • p.2.1) = handleToEuc4 q := rfl
      rw [hq, D_s1.disc.extMap_eq]
      exact Set.disjoint_left.mp D_s1.disc.disjoint_K ⟨q, rfl⟩
  -- `bij_fderiv` for `F_out` on `StandardHandle`:
  have hdisc_out_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_out (handleToEuc4 p)) ∘ F_out) (handleToEuc4 p)) := fun p => by
    have hw_ev : ∀ᶠ z in 𝓝 (handleToEuc4 p), wSq15 (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 := by
      have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 5 / 4} :=
        isOpen_lt ((continuous_norm.comp euc4SndCLM.continuous).pow 2) continuous_const
      filter_upwards [hO.mem_nhds (by
        show ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ^ 2 < 5 / 4
        rw [hHE2 p]
        have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc2)])] with z hz
      exact wSq15_eq_of_norm_sq_le _ hz.le
    by_cases h1 : ‖(p.1 : Euc2) - y_D‖ < δ₀
    · let q : StandardHandle :=
        (⟨δ₀⁻¹ • (p.1.1 - y_D), mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]
          exact h1.le)⟩,
         ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
      let L_in : Euc4 → Euc4 := fun z => affDisc4DInv y_D δ₀ (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (1 / 2 : ℝ) • (euc4ToEuc2Prod z).2))
      have hLin_at : L_in (handleToEuc4 p) = handleToEuc4 q := by
        simp [L_in, affDisc4DInv, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hF_ev : F_out =ᶠ[𝓝 (handleToEuc4 p)] (D_sub_out.disc.extMap ∘ L_in) := by
        filter_upwards [hev_in (handleToEuc4 p) (by rw [hHE1 p]; exact h1), hw_ev] with z hz hwz
        rw [hz]; dsimp only [rawIn, L_in, Function.comp_apply]; rw [hwz]
      have hval_eq : F_out (handleToEuc4 p) = D_sub_out.disc.extMap (handleToEuc4 q) := by
        rw [hF_ev.self_of_nhds, Function.comp_apply, hLin_at]
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_out (handleToEuc4 p)) ∘ F_out) (handleToEuc4 p) =
          fderiv ℝ ((chartAt Euc4 (D_sub_out.disc.extMap (handleToEuc4 q)) ∘ D_sub_out.disc.extMap) ∘ L_in) (handleToEuc4 p) := by
        rw [hval_eq]
        exact (hF_ev.fun_comp (chartAt Euc4 (D_sub_out.disc.extMap (handleToEuc4 q)))).fderiv_eq
      rw [hfd_eq]
      have hDso_diff : DifferentiableAt ℝ (chartAt Euc4 (D_sub_out.disc.extMap (handleToEuc4 q)) ∘ D_sub_out.disc.extMap)
          (L_in (handleToEuc4 p)) := by
        rw [hLin_at]
        let c := chartAt Euc4 (D_sub_out.disc.extMap (handleToEuc4 q))
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 q)
              D_sub_out.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hLin_cd : ContDiff ℝ ∞ L_in :=
        (contDiff_affDisc4DInv y_D δ₀).comp (euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
          (euc4SndCLM.contDiff.const_smul (1 / 2 : ℝ))))
      have hLin_bij : Function.Bijective (fderiv ℝ L_in (handleToEuc4 p)) := by
        let L_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod (affDisc4D y_D δ₀ z)).1,
          (2 : ℝ) • (euc4ToEuc2Prod (affDisc4D y_D δ₀ z)).2)
        have hLinv_cd : ContDiff ℝ ∞ L_inv :=
          euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.comp (contDiff_affDisc4D y_D δ₀)).prodMk
            ((euc4SndCLM.contDiff.comp (contDiff_affDisc4D y_D δ₀)).const_smul 2))
        have hlinv : ∀ z, L_inv (L_in z) = z := fun z => by
          dsimp only [L_inv, L_in]
          rw [affDisc4D_rightInv y_D hδ₀_pos.ne', euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
        have hc := fderiv_comp (handleToEuc4 p) (hLinv_cd.differentiable (by simp) _) (hLin_cd.differentiable (by simp) _)
        rw [show L_inv ∘ L_in = id from funext hlinv, fderiv_id] at hc
        have hinj : Function.Injective (fderiv ℝ L_in (handleToEuc4 p)).toLinearMap := fun v₁ v₂ hv => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          have hv' : fderiv ℝ L_in (handleToEuc4 p) v₁ = fderiv ℝ L_in (handleToEuc4 p) v₂ := hv
          rw [ha, hb, hv']
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      rw [fderiv_comp _ hDso_diff (hLin_cd.differentiable (by simp) _), hLin_at]
      exact (D_sub_out.bij_fderiv q).comp hLin_bij
    · push Not at h1
      let q : StandardHandle := (p.1, ⟨s_half p.1.1 • p.2.1, by
        have hb := hshalf_bounds p.1.1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      let L_out : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s_half (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
      have hLout_at : L_out (handleToEuc4 p) = handleToEuc4 q := by
        simp [L_out, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hF_ev : F_out =ᶠ[𝓝 (handleToEuc4 p)] (D_s1.disc.extMap ∘ L_out) := by
        filter_upwards [hev_out (handleToEuc4 p) (by rw [hHE1 p]; nlinarith), hw_ev] with z hz hwz
        rw [hz]; dsimp only [rawOut, L_out, Function.comp_apply]; rw [hwz]
      have hval_eq : F_out (handleToEuc4 p) = D_s1.disc.extMap (handleToEuc4 q) := by
        rw [hF_ev.self_of_nhds, Function.comp_apply, hLout_at]
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_out (handleToEuc4 p)) ∘ F_out) (handleToEuc4 p) =
          fderiv ℝ ((chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 q)) ∘ D_s1.disc.extMap) ∘ L_out) (handleToEuc4 p) := by
        rw [hval_eq]
        exact (hF_ev.fun_comp (chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 q)))).fderiv_eq
      rw [hfd_eq]
      have hDs1_diff : DifferentiableAt ℝ (chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 q)) ∘ D_s1.disc.extMap)
          (L_out (handleToEuc4 p)) := by
        rw [hLout_at]
        let c := chartAt Euc4 (D_s1.disc.extMap (handleToEuc4 q))
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 q)
              D_s1.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hLout_cd : ContDiff ℝ ∞ L_out :=
        euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
          ((hshalf_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
      have hLout_bij : Function.Bijective (fderiv ℝ L_out (handleToEuc4 p)) := by
        let L_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (s_half (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
        have hLinv_cd : ContDiff ℝ ∞ L_inv :=
          euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
            (((hshalf_cd.comp euc4FstCLM.contDiff).inv fun z =>
              (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hshalf_bounds _).1).ne').smul euc4SndCLM.contDiff))
        have hlinv : ∀ z, L_inv (L_out z) = z := fun z => by
          dsimp only [L_inv, L_out]
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
            inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hshalf_bounds _).1).ne', one_smul]
          exact euc2ProdToEuc4_euc4ToEuc2Prod z
        have hc := fderiv_comp (handleToEuc4 p) (hLinv_cd.differentiable (by simp) _) (hLout_cd.differentiable (by simp) _)
        rw [show L_inv ∘ L_out = id from funext hlinv, fderiv_id] at hc
        have hinj : Function.Injective (fderiv ℝ L_out (handleToEuc4 p)).toLinearMap := fun v₁ v₂ hv => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hc
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hc
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          have hv' : fderiv ℝ L_out (handleToEuc4 p) v₁ = fderiv ℝ L_out (handleToEuc4 p) v₂ := hv
          rw [ha, hb, hv']
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      rw [fderiv_comp _ hDs1_diff (hLout_cd.differentiable (by simp) _), hLout_at]
      exact (D_s1.bij_fderiv q).comp hLout_bij
  let disc_out : CInfFramedDisc b_D :=
    { framing := ⟨fun p => F_out (handleToEuc4 p), hFout_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => by
        have hge : 2 * δ₀ ≤ ‖(q.1.1 : Euc2) - y_D‖ := by
          have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          have htri := norm_sub_norm_le (q.1.1 : Euc2) y_D
          linarith [le_abs_self (‖(q.1.1 : Euc2)‖ - ‖y_D‖)]
        exact (hFout_eq_D_out q.1 hge).trans (D.disc.agrees_boundary q)
      disjoint_K := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ => hp ▸ hFout_avoids_K p
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hFout_cd.contMDiffAt (hdisc_out_bij p)
        exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hU_inj hp₁ hp₂ hEq)⟩
      extMap := F_out
      contMDiff_extMap := hFout_cd
      extMap_eq := fun _ => rfl }
  -- Framing range & open-base containment:
  have hdisc_out_in_U : ∀ p : StandardHandle, ‖(p.1 : Euc2) - y_D‖ < r_mid →
      disc_out.framing p ∈ U_room ∧ disc_out.framing p ∉ range b_D.map := fun p hp => by
    have hw1 : wSq15 (p.2 : Euc2) = (p.2 : Euc2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc2)])
    change F_out (handleToEuc4 p) ∈ U_room ∧ F_out (handleToEuc4 p) ∉ range b_D.map
    dsimp only [F_out, rawIn]
    rw [hHE1 p, hHE2 p, ite_eq_left hp, hw1]
    let q : StandardHandle :=
      (⟨δ₀⁻¹ • (p.1.1 - y_D), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]
        dsimp only [r_mid] at hp; nlinarith)⟩,
       ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    have hq_open : (q.1 : Euc2) ∈ OpenD2 := by
      rw [mem_ball_zero_iff]; dsimp only [q]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_lt_one hδ₀_pos]
      dsimp only [r_mid] at hp; nlinarith
    have hq : affDisc4DInv y_D δ₀ (euc2ProdToEuc4 (p.1.1, (1 / 2 : ℝ) • p.2.1)) = handleToEuc4 q := by
      simp [affDisc4DInv, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq, D_sub_out.disc.extMap_eq]
    have hmemU : D_sub_out.disc.framing q ∈ U_room := hDso_open_U ⟨q, hq_open, rfl⟩
    exact ⟨hmemU, Set.disjoint_left.mp hU_bD hmemU⟩
  have hdisc_out_ge_rng : ∀ p : StandardHandle, r_mid ≤ ‖(p.1 : Euc2) - y_D‖ →
      disc_out.framing p ∈ range D.disc.framing ∧
      ((p.1 : Euc2) ∈ OpenD2 → disc_out.framing p ∈ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    intro p hp
    have hw1 : wSq15 (p.2 : Euc2) = (p.2 : Euc2) :=
      wSq15_eq_of_norm_sq_le _ (by have h := mem_closedBall_zero_iff.mp p.2.2; nlinarith [norm_nonneg (p.2 : Euc2)])
    change F_out (handleToEuc4 p) ∈ range D.disc.framing ∧
      ((p.1 : Euc2) ∈ OpenD2 → F_out (handleToEuc4 p) ∈ D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    dsimp only [F_out, rawOut]
    rw [hHE1 p, hHE2 p, ite_eq_right (not_lt.mpr hp), hw1]
    let q : StandardHandle := (p.1, ⟨s_half p.1.1 • p.2.1, by
      have hb := hshalf_bounds p.1.1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hq : euc2ProdToEuc4 (p.1.1, s_half p.1.1 • p.2.1) = handleToEuc4 q := rfl
    rw [hq, D_s1.disc.extMap_eq]
    exact ⟨hDs1_rng ⟨q, rfl⟩, fun hpo => hDs1_open ⟨q, hpo, rfl⟩⟩
  have hdisc_out_open_disj_b : Disjoint (disc_out.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_D.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hb
    by_cases h1 : ‖(p.1 : Euc2) - y_D‖ < r_mid
    · exact (hdisc_out_in_U p h1).2 hb
    · exact Set.disjoint_left.mp D.open_disj_bdy ((hdisc_out_ge_rng p (not_lt.mp h1)).2 hp) hb
  let D_out : SmoothCap4D b_D := ⟨disc_out, hdisc_out_bij, hdisc_out_open_disj_b⟩
  -- Core formulas for `D_out`:
  have hDout_core_ge : ∀ x : ClosedD2, δ₀ ≤ ‖(x : Euc2) - y_D‖ → D_out.disc.core x = D.disc.core x := by
    intro x hx
    have hge : r_mid ≤ ‖(x : Euc2) - y_D‖ := by dsimp only [r_mid]; nlinarith
    change F_out (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.disc.core x
    dsimp only [F_out, rawOut]
    rw [hHE1 (x, ⟨0, mem_closedBall_self zero_le_one⟩), hHE2 (x, ⟨0, mem_closedBall_self zero_le_one⟩),
      ite_eq_right (not_lt.mpr hge), wSq15_zero, smul_zero]
    exact (D_s1.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).trans (hDs1_coreEq x)
  have hDout_core_lt : ∀ x : ClosedD2, (hx : ‖(x : Euc2) - y_D‖ < δ₀) →
      D_out.disc.core x = D_sub_out.disc.core ⟨δ₀⁻¹ • (x.1 - y_D), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]
        exact hx.le)⟩ := by
    intro x hx
    have hEq := (hev_in (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by rw [hHE1]; exact hx)).self_of_nhds
    change F_out (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [hEq]
    dsimp only [rawIn]
    rw [hHE1 (x, ⟨0, mem_closedBall_self zero_le_one⟩), hHE2 (x, ⟨0, mem_closedBall_self zero_le_one⟩),
      wSq15_zero, smul_zero]
    exact D_sub_out.disc.extMap_eq (⟨δ₀⁻¹ • (x.1 - y_D), _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Core localization & range containment:
  have hDout_core_loc : ∀ x : ClosedD2, D_out.disc.core x ≠ D.disc.core x → D_out.disc.core x ∈ U_room := by
    intro x hne
    have hlt : ‖(x : Euc2) - y_D‖ < δ₀ := by
      by_contra hge; exact hne (hDout_core_ge x (not_lt.mp hge))
    rw [hDout_core_lt x hlt]
    refine hDso_open_U ⟨(⟨δ₀⁻¹ • (x.1 - y_D), _⟩, ⟨0, mem_closedBall_self zero_le_one⟩), ?_, rfl⟩
    change δ₀⁻¹ • (x.1 - y_D) ∈ OpenD2
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_lt_one hδ₀_pos]
    exact hlt
  have hDout_rng : range D_out.disc.framing ⊆ range D.disc.framing ∪ U_room := by
    rintro _ ⟨p, rfl⟩
    by_cases h1 : ‖(p.1 : Euc2) - y_D‖ < r_mid
    · exact Or.inr (hdisc_out_in_U p h1).1
    · exact Or.inl (hdisc_out_ge_rng p (not_lt.mp h1)).1
  have hDout_open : D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases h1 : ‖(p.1 : Euc2) - y_D‖ < r_mid
    · exact Or.inr (hdisc_out_in_U p h1).1
    · exact Or.inl ((hdisc_out_ge_rng p (not_lt.mp h1)).2 hp)
  have hDout_in_core : ∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < δ₀ →
      D_out.disc.core x ∈ (D.disc.core '' Metric.ball ⟨y_D, ball_subset_closedBall hy_D⟩ δ₀) ∪
        (U_room \ C_avoid) ∪ range D_contr.disc.core ∪ range D_merid.disc.framing := by
    intro x hx
    rw [hDout_core_lt x hx]
    let x' : ClosedD2 := ⟨δ₀⁻¹ • (x.1 - y_D), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]; exact hx.le)⟩
    by_cases hρ : ρ_s ≤ ‖(x' : Euc2) - 0‖
    · rw [hDso_out_core x' hρ]
      have hEq : D_sub1.disc.core x' = D.disc.core x := by
        rw [bridge_core_eq_discCoreMap4D D_sub1.disc, bridge_core_eq_discCoreMap4D D.disc, hDsub1_core_eq]
        dsimp only [x']; rw [smul_smul, mul_inv_cancel₀ hδ₀_pos.ne', one_smul, add_sub_cancel]
      rw [hEq]
      exact Or.inl (Or.inl (Or.inl ⟨x, by rwa [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm], rfl⟩))
    · push Not at hρ
      rcases hDso_in_core x' hρ with (hUC | hC) | hM
      · exact Or.inl (Or.inl (Or.inr ⟨hUC.1, fun hc => hUC.2 (Or.inl hc)⟩))
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hM
  -- Cross-zone disjointness of `D_out.disc.core` between `{‖x - y_D‖ < δ₀}` and `{δ₀ ≤ ‖x - y_D‖}`:
  have hDout_cross_disj : ∀ x y : ClosedD2, ‖(x : Euc2) - y_D‖ < δ₀ → δ₀ ≤ ‖(y : Euc2) - y_D‖ →
      D_out.disc.core x ≠ D_out.disc.core y := by
    intro x y hx hy hEq
    rw [hDout_core_lt x hx, hDout_core_ge y hy] at hEq
    let x' : ClosedD2 := ⟨δ₀⁻¹ • (x.1 - y_D), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]; exact hx.le)⟩
    by_cases hρ : ρ_s ≤ ‖(x' : Euc2) - 0‖
    · rw [hDso_out_core x' hρ] at hEq
      have hxEq : D_sub1.disc.core x' = D.disc.core x := by
        rw [bridge_core_eq_discCoreMap4D D_sub1.disc, bridge_core_eq_discCoreMap4D D.disc, hDsub1_core_eq]
        dsimp only [x']; rw [smul_smul, mul_inv_cancel₀ hδ₀_pos.ne', one_smul, add_sub_cancel]
      by_cases hy_far : r_inj / 2 ≤ ‖(y : Euc2) - y_D‖
      · exact (hDsub1_rng_Wloc (D_sub1.disc.range_core_subset ⟨x', rfl⟩)).1.2 ⟨y, hy_far, hEq.symm⟩
      · push Not at hy_far
        rw [hxEq, bridge_core_eq_discCoreMap4D D.disc, bridge_core_eq_discCoreMap4D D.disc] at hEq
        have he := hD_inj_ball
          ⟨(x.1, 0), ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), Metric.mem_ball_self hr_inj_pos⟩, rfl⟩
          ⟨(y.1, 0), ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), Metric.mem_ball_self hr_inj_pos⟩, rfl⟩
          hEq
        have hxy : (x : Euc2) = y.1 := by
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) he
        rw [hxy] at hx; linarith
    · push Not at hρ
      rcases hDso_in_core x' hρ with (hUC | hC) | hM
      · exact hUC.2 (Or.inr ⟨y, hy, hEq.symm⟩)
      · exact Set.disjoint_left.mp hD_disj_contr ⟨y, hEq.symm⟩ (D_contr.disc.range_core_subset hC)
      · exact Set.disjoint_left.mp hD_disj_merid ⟨y, hEq.symm⟩ hM
  -- Self-transversality of `D_out`:
  have hDout_sign : ∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0 := by
    intro x y hxy hEq
    by_cases hx : ‖(x : Euc2) - y_D‖ < δ₀
    · have hy : ‖(y : Euc2) - y_D‖ < δ₀ := by
        by_contra hge; exact hDout_cross_disj x y hx (not_lt.mp hge) hEq
      let x' : ClosedD2 := ⟨δ₀⁻¹ • (x.1 - y_D), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]; exact hx.le)⟩
      let y' : ClosedD2 := ⟨δ₀⁻¹ • (y.1 - y_D), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]; exact hy.le)⟩
      let ψ : Euc2 → Euc2 := fun u => δ₀⁻¹ • (u - y_D)
      have hev_core : ∀ u : Euc2, ‖u - y_D‖ < δ₀ → discCoreMap4D D_out.disc =ᶠ[𝓝 u] (discCoreMap4D D_sub_out.disc ∘ ψ) := by
        intro u hu
        have hO : IsOpen {q : Euc2 | ‖q - y_D‖ < δ₀} := isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const
        filter_upwards [hO.mem_nhds hu] with q hq
        change F_out (euc2ProdToEuc4 (q, 0)) = _
        rw [(hev_in (euc2ProdToEuc4 (q, 0)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hq)).self_of_nhds]
        dsimp only [rawIn, ψ, Function.comp_apply, discCoreMap4D]
        simp [affDisc4DInv, euc4ToEuc2Prod_euc2ProdToEuc4, wSq15_zero]
      rw [manifoldTransverseSign4D_congr_nhds orient (hev_core x.1 hx) (hev_core y.1 hy)]
      have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_sub_out.disc) :=
        D_sub_out.disc.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hDso_diff : ∀ u : Euc2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_sub_out.disc u) ∘ discCoreMap4D D_sub_out.disc) u := fun u => by
        let c := chartAt Euc4 (discCoreMap4D D_sub_out.disc u)
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp u hsm.contMDiffAt)).differentiableAt (by simp)
      have hψ_diff : ∀ u : Euc2, DifferentiableAt ℝ ψ u := fun u =>
        (differentiableAt_id.sub (differentiableAt_const y_D)).const_smul δ₀⁻¹
      have hdet_pos : ∀ u : Euc2, 0 < LinearMap.det (fderiv ℝ ψ u).toLinearMap :=
        det_fderiv_affInv2D_pos y_D hδ₀_pos
      have hEq' : D_sub_out.disc.core x' = D_sub_out.disc.core y' := by
        rw [← hDout_core_lt x hx, ← hDout_core_lt y hy]; exact hEq
      have hEq_core : discCoreMap4D D_sub_out.disc (ψ x.1) = discCoreMap4D D_sub_out.disc (ψ y.1) := by
        rw [← bridge_core_eq_discCoreMap4D D_sub_out.disc x', ← bridge_core_eq_discCoreMap4D D_sub_out.disc y']
        exact hEq'
      rw [manifoldTransverseSign4D_comp_diffeo_left orient (hDso_diff (ψ x.1)) (hψ_diff x.1) (hdet_pos x.1).ne',
        ite_eq_left (hdet_pos x.1), one_mul]
      have hdiff_r : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_sub_out.disc (ψ x.1)) ∘ discCoreMap4D D_sub_out.disc) (ψ y.1) := by
        rw [hEq_core]; exact hDso_diff (ψ y.1)
      rw [manifoldTransverseSign4D_comp_diffeo_right orient hdiff_r (hψ_diff y.1) (hdet_pos y.1).ne',
        ite_eq_left (hdet_pos y.1), one_mul]
      have hxy' : x' ≠ y' := fun hs => by
        have hval : δ₀⁻¹ • (x.1 - y_D) = δ₀⁻¹ • (y.1 - y_D) := congrArg Subtype.val hs
        have hsub := smul_right_injective Euc2 (inv_ne_zero hδ₀_pos.ne') hval
        exact hxy (Subtype.ext (sub_left_inj.mp hsub))
      exact hDso_sign x' y' hxy' hEq'
    · push Not at hx
      have hy : δ₀ ≤ ‖(y : Euc2) - y_D‖ := by
        by_contra hlt; exact hDout_cross_disj y x (not_le.mp hlt) hx hEq.symm
      have hev_out_core : ∀ u : Euc2, δ₀ ≤ ‖u - y_D‖ → discCoreMap4D D_out.disc =ᶠ[𝓝 u] discCoreMap4D D.disc := by
        intro u hu
        have hO : IsOpen {q : Euc2 | R_c * δ₀ < ‖q - y_D‖} := isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)
        filter_upwards [hO.mem_nhds (show R_c * δ₀ < ‖u - y_D‖ by nlinarith [hRc_lt1, hδ₀_pos, hu])] with q hq
        change F_out (euc2ProdToEuc4 (q, 0)) = _
        rw [(hev_out (euc2ProdToEuc4 (q, 0)) (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hq)).self_of_nhds]
        dsimp only [rawOut]
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, wSq15_zero, smul_zero]
        exact congrFun hDs1_coreMap q
      rw [manifoldTransverseSign4D_congr_nhds orient (hev_out_core x.1 hx) (hev_out_core y.1 hy)]
      rw [hDout_core_ge x hx, hDout_core_ge y hy] at hEq
      exact hD_sign x y hxy hEq
  -- Crossing elimination with `F`:
  have hDout_elim : ∀ x : ClosedD2, D_out.disc.core x ∈ range F.core →
      D_out.disc.core x ∉ range D_contr.disc.core →
      D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D := by
    intro x hxF hxC
    by_cases hx : ‖(x : Euc2) - y_D‖ < δ₀
    · rw [hDout_core_lt x hx] at hxF hxC
      let x' : ClosedD2 := ⟨δ₀⁻¹ • (x.1 - y_D), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ₀_pos, inv_mul_eq_div, div_le_one hδ₀_pos]; exact hx.le)⟩
      obtain ⟨hsubF, hx'ne⟩ := hDso_elim x' hxF hxC
      have hEq : D_sub1.disc.core x' = D.disc.core x := by
        rw [bridge_core_eq_discCoreMap4D D_sub1.disc, bridge_core_eq_discCoreMap4D D.disc, hDsub1_core_eq]
        dsimp only [x']; rw [smul_smul, mul_inv_cancel₀ hδ₀_pos.ne', one_smul, add_sub_cancel]
      refine ⟨hEq ▸ hsubF, fun hEqy => hx'ne ?_⟩
      change δ₀⁻¹ • (x.1 - y_D) = 0; rw [hEqy, sub_self, smul_zero]
    · push Not at hx
      rw [hDout_core_ge x hx] at hxF
      exact ⟨hxF, fun hEqy => by rw [hEqy, sub_self, norm_zero] at hx; linarith⟩
  exact ⟨D_out, δ₀, hδ₀_pos, hδ₀_bdy, hFout_eq_D_out, hDout_core_ge, hDout_core_loc,
    hDout_rng, hDout_open, hDout_in_core, hDout_sign, hDout_elim⟩

end BridgeExteriorTubing

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.bridge_orderedDPSet4D_sum_even
#print axioms Poincare4DModern.Core.bridge_discSelfInterSignSum_eq_add_of_equiv_sum
#print axioms Poincare4DModern.Core.bridge_discSelfInterSignSum_eq_add_pair_of_equiv_sum
#print axioms Poincare4DModern.Core.exists_v3_exterior_dual_contraction_disjSelf_ST
#print axioms Poincare4DModern.Core.bridge_exterior_eliminate_crossing_ST
#print axioms Poincare4DModern.Core.bridge_exterior_eliminate_crossing_inBall_ST
