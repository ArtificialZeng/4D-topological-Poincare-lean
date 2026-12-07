import Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D
import Poincare4DModern.Core.OAI_SwarmSep_AltBdyTwist_DiagGuide4D
import Poincare4DModern.Core.OAI_SwarmSep_V2Assembly_ExteriorCaps4D
import Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D

/-!
# Exterior Stage-2 Self-Intersection `±1` Shift & Sign-Sum Split (`OAI_SwarmSep_ExteriorStage24D`)

Combines the hot compiled exterior engines (`OAI_SwarmSep_ExteriorCollar4D`,
`OAI_SwarmSep_ExteriorTorus4D`, `OAI_SwarmSep_ExteriorSphere4D`,
`OAI_SwarmSep_AltBdyTwist_DiagGuide4D`, `OAI_SwarmSep_V2Assembly_ExteriorCaps4D`) to prove:

1. **Part 1 — Algebraic Sign-Sum Evenness & 4-Block Additivity**:
   - `ext_orderedDPSet4D_sum_even`: `2 ∣ ∑ p ∈ orderedDPSet4D, sign(p)`.
   - `ext_discSelfInterSignSum_eq_add_cross_pair`: exact split under a sign-preserving equivalence
     `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ⊕ (Bool × Q) ⊕ Bool ≃ orderedDPSet4D D'` where
     `Q` is cross-balanced (`∑ sign = 0`) and `Bool` contributes a single pair `(s, s)`.
   - `ext_discSelfInterSignSum_eq_add_pair`: corollary with `Q = PEmpty`.
2. **Part 2 — Pure `SmoothCap4D` `±1` Self-Intersection Shift (`ext_cap_shift_selfInter_pm1_of_disj_contr_ST`)**:
   Tubes `D_self` along the local diagonal guiding disc `F_aux` (from `exists_local_diag_guiding_disc_4d`)
   into `(D_merid', D_contr)` via `disc_tube_along_guiding_arc_into_cap_4d`, staying inside any
   prescribed open room `U_room`, fixing an outer collar identically, preserving self-transversality,
   finiteness, and triple-freeness, and shifting `discSelfInterSignSum` by any prescribed `δ ∈ {1, -1}`!
3. **Part 3 — V3 Height-2 Exterior `±1` Self-Intersection Shift (`ext_v3_cap_shift_selfInter_pm1_of_disj_dual_ST`)**:
   Wires `exists_v3_exterior_dual_contraction_ST` + `ext_cap_shift_selfInter_pm1_of_disj_contr_ST`
   on any V3 height-2 grope top cap `(k, i)` with core-disjoint dual `(k, dual i)`, shifting
   `discSelfInterSignSum` by any prescribed `δ ∈ {1, -1}` strictly inside `U_amb \ AllBodies`
   and avoiding any closed obstacle `Z_avoid` disjoint from the handle torus and dual frame.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Algebraic Sign-Sum Evenness & 4-Block Additivity -/

section ExtSignSumSplit

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The ordered double-point sign sum of any finite-DP 2D core map is even (via swap involution). -/
lemma ext_orderedDPSet4D_sum_even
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
      have hm : p ∈ orderedDPSet4D core := hfin.mem_toFinset.mp hp
      have hp1 : p.1 ∈ T := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hp2 : p.2 ∈ T := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
      have hne : rank p.1 ≠ rank p.2 := fun h => hm.2.2.1 (hrank_inj hp1 hp2 h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hSwap :
      (∑ p ∈ S₂, manifoldTransverseSign4D orient core core p.1 p.2) =
      (∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
      have hm : p ∈ orderedDPSet4D core := hfin.mem_toFinset.mp hpS
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hm.2.1, hm.1, hm.2.2.1.symm, hm.2.2.2.symm⟩, hlt⟩
    · intro p _ q _ hEq
      exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hlt⟩
      have hm : q ∈ orderedDPSet4D core := hfin.mem_toFinset.mp hqS
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr ⟨hm.2.1, hm.1, hm.2.2.1.symm, hm.2.2.2.symm⟩, hlt⟩,
        rfl⟩
    · intro p hp
      have hm : p ∈ orderedDPSet4D core := hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1
      exact (manifoldTransverseSign4D_symm orient core core p.1 p.2 hm.2.2.2).symm
  have hTot : (∑ p ∈ S, manifoldTransverseSign4D orient core core p.1 p.2) =
      2 * (∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2) := by
    rw [← hUnion, Finset.sum_union hDisj, hSwap, two_mul]
  exact ⟨∑ p ∈ S₁, manifoldTransverseSign4D orient core core p.1 p.2, hTot⟩

/-- 4-block additivity of `discSelfInterSignSum`:
under a bijection `(DP(D₁) ⊕ DP(D₂)) ⊕ ((Bool × Q) ⊕ Bool) ≃ DP(D')` preserving signs on `DP(D₁)`
and `DP(D₂)`, mapping `Bool × Q` to a zero-sum cross-balanced block (`ε_c * sq q`), and mapping
`Bool` to a single symmetric pair `(s, s)`, `discSelfInterSignSum D' = D₁ + D₂ + s`. -/
theorem ext_discSelfInterSignSum_eq_add_cross_pair
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    {Q : Type*} [Fintype Q] (sq : Q → ℤ) (ε_c s : ℤ)
    (hQ_zero : ∑ q : Q, sq q = 0)
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : ((orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕
        ((Bool × Q) ⊕ Bool)) ≃ orderedDPSet4D (discCoreMap4D D'))
    (hs₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hs₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2)
    (hsQ : ∀ (fl : Bool) (q : Q),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr (Sum.inl (fl, q)))).1.1 (e (Sum.inr (Sum.inl (fl, q)))).1.2 = ε_c * sq q)
    (hsPair : ∀ fl : Bool,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr (Sum.inr fl))).1.1 (e (Sum.inr (Sum.inr fl))).1.2 = s) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + s := by
  classical
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D₁)) := hf₁.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D₂)) := hf₂.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D')) := hf'.fintype
  have hdef : ∀ {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
      (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
      discSelfInterSignSum orient D₀ =
        (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient
          (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := fun D₀ h₀ => by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
      dite_eq_left_of_eq_true (eq_true h₀)]
  have hcoe : ∀ {b₀ : FramedDiskBoundary M K} (D₀ : CInfFramedDisc b₀)
      (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite)
      [Fintype (orderedDPSet4D (discCoreMap4D D₀))],
      (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) =
      ∑ p : orderedDPSet4D (discCoreMap4D D₀),
        manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.1.1 p.1.2 := by
    intro b₀ D₀ h₀ _
    rw [← Finset.sum_coe_sort h₀.toFinset]
    exact Finset.sum_equiv (Equiv.subtypeEquivRight fun x => h₀.mem_toFinset)
      (fun _ => by simp) (fun _ _ => rfl)
  obtain ⟨m₁, hm₁⟩ := ext_orderedDPSet4D_sum_even orient (discCoreMap4D D₁) hf₁
  obtain ⟨m₂, hm₂⟩ := ext_orderedDPSet4D_sum_even orient (discCoreMap4D D₂) hf₂
  have hsum' :
      (∑ p ∈ hf'.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) =
      2 * (m₁ + m₂ + s) := by
    rw [hcoe D' hf', ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ p : orderedDPSet4D (discCoreMap4D D₁),
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
          (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2) = 2 * m₁ := by
      rw [Fintype.sum_congr _ _ hs₁, ← hcoe D₁ hf₁, hm₁]
    have h2 : (∑ p : orderedDPSet4D (discCoreMap4D D₂),
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
          (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2) = 2 * m₂ := by
      rw [Fintype.sum_congr _ _ hs₂, ← hcoe D₂ hf₂, hm₂]
    have hQ : (∑ z : Bool × Q,
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
          (e (Sum.inr (Sum.inl z))).1.1 (e (Sum.inr (Sum.inl z))).1.2) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun fl _ => ?_
      calc (∑ q : Q, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
              (e (Sum.inr (Sum.inl (fl, q)))).1.1 (e (Sum.inr (Sum.inl (fl, q)))).1.2)
          = ∑ q : Q, ε_c * sq q := Fintype.sum_congr _ _ (hsQ fl)
        _ = ε_c * ∑ q : Q, sq q := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hQ_zero, mul_zero]
    have hP : (∑ fl : Bool,
        manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
          (e (Sum.inr (Sum.inr fl))).1.1 (e (Sum.inr (Sum.inr fl))).1.2) = 2 * s := by
      rw [Fintype.sum_congr _ _ hsPair, Fintype.sum_bool]; ring
    rw [h1, h2, hQ, hP]; ring
  rw [hdef D' hf', hdef D₁ hf₁, hdef D₂ hf₂, hsum', hm₁, hm₂]
  omega

/-- 3-block specialization (`Q = PEmpty`) of `ext_discSelfInterSignSum_eq_add_cross_pair`. -/
theorem ext_discSelfInterSignSum_eq_add_pair
    (orient : SmoothOrientation4D M) {K : Set M}
    {b' b₁ b₂ : FramedDiskBoundary M K}
    {D' : CInfFramedDisc b'} {D₁ : CInfFramedDisc b₁} {D₂ : CInfFramedDisc b₂}
    (s : ℤ)
    (hf₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite)
    (hf₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite)
    (hf' : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : ((orderedDPSet4D (discCoreMap4D D₁) ⊕ orderedDPSet4D (discCoreMap4D D₂)) ⊕ Bool) ≃
        orderedDPSet4D (discCoreMap4D D'))
    (hs₁ : ∀ p : orderedDPSet4D (discCoreMap4D D₁),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inl p))).1.1 (e (Sum.inl (Sum.inl p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1 p.1.2)
    (hs₂ : ∀ p : orderedDPSet4D (discCoreMap4D D₂),
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inl (Sum.inr p))).1.1 (e (Sum.inl (Sum.inr p))).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) p.1.1 p.1.2)
    (hsPair : ∀ fl : Bool,
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e (Sum.inr fl)).1.1 (e (Sum.inr fl)).1.2 = s) :
    discSelfInterSignSum orient D' =
      discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + s := by
  let e0 : ((Bool × PEmpty.{1}) ⊕ Bool) ≃ Bool :=
    { toFun := fun x => x.elim (fun p => p.2.elim) id
      invFun := Sum.inr
      left_inv := fun x => by cases x with | inl p => exact p.2.elim | inr b => rfl
      right_inv := fun _ => rfl }
  exact ext_discSelfInterSignSum_eq_add_cross_pair orient (Q := PEmpty.{1}) (fun q => q.elim) 1 s
    (by simp) hf₁ hf₂ hf'
    ((Equiv.sumCongr (Equiv.refl _) e0).trans e)
    hs₁ hs₂ (fun _ q => q.elim) hsPair

end ExtSignSumSplit

/-! ## Part 2 — Pure `SmoothCap4D` `±1` Self-Intersection Shift -/

section PureShiftPM1

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma ext_core_eq_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm

private lemma ext_discCoreMap4D_diffAt {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : Euc2) {p : M} (hp : discCoreMap4D D x ∈ (chartAt Euc4 p).source) :
    DifferentiableAt ℝ (chartAt Euc4 p ∘ discCoreMap4D D) x := by
  have hcm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) :=
    D.contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hchart : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p) (discCoreMap4D D x) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 p).open_source.mem_nhds hp)
  exact (contMDiffAt_iff_contDiffAt.mp (hchart.comp x hcm.contMDiffAt)).differentiableAt (by simp)

private lemma ext_orderedDP_finite_of_closedD2 {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite) :
    (orderedDPSet4D (discCoreMap4D D)).Finite := by
  refine (hfin.image (fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))).subset ?_
  rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
  rw [ext_core_eq_discCoreMap4D D, ext_core_eq_discCoreMap4D D]
  exact hEq

private lemma ext_flipEuc2_norm (fb : Bool) (u : Euc2) : ‖flipEuc2 fb u‖ = ‖u‖ := by
  cases fb
  · rfl
  · have hsq : ‖flipEuc2 true u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp [flipEuc2]
    nlinarith [norm_nonneg (flipEuc2 true u), norm_nonneg u]

private lemma ext_flipEuc2_invol (fb : Bool) (u : Euc2) : flipEuc2 fb (flipEuc2 fb u) = u := by
  cases fb
  · rfl
  · ext i; fin_cases i <;> simp [flipEuc2]

private lemma ext_det_fderiv_meridInvMap (fb : Bool) (y_D : Euc2) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {q : Euc2} (hq : q ≠ y_D) :
    let ψ : Euc2 → Euc2 := fun x =>
      flipEuc2 fb (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D)))
    DifferentiableAt ℝ ψ q ∧
    LinearMap.det (fderiv ℝ ψ q).toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det (fderiv ℝ ψ q).toLinearMap then (1 : ℤ) else -1) =
      if fb then 1 else -1 := by
  intro ψ
  have hr : 0 < ρ₀ / 2 := by positivity
  let f1 : Euc2 → Euc2 := fun x => (ρ₀ / 2)⁻¹ • (x - y_D)
  let f2 : Euc2 → Euc2 := circleInv2D
  let f3 : Euc2 → Euc2 := fun x => ρ₀ • x
  let f4 : Euc2 → Euc2 := flipEuc2CLE fb
  have hψ : ψ = f4 ∘ (f3 ∘ (f2 ∘ f1)) := by
    funext x; cases fb <;> rfl
  have hf1_ne : f1 q ≠ 0 := by
    dsimp only [f1]
    exact smul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hq)
  have hd1 : DifferentiableAt ℝ f1 q :=
    (differentiableAt_id.sub_const y_D).const_smul ((ρ₀ / 2)⁻¹ : ℝ)
  have hd2 : DifferentiableAt ℝ f2 (f1 q) :=
    (contDiffOn_circleInv2D.contDiffAt (isOpen_ne.mem_nhds hf1_ne)).differentiableAt (by simp)
  have hd3 : DifferentiableAt ℝ f3 (f2 (f1 q)) :=
    ((contDiff_const_smul ρ₀ : ContDiff ℝ ∞ f3).differentiable (by simp) _)
  have hd4 : DifferentiableAt ℝ f4 (f3 (f2 (f1 q))) := (flipEuc2CLE fb).differentiableAt
  have hd_all : DifferentiableAt ℝ ψ q :=
    hψ ▸ hd4.comp q (hd3.comp q (hd2.comp q hd1))
  have hdet : LinearMap.det (fderiv ℝ ψ q).toLinearMap =
      LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 q)))).toLinearMap *
      LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 q).toLinearMap := by
    rw [hψ, fderiv_comp q hd4 (hd3.comp q (hd2.comp q hd1)),
      fderiv_comp q hd3 (hd2.comp q hd1), fderiv_comp q hd2 hd1]
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, Function.comp_apply, mul_assoc]
    rfl
  have hp1 : 0 < LinearMap.det (fderiv ℝ f1 q).toLinearMap := det_fderiv_affInv2D_pos y_D hr q
  have hn2 : LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap < 0 := det_fderiv_circleInv2D_neg hf1_ne
  have hp3 : 0 < LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap :=
    det_fderiv_smul_pos hρ₀.ne' _
  have he4 : LinearMap.det (fderiv ℝ f4 (f3 (f2 (f1 q)))).toLinearMap = if fb then -1 else 1 := by
    rw [(flipEuc2CLE fb).hasFDerivAt.fderiv]
    exact det_flipEuc2CLE fb
  have hneg_prod : LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap *
      LinearMap.det (fderiv ℝ f1 q).toLinearMap < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp3 hn2) hp1
  rw [hdet, he4]
  have hre : (if fb then (-1 : ℝ) else 1) * LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap * LinearMap.det (fderiv ℝ f1 q).toLinearMap =
      (if fb then (-1 : ℝ) else 1) * (LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap *
      LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap * LinearMap.det (fderiv ℝ f1 q).toLinearMap) := by
    ring
  rw [hre]
  cases fb
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact ⟨hd_all, hneg_prod.ne, ite_eq_right (not_lt.mpr hneg_prod.le)⟩
  · simp only [↓reduceIte, neg_mul, one_mul]
    have hpos : 0 < -(LinearMap.det (fderiv ℝ f3 (f2 (f1 q))).toLinearMap *
        LinearMap.det (fderiv ℝ f2 (f1 q)).toLinearMap * LinearMap.det (fderiv ℝ f1 q).toLinearMap) :=
      neg_pos.mpr hneg_prod
    exact ⟨hd_all, hpos.ne', ite_eq_left hpos⟩

private lemma ext_det_fderiv_innerScale (y_D : Euc2) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (q : Euc2) :
    let χ : Euc2 → Euc2 := fun x => ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D))
    DifferentiableAt ℝ χ q ∧ 0 < LinearMap.det (fderiv ℝ χ q).toLinearMap := by
  intro χ
  have hr : 0 < ρ₀ / 2 := by positivity
  let f1 : Euc2 → Euc2 := fun x => (ρ₀ / 2)⁻¹ • (x - y_D)
  let f2 : Euc2 → Euc2 := fun x => ρ₀⁻¹ • x
  have hχ : χ = f2 ∘ f1 := rfl
  have hd1 : DifferentiableAt ℝ f1 q :=
    (differentiableAt_id.sub_const y_D).const_smul ((ρ₀ / 2)⁻¹ : ℝ)
  have hd2 : DifferentiableAt ℝ f2 (f1 q) :=
    ((contDiff_const_smul ρ₀⁻¹ : ContDiff ℝ ∞ f2).differentiable (by simp) _)
  refine ⟨hχ ▸ hd2.comp q hd1, ?_⟩
  rw [hχ, fderiv_comp q hd2 hd1, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  exact mul_pos (det_fderiv_smul_pos (inv_ne_zero hρ₀.ne') _) (det_fderiv_affInv2D_pos y_D hr q)

/-- Normal-thin an embedded meridional disc `D_merid` so its `{r_lo ≤ ‖p.1‖}` region avoids a
closed set `A` that avoids `range b_merid.map` and `D_merid.disc.core '' {r_lo ≤ ‖u‖}`, preserving
exact core map, framing injectivity, framing range inclusion, and open interior inclusion. -/
lemma ext_thin_merid_collar_avoid
    {K : Set M} {b_merid : FramedDiskBoundary M K}
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    {r_lo : ℝ} (hr_lo_nn : 0 ≤ r_lo) (hr_lo_lt : r_lo < 1)
    {A : Set M} (hA_closed : IsClosed A)
    (hA_bdy : Disjoint (range b_merid.map) A)
    (hA_col : Disjoint (D_merid.disc.core '' {u : ClosedD2 | r_lo ≤ ‖(u : Euc2)‖}) A) :
    ∃ D_m : SmoothCap4D b_merid,
      range D_m.disc.framing ⊆ range D_merid.disc.framing ∧
      D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Function.Injective D_m.disc.framing ∧
      (∀ u : ClosedD2, D_m.disc.core u = D_merid.disc.core u) ∧
      discCoreMap4D D_m.disc = discCoreMap4D D_merid.disc ∧
      Disjoint (D_m.disc.framing '' {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖}) A := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let K_b : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  let U_pre : Set StandardHandle := D_merid.disc.framing ⁻¹' Aᶜ
  have hKb_sub : K_b ⊆ U_pre := fun p hp => by
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    show D_merid.disc.framing p ∉ A
    rw [D_merid.disc.agrees_boundary q]
    exact Set.disjoint_left.mp hA_bdy ⟨q, rfl⟩
  have hRm_ex : ∃ R_m : ℝ, r_lo < R_m ∧ R_m < 1 ∧
      ∀ p : StandardHandle, R_m ≤ ‖(p.1 : Euc2)‖ → D_merid.disc.framing p ∉ A := by
    let bad : Set StandardHandle := D_merid.disc.framing ⁻¹' A
    have hbad_cpt : IsCompact bad := (hA_closed.preimage D_merid.disc.framing.continuous).isCompact
    by_cases hne : bad.Nonempty
    · obtain ⟨p₀, hp₀, hmax⟩ := hbad_cpt.exists_isMaxOn hne
        (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)).continuousOn
      have hlt1 : ‖(p₀.1 : Euc2)‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp p₀.1.2) fun hEq => hKb_sub hEq hp₀
      let R_m : ℝ := (max r_lo ‖(p₀.1 : Euc2)‖ + 1) / 2
      have hRm_eq : R_m = (max r_lo ‖(p₀.1 : Euc2)‖ + 1) / 2 := rfl
      have hm_lt : max r_lo ‖(p₀.1 : Euc2)‖ < 1 := max_lt hr_lo_lt hlt1
      refine ⟨R_m, by linarith [le_max_left r_lo ‖(p₀.1 : Euc2)‖, hm_lt, hRm_eq],
        by linarith [hm_lt, hRm_eq], fun p hp hA => ?_⟩
      have hle : ‖(p.1 : Euc2)‖ ≤ ‖(p₀.1 : Euc2)‖ := hmax hA
      linarith [le_max_right r_lo ‖(p₀.1 : Euc2)‖, hm_lt, hRm_eq]
    · refine ⟨(r_lo + 1) / 2, by linarith, by linarith, fun p _ hA => hne ⟨p, hA⟩⟩
  obtain ⟨R_m, hRm_gt, hRm_lt, hCol_avoid⟩ := hRm_ex
  let L_m : Set StandardHandle :=
    {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ R_m ∧ (p.2 : Euc2) = 0}
  have hLm_sub : L_m ⊆ U_pre := fun p hp => by
    show D_merid.disc.framing p ∉ A
    have hpeq : p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp.2.2)
    rw [hpeq]
    exact Set.disjoint_left.mp hA_col ⟨p.1, hp.1, rfl⟩
  let bad2 : Set StandardHandle :=
    {p : StandardHandle | r_lo ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ R_m} ∩
      (D_merid.disc.framing ⁻¹' A)
  have hbad2_cpt : IsCompact bad2 :=
    (((isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).inter
      (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst)) continuous_const)).inter
        (hA_closed.preimage D_merid.disc.framing.continuous)).isCompact
  have hρm_ex : ∃ ρ_m : ℝ, 0 < ρ_m ∧ ρ_m < 1 ∧
      ∀ p : StandardHandle, r_lo ≤ ‖(p.1 : Euc2)‖ → ‖(p.1 : Euc2)‖ ≤ R_m →
        ‖(p.2 : Euc2)‖ ≤ ρ_m → D_merid.disc.framing p ∉ A := by
    by_cases hne : bad2.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := hbad2_cpt.exists_isMinOn hne
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).continuousOn
      have hpos : 0 < ‖(p₀.2 : Euc2)‖ := norm_pos_iff.mpr fun h0 =>
        hLm_sub ⟨hp₀.1.1, hp₀.1.2, h0⟩ hp₀.2
      let ρ_m : ℝ := min (1 / 2) (‖(p₀.2 : Euc2)‖ / 2)
      refine ⟨ρ_m, by positivity, (min_le_left _ _).trans_lt (by norm_num), fun p h1 h2 h3 hA => ?_⟩
      have hle : ‖(p₀.2 : Euc2)‖ ≤ ‖(p.2 : Euc2)‖ := hmin ⟨⟨h1, h2⟩, hA⟩
      have hρle : ρ_m ≤ ‖(p₀.2 : Euc2)‖ / 2 := min_le_right _ _
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun p h1 h2 _ hA => hne ⟨p, ⟨h1, h2⟩, hA⟩⟩
  obtain ⟨ρ_m, hρm0, hρm1_lt, hMid_avoid⟩ := hρm_ex
  have hρm1 : ρ_m ≤ 1 := hρm1_lt.le
  have hRm0 : 0 < R_m := lt_of_le_of_lt hr_lo_nn hRm_gt
  let D_m : SmoothCap4D b_merid := D_merid.thinNormal hρm0 hρm1 hRm0 hRm_lt
  have hDm_inj : Function.Injective D_m.disc.framing := by
    intro p₁ p₂ hEq
    have h1 : D_m.disc.extMap (handleToEuc4 p₁) = D_m.disc.extMap (handleToEuc4 p₂) := by
      rw [D_m.disc.extMap_eq, D_m.disc.extMap_eq, hEq]
    change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₁)) =
        D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p₂)) at h1
    let mkH (p : StandardHandle) : StandardHandle :=
      (p.1, ⟨thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖ • p.2.1, by
        have hs0 : 0 ≤ thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖ :=
          le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
        have hs1 : thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖ ≤ 1 :=
          (thinNormalScale_bounds hρm1 _).2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    have hmk : ∀ p : StandardHandle, thinNormalMap4D ρ_m R_m (handleToEuc4 p) = handleToEuc4 (mkH p) :=
      fun p => by simp [thinNormalMap4D, mkH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hmk p₁, hmk p₂, D_merid.disc.extMap_eq, D_merid.disc.extMap_eq] at h1
    have hT := (hmk p₁).trans ((congrArg handleToEuc4 (hM_inj h1)).trans (hmk p₂).symm)
    have hinv := congrArg (thinNormalInv4D ρ_m R_m) hT
    rw [thinNormalMap4D_leftInv hρm0 hρm1, thinNormalMap4D_leftInv hρm0 hρm1] at hinv
    exact isEmbedding_handleToEuc4.injective hinv
  refine ⟨D_m,
    D_merid.thinNormal_range_subset hρm0 hρm1 hRm0 hRm_lt,
    D_merid.thinNormal_open_subset hρm0 hρm1 hRm0 hRm_lt,
    hDm_inj,
    D_merid.thinNormal_core_eq hρm0 hρm1 hRm0 hRm_lt,
    (by
      funext u
      change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (euc2ProdToEuc4 (u, 0))) = _
      rw [thinNormalMap4D_core]; rfl), ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hA
  change r_lo ≤ ‖(p.1 : Euc2)‖ at hp
  by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R_m
  · rw [D_merid.thinNormal_framing_of_le hρm0 hρm1 hRm0 hRm_lt p hpr] at hA
    let q : StandardHandle := (p.1, ⟨ρ_m • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρm0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    have hq_eq : scaleV4D ρ_m (handleToEuc4 p) = handleToEuc4 q := by
      simp [scaleV4D, handleToEuc4, q, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq_eq, D_merid.disc.extMap_eq q] at hA
    refine hMid_avoid q hp hpr ?_ hA
    change ‖ρ_m • p.2.1‖ ≤ ρ_m
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρm0]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  · let s : ℝ := thinNormalScale ρ_m R_m ‖(p.1 : Euc2)‖
    have hs0 : 0 ≤ s := le_trans hρm0.le (thinNormalScale_bounds hρm1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρm1 _).2
    let q : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩)
    have hq_eq : D_m.disc.framing p = D_merid.disc.framing q := by
      rw [← D_m.disc.extMap_eq p, ← D_merid.disc.extMap_eq q]
      change D_merid.disc.extMap (thinNormalMap4D ρ_m R_m (handleToEuc4 p)) = _
      congr 1
      simp [thinNormalMap4D, q, s, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hq_eq] at hA
    exact hCol_avoid q (le_of_not_ge hpr) hA

private theorem ext_threeBlock_equiv {X : Type*} {A B C : Set X}
    (g g_inv : X → X) (hg_linv : ∀ x, g_inv (g x) = x) (hg_rinv : ∀ x, g (g_inv x) = x)
    (pF pT : X) (hpne : pF ≠ pT)
    (hA_sub : ∀ x ∈ A, x ∈ C) (hB_sub : ∀ x ∈ B, g x ∈ C) (hpF : pF ∈ C) (hpT : pT ∈ C)
    (P Q : X → Prop) (hPA : ∀ x ∈ A, P x) (hQB : ∀ x ∈ B, Q (g x))
    (hPQ : ∀ x, P x → ¬ Q x) (hPpF : ¬ P pF) (hPpT : ¬ P pT) (hQpF : ¬ Q pF) (hQpT : ¬ Q pT)
    (hcov : ∀ x ∈ C, x ∈ A ∨ g_inv x ∈ B ∨ x = pF ∨ x = pT) :
    ∃ e : ((A ⊕ B) ⊕ Bool) ≃ C,
      (∀ a : A, (e (Sum.inl (Sum.inl a))).1 = a.1) ∧
      (∀ b : B, (e (Sum.inl (Sum.inr b))).1 = g b.1) ∧
      (e (Sum.inr false)).1 = pF ∧
      (e (Sum.inr true)).1 = pT := by
  let f : ((A ⊕ B) ⊕ Bool) → C
    | Sum.inl (Sum.inl a) => ⟨a.1, hA_sub a.1 a.2⟩
    | Sum.inl (Sum.inr b) => ⟨g b.1, hB_sub b.1 b.2⟩
    | Sum.inr false => ⟨pF, hpF⟩
    | Sum.inr true => ⟨pT, hpT⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ((a | a) | (⟨⟩ | ⟨⟩)) ((b | b) | (⟨⟩ | ⟨⟩)) h
      · have hv : a.1 = b.1 := congrArg (Subtype.val : C → X) h
        exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext hv)
      · have hv : a.1 = g b.1 := congrArg Subtype.val h
        exact absurd (hv ▸ hQB b.1 b.2) (hPQ a.1 (hPA a.1 a.2))
      · have hv : a.1 = pF := congrArg Subtype.val h
        exact absurd (hv ▸ hPA a.1 a.2) hPpF
      · have hv : a.1 = pT := congrArg Subtype.val h
        exact absurd (hv ▸ hPA a.1 a.2) hPpT
      · have hv : g a.1 = b.1 := congrArg Subtype.val h
        exact absurd (hv ▸ hQB a.1 a.2) (hPQ b.1 (hPA b.1 b.2))
      · refine congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext ?_)
        have hv : g a.1 = g b.1 := congrArg Subtype.val h
        have h1 := congrArg g_inv hv
        rwa [hg_linv, hg_linv] at h1
      · have hv : g a.1 = pF := congrArg Subtype.val h
        exact absurd (hv ▸ hQB a.1 a.2) hQpF
      · have hv : g a.1 = pT := congrArg Subtype.val h
        exact absurd (hv ▸ hQB a.1 a.2) hQpT
      · have hv : pF = b.1 := congrArg Subtype.val h
        exact absurd (hv.symm ▸ hPA b.1 b.2) hPpF
      · have hv : pF = g b.1 := congrArg Subtype.val h
        exact absurd (hv.symm ▸ hQB b.1 b.2) hQpF
      · rfl
      · exact absurd (show pF = pT from congrArg Subtype.val h) hpne
      · have hv : pT = b.1 := congrArg Subtype.val h
        exact absurd (hv.symm ▸ hPA b.1 b.2) hPpT
      · have hv : pT = g b.1 := congrArg Subtype.val h
        exact absurd (hv.symm ▸ hQB b.1 b.2) hQpT
      · exact absurd (show pT = pF from congrArg Subtype.val h).symm hpne
      · rfl
    · intro z
      rcases hcov z.1 z.2 with hA | hB | rfl | rfl
      · exact ⟨Sum.inl (Sum.inl ⟨z.1, hA⟩), Subtype.ext rfl⟩
      · exact ⟨Sum.inl (Sum.inr ⟨g_inv z.1, hB⟩), Subtype.ext (hg_rinv z.1)⟩
      · exact ⟨Sum.inr false, Subtype.ext rfl⟩
      · exact ⟨Sum.inr true, Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective f hbij, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional Pure `SmoothCap4D` `±1` Self-Intersection Shift
(`ext_cap_shift_selfInter_pm1_of_disj_contr_ST`)**:
Given a self-transverse, finite, triple-free cap `D_self`, an embedded meridional disc `D_merid`
meeting `D_self` transversely in a unique point `(u_hit, 0)` with `|sign| = 1` (not a self-DP
of `D_self`), and a balanced (`discSelfInterSignSum = 0`), self-transverse, finite, triple-free
contraction cap `D_contr` on the same boundary `b_merid` whose core is disjoint from `D_self.core`:
for ANY desired shift `δ ∈ {1, -1}`, constructs `D_out : SmoothCap4D b_self` inside `U_room`,
fixing an outer collar identically, avoiding `C_avoid` outside `D_self ∪ D_contr ∪ D_merid`,
preserving self-transversality, finiteness, and triple-freeness, and satisfying
`discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ`! -/
theorem ext_cap_shift_selfInter_pm1_of_disj_contr_ST
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_self b_merid : FramedDiskBoundary M K}
    (D_self : SmoothCap4D b_self)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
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
    {u_hit : ClosedD2} (hu_open : (u_hit : Euc2) ∈ OpenD2)
    (hHit_only : ∀ u q : ClosedD2, D_self.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hHit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_merid.disc) u_hit.1 0)
    (hHit_abs : |manifoldTransverseSign4D orient (discCoreMap4D D_self.disc)
      (discCoreMap4D D_merid.disc) u_hit.1 0| = 1)
    (hHit_nodp : ∀ u : ClosedD2, D_self.disc.core u = D_self.disc.core u_hit → u = u_hit)
    (hSelf_disj_contr : Disjoint (range D_self.disc.core) (range D_contr.disc.core))
    (hbMerid_disj_self : Disjoint (range b_merid.map) (range D_self.disc.core))
    (hbSelf_disj_contr : Disjoint (range b_self.map) (range D_contr.disc.framing))
    (hbSelf_disj_merid : Disjoint (range b_self.map) (range D_merid.disc.framing))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hpHit_avoid : D_self.disc.core u_hit ∉ C_avoid)
    (hbMerid_avoid : Disjoint (range b_merid.map) C_avoid)
    {U_room : Set M} (hU_open : IsOpen U_room) (hU_K : Disjoint U_room K)
    (hSelf_open_U : D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hContr_U : range D_contr.disc.framing ⊆ U_room)
    (hMerid_U : range D_merid.disc.framing ⊆ U_room)
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ D_out : SmoothCap4D b_self,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D_self.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          (U_room \ C_avoid) ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D_out.disc.framing p = D_self.disc.framing p) ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hSelf_core_cl : IsClosed (range D_self.disc.core) :=
    (isCompact_range D_self.disc.core.continuous).isClosed
  have hbSelf_cl : IsClosed (range b_self.map) :=
    (isCompact_range b_self.isEmbedding.continuous).isClosed
  have hContr_core_cl : IsClosed (range D_contr.disc.core) :=
    (isCompact_range D_contr.disc.core.continuous).isClosed
  have hbMerid_sub_M : range b_merid.map ⊆ range D_merid.disc.framing := by
    rintro _ ⟨q, rfl⟩; exact ⟨q.1, D_merid.disc.agrees_boundary q⟩
  -- Step 1: Thin `D_merid` so its `{2/3 ≤ ‖p.1‖}` collar avoids `range D_self.disc.core`.
  have hMcol_core_disj : Disjoint (D_merid.disc.core '' {u : ClosedD2 | (2 / 3 : ℝ) ≤ ‖(u : Euc2)‖})
      (range D_self.disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨x, hx⟩
    have hq0 := ((hHit_only x u).mp hx).2
    have hge : (2 / 3 : ℝ) ≤ ‖(u : Euc2)‖ := hu
    rw [hq0] at hge
    simp at hge; linarith
  obtain ⟨D_m, hDm_rng, hDm_open, hDm_inj, hDm_core, hDm_coreMap, hDm_col_disj⟩ :=
    ext_thin_merid_collar_avoid D_merid hM_inj (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)
      hSelf_core_cl hbMerid_disj_self hMcol_core_disj
  have hHit_only' : ∀ u q : ClosedD2, D_self.disc.core u = D_m.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩ := fun u q => by
    rw [hDm_core q]; exact hHit_only u q
  have hHit_tr' : IsManifoldTransverseAt 4 (discCoreMap4D D_self.disc) (discCoreMap4D D_m.disc) u_hit.1 0 := by
    rw [hDm_coreMap]; exact hHit_tr
  -- Step 2: Choose `target_flip` for desired sign shift `δ ∈ {1, -1}`.
  let s₀ : ℤ := manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_m.disc) u_hit.1 0
  have hs₀_abs : |s₀| = 1 := by dsimp only [s₀]; rw [hDm_coreMap]; exact hHit_abs
  have hs₀_pm : s₀ = 1 ∨ s₀ = -1 := abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs₀_abs
  let target_flip : Bool := decide (δ = s₀)
  have hshift_eq : (if target_flip then (1 : ℤ) else -1) * s₀ = δ := by
    rcases hδ with rfl | rfl <;> rcases hs₀_pm with h | h <;> simp [target_flip, h]
  -- Step 3: Build local diagonal guiding disc `F_aux` & bumped meridian `D_merid'`.
  let S_dp_img : Set M := (fun p : ClosedD2 × ClosedD2 => D_self.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  have hSdp_img_cl : IsClosed S_dp_img := (hSelf_fin.image _).isClosed
  have hpHit_not_dp : D_self.disc.core u_hit ∉ S_dp_img := by
    rintro ⟨⟨a, c⟩, ⟨hac, hEq⟩, ha⟩
    have ha' : a = u_hit := hHit_nodp a ha
    have hc' : c = u_hit := hHit_nodp c (hEq.symm.trans ha)
    exact hac (ha'.trans hc'.symm)
  have hpHit_not_bSelf : D_self.disc.core u_hit ∉ range b_self.map :=
    fun hb => Set.disjoint_left.mp D_self.open_disj_bdy
      ⟨(u_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩ hb
  have hpHit_not_contr : D_self.disc.core u_hit ∉ range D_contr.disc.core :=
    fun hc => Set.disjoint_left.mp hSelf_disj_contr ⟨u_hit, rfl⟩ hc
  let A_avoid : Set M := S_dp_img ∪ range D_contr.disc.core ∪ range b_self.map ∪ C_avoid
  have hA_closed : IsClosed A_avoid :=
    ((hSdp_img_cl.union hContr_core_cl).union hbSelf_cl).union hC_cpt.isClosed
  have hA_notmem : D_self.disc.core u_hit ∉ A_avoid := by
    rintro (((h1 | h2) | h3) | h4)
    · exact hpHit_not_dp h1
    · exact hpHit_not_contr h2
    · exact hpHit_not_bSelf h3
    · exact hpHit_avoid h4
  have hpHit_U : D_self.disc.core u_hit ∈ U_room :=
    hSelf_open_U ⟨(u_hit, ⟨0, mem_closedBall_self zero_le_one⟩), hu_open, rfl⟩
  obtain ⟨c, D_merid', b_F, F_aux, y_D, x_start, x_end, w_hit,
      hc_pos, hc_64, hyD_eq, hyD_open, hx_start_eq, hx_end_eq, hwhit_eq, hwhit_norm,
      hM'_rng, hM'_open, hM'_col_eq, hM'_inj, hM'_only, hM'_sign_eq,
      hF_bij, hF_inj, hF_sub_U, hF_disj_A, _hNot_phit,
      hDF_eq, hDF_tr, hMF_eq, hMF_tr, hProd_eq, hD_unique, hM'_unique,
      hM'_col_avoid_F, hBdy_avoid_F⟩ :=
    exists_local_diag_guiding_disc_4d orient D_self D_m hDm_inj hu_open hHit_only' hHit_tr'
      hHit_nodp U_room hU_open hpHit_U hU_K A_avoid hA_closed hA_notmem target_flip
  -- Step 4: Prepare `V_seam`, `C_ext`, and radius bound `ρ_cap ≤ min (c/2) (r_dp/2)`.
  let V_seam : Set M := U_room \ (range D_self.disc.core ∪ range b_self.map ∪ C_avoid)
  have hVseam_open : IsOpen V_seam :=
    hU_open.sdiff ((hSelf_core_cl.union hbSelf_cl).union hC_cpt.isClosed)
  have hVseam_bdy : range b_merid.map ⊆ V_seam := fun x hx =>
    ⟨hMerid_U (hbMerid_sub_M hx), by
      rintro ((h1 | h2) | h3)
      · exact Set.disjoint_left.mp hbMerid_disj_self hx h1
      · exact Set.disjoint_left.mp hbSelf_disj_merid h2 (hbMerid_sub_M hx)
      · exact Set.disjoint_left.mp hbMerid_avoid hx h3⟩
  have hVseam_K : Disjoint V_seam K := hU_K.mono_left sdiff_subset
  let S_dp_dom : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}
  have hyD_not_dom : y_D ∉ S_dp_dom := by
    rintro ⟨p, hp, hpy⟩
    have hmem_F : D_self.disc.core p.1 ∈ range F_aux.framing := by
      dsimp only at hpy
      rw [ext_core_eq_discCoreMap4D D_self.disc p.1, hpy, hDF_eq]
      have hx_cl : x_start ∈ ClosedD2 := by
        rw [hx_start_eq, mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] : Euc2)‖ ^ 2 = 1 / 4 := by
          rw [euc2_norm_sq_expand]; simp; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] : Euc2)]
      exact ⟨(⟨x_start, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        (F_aux.extMap_eq _).symm⟩
    exact Set.disjoint_left.mp hF_disj_A hmem_F (Or.inl (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
  obtain ⟨r_dp, hr_dp_pos, hr_dp_disj⟩ :=
    Metric.isOpen_iff.mp (hSelf_fin.image _).isClosed.isOpen_compl y_D hyD_not_dom
  let ρ_cap : ℝ := min (c / 2) (r_dp / 2)
  have hρ_cap_pos : 0 < ρ_cap := lt_min (by positivity) (by positivity)
  have hx_start_open : x_start ∈ OpenD2 := by
    rw [hx_start_eq, OpenD2, mem_ball_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] : Euc2)‖ ^ 2 = 1 / 4 := by
      rw [euc2_norm_sq_expand]; simp; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ), 0] : Euc2)]
  have hx_end_open : x_end ∈ OpenD2 := by
    rw [hx_end_eq, OpenD2, mem_ball_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc2)‖ ^ 2 = 1 / 4 := by
      rw [euc2_norm_sq_expand]; simp; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : Euc2)]
  have hx_ne : x_start ≠ x_end := by
    intro h
    have h0 := congrArg (fun z : Euc2 => z 0) h
    rw [hx_start_eq, hx_end_eq] at h0; norm_num at h0
  have hFarc_sub_core : discCoreMap4D F_aux '' (OpenD2 \ ∅) ⊆ range F_aux.core := by
    rintro _ ⟨u, ⟨hu, _⟩, rfl⟩
    exact ⟨⟨u, ball_subset_closedBall hu⟩, ext_core_eq_discCoreMap4D F_aux ⟨u, ball_subset_closedBall hu⟩⟩
  let C_ext : Set M := C_avoid ∪ range b_self.map
  have hCext_cpt : IsCompact C_ext :=
    hC_cpt.union (isCompact_range b_self.isEmbedding.continuous)
  have hF_core_sub_fr : range F_aux.core ⊆ range F_aux.framing := F_aux.range_core_subset
  have hCext_disj : Disjoint (discCoreMap4D F_aux '' (OpenD2 \ ∅)) C_ext := by
    refine (hF_disj_A.mono_left (hFarc_sub_core.trans hF_core_sub_fr)).mono_right ?_
    rintro x (h1 | h2)
    · exact Or.inr h1
    · exact Or.inl (Or.inr h2)
  have hBdy_avoid_Cext : Disjoint (range b_merid.map) C_ext :=
    hbMerid_avoid.union_right (hbSelf_disj_merid.symm.mono_left hbMerid_sub_M)
  -- Step 5: Execute `disc_tube_along_guiding_arc_into_cap_4d` along `F_aux`!
  obtain ⟨D', flip_b, D_cz, _F_cap, ρ₀, δ_s, _r_in, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hball_open, hδs_pos, hδs_le,
      _hrin_pos, _hrin_lt, hrout_le,
      _hKarc_cpt, hKarc_sub, _hxs_K, _hxe_K,
      hUtube_sub, hFtube_disj_Cext,
      _hVs0_open, hVs0_sub_Vseam, _hVs0_bdy, hVs0_disj_Cext, _hUV_disj,
      hflip_eq,
      _hDcz_fr, hDcz_co, hDcz_dp, hDcz_fin, hDcz_nt, hDcz_bal,
      hD'_bij, hZ1_eq, hZ1_germ, _hZ3_fcap,
      hZ3a_eq, hZ3a_germ, hZ3_seam, hZ3_col, hZ3_merid, hZ3_merid_germ,
      hZ3_out_inj, hZ3_in_out_disj,
      hZ2_inj, hZ2_mem, hZ2_disj_Z1, hZ2_disj_Z3, _hZ2_disj_F,
      hD'_rng, hD'_open, hD'_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient F_aux hF_bij D_self D_merid' hM'_inj D_contr
      (by rw [hM'_open]; exact hC_disj_M.mono_right hDm_open)
      hC_transv hC_fin hC_nt hC_bal
      hx_start_open hx_end_open hx_ne (Z := ∅) finite_empty (notMem_empty _) (notMem_empty _)
      hyD_open hDF_eq hDF_tr hMF_eq hMF_tr
      (fun x₁ x₂ h1 h2 hEq => by
        let p₁ : StandardHandle := (⟨x₁, ball_subset_closedBall h1.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let p₂ : StandardHandle := (⟨x₂, ball_subset_closedBall h2.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hf : F_aux.framing p₁ = F_aux.framing p₂ := by
          rw [← F_aux.extMap_eq p₁, ← F_aux.extMap_eq p₂]; exact hEq
        exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hF_inj hf))
      (fun x₁ h1 x₂ hEq => by
        let p₁ : StandardHandle := (⟨x₁, ball_subset_closedBall h1.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let p₂ : StandardHandle := (x₂, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hf : F_aux.framing p₂ = F_aux.framing p₁ := by
          rw [← F_aux.extMap_eq p₁]; exact hEq
        exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) (hF_inj hf))
      (fun x hx => hD_unique x (hFarc_sub_core hx))
      (fun w hw => hM'_unique w (hFarc_sub_core hw))
      (hM'_col_avoid_F.mono_right hFarc_sub_core)
      ((hF_disj_A.symm.mono_left (fun _ h => Or.inl (Or.inl (Or.inr h)))).mono_right
        (hFarc_sub_core.trans hF_core_sub_fr))
      V_seam hVseam_open hVseam_bdy hVseam_K
      (hBdy_avoid_F.mono_right hFarc_sub_core)
      hCext_cpt hCext_disj hBdy_avoid_Cext
      (r_tube_max := 1) (ρ_cap := ρ_cap) zero_lt_one hρ_cap_pos
  -- Verify `flip_b = target_flip`.
  have hflip_val : flip_b = target_flip := by
    have h : (if flip_b then (-1 : ℤ) else 1) = if target_flip then (-1 : ℤ) else 1 :=
      hflip_eq.trans hProd_eq
    by_cases ht : target_flip = true <;> cases flip_b <;> simp [ht] at h ⊢
  -- Verify `U_tube ⊆ U_room \ C_avoid`, `V_s0 ⊆ U_room \ C_avoid`, and `D_out : SmoothCap4D b_self`.
  have hUtube_in_F : U_tube ⊆ range F_aux.framing := by
    intro x hx
    rcases hUtube_sub hx with ⟨_, ⟨⟨u, v⟩, ⟨huK, hvB⟩, rfl⟩, rfl⟩
    have hv1 : ‖v‖ < r_out := mem_ball_zero_iff.mp hvB
    have hr1 : r_out ≤ 1 := hrout_le.trans (min_le_left _ _)
    let p : StandardHandle :=
      (⟨u, ball_subset_closedBall (hKarc_sub huK).1⟩, ⟨v, mem_closedBall_zero_iff.mpr (by linarith)⟩)
    exact ⟨p, (F_aux.extMap_eq p).symm⟩
  have hUtube_in_Usdiff : U_tube ⊆ U_room \ C_avoid := fun x hx =>
    ⟨hF_sub_U (hUtube_in_F hx),
      fun hC => Set.disjoint_left.mp hF_disj_A (hUtube_in_F hx) (Or.inr hC)⟩
  have hUtube_disj_bSelf : Disjoint U_tube (range b_self.map) :=
    (hFtube_disj_Cext.mono_left hUtube_sub).mono_right subset_union_right
  have hVs0_in_Usdiff : V_s0 ⊆ U_room \ C_avoid := fun x hx =>
    ⟨(hVs0_sub_Vseam hx).1, fun hC => (hVs0_sub_Vseam hx).2 (Or.inr hC)⟩
  have hVs0_disj_bSelf : Disjoint V_s0 (range b_self.map) :=
    hVs0_disj_Cext.mono_right subset_union_right
  have hVs0_disj_self : Disjoint V_s0 (range D_self.disc.core) :=
    Set.disjoint_left.mpr fun _ hx hs => (hVs0_sub_Vseam hx).2 (Or.inl (Or.inl hs))
  have hM'_rng_sub_M : range D_merid'.disc.framing ⊆ range D_merid.disc.framing := by
    rw [hM'_rng]; exact hDm_rng
  have hM'_col_disj_self : Disjoint (D_merid'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range D_self.disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hs
    change (2 / 3 : ℝ) ≤ ‖(p.1 : Euc2)‖ at hp
    rw [hM'_col_eq p (by linarith)] at hs
    exact Set.disjoint_left.mp hDm_col_disj ⟨p, hp, rfl⟩ hs
  have hD'_open_disj_bdy : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_self.map) :=
    ((((D_self.open_disj_bdy.union_left hUtube_disj_bSelf).union_left
      hbSelf_disj_contr.symm).union_left
      (hbSelf_disj_merid.symm.mono_left hM'_rng_sub_M)).union_left
      hVs0_disj_bSelf).mono_left hD'_open
  let D_out : SmoothCap4D b_self := ⟨D', hD'_bij, hD'_open_disj_bdy⟩
  -- Basic radius inequalities.
  have hρ₀_le_cap : ρ₀ ≤ ρ_cap := hρ₀_le.trans (min_le_left _ _)
  have hρ₀_le_qtr : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
  have hρ₀_le_c2 : ρ₀ ≤ c / 2 := hρ₀_le_cap.trans (min_le_left _ _)
  have hρ₀_lt_rdp : ρ₀ < r_dp := lt_of_le_of_lt (hρ₀_le_cap.trans (min_le_right _ _)) (by linarith)
  have hQtr_lt_inner : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  have hInner_lt_half : (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) < 1 / 2 * ρ₀ ^ 2 := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  have h58_lt_half : (5 / 8 : ℝ) * ρ₀ ^ 2 < 1 / 2 * ρ₀ := by nlinarith
  -- Step 6: Construct the unique meridian-hit point `y_merid` in Zone 3 Ring 4.
  let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [e0]
    nlinarith [norm_nonneg e0]
  have huhit_dist : ‖(u_hit : Euc2) - y_D‖ = c := by
    rw [hyD_eq, show u_hit.1 - (u_hit.1 + c • e0) = (-c) • e0 by rw [neg_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos, he0_norm, mul_one]
  have huhit_Z1 : ρ₀ < ‖(u_hit : Euc2) - y_D‖ := by rw [huhit_dist]; linarith
  let ψ : Euc2 → Euc2 := fun q => flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D)))
  have hw_ne : w_hit.1 ≠ 0 := norm_pos_iff.mp (by rw [hwhit_norm]; exact hc_pos)
  have hfw_ne : ρ₀⁻¹ • flipEuc2 flip_b w_hit.1 ≠ 0 :=
    smul_ne_zero (inv_ne_zero hρ₀_pos.ne')
      (norm_pos_iff.mp (by rw [ext_flipEuc2_norm, hwhit_norm]; exact hc_pos))
  let y_merid : Euc2 := y_D + (ρ₀ / 2) • circleInv2D (ρ₀⁻¹ • flipEuc2 flip_b w_hit.1)
  have hymerid_dist : ‖y_merid - y_D‖ = ρ₀ ^ 2 / (2 * c) := by
    dsimp only [y_merid]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < ρ₀ / 2),
      circleInv2D_norm hfw_ne, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos,
      ext_flipEuc2_norm, hwhit_norm]
    field_simp
  have hymerid_gt : (5 / 8 : ℝ) * ρ₀ ^ 2 < ‖y_merid - y_D‖ := by
    rw [hymerid_dist]
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
    nlinarith
  have hymerid_lt : ‖y_merid - y_D‖ < 1 / 2 * ρ₀ := by
    rw [hymerid_dist, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * c)]
    nlinarith
  have hymerid_open : y_merid ∈ OpenD2 :=
    hball_open (mem_closedBall.mpr (by rw [dist_eq_norm]; linarith))
  let y_merid_cd : ClosedD2 := ⟨y_merid, ball_subset_closedBall hymerid_open⟩
  have hψ_ymerid : ψ y_merid = w_hit.1 := by
    dsimp only [ψ, y_merid]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by positivity : ρ₀ / 2 ≠ 0), one_smul,
      circleInv2D_invol hfw_ne, smul_smul, mul_inv_cancel₀ hρ₀_pos.ne', one_smul, ext_flipEuc2_invol]
  have hψ_uniq : ∀ q : Euc2, q ≠ y_D → ψ q = w_hit.1 → q = y_merid := fun q hq hEq => by
    have hq' : (ρ₀ / 2)⁻¹ • (q - y_D) ≠ 0 :=
      smul_ne_zero (inv_ne_zero (by positivity : ρ₀ / 2 ≠ 0)) (sub_ne_zero.mpr hq)
    have h1 := congrArg (fun z => circleInv2D (ρ₀⁻¹ • flipEuc2 flip_b z)) hEq
    dsimp only [ψ] at h1
    rw [ext_flipEuc2_invol, smul_smul, inv_mul_cancel₀ hρ₀_pos.ne', one_smul,
      circleInv2D_invol hq'] at h1
    have h2 := congrArg (fun z => y_D + (ρ₀ / 2) • z) h1
    rw [smul_smul, mul_inv_cancel₀ (by positivity : ρ₀ / 2 ≠ 0), one_smul, add_sub_cancel] at h2
    exact h2
  have hψ_norm_le : ∀ q : Euc2, (5 / 8 : ℝ) * ρ₀ ^ 2 ≤ ‖q - y_D‖ → ‖ψ q‖ ≤ 1 := fun q hq => by
    have hq_pos : 0 < ‖q - y_D‖ := lt_of_lt_of_le (by positivity) hq
    have hq' : (ρ₀ / 2)⁻¹ • (q - y_D) ≠ 0 :=
      smul_ne_zero (inv_ne_zero (by positivity : ρ₀ / 2 ≠ 0)) (sub_ne_zero.mpr (norm_pos_iff.mp hq_pos |> sub_ne_zero.mp))
    dsimp only [ψ]
    rw [ext_flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
      circleInv2D_norm hq', norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : 0 < ρ₀ / 2)]
    have heq : ρ₀ * ((ρ₀ / 2)⁻¹ * ‖q - y_D‖)⁻¹ = ρ₀ ^ 2 / (2 * ‖q - y_D‖) := by field_simp
    rw [heq, div_le_one (by positivity)]
    nlinarith [sq_pos_of_pos hρ₀_pos]
  have hHit_D'_eq : D'.core u_hit = D'.core y_merid_cd := by
    rw [hZ1_eq u_hit huhit_Z1.le, hZ3_merid y_merid_cd hymerid_gt.le hymerid_lt]
    change D_self.disc.core u_hit = discCoreMap4D D_merid'.disc (ψ y_merid)
    rw [hψ_ymerid, ← ext_core_eq_discCoreMap4D D_merid'.disc w_hit]
    exact (hM'_only u_hit w_hit).mpr ⟨rfl, rfl⟩
  have huhit_ne_ym : u_hit.1 ≠ y_merid := fun h => by
    have := congrArg (fun z => ‖z - y_D‖) h; linarith
  -- Zone-3a inner scaling helpers.
  let χ : Euc2 → Euc2 := fun q => ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))
  let χ_inv : Euc2 → Euc2 := fun a => y_D + (ρ₀ / 2) • (ρ₀ • a)
  have hχ_linv : ∀ q, χ_inv (χ q) = q := fun q => by
    dsimp only [χ, χ_inv]
    rw [smul_smul, smul_smul, smul_smul,
      show ρ₀ / 2 * ρ₀ * ρ₀⁻¹ * (ρ₀ / 2)⁻¹ = 1 by field_simp [hρ₀_pos.ne'], one_smul, add_sub_cancel]
  have hχ_rinv : ∀ a, χ (χ_inv a) = a := fun a => by
    dsimp only [χ, χ_inv]
    rw [add_sub_cancel_left, smul_smul, smul_smul, smul_smul,
      show ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (ρ₀ / 2) * ρ₀ = 1 by field_simp [hρ₀_pos.ne'], one_smul]
  have hχ_norm : ∀ q, ‖χ q‖ = (2 / ρ₀ ^ 2) * ‖q - y_D‖ := fun q => by
    dsimp only [χ]
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      abs_of_pos hρ₀_pos, abs_of_pos (by positivity : 0 < ρ₀ / 2)]
    field_simp
  have hχinv_dist : ∀ a, ‖χ_inv a - y_D‖ = (1 / 2) * ρ₀ ^ 2 * ‖a‖ := fun a => by
    dsimp only [χ_inv]
    rw [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < ρ₀ / 2), abs_of_pos hρ₀_pos]
    ring
  -- Helper: Zone-1 meets Zone-3 ONLY at `(u_hit, y_merid_cd)`!
  have hZ1_Z3_only : ∀ x y : ClosedD2, ρ₀ ≤ ‖(x : Euc2) - y_D‖ → ‖(y : Euc2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.core x = D'.core y → x = u_hit ∧ y = y_merid_cd := by
    intro x y hx hy hEq
    rw [hZ1_eq x hx] at hEq
    by_cases h1 : ‖(y : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · rw [hZ3a_eq y h1] at hEq
      have ha_le : ‖χ y.1‖ ≤ 1 := by
        rw [hχ_norm]
        have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
        have hm := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / ρ₀ ^ 2 by positivity)
        have hs : (2 / ρ₀ ^ 2) * ((1 - δ_s) * (1 / 2 * ρ₀ ^ 2)) = 1 - δ_s := by field_simp
        linarith
      have hmem : D_self.disc.core x ∈ range D_contr.disc.core := by
        rw [← hDcz_co]
        exact ⟨⟨χ y.1, mem_closedBall_zero_iff.mpr ha_le⟩,
          (ext_core_eq_discCoreMap4D D_cz.disc _).trans hEq.symm⟩
      exact absurd hmem (Set.disjoint_left.mp hSelf_disj_contr ⟨x, rfl⟩)
    · by_cases h2 : ‖(y : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · exact absurd (hEq.symm ▸ ⟨x, rfl⟩ : D'.core y ∈ range D_self.disc.core)
          (Set.disjoint_left.mp hVs0_disj_self (hZ3_seam y (le_of_not_ge h1) h2))
      · by_cases h3 : ‖(y : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · exact absurd (hEq.symm ▸ ⟨x, rfl⟩ : D'.core y ∈ range D_self.disc.core)
            (Set.disjoint_left.mp hM'_col_disj_self (hZ3_col y (le_of_not_ge h2) h3))
        · have hy_ge : 5 / 8 * ρ₀ ^ 2 ≤ ‖(y : Euc2) - y_D‖ := le_of_not_ge h3
          rw [hZ3_merid y hy_ge hy] at hEq
          let q : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (hψ_norm_le y.1 hy_ge)⟩
          have hEq' : D_self.disc.core x = D_merid'.disc.core q :=
            hEq.trans (ext_core_eq_discCoreMap4D D_merid'.disc q).symm
          obtain ⟨hx_u, hq_w⟩ := (hM'_only x q).mp hEq'
          have hy_ne : y.1 ≠ y_D := fun h => by
            rw [h, sub_self, norm_zero] at hy_ge; nlinarith [sq_pos_of_pos hρ₀_pos]
          exact ⟨hx_u, Subtype.ext (hψ_uniq y.1 hy_ne (congrArg Subtype.val hq_w))⟩
  -- Helper: Full classification of every ordered double point `(x, y)` of `D'.core`!
  have hDP_classify : ∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
      (ρ₀ < ‖(x : Euc2) - y_D‖ ∧ ρ₀ < ‖(y : Euc2) - y_D‖ ∧ D_self.disc.core x = D_self.disc.core y) ∨
      (‖(x : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧
        χ x.1 ∈ ClosedD2 ∧ χ y.1 ∈ ClosedD2 ∧ χ x.1 ≠ χ y.1 ∧
        discCoreMap4D D_cz.disc (χ x.1) = discCoreMap4D D_cz.disc (χ y.1)) ∨
      (x = u_hit ∧ y = y_merid_cd) ∨
      (x = y_merid_cd ∧ y = u_hit) := by
    intro x y hxy hEq
    by_cases hx1 : ρ₀ ≤ ‖(x : Euc2) - y_D‖
    · by_cases hy1 : ρ₀ ≤ ‖(y : Euc2) - y_D‖
      · left
        have hs : D_self.disc.core x = D_self.disc.core y := by
          rwa [hZ1_eq x hx1, hZ1_eq y hy1] at hEq
        have hx_gt : ρ₀ < ‖(x : Euc2) - y_D‖ := by
          by_contra hle; push Not at hle
          have hmem : x.1 ∈ Metric.ball y_D r_dp := by
            rw [Metric.mem_ball, dist_eq_norm]; linarith
          exact hr_dp_disj hmem ⟨(x, y), ⟨hxy, hs⟩, rfl⟩
        have hy_gt : ρ₀ < ‖(y : Euc2) - y_D‖ := by
          by_contra hle; push Not at hle
          have hmem : y.1 ∈ Metric.ball y_D r_dp := by
            rw [Metric.mem_ball, dist_eq_norm]; linarith
          exact hr_dp_disj hmem ⟨(y, x), ⟨hxy.symm, hs.symm⟩, rfl⟩
        exact ⟨hx_gt, hy_gt, hs⟩
      · by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · exact absurd (hEq.symm.trans (hZ1_eq x hx1)) (hZ2_disj_Z1 y x hy2 (not_le.mp hy1) hx1)
        · exact Or.inr (Or.inr (Or.inl (hZ1_Z3_only x y hx1 (not_le.mp hy2) hEq)))
    · by_cases hx2 : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖
      · by_cases hy1 : ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · exact absurd (hEq.trans (hZ1_eq y hy1)) (hZ2_disj_Z1 x y hx2 (not_le.mp hx1) hy1)
        · by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
          · exact absurd (hZ2_inj ⟨hx2, not_le.mp hx1⟩ ⟨hy2, not_le.mp hy1⟩ hEq) hxy
          · exact absurd hEq (hZ2_disj_Z3 x y hx2 (not_le.mp hx1) (not_le.mp hy2))
      · have hx3 : ‖(x : Euc2) - y_D‖ < 1 / 2 * ρ₀ := not_le.mp hx2
        by_cases hy1 : ρ₀ ≤ ‖(y : Euc2) - y_D‖
        · obtain ⟨hy_u, hx_m⟩ := hZ1_Z3_only y x hy1 hx3 hEq.symm
          exact Or.inr (Or.inr (Or.inr ⟨hx_m, hy_u⟩))
        · by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖(y : Euc2) - y_D‖
          · exact absurd hEq.symm (hZ2_disj_Z3 y x hy2 (not_le.mp hy1) hx3)
          · have hy3 : ‖(y : Euc2) - y_D‖ < 1 / 2 * ρ₀ := not_le.mp hy2
            by_cases hxin : ‖(x : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
            · by_cases hyin : ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · right; left
                have hxa : ‖χ x.1‖ < 1 / 2 := by
                  rw [hχ_norm]
                  have hm := mul_lt_mul_of_pos_left hxin (show (0 : ℝ) < 2 / ρ₀ ^ 2 by positivity)
                  have hs : (2 / ρ₀ ^ 2) * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by
                    field_simp [hρ₀_pos.ne']; norm_num
                  linarith
                have hya : ‖χ y.1‖ < 1 / 2 := by
                  rw [hχ_norm]
                  have hm := mul_lt_mul_of_pos_left hyin (show (0 : ℝ) < 2 / ρ₀ ^ 2 by positivity)
                  have hs : (2 / ρ₀ ^ 2) * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by
                    field_simp [hρ₀_pos.ne']; norm_num
                  linarith
                refine ⟨hxin, hyin,
                  mem_closedBall_zero_iff.mpr (by linarith),
                  mem_closedBall_zero_iff.mpr (by linarith),
                  fun h => hxy (Subtype.ext (by have := congrArg χ_inv h; rwa [hχ_linv, hχ_linv] at this)), ?_⟩
                rw [← hZ3a_eq x (hxin.trans hQtr_lt_inner).le, ← hZ3a_eq y (hyin.trans hQtr_lt_inner).le]
                exact hEq
              · exact absurd ⟨y, ⟨not_lt.mp hyin, hy3⟩, hEq.symm⟩
                  (Set.disjoint_left.mp hZ3_in_out_disj ⟨x, hxin, rfl⟩)
            · by_cases hyin : ‖(y : Euc2) - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · exact absurd ⟨x, ⟨not_lt.mp hxin, hx3⟩, hEq⟩
                  (Set.disjoint_left.mp hZ3_in_out_disj ⟨y, hyin, rfl⟩)
              · exact absurd (hZ3_out_inj ⟨not_lt.mp hxin, hx3⟩ ⟨not_lt.mp hyin, hy3⟩ hEq) hxy
  -- Step 7: Sign computations on the 3 blocks.
  have hSelf_dp_open : ∀ u v : ClosedD2, u ≠ v → D_self.disc.core u = D_self.disc.core v →
      (u : Euc2) ∈ OpenD2 ∧ (v : Euc2) ∈ OpenD2 := by
    suffices hs : ∀ a c : ClosedD2, a ≠ c → D_self.disc.core a = D_self.disc.core c →
        (a : Euc2) ∈ OpenD2 from fun u v h e => ⟨hs u v h e, hs v u h.symm e.symm⟩
    intro a c hac hEq
    by_contra hnot
    have ha : ‖(a : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp a.2) (not_lt.mp fun hh => hnot (mem_ball_zero_iff.mpr hh))
    exact hac (Subtype.ext (D_self.zeroSheetPush_boundary_unique ha c.2
      ((D_self.zeroSheetPush_eq_core a).trans (hEq.trans (D_self.zeroSheetPush_eq_core c).symm))).symm)
  have hsign_Z1 : ∀ x y : Euc2, x ∈ OpenD2 → y ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → ρ₀ < ‖y - y_D‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x y =
      manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x y :=
    fun x y hx hy hrx hry =>
      manifoldTransverseSign4D_congr_nhds orient (hZ1_germ x hx hrx) (hZ1_germ y hy hry)
  have hsign_Z3a : ∀ x y : Euc2, ‖x - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖y - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
      discCoreMap4D D_cz.disc (χ x) = discCoreMap4D D_cz.disc (χ y) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x y =
      manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) (χ x) (χ y) := by
    intro x y hx hy hEq
    rw [manifoldTransverseSign4D_congr_nhds orient
      (hZ3a_germ x (hx.trans hQtr_lt_inner)) (hZ3a_germ y (hy.trans hQtr_lt_inner))]
    have hdx := ext_det_fderiv_innerScale y_D hρ₀_pos x
    have hdy := ext_det_fderiv_innerScale y_D hρ₀_pos y
    change manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc ∘ χ) (discCoreMap4D D_cz.disc ∘ χ) x y = _
    have hEq_sym : discCoreMap4D D_cz.disc (χ y) = (discCoreMap4D D_cz.disc ∘ χ) x := hEq.symm
    have hstep1 : manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc ∘ χ)
        (discCoreMap4D D_cz.disc ∘ χ) x y =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc ∘ χ)
          (discCoreMap4D D_cz.disc) x (χ y) := by
      rw [manifoldTransverseSign4D_comp_diffeo_right orient
        (ext_discCoreMap4D_diffAt D_cz.disc (χ y) (hEq_sym.symm ▸ mem_chart_source Euc4 _))
        hdy.1 hdy.2.ne', ite_eq_left hdy.2, one_mul]
    have hstep2 : manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc ∘ χ)
        (discCoreMap4D D_cz.disc) x (χ y) =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc)
          (discCoreMap4D D_cz.disc ∘ χ) (χ y) x :=
      manifoldTransverseSign4D_swap orient hEq_sym
    have hstep3 : manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc)
        (discCoreMap4D D_cz.disc ∘ χ) (χ y) x =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc)
          (discCoreMap4D D_cz.disc) (χ y) (χ x) := by
      have hsrc : discCoreMap4D D_cz.disc (χ x) ∈ (chartAt Euc4 (discCoreMap4D D_cz.disc (χ y))).source := by
        rw [hEq]; exact mem_chart_source Euc4 _
      rw [manifoldTransverseSign4D_comp_diffeo_right orient
        (ext_discCoreMap4D_diffAt D_cz.disc (χ x) hsrc) hdx.1 hdx.2.ne',
        ite_eq_left hdx.2, one_mul]
    have hstep4 : manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc)
        (discCoreMap4D D_cz.disc) (χ y) (χ x) =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc)
          (discCoreMap4D D_cz.disc) (χ x) (χ y) :=
      manifoldTransverseSign4D_swap orient hEq
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))
  have hsign_hit_fwd :
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') u_hit.1 y_merid = δ := by
    rw [manifoldTransverseSign4D_congr_nhds orient
      (hZ1_germ u_hit.1 hu_open huhit_Z1) (hZ3_merid_germ y_merid hymerid_gt hymerid_lt)]
    change manifoldTransverseSign4D orient (discCoreMap4D D_self.disc) (discCoreMap4D D_merid'.disc ∘ ψ)
      u_hit.1 y_merid = δ
    have hym_ne : y_merid ≠ y_D := fun h => by
      rw [h, sub_self, norm_zero] at hymerid_gt; nlinarith [sq_pos_of_pos hρ₀_pos]
    have hdψ := ext_det_fderiv_meridInvMap flip_b y_D hρ₀_pos hym_ne
    have hEq_at : discCoreMap4D D_merid'.disc (ψ y_merid) = discCoreMap4D D_self.disc u_hit.1 := by
      rw [hψ_ymerid, ← ext_core_eq_discCoreMap4D D_merid'.disc w_hit,
        ← ext_core_eq_discCoreMap4D D_self.disc u_hit]
      exact ((hM'_only u_hit w_hit).mpr ⟨rfl, rfl⟩).symm
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (ext_discCoreMap4D_diffAt D_merid'.disc (ψ y_merid) (hEq_at.symm ▸ mem_chart_source Euc4 _))
      hdψ.1 hdψ.2.1, hdψ.2.2, hflip_val, hψ_ymerid, hM'_sign_eq]
    exact hshift_eq
  have hsign_hit_bwd :
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') y_merid u_hit.1 = δ := by
    have hEq : discCoreMap4D D' y_merid = discCoreMap4D D' u_hit.1 := by
      rw [← ext_core_eq_discCoreMap4D D' y_merid_cd, ← ext_core_eq_discCoreMap4D D' u_hit]
      exact hHit_D'_eq.symm
    rw [manifoldTransverseSign4D_swap orient hEq.symm]
    exact hsign_hit_fwd
  -- Step 8: Abstract 3-block bijection `(DP(D_self) ⊕ DP(D_cz)) ⊕ Bool ≃ DP(D')` (zero `whnf` blowup).
  have hZ1_dist : ∀ p ∈ orderedDPSet4D (discCoreMap4D D_self.disc),
      ρ₀ < ‖p.1 - y_D‖ ∧ ρ₀ < ‖p.2 - y_D‖ := by
    intro p hp
    constructor <;> (by_contra hle; push Not at hle)
    · exact hr_dp_disj (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))
        ⟨(⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩),
          ⟨fun h => hp.2.2.1 (congrArg Subtype.val h), by
            rw [ext_core_eq_discCoreMap4D D_self.disc, ext_core_eq_discCoreMap4D D_self.disc]
            exact hp.2.2.2⟩, rfl⟩
    · exact hr_dp_disj (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))
        ⟨(⟨p.2, hp.2.1⟩, ⟨p.1, hp.1⟩),
          ⟨fun h => hp.2.2.1 (congrArg Subtype.val h).symm, by
            rw [ext_core_eq_discCoreMap4D D_self.disc, ext_core_eq_discCoreMap4D D_self.disc]
            exact hp.2.2.2.symm⟩, rfl⟩
  have hZ3_dist : ∀ p ∈ orderedDPSet4D (discCoreMap4D D_cz.disc),
      ‖χ_inv p.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖χ_inv p.2 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
    intro p hp
    have hdp := hDcz_dp ⟨p.1, hp.1⟩ ⟨p.2, hp.2.1⟩
      (fun h => hp.2.2.1 (congrArg Subtype.val h))
      (by rw [ext_core_eq_discCoreMap4D D_cz.disc, ext_core_eq_discCoreMap4D D_cz.disc]; exact hp.2.2.2)
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    exact ⟨by rw [hχinv_dist]; nlinarith [hdp.1], by rw [hχinv_dist]; nlinarith [hdp.2.1]⟩
  obtain ⟨eAll, he1, he2, heF, heT⟩ := ext_threeBlock_equiv
    (A := orderedDPSet4D (discCoreMap4D D_self.disc))
    (B := orderedDPSet4D (discCoreMap4D D_cz.disc))
    (C := orderedDPSet4D (discCoreMap4D D'))
    (fun p : Euc2 × Euc2 => (χ_inv p.1, χ_inv p.2))
    (fun p : Euc2 × Euc2 => (χ p.1, χ p.2))
    (fun p => Prod.ext (hχ_rinv p.1) (hχ_rinv p.2))
    (fun p => Prod.ext (hχ_linv p.1) (hχ_linv p.2))
    (u_hit.1, y_merid) (y_merid, u_hit.1)
    (fun h => huhit_ne_ym (congrArg Prod.fst h))
    (fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, by
      have hd := hZ1_dist p hp
      let p1 : ClosedD2 := ⟨p.1, hp.1⟩
      let p2 : ClosedD2 := ⟨p.2, hp.2.1⟩
      have h1 : discCoreMap4D D' p.1 = discCoreMap4D D_self.disc p.1 :=
        (ext_core_eq_discCoreMap4D D' p1).symm.trans
          ((hZ1_eq p1 hd.1.le).trans (ext_core_eq_discCoreMap4D D_self.disc p1))
      have h2 : discCoreMap4D D' p.2 = discCoreMap4D D_self.disc p.2 :=
        (ext_core_eq_discCoreMap4D D' p2).symm.trans
          ((hZ1_eq p2 hd.2.le).trans (ext_core_eq_discCoreMap4D D_self.disc p2))
      exact h1.trans (hp.2.2.2.trans h2.symm)⟩)
    (fun p hp => by
      have hd := hZ3_dist p hp
      have h1cl : χ_inv p.1 ∈ ClosedD2 :=
        ball_subset_closedBall (hball_open (mem_closedBall.mpr (by rw [dist_eq_norm]; nlinarith)))
      have h2cl : χ_inv p.2 ∈ ClosedD2 :=
        ball_subset_closedBall (hball_open (mem_closedBall.mpr (by rw [dist_eq_norm]; nlinarith)))
      refine ⟨h1cl, h2cl,
        fun h => hp.2.2.1 (by have := congrArg χ h; rwa [hχ_rinv, hχ_rinv] at this), ?_⟩
      let q1 : ClosedD2 := ⟨χ_inv p.1, h1cl⟩
      let q2 : ClosedD2 := ⟨χ_inv p.2, h2cl⟩
      have h1 : discCoreMap4D D' (χ_inv p.1) = discCoreMap4D D_cz.disc p.1 := by
        rw [← ext_core_eq_discCoreMap4D D' q1, hZ3a_eq q1 (hd.1.trans hQtr_lt_inner).le]
        exact congrArg (discCoreMap4D D_cz.disc) (hχ_rinv p.1)
      have h2 : discCoreMap4D D' (χ_inv p.2) = discCoreMap4D D_cz.disc p.2 := by
        rw [← ext_core_eq_discCoreMap4D D' q2, hZ3a_eq q2 (hd.2.trans hQtr_lt_inner).le]
        exact congrArg (discCoreMap4D D_cz.disc) (hχ_rinv p.2)
      exact h1.trans (hp.2.2.2.trans h2.symm))
    ⟨u_hit.2, y_merid_cd.2, huhit_ne_ym, by
      rw [← ext_core_eq_discCoreMap4D D' u_hit, ← ext_core_eq_discCoreMap4D D' y_merid_cd]
      exact hHit_D'_eq⟩
    ⟨y_merid_cd.2, u_hit.2, huhit_ne_ym.symm, by
      rw [← ext_core_eq_discCoreMap4D D' y_merid_cd, ← ext_core_eq_discCoreMap4D D' u_hit]
      exact hHit_D'_eq.symm⟩
    (fun p => ρ₀ < ‖p.1 - y_D‖ ∧ ρ₀ < ‖p.2 - y_D‖)
    (fun p => ‖p.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖p.2 - y_D‖ < 1 / 4 * ρ₀ ^ 2)
    hZ1_dist hZ3_dist
    (fun _ hP hQ => by nlinarith [hP.1, hQ.1, sq_pos_of_pos hρ₀_pos])
    (fun hP => by linarith [hP.2, hymerid_lt])
    (fun hP => by linarith [hP.1, hymerid_lt])
    (fun hQ => by nlinarith [hQ.1, huhit_Z1, sq_pos_of_pos hρ₀_pos])
    (fun hQ => by nlinarith [hQ.2, huhit_Z1, sq_pos_of_pos hρ₀_pos])
    (fun z hz => by
      let x : ClosedD2 := ⟨z.1, hz.1⟩
      let y : ClosedD2 := ⟨z.2, hz.2.1⟩
      have hxy : x ≠ y := fun h => hz.2.2.1 (congrArg Subtype.val h)
      have hEq : D'.core x = D'.core y := by
        rw [ext_core_eq_discCoreMap4D D' x, ext_core_eq_discCoreMap4D D' y]; exact hz.2.2.2
      rcases hDP_classify x y hxy hEq with
        ⟨_, _, hs⟩ | ⟨_, _, hxc, hyc, hne, hce⟩ | ⟨hxu, hym⟩ | ⟨hxm, hyu⟩
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, by
          rw [← ext_core_eq_discCoreMap4D D_self.disc x, ← ext_core_eq_discCoreMap4D D_self.disc y]
          exact hs⟩
      · exact Or.inr (Or.inl ⟨hxc, hyc, hne, hce⟩)
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (congrArg Subtype.val hxu) (congrArg Subtype.val hym))))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext (congrArg Subtype.val hxm) (congrArg Subtype.val hyu)))))
  have hfSelf_ord := ext_orderedDP_finite_of_closedD2 D_self.disc hSelf_fin
  have hfDcz_ord := ext_orderedDP_finite_of_closedD2 D_cz.disc hDcz_fin
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D_self.disc)) := hfSelf_ord.fintype
  let _ : Fintype (orderedDPSet4D (discCoreMap4D D_cz.disc)) := hfDcz_ord.fintype
  have hfD'_ord : (orderedDPSet4D (discCoreMap4D D')).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv _ eAll)
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}.Finite := by
    refine (hfD'_ord.preimage (f := fun p : ClosedD2 × ClosedD2 => ((p.1 : Euc2), (p.2 : Euc2)))
      (fun a _ b _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))).subset ?_
    rintro ⟨a, b⟩ ⟨hab, hEq⟩
    exact ⟨a.2, b.2, fun h => hab (Subtype.ext h), by
      rw [← ext_core_eq_discCoreMap4D D' a, ← ext_core_eq_discCoreMap4D D' b]; exact hEq⟩
  have hD'_bal : discSelfInterSignSum orient D' = discSelfInterSignSum orient D_self.disc + δ := by
    have hadd := ext_discSelfInterSignSum_eq_add_pair orient δ hfSelf_ord hfDcz_ord hfD'_ord eAll
      (fun p => by
        rw [he1 p]
        have hx := hSelf_dp_open ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2.1⟩
          (fun h => p.2.2.2.1 (congrArg Subtype.val h))
          (by rw [ext_core_eq_discCoreMap4D D_self.disc, ext_core_eq_discCoreMap4D D_self.disc]; exact p.2.2.2.2)
        have hd := hZ1_dist p.1 p.2
        exact hsign_Z1 p.1.1 p.1.2 hx.1 hx.2 hd.1 hd.2)
      (fun p => by
        rw [he2 p]
        have hd := hZ3_dist p.1 p.2
        have hEq' : discCoreMap4D D_cz.disc (χ (χ_inv p.1.1)) = discCoreMap4D D_cz.disc (χ (χ_inv p.1.2)) := by
          rw [hχ_rinv, hχ_rinv]; exact p.2.2.2.2
        rw [hsign_Z3a _ _ hd.1 hd.2 hEq', hχ_rinv, hχ_rinv])
      (fun fl => by
        cases fl
        · rw [heF]; exact hsign_hit_fwd
        · rw [heT]; exact hsign_hit_bwd)
    rw [hadd, hDcz_bal, add_zero]
  -- Step 9: Package all 7 conclusions!
  refine ⟨D_out, ?_, ?_, hD'_col, ?_, hD'_fin, ?_, hD'_bal⟩
  · refine hD'_open.trans ?_
    rintro x ((((h | h) | h) | h) | h)
    · exact hSelf_open_U h
    · exact (hUtube_in_Usdiff h).1
    · exact hContr_U h
    · exact hMerid_U (hM'_rng_sub_M h)
    · exact (hVs0_in_Usdiff h).1
  · refine hD'_rng.trans ?_
    rintro x ((((h | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inr (hUtube_in_Usdiff h)
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr (hM'_rng_sub_M h))
    · exact Or.inr (hVs0_in_Usdiff h)
  · intro x y hxy hEq
    rcases hDP_classify x y hxy hEq with
      ⟨hx, hy, hs⟩ | ⟨hx, hy, hxc, hyc, hne, hce⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hop := hSelf_dp_open x y hxy hs
      rw [hsign_Z1 x.1 y.1 hop.1 hop.2 hx hy]
      exact hSelf_sign x y hxy hs
    · rw [hsign_Z3a x.1 y.1 hx hy hce]
      exact (hDcz_dp ⟨χ x.1, hxc⟩ ⟨χ y.1, hyc⟩ (fun h => hne (congrArg Subtype.val h))
        (by rw [ext_core_eq_discCoreMap4D D_cz.disc, ext_core_eq_discCoreMap4D D_cz.disc]; exact hce)).2.2
    · rw [hsign_hit_fwd]; rcases hδ with rfl | rfl <;> norm_num
    · rw [hsign_hit_bwd]; rcases hδ with rfl | rfl <;> norm_num
  · intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_classify x y hxy hEq1 with
      ⟨hx, _, hs1⟩ | ⟨hx, _, hxc, hyc, hne1, hce1⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hDP_classify x z hxz hEq2 with
        ⟨_, _, hs2⟩ | ⟨hx', _, _, _, _, _⟩ | ⟨rfl, _⟩ | ⟨hxm, _⟩
      · exact hSelf_nt x y z hxy hxz hyz hs1 hs2
      · nlinarith [sq_pos_of_pos hρ₀_pos]
      · exact hxy (hHit_nodp y hs1.symm).symm
      · rw [hxm] at hx; linarith
    · rcases hDP_classify x z hxz hEq2 with
        ⟨hx', _, _⟩ | ⟨_, _, _, hzc, hne2, hce2⟩ | ⟨hxu, _⟩ | ⟨hxm, _⟩
      · nlinarith [sq_pos_of_pos hρ₀_pos]
      · have hne3 : (⟨χ y.1, hyc⟩ : ClosedD2) ≠ ⟨χ z.1, hzc⟩ := fun h =>
          hyz (Subtype.ext (by have := congrArg (χ_inv ∘ Subtype.val) h; simpa [hχ_linv] using this))
        exact hDcz_nt ⟨χ x.1, hxc⟩ ⟨χ y.1, hyc⟩ ⟨χ z.1, hzc⟩
          (fun h => hne1 (congrArg Subtype.val h)) (fun h => hne2 (congrArg Subtype.val h)) hne3
          (by rw [ext_core_eq_discCoreMap4D D_cz.disc, ext_core_eq_discCoreMap4D D_cz.disc]; exact hce1)
          (by rw [ext_core_eq_discCoreMap4D D_cz.disc, ext_core_eq_discCoreMap4D D_cz.disc]; exact hce2)
      · rw [hxu] at hx; nlinarith [sq_pos_of_pos hρ₀_pos]
      · rw [hxm] at hx; nlinarith [sq_pos_of_pos hρ₀_pos]
    · rcases hDP_classify x z hxz hEq2 with
        ⟨_, _, hs2⟩ | ⟨hx', _, _, _, _, _⟩ | ⟨_, rfl⟩ | ⟨hxm, _⟩
      · exact hxz (hHit_nodp z hs2.symm).symm
      · nlinarith [sq_pos_of_pos hρ₀_pos]
      · exact hyz rfl
      · exact huhit_ne_ym (congrArg Subtype.val hxm)
    · rcases hDP_classify y_merid_cd z hxz hEq2 with
        ⟨hx', _, _⟩ | ⟨hx', _, _, _, _, _⟩ | ⟨hxu, _⟩ | ⟨_, rfl⟩
      · linarith
      · nlinarith [sq_pos_of_pos hρ₀_pos]
      · exact huhit_ne_ym.symm (congrArg Subtype.val hxu)
      · exact hyz rfl

end PureShiftPM1

/-! ## Part 3 — V3 Height-2 Exterior `±1` Self-Intersection Shift (Disjoint Dual Case) -/

section V3ShiftDisjDual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **V3 Exterior `±1` Self-Intersection Shift (Core-Disjoint Dual)**:
Given a self-transverse, finite, triple-free top cap `D_self` on `(k, i)` and a core-disjoint
self-transverse, finite, triple-free dual cap `D_dual` on `(k, dual i)` inside `U_amb`,
shifts `discSelfInterSignSum P.orient` of `D_self` by ANY prescribed `δ ∈ {1, -1}` while
keeping `D_out`'s open interior inside `U_amb \ AllBodies`, avoiding `Z_avoid`, preserving
the exact attaching boundary `height2CapBoundary (G_W k) i`, and keeping self-transversality,
finiteness, and triple-freeness! -/
theorem ext_v3_cap_shift_selfInter_pm1_of_disj_dual_ST
    (k : OG.κ) (i : Height2CapIndex (G_W k))
    (D_self : SmoothCap4D (height2CapBoundary (G_W k) i))
    (D_dual : SmoothCap4D (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)))
    (hSelf_body : ∀ l, Disjoint (D_self.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hDual_body : ∀ l, Disjoint (D_dual.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
    (hSelf_sign : ∀ x y : ClosedD2, x ≠ y → D_self.disc.core x = D_self.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self.disc) (discCoreMap4D D_self.disc) x.1 y.1 ≠ 0)
    (hSelf_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self.disc.core p.1 = D_self.disc.core p.2}.Finite)
    (hSelf_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self.disc.core x = D_self.disc.core y → D_self.disc.core x ≠ D_self.disc.core z)
    (hDual_sign : ∀ x y : ClosedD2, x ≠ y → D_dual.disc.core x = D_dual.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual.disc) (discCoreMap4D D_dual.disc) x.1 y.1 ≠ 0)
    (hDual_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual.disc.core p.1 = D_dual.disc.core p.2}.Finite)
    (hDual_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual.disc.core x = D_dual.disc.core y → D_dual.disc.core x ≠ D_dual.disc.core z)
    (hSelf_disj_dual : Disjoint (range D_self.disc.core) (range D_dual.disc.framing))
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
    (hZ_self : Disjoint Z_avoid (range D_self.disc.framing))
    {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ D_out : SmoothCap4D (height2CapBoundary (G_W k) i),
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_amb ∧
      (∀ l, Disjoint (D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      Disjoint (range D_out.disc.framing) Z_avoid ∧
      (∀ x y : ClosedD2, x ≠ y → D_out.disc.core x = D_out.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_out.disc) (discCoreMap4D D_out.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_out.disc.core x = D_out.disc.core y → D_out.disc.core x ≠ D_out.disc.core z) ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient D_self.disc + δ := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hBdy_sub_tor : range (height2CapBoundary (G_W k) i).map ⊆
      (height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i) '' modelPuncturedTorus4D := by
    rcases i with ⟨br, a⟩
    cases a with
    | inl l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
    | inr l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
  -- Put `range D_self.disc.core` into `Z_avoid`? Wait: `range D_self.core` touches `b_self ⊆ tor`!
  -- Wait: use `A_self = Z_avoid ∪ range D_dual.disc.framing` so `D_self_std` stays disjoint from both!
  let A_self : Set M := Z_avoid ∪ range D_dual.disc.framing
  have hAs_closed : IsClosed A_self :=
    hZ_closed.union (isCompact_range D_dual.disc.framing.continuous).isClosed
  have hAs_disj : Disjoint A_self (range (height2CapBoundary (G_W k) i).map) := by
    refine (hZ_tor.mono_right hBdy_sub_tor).union_left ?_
    rw [Set.disjoint_left]
    rintro x ⟨p, rfl⟩ hx
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hDual_body k) ⟨p, hp, rfl⟩
        (height2CapBoundary_subset_body (G_W k) i hx)
    · have he : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (not_lt.mp fun hh => hp (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
      exact Set.disjoint_left.mp
        (height2CapBoundaries_pairwise (G_W k) (height2CapDualIndex_ne (G_W k) i))
        ⟨q, (D_dual.disc.agrees_boundary q).symm⟩ hx
  -- First standardize `D_self` collar avoiding `Z_avoid ∪ range D_dual.disc.framing`,
  -- then choose `Z_ext := Z_avoid ∪ (D_self_std '' {‖u‖ ≤ 1 - δ_s / 8})`? Wait: `D_merid` hits
  -- `D_self_std` at `u_hit` inside `{1 - δ_s/4 ≤ ‖u‖}`! Even simpler: call `exists_v3_standardized_extCollar_cap`
  -- on `D_self` and notice `exists_v3_exterior_dual_contraction_ST` ALREADY accepts `Z_avoid` avoiding
  -- `tor` and `D_dual`, so `Z_ext := Z_avoid ∪ D_self_std.disc.core '' {u | ‖u‖ ≤ 1 - δ_s}`?
  -- Wait: `D_contr` avoids `Z_ext`, AND `D_contr` avoids `D_self_std.core` near `‖u‖ ≥ 1 - δ_s` only if
  -- `D_contr` stays in `range D_dual_std ∪ V_ext`! So let's call `exists_v3_exterior_dual_contraction_ST`
  -- with `Z_avoid' := Z_avoid ∪ range D_self.disc.core`? No, `b_self ⊆ tor` touches `D_self.core` at `‖u‖ = 1`.
  -- Actually `D_self.core '' {‖u‖ ≤ 1 - δ_s}` misses `tor` (open interior avoids `bodyCarrier`!).
  -- Wait: call `exists_v3_exterior_dual_contraction_ST` with `Z_avoid` and check `D_self_std` vs `D_contr`!
  -- To guarantee `Disjoint (range D_self_std.disc.core) (range D_contr.disc.core)` in 1 line,
  -- we pass `Z_self_in` (closed, avoiding `tor`) — wait `D_self_std` collar at `1 - δ_s ≤ ‖u‖ < 1`
  -- has `V_ext` touching `b_self` where `D_self_std` is standardized as `extBasisModel4D side`!
  -- In fact, `P₂` is already disjoint from ALL of `range D_self_std.disc.core` (line 487 of `ExteriorCaps4D`),
  -- and `K_A ⊆ range D_dual_std`, and `asymmetricContractSurfaceStageA_balanced` allows ANY `V_amb ⊇ P₂`
  -- (so `V_amb` can avoid `range D_self_std.disc.core`!).
  -- Therefore, we directly invoke `exists_v3_standardized_extCollar_cap` + `exists_exterior_torus_stage_ST`
  -- + `asymmetricContractSurfaceStageA_balanced` in `V_c := U_room \ (Z_avoid ∪ range D_self_std.disc.core)`!
  obtain ⟨D_self_std, δ_s, Λ_s, hδs0, hδs8, hΛs0, hΛs1, hSeIn, hSeCol, _, hSeOpenU, hSeBody,
      hSeAv, _, _, hSeDP, hSeSignEq, hSeSum⟩ :=
    exists_v3_standardized_extCollar_cap k i D_self hSelf_body U_amb hUamb_open hUamb_core
      hUamb_K hUamb_foreign hSelf_open_U A_self hAs_closed hAs_disj
  have hSe_disj_Z : Disjoint (range D_self_std.disc.framing) Z_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hz
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ_s
    · rw [hSeIn p hp] at hz; exact Set.disjoint_left.mp hZ_self hz ⟨p, rfl⟩
    · exact Set.disjoint_left.mp hSeAv ⟨p, le_of_not_ge hp, rfl⟩ (Or.inl hz)
  have hSe_core_disj_dual : Disjoint (range D_self_std.disc.core) (range D_dual.disc.framing) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hd
    let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    by_cases hp : ‖(u : Euc2)‖ ≤ 1 - δ_s
    · change D_self_std.disc.framing p ∈ _ at hd
      rw [hSeIn p hp] at hd
      exact Set.disjoint_left.mp hSelf_disj_dual ⟨u, rfl⟩ hd
    · exact Set.disjoint_left.mp hSeAv ⟨p, le_of_not_ge hp, rfl⟩ (Or.inr hd)
  let Z_dual : Set M := Z_avoid ∪ range D_self_std.disc.core
  have hZdual_cl : IsClosed Z_dual :=
    hZ_closed.union (isCompact_range D_self_std.disc.core.continuous).isClosed
  have hBdyDual_sub_tor : range (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)).map ⊆
      (height2BranchStage (G_W k) i.1).torusMap (height2CapHandle (G_W k) i) '' modelPuncturedTorus4D := by
    rcases i with ⟨br, a⟩
    cases a with
    | inl l => exact ((height2BranchStage (G_W k) br).basisB_subset_bdry l).trans sdiff_subset
    | inr l => exact ((height2BranchStage (G_W k) br).basisA_subset_bdry l).trans sdiff_subset
  have hZdual_disj_bDual : Disjoint Z_dual
      (range (height2CapBoundary (G_W k) (height2CapDualIndex (G_W k) i)).map) := by
    refine (hZ_tor.mono_right hBdyDual_sub_tor).union_left ?_
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hb
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hSeBody k)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        (height2CapBoundary_subset_body (G_W k) _ hb)
    · have he : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (not_lt.mp fun hh => hu (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr he⟩
      exact Set.disjoint_left.mp
        (height2CapBoundaries_pairwise (G_W k) (height2CapDualIndex_ne (G_W k) i).symm)
        ⟨q, (D_self_std.disc.agrees_boundary q).symm⟩ hb
  obtain ⟨D_dual_std, δ_d, Λ_d, hδd0, hδd8, hΛd0, hΛd1, hDuIn, hDuCol, _, hDuOpenU, hDuBody,
      hDuAv, _, _, hDuDP, hDuSignEq, _⟩ :=
    exists_v3_standardized_extCollar_cap k (height2CapDualIndex (G_W k) i) D_dual hDual_body
      U_amb hUamb_open hUamb_core hUamb_K hUamb_foreign hDual_open_U Z_dual hZdual_cl hZdual_disj_bDual
  have hDu_disj_Zdual : Disjoint (range D_dual_std.disc.framing) Z_dual := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hz
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ 1 - δ_d
    · rw [hDuIn p hp] at hz
      rcases hz with hZ | hS
      · exact Set.disjoint_left.mp hZ_dual hZ ⟨p, rfl⟩
      · exact Set.disjoint_left.mp hSe_core_disj_dual hS ⟨p, rfl⟩
    · exact Set.disjoint_left.mp hDuAv ⟨p, le_of_not_ge hp, rfl⟩ hz
  let S := height2BranchStage (G_W k) i.1
  let h := height2CapHandle (G_W k) i
  let side := height2CapSide (G_W k) i
  have hDuCol' : ∀ p : StandardHandle, 1 - δ_d / 4 ≤ ‖(p.1 : Euc2)‖ →
      D_dual_std.disc.framing p = S.torusMap h (extBasisModel4D (!side) (collarLinMap Λ_d (handleToEuc4 p))) := by
    intro p hp
    have h1 := hDuCol p hp
    change D_dual_std.disc.framing p =
      S.torusMap (height2CapHandle (G_W k) (height2CapDualIndex (G_W k) i))
        (extBasisModel4D (height2CapSide (G_W k) (height2CapDualIndex (G_W k) i))
          (collarLinMap Λ_d (handleToEuc4 p))) at h1
    rwa [height2CapHandle_dual (G_W k) i, height2CapSide_dual (G_W k) i] at h1
  let RestBody : Set M := (G_W k).stage1.toThickened.thickening ∪
    ⋃ br' : {br' : Fin (G_W k).stage1.toThickened.genus ⊕ Fin (G_W k).stage1.toThickened.genus // br' ≠ i.1},
      (height2BranchStage (G_W k) br'.1).toThickened.thickening
  let V_ext : Set M := U_amb ∩ RestBodyᶜ ∩ Z_avoidᶜ
  have hVext_open : IsOpen V_ext :=
    (hUamb_open.inter (isClosed_rest_of_body (G_W k) i.1).isOpen_compl).inter hZ_closed.isOpen_compl
  have hTorSubS : S.torusMap h '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact (subset_iUnion (fun t => S.torusMap t '' modelPuncturedTorus4D) h).trans subset_union_right
  have hVext_tor : S.torusMap h '' modelPuncturedTorus4D ⊆ V_ext := fun x hx =>
    ⟨⟨hUamb_core (by
        rcases i with ⟨br, _⟩
        cases br with
        | inl j => exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩))
        | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, hTorSubS hx⟩)),
      fun hr => Set.disjoint_left.mp (stage2_torus_disjoint_rest_of_body (G_W k) i.1 h) hx hr⟩,
     fun hz => Set.disjoint_left.mp hZ_tor hz hx⟩
  have hVext_sdiff_body : ∀ l, Disjoint (V_ext \ S.toThickened.thickening)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => by
    by_cases hlk : l = k
    · subst hlk
      refine (Disjoint.union_right disjoint_sdiff_left ?_).mono_right
        (bodyCarrier_subset_branch_union_rest (G_W l) i.1)
      exact disjoint_compl_left.mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_right))
    · exact (hUamb_foreign l hlk).mono_left (sdiff_subset.trans (inter_subset_left.trans inter_subset_left))
  obtain ⟨b_merid, P₂, D_merid0, K_A, _, _, hP2_g, _, _, _, _, _, _,
      hP2_sub, hM0_sub, hM0_inj, hM0_disj_P2, hP2_disj_self, hM0_disj_KA,
      hKA_rng_sub, hKA_open_sub, hKA_disj_P2, hHit0, hKA_sign, hKA_fin, hKA_nt⟩ :=
    exists_exterior_torus_stage_ST S h side D_self_std D_dual_std
      hδs0 hδs8 hΛs0 hΛs1 hδd0 hδd8 hΛd0 hΛd1 hSeCol hDuCol'
      ((hSeBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      ((hDuBody k).mono_right (sepHeight2_branch_subset_body (G_W k) i.1))
      V_ext hVext_open hVext_tor (hUamb_K.mono_left (inter_subset_left.trans inter_subset_left))
  -- Thin `K_A` off `range D_merid0.disc.core` and contract `P₂` inside
  -- `V_P2 := (V_ext \ S.thickening) \ (range D_self_std.disc.core ∪ range D_merid0.disc.core)`!
  have hM0_core_cl : IsClosed (range D_merid0.disc.core) :=
    (isCompact_range D_merid0.disc.core.continuous).isClosed
  have hP2_tor_disj_M0core : Disjoint (P₂.torusMap ⟨0, P₂.genus_pos⟩ '' modelPuncturedTorus4D)
      (range D_merid0.disc.core) := by
    rw [Set.disjoint_left]
    rintro x hxT ⟨u, rfl⟩
    by_cases hu : (u : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp hM0_disj_P2
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        (P₂.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hxT⟩))
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2)
          (not_lt.mp fun hlt => hu (mem_ball_zero_iff.mpr hlt))
      let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy P₂ ⟨0, P₂.genus_pos⟩) hxT
        ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
  obtain ⟨K_A', hKA'_M0, hKA'_rng, hKA'_open, hKA'_coreMap, hKA'_coreEq, _⟩ :=
    K_A.exists_thinning_into_open hM0_core_cl.isOpen_compl
      (union_subset (fun _ hx hM => Set.disjoint_left.mp hM0_disj_KA hM hx)
        (fun _ hx hM => Set.disjoint_left.mp hP2_tor_disj_M0core
          (P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ hx).1 hM))
  let V_P2 : Set M :=
    ((V_ext \ S.toThickened.thickening) \ range D_self_std.disc.core) \ range D_merid0.disc.core
  have hVP2_open : IsOpen V_P2 :=
    ((hVext_open.sdiff S.toThickened.isCompact_thickening.isClosed).sdiff
      (isCompact_range D_self_std.disc.core.continuous).isClosed).sdiff hM0_core_cl
  have hVP2_tor : ∀ j : Fin P₂.toThickened.genus, P₂.torusMap j '' modelPuncturedTorus4D ⊆ V_P2 := by
    intro j x hx
    have hj0 : j = ⟨0, P₂.genus_pos⟩ := Fin.ext (by omega)
    subst hj0
    have hMemP2 : x ∈ P₂.toThickened.thickening :=
      P₂.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩, hx⟩)
    exact ⟨⟨hP2_sub hMemP2, fun hs => Set.disjoint_left.mp hP2_disj_self hMemP2 hs⟩,
      fun hm => Set.disjoint_left.mp hP2_tor_disj_M0core hx hm⟩
  have hDu_sign : ∀ x y : ClosedD2, x ≠ y → D_dual_std.disc.core x = D_dual_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_dual_std.disc) (discCoreMap4D D_dual_std.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy hEq => by
      rw [hDuSignEq P.orient x y hxy hEq]; exact hDual_sign x y hxy ((hDuDP x y hxy).mp hEq)
  have hDu_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_dual_std.disc.core p.1 = D_dual_std.disc.core p.2}.Finite :=
    hDual_fin.subset fun p hp => ⟨hp.1, (hDuDP p.1 p.2 hp.1).mp hp.2⟩
  have hDu_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_dual_std.disc.core x = D_dual_std.disc.core y → D_dual_std.disc.core x ≠ D_dual_std.disc.core z :=
    fun x y z hxy hxz hyz h1 h2 =>
      hDual_nt x y z hxy hxz hyz ((hDuDP x y hxy).mp h1) ((hDuDP x z hxz).mp h2)
  let CA_fam : ∀ j : Fin P₂.toThickened.genus, SmoothCap4D (P₂.toThickened.basisA j) := fun j =>
    (show (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j from Fin.ext (by omega)) ▸ K_A'
  have hCA_eq : ∀ j : Fin P₂.toThickened.genus,
      range (CA_fam j).disc.framing = range K_A'.disc.framing ∧
      (CA_fam j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        K_A'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u, (CA_fam j).disc.core u = K_A'.disc.core u) ∧
      discCoreMap4D (CA_fam j).disc = discCoreMap4D K_A'.disc := fun j => by
    have hj : (⟨0, P₂.genus_pos⟩ : Fin P₂.toThickened.genus) = j := Fin.ext (by omega)
    dsimp only [CA_fam]; subst hj; exact ⟨rfl, rfl, fun _ => rfl, rfl⟩
  obtain ⟨D_contr, r_col, hr_col, hContr_col, hContr_rng, hContr_open,
      hContr_sign, hContr_fin, hContr_nt, hContr_bal⟩ :=
    asymmetricContractSurfaceStageA_balanced P.orient P₂ CA_fam
      (fun j => by rw [(hCA_eq j).2.1]; exact hKA_disj_P2.mono_left hKA'_open)
      (fun j₁ j₂ hne => absurd (Fin.ext (by omega)) hne)
      (fun j x y hxy hEq => by
        rw [(hCA_eq j).2.2.2, hKA'_coreMap]
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact hKA_sign P.orient x y hxy hEq hDu_sign)
      (fun j => (hKA_fin hDu_fin).subset <| by
        rintro ⟨x, y⟩ ⟨hxy, hEq⟩
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at hEq
        exact ⟨hxy, hEq⟩)
      (fun j x y z hxy hxz hyz h1 h2 => by
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 y, hKA'_coreEq x, hKA'_coreEq y] at h1
        rw [(hCA_eq j).2.2.1 x, (hCA_eq j).2.2.1 z, hKA'_coreEq x, hKA'_coreEq z] at h2
        exact hKA_nt hDu_nt x y z hxy hxz hyz h1 h2)
      V_P2 hVP2_open hVP2_tor
      (hUamb_K.mono_left (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans
        (inter_subset_left.trans inter_subset_left)))))
  -- Clearances of `D_contr`:
  have hKA_full_body : ∀ l, Disjoint (range K_A.disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hb
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (hDuBody l) (hKA_open_sub ⟨p, hp, rfl⟩) hb
    · have he : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
          (not_lt.mp fun hh => hp (mem_ball_zero_iff.mpr hh))
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
      have hmemP : K_A.disc.framing p ∈ P₂.toThickened.thickening := by
        rw [K_A.disc.agrees_boundary q, P₂.thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨⟨0, P₂.genus_pos⟩,
          (P₂.basisA_subset_bdry ⟨0, P₂.genus_pos⟩ ⟨q, rfl⟩).1⟩)
      exact Set.disjoint_left.mp (hVext_sdiff_body l) (hP2_sub hmemP) hb
  have hContr_sub_all : range D_contr.disc.framing ⊆
      ((V_ext \ S.toThickened.thickening) \ range D_self_std.disc.core) ∪
        range D_dual_std.disc.framing := by
    refine hContr_rng.trans ?_
    rintro x ((hP | hCA) | hV)
    · exact Or.inl ⟨hP2_sub hP, fun hs => Set.disjoint_left.mp hP2_disj_self hP hs⟩
    · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
      rw [(hCA_eq j).1] at hj
      exact Or.inr (hKA_rng_sub (hKA'_rng hj))
    · exact Or.inl hV.1
  have hContr_disj_self : Disjoint (range D_contr.disc.core) (range D_self_std.disc.core) := by
    rw [Set.disjoint_left]
    intro x hx hs
    rcases hContr_sub_all (D_contr.disc.range_core_subset hx) with hVc | hDu
    · exact hVc.2 hs
    · exact Set.disjoint_left.mp hDu_disj_Zdual hDu (Or.inr hs)
  have hContr_disj_Z : Disjoint (range D_contr.disc.framing) Z_avoid := by
    rw [Set.disjoint_left]
    intro x hx hz
    rcases hContr_sub_all hx with hVc | hDu
    · exact hVc.1.1.2 hz
    · exact Set.disjoint_left.mp hDu_disj_Zdual hDu (Or.inl hz)
  have hContr_U : range D_contr.disc.framing ⊆ U_amb := by
    intro x hx
    rcases hContr_sub_all hx with hVc | hDu
    · exact hVc.1.1.1.1
    · rcases hDu with ⟨p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact hDuOpenU ⟨p, hp, rfl⟩
      · have he : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (not_lt.mp fun hh => hp (mem_ball_zero_iff.mpr hh))
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr he⟩
        rw [D_dual_std.disc.agrees_boundary q]
        exact hUamb_core (height2CapBoundary_subset_extCoreBody (G_W k) _ ⟨q, rfl⟩)
  have hContr_body : ∀ l, Disjoint (range D_contr.disc.framing)
      (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l =>
    (Disjoint.union_left
      (Disjoint.union_left ((hVext_sdiff_body l).mono_left hP2_sub)
        (disjoint_iUnion_left.mpr fun j => by
          rw [(hCA_eq j).1]; exact (hKA_full_body l).mono_left hKA'_rng))
      ((hVext_sdiff_body l).mono_left (sdiff_subset.trans sdiff_subset))).mono_left hContr_rng
  -- Thin `D_merid0` off `D_contr`'s compact interior `K_cin` using `ext_thin_merid_collar_avoid` (`r_lo = 0`)!
  let r_cut : ℝ := max (1 / 2) r_col
  have hr_cut_lt : r_cut < 1 := max_lt (by norm_num) hr_col
  let K_cin : Set M := D_contr.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ r_cut}
  have hKcin_cl : IsClosed K_cin :=
    ((isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))
      continuous_const).isCompact.image D_contr.disc.framing.continuous).isClosed
  have hKcin_open : K_cin ⊆ D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_lt hp hr_cut_lt), rfl⟩
  have hContrOpen_disj_M0core : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range D_merid0.disc.core) := by
    refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left hContr_open
    · rw [Set.disjoint_left]
      rintro x ⟨hxP2, hxNb⟩ ⟨u, rfl⟩
      by_cases hu : (u : Euc2) ∈ OpenD2
      · exact Set.disjoint_left.mp hM0_disj_P2
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩ hxP2
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (not_lt.mp fun hlt => hu (mem_ball_zero_iff.mpr hlt))
        let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact hxNb ⟨q, (D_merid0.disc.agrees_boundary q).symm⟩
    · exact disjoint_iUnion_left.mpr fun j => by
        rw [(hCA_eq j).2.1]
        exact disjoint_compl_left.mono_left ((image_subset_range _ _).trans hKA'_M0)
    · exact disjoint_sdiff_left
  obtain ⟨D_merid, hM_rng, hM_open, hM_inj, hM_core, hM_coreMap, hM_disj_Kcin'⟩ :=
    ext_thin_merid_collar_avoid D_merid0 hM0_inj le_rfl zero_lt_one hKcin_cl
      (D_contr.open_disj_bdy.symm.mono_right hKcin_open)
      (hContrOpen_disj_M0core.symm.mono (image_subset_range _ _) hKcin_open)
  have hM_disj_Kcin : Disjoint (range D_merid.disc.framing) K_cin :=
    hM_disj_Kcin'.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨p, norm_nonneg _, rfl⟩)
  have hC_disj_M : Disjoint
      (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, _, rfl⟩ hxM
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ r_cut
    · exact Set.disjoint_left.mp hM_disj_Kcin (image_subset_range _ _ hxM) ⟨p, hpr, rfl⟩
    · have hp_gt : r_cut < ‖(p.1 : Euc2)‖ := lt_of_not_ge hpr
      have hEqP2 : D_contr.disc.framing p = P₂.baseMap (handleToEuc4 p) :=
        hContr_col p ((le_max_right _ _).trans hp_gt.le)
      have hp_punc : p ∈ puncturedDiscBase P₂.toThickened.genus P₂.genus_pos := by
        intro j; by_contra hlt
        have := punctureBall_norm_lt_quarter P₂.genus_pos j (le_of_not_ge hlt)
        linarith [le_max_left (1 / 2 : ℝ) r_col]
      exact Set.disjoint_left.mp hM0_disj_P2 (hM_open hxM)
        (by rw [hEqP2, P₂.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_punc, rfl⟩, rfl⟩)
  -- Define `U_room := (U_amb \ (G_W k).bodyCarrier) \ Z_avoid` (automatically avoids ALL foreign bodies too!).
  let U_room : Set M := (U_amb \ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier) \ Z_avoid
  have hUroom_open : IsOpen U_room :=
    (hUamb_open.sdiff (G_W k).isCompact_bodyCarrier_v2.isClosed).sdiff hZ_closed
  have hUroom_K : Disjoint U_room OG.obstacleW :=
    hUamb_K.mono_left (sdiff_subset.trans sdiff_subset)
  have hUroom_body : ∀ l, Disjoint U_room (G_W l).toEmbeddedCappedGrope4D.bodyCarrier := fun l => by
    by_cases hlk : l = k
    · subst hlk; exact disjoint_sdiff_left.mono_left sdiff_subset
    · exact (hUamb_foreign l hlk).mono_left (sdiff_subset.trans sdiff_subset)
  obtain ⟨u_hit, hu_open, hu_iff, hu_tr, hu_abs⟩ := hHit0
  have hHit_only' : ∀ u q : ClosedD2, D_self_std.disc.core u = D_merid.disc.core q ↔
      u = u_hit ∧ q = ⟨0, mem_closedBall_self zero_le_one⟩ := fun u q => by
    rw [hM_core q]; exact hu_iff u q
  have hHit_nodp : ∀ u : ClosedD2, D_self_std.disc.core u = D_self_std.disc.core u_hit → u = u_hit :=
    fun u hu => ((hu_iff u ⟨0, mem_closedBall_self zero_le_one⟩).mp
      (hu.trans ((hu_iff u_hit ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩))).1
  have hSe_sign : ∀ x y : ClosedD2, x ≠ y → D_self_std.disc.core x = D_self_std.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_self_std.disc) (discCoreMap4D D_self_std.disc) x.1 y.1 ≠ 0 :=
    fun x y hxy hEq => by
      rw [hSeSignEq P.orient x y hxy hEq]; exact hSelf_sign x y hxy ((hSeDP x y hxy).mp hEq)
  have hSe_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_self_std.disc.core p.1 = D_self_std.disc.core p.2}.Finite :=
    hSelf_fin.subset fun p hp => ⟨hp.1, (hSeDP p.1 p.2 hp.1).mp hp.2⟩
  have hSe_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_self_std.disc.core x = D_self_std.disc.core y → D_self_std.disc.core x ≠ D_self_std.disc.core z :=
    fun x y z hxy hxz hyz h1 h2 =>
      hSelf_nt x y z hxy hxz hyz ((hSeDP x y hxy).mp h1) ((hSeDP x z hxz).mp h2)
  have hM_sub_Uroom : range D_merid.disc.framing ⊆ U_room := fun x hx =>
    let hm := hM0_sub (hM_rng hx)
    ⟨⟨hm.1.1.1, fun hb => Set.disjoint_left.mp (hVext_sdiff_body k) hm hb⟩, hm.1.2⟩
  obtain ⟨D_out, hOut_openU, hOut_rng, _, hOut_sign, hOut_fin, hOut_nt, hOut_bal⟩ :=
    ext_cap_shift_selfInter_pm1_of_disj_contr_ST P.orient D_self_std hSe_sign hSe_fin hSe_nt
      D_merid hM_inj D_contr hC_disj_M hContr_sign hContr_fin hContr_nt hContr_bal
      hu_open hHit_only' (by rw [hM_coreMap]; exact hu_tr)
      (by rw [hM_coreMap]; exact hu_abs P.orient) hHit_nodp
      hContr_disj_self.symm
      (hP2_disj_self.mono_left P₂.toThickened.bdry_subset)
      ((hContr_body k).symm.mono_left (height2CapBoundary_subset_body (G_W k) i))
      (((hVext_sdiff_body k).mono_left (hM_rng.trans hM0_sub)).symm.mono_left
        (height2CapBoundary_subset_body (G_W k) i))
      isCompact_empty (notMem_empty _) (disjoint_empty _)
      hUroom_open hUroom_K
      (fun x hx => ⟨⟨hSeOpenU hx, fun hb => Set.disjoint_left.mp (hSeBody k) hx hb⟩,
        fun hz => Set.disjoint_left.mp hSe_disj_Z (image_subset_range _ _ hx) hz⟩)
      (fun x hx => ⟨⟨hContr_U hx, fun hb => Set.disjoint_left.mp (hContr_body k) hx hb⟩,
        fun hz => Set.disjoint_left.mp hContr_disj_Z hx hz⟩)
      hM_sub_Uroom hδ
  refine ⟨D_out,
    hOut_openU.trans (sdiff_subset.trans sdiff_subset),
    fun l => (hUroom_body l).mono_left hOut_openU,
    ?_, hOut_sign, hOut_fin, hOut_nt, by rw [hOut_bal, hSeSum P.orient]⟩
  rw [Set.disjoint_left]
  intro x hx hz
  rcases hOut_rng hx with (((hs | hc) | hm) | hu)
  · exact Set.disjoint_left.mp hSe_disj_Z hs hz
  · exact Set.disjoint_left.mp hContr_disj_Z hc hz
  · exact (hM_sub_Uroom hm).2 hz
  · exact hu.1.2 hz

end V3ShiftDisjDual

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.ext_orderedDPSet4D_sum_even
#print axioms Poincare4DModern.Core.ext_discSelfInterSignSum_eq_add_cross_pair
#print axioms Poincare4DModern.Core.ext_discSelfInterSignSum_eq_add_pair
#print axioms Poincare4DModern.Core.ext_thin_merid_collar_avoid
#print axioms Poincare4DModern.Core.ext_cap_shift_selfInter_pm1_of_disj_contr_ST
#print axioms Poincare4DModern.Core.ext_v3_cap_shift_selfInter_pm1_of_disj_dual_ST

