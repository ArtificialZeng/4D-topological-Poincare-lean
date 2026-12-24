import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ExteriorSphere4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_SingleGrope4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Cross-Shell Separation Engine (Part 2) — Balanced Exterior Crossing Elimination & Diffeomorphism Push Invariance

Builds two 100% unconditional geometric engines directly on top of the hot compiled `.olean`s
`OAI_SwarmSep_ExteriorSphere4D`, `OAI_SwarmSep_AsymTools4D`, and `OAI_SwarmSep_FinitePush4D`:

1. **Algebraic Sign-Sum Evenness & Disjoint-Sum Additivity**:
   - `orderedDPSet4D_sum_even`: proves `2 ∣ ∑ p ∈ hfin.toFinset, manifoldTransverseSign4D orient f f p.1 p.2`
     via the fixed-point-free sign-preserving swap involution `(u, v) ↔ (v, u)`.
   - `discSelfInterSignSum_eq_add_of_equiv_sum`: proves exact additivity
     `discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂`
     under any sign-preserving disjoint-sum equivalence `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ≃ orderedDPSet4D D'`.
2. **Unconditional Balanced Exterior Single-Crossing Elimination
   (`swarm_crossShell_exterior_eliminate_crossing_balanced_ST`)**:
   Upgrades `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d` to a complete
   balanced `SmoothCap4D b_D` surgery theorem:
   - constructs `D_out : SmoothCap4D b_D` staying strictly inside ANY prescribed open surgery room
     `U_room` (such as `sepSurgeryOpen Q k`, preserving `cap_open_body`, `cap_foreign_body`,
     `cap_dual`, `cap_open_ext`, and any compact obstacle avoidance `C_avoid`),
   - preserves an exact outer collar `R_col ≤ ‖p.1‖` identically (preserving standardized exterior collars!),
   - preserves `cap_sign`, `cap_finite`, `cap_no_triple`, AND proves exact algebraic balance preservation
     `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc`,
   - eliminates the crossing `(y_D, x_start)` with `F` (strictly reducing `F`-crossings whenever
     `Disjoint (range D_contr.disc.core) (range F.core)`).
3. **Unconditional Diffeomorphism Push Balance Preservation**:
   - `swarm_crossShell_mapDiffeoRel_preserves_invariants`: proves via `frameOrientSignAt4D_const` that
     for EVERY `SmoothDiffeo4D M` `Φ` (no orientation hypothesis required!), `C.mapDiffeoRel Φ`
     preserves `cap_sign`, `cap_finite`, `cap_no_triple`, multiplies `discSelfInterSignSum` by a
     constant sign `ε₀ ∈ {1, -1}`, and therefore ALWAYS preserves `discSelfInterSignSum = 0`!
   - `swarm_crossShell_finiteCorePush_preserves_balance`: upgrades `exists_finite_coreSeparatedCaps`
     to preserve `cap_sign`, `cap_finite`, `cap_no_triple`, and `discSelfInterSignSum = 0` on every
     cap in any finite triple-free balanced batch inside an open room `N`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

/-! ## Part 1 — Sign-Sum Evenness & Disjoint-Sum Additivity -/

section SignSumAdditivity

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- The ordered double-point sign sum of any finite-DP 2D core map in a 4-manifold is even,
because `(u, v) ↦ (v, u)` is a fixed-point-free sign-preserving involution (`manifoldTransverseSign4D_symm`). -/
lemma orderedDPSet4D_sum_even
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
    have hFin : eT ⟨x, hx⟩ = eT ⟨y, hy⟩ := Fin.ext hEq
    exact congrArg Subtype.val (eT.injective hFin)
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
Under any sign-preserving bijection `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ≃ orderedDPSet4D D'`,
the algebraic self-intersection sign sum splits additively! -/
theorem discSelfInterSignSum_eq_add_of_equiv_sum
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
    have hSub : e (Sum.inl ⟨p.1, (hf₁.mem_toFinset).mp p.2⟩) =
        e (Sum.inr ⟨q.1, (hf₂.mem_toFinset).mp q.2⟩) := Subtype.ext hEq.symm
    have hSum := e.injective hSub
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
  obtain ⟨m₁, hm₁⟩ := orderedDPSet4D_sum_even orient (discCoreMap4D D₁) hf₁
  obtain ⟨m₂, hm₂⟩ := orderedDPSet4D_sum_even orient (discCoreMap4D D₂) hf₂
  rw [hTotal, hm₁, hm₂]
  omega

end SignSumAdditivity

/-! ## Part 2 — Unconditional Balanced Exterior Single-Crossing Elimination -/

section BalancedExteriorTubing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma crossShell_cap_dp_in_openD2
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

private lemma crossShell_core_eq_discCoreMap4D
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (x : ClosedD2) :
    D.core x = discCoreMap4D D x.1 := by
  have h := D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact h.symm

set_option maxHeartbeats 1200000 in
/-- **Unconditional Balanced Exterior Single-Crossing Elimination
(`swarm_crossShell_exterior_eliminate_crossing_balanced_ST`)**:
Upgrades `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d` to a full
balanced `SmoothCap4D b_D` surgery theorem preserving:
1. Open room confinement `D_out.disc.framing '' {p | p.1 ∈ OpenD2} ⊆ U_room` (so when
   `U_room = sepSurgeryOpen Q k`, ALL body, foreign-body, dual, and exterior-obstacle
   clearances are preserved identically!),
2. Compact obstacle avoidance (`U_tube` and `V_s0` avoid `C_avoid`),
3. Exact outer collar agreement (`R_col ≤ ‖p.1‖ → D_out.disc.framing p = D.disc.framing p`,
   preserving any standardized exterior collar!),
4. Self-transversality (`cap_sign`), finiteness (`cap_finite`), triple-freeness (`cap_no_triple`),
   AND **exact algebraic balance preservation**
   `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc`,
5. Elimination of the crossing `(y_D, x_start)` with `F` (strictly reducing `F`-crossings
   whenever `Disjoint (range D_contr.disc.core) (range F.core)`). -/
theorem swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST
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
    (hFarc_U : discCoreMap4D F '' (OpenD2 \ Z) ⊆ U_room)
    {ρ_max : ℝ} (hρ_max : 0 < ρ_max) :
    ∃ D_out : SmoothCap4D b_D,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          ((range F.framing ∪ V_seam) ∩ (U_room \ C_avoid)) ∧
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
        D.disc.core x ∈ range F.core ∧ (x : Euc2) ≠ y_D) ∧
      (∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ ρ_max ∧
        (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → D_out.disc.core x = D.disc.core x) ∧
        (∀ x : ClosedD2, (x : Euc 2) ∈ OpenD2 → ρ₀ < ‖(x : Euc 2) - y_D‖ →
          discCoreMap4D D_out.disc =ᶠ[𝓝 x.1] discCoreMap4D D.disc) ∧
        (∀ x w : ClosedD2, ρ₀ ≤ ‖(x : Euc 2) - y_D‖ → x ≠ w →
          D_out.disc.core x = D_out.disc.core w → D.disc.core x = D.disc.core w)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  -- Step 1: Compact extended avoidance set `C_ext` enforcing BOTH `U_room` containment and `range b_D.map` avoidance!
  let C_room : Set M := range F.framing \ U_room
  have hCroom_cpt : IsCompact C_room :=
    (isCompact_range F.framing.continuous).diff hU_open
  let C_ext : Set M := C_avoid ∪ range b_D.map ∪ C_room
  have hCext_cpt : IsCompact C_ext :=
    (hC_cpt.union (isCompact_range b_D.isEmbedding.continuous)).union hCroom_cpt
  have hCext_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_ext :=
    (hC_disj.union_right hbD_disj_arc.symm).union_right
      (Set.disjoint_left.mpr fun _ hx hcr => hcr.2 (hFarc_U hx))
  have hBdy_avoid_Cext : Disjoint (range b_merid.map) C_ext :=
    (hBdy_avoid_C.union_right (hbD_disj_Vseam.symm.mono_left hVseam_bdy)).union_right
      (Set.disjoint_left.mpr fun _ hx hcr => hcr.2 (hVseam_U (hVseam_bdy hx)))
  -- Step 2: Choose `ρ_cap > 0` separating `y_D` strictly from all self-DPs of `D`!
  let S_dp : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  have hSdp_fin : S_dp.Finite := hD_fin.image _
  have hyD_not_Sdp : y_D ∉ S_dp := by
    rintro ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩
    have hca : (c : Euc2) ≠ (a : Euc2) := fun h => hac (Subtype.ext h.symm)
    have hEq' : D.disc.core c = D.disc.core ⟨a.1, ball_subset_closedBall hy_D⟩ := hEq.symm
    exact hD_yD_simple c hca hEq'
  obtain ⟨r_dp, hr_dp_pos, hr_dp_sub⟩ :=
    Metric.isOpen_iff.mp hSdp_fin.isClosed.isOpen_compl y_D hyD_not_Sdp
  set ρ_cap : ℝ := min (r_dp / 2) ρ_max
  have hρ_cap_pos : 0 < ρ_cap := lt_min (by positivity) hρ_max
  -- Step 3: Invoke the hot `disc_tube_along_guiding_arc_into_cap_4d`!
  obtain ⟨D', flip_b, D_cz, _F_cap, ρ₀, δ_s, r_in, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hBall_open, hδs_pos, hδs_le, _hrin_pos, _hrin_lt, hrout_le,
      _hKarc_cpt, hKarc_sub, _hxs_K, _hxe_K, hUtube_sub, hFtube_disj_Cext,
      _hVs0_open, hVs0_sub_Vseam, _hbdy_Vs0, hVs0_disj_Cext, _hUtube_Vs0, _hFlipSign,
      hDcz_fr, hDcz_co, hDcz_dp, hDcz_fin, hDcz_nt, hDcz_bal,
      hD'_bij, hZ1_eq, hZ1_nhds, _hZ3_Fcap, hZ3a_eq, hZ3a_nhds,
      hZ3_seam, hZ3_col, hZ3_merid, _hZ3_merid_nhds,
      hZ3b_inj, hZ3a_disj_Z3b, hZ2_inj, hZ2_in_U, hZ2_disj_Z1, hZ2_disj_Z3, hZ2_disj_F,
      hD'_rng, hD'_open, hD'_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d orient F hF_bij D D_merid hM_inj D_contr hC_disj_M
      hC_transv hC_fin hC_nt hC_bal hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D
      hDF_eq hDF_transv hMF_eq hMF_transv hF_arc_inj hF_no_self hD_avoid_arc hM_only
      hM_col_avoid_arc hC_avoid_arc V_seam hVseam_open hVseam_bdy hVseam_K hBdy_avoid_arc
      hCext_cpt hCext_disj hBdy_avoid_Cext (r_tube_max := 1) (ρ_cap := ρ_cap) zero_lt_one hρ_cap_pos
  -- Step 4: Verify `U_tube ⊆ U_room \ C_avoid`, `V_s0 ⊆ U_room \ C_avoid`, and `SmoothCap4D b_D`!
  have hUtube_in_F : U_tube ⊆ range F.framing := by
    intro x hx
    rcases hUtube_sub hx with ⟨z, ⟨⟨u, v⟩, ⟨huK, hvB⟩, rfl⟩, rfl⟩
    have huD : u ∈ ClosedD2 := ball_subset_closedBall (hKarc_sub huK).1
    have hvD : v ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff]
      have hv1 : ‖v‖ < r_out := mem_ball_zero_iff.mp hvB
      have hr1 : r_out ≤ 1 := hrout_le.trans (min_le_left _ _)
      linarith
    let p : StandardHandle := (⟨u, huD⟩, ⟨v, hvD⟩)
    exact ⟨p, (F.extMap_eq p).symm⟩
  have hUtube_disj_Cext : Disjoint U_tube C_ext := hFtube_disj_Cext.mono_left hUtube_sub
  have hUtube_in_U : U_tube ⊆ U_room := fun x hx => by
    by_contra hxU
    exact Set.disjoint_left.mp hUtube_disj_Cext hx (Or.inr ⟨hUtube_in_F hx, hxU⟩)
  have hUtube_in_Usdiff : U_tube ⊆ U_room \ C_avoid := fun x hx =>
    ⟨hUtube_in_U hx, fun hC => Set.disjoint_left.mp hUtube_disj_Cext hx (Or.inl (Or.inl hC))⟩
  have hVs0_in_Usdiff : V_s0 ⊆ U_room \ C_avoid := fun x hx =>
    ⟨hVseam_U (hVs0_sub_Vseam hx), fun hC => Set.disjoint_left.mp hVs0_disj_Cext hx (Or.inl (Or.inl hC))⟩
  have hD'_open_disj_bdy : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_D.map) := by
    refine ((((D.open_disj_bdy.union_left
      (hUtube_disj_Cext.mono_right (subset_union_right.trans subset_union_left))).union_left
      hbD_disj_contr.symm).union_left
      hbD_disj_merid.symm).union_left
      (hVs0_disj_Cext.mono_right (subset_union_right.trans subset_union_left))).mono_left hD'_open
  let D_out : SmoothCap4D b_D := ⟨D', hD'_bij, hD'_open_disj_bdy⟩
  -- Step 5: Exact Zone-3 containment away from `range D.disc.core`!
  have hρ₀_le_quarter : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
  have hρ₀_le_cap : ρ₀ ≤ ρ_cap := hρ₀_le.trans (min_le_left _ _)
  have hρ₀_lt_rdp : ρ₀ < r_dp := by
    have hrc : ρ_cap ≤ r_dp / 2 := min_le_left _ _
    linarith
  have hρ₀_le_max : ρ₀ ≤ ρ_max := hρ₀_le_cap.trans (min_le_right _ _)
  have hQuarterSq_lt_inner : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    nlinarith
  have hInner_lt_half : (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) < 1 / 2 * ρ₀ ^ 2 := by
    have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
    nlinarith
  have hFiveEighths_lt : (5 / 8 : ℝ) * ρ₀ ^ 2 < 1 / 2 * ρ₀ := by nlinarith
  have hZ3_range : ∀ x : ClosedD2, ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.core x ∈ range D_contr.disc.core ∪ V_seam ∪ range D_merid.disc.framing := by
    intro x hx
    by_cases h1 : ‖(x : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · left; left
      rw [hZ3a_eq x h1, ← hDcz_co]
      let u : Euc 2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D))
      have hu_norm : ‖u‖ ≤ 1 := by
        dsimp only [u]
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_inv, abs_of_pos hρ₀_pos, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
        have hsq : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos
        have hEq1 : ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖(x : Euc 2) - y_D‖) = (2 / ρ₀ ^ 2) * ‖(x : Euc 2) - y_D‖ := by
          field_simp
        rw [hEq1]
        have hle1 : (2 / ρ₀ ^ 2) * ‖(x : Euc 2) - y_D‖ ≤ 1 - δ_s := by
          have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / ρ₀ ^ 2 by positivity)
          have hsimp : (2 / ρ₀ ^ 2) * ((1 - δ_s) * (1 / 2 * ρ₀ ^ 2)) = 1 - δ_s := by field_simp
          linarith
        linarith
      exact ⟨⟨u, mem_closedBall_zero_iff.mpr hu_norm⟩, crossShell_core_eq_discCoreMap4D D_cz.disc _⟩
    · by_cases h2 : ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · left; right
        exact hVs0_sub_Vseam (hZ3_seam x (le_of_not_ge h1) h2)
      · by_cases h3 : ‖(x : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · right
          exact image_subset_range _ _ (hZ3_col x (le_of_not_ge h2) h3)
        · right
          rw [hZ3_merid x (le_of_not_ge h3) hx]
          let w : Euc 2 := flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)))
          have hq_norm : (5 / 4 : ℝ) * ρ₀ ≤ ‖(ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
            have hlt : 5 / 8 * ρ₀ ^ 2 < ‖(x : Euc 2) - y_D‖ := lt_of_not_ge h3
            have hEq2 : (ρ₀ / 2)⁻¹ * (5 / 8 * ρ₀ ^ 2) = 5 / 4 * ρ₀ := by field_simp; ring
            have hmul := mul_le_mul_of_nonneg_left hlt.le (show (0 : ℝ) ≤ (ρ₀ / 2)⁻¹ by positivity)
            linarith
          have hq_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)‖ := by nlinarith
          have hw_le : ‖w‖ ≤ 1 := by
            dsimp only [w]
            rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
              circleInv2D_norm (norm_pos_iff.mp hq_pos)]
            have hmul := mul_le_mul_of_nonneg_left
              (inv_anti₀ (by nlinarith : 0 < (5 / 4 : ℝ) * ρ₀) hq_norm) hρ₀_pos.le
            have hsimp : ρ₀ * ((5 / 4 : ℝ) * ρ₀)⁻¹ = 4 / 5 := by field_simp
            linarith
          exact D_merid.disc.range_core_subset
            ⟨⟨w, mem_closedBall_zero_iff.mpr hw_le⟩, crossShell_core_eq_discCoreMap4D D_merid.disc _⟩
  have hZ3_disj_Dcore : ∀ x₁ x₂ : ClosedD2, ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.core x₁ ≠ D.disc.core x₂ := by
    intro x₁ x₂ hx₁ hEq
    have hm1 := hZ3_range x₁ hx₁
    have hm2 : D'.core x₁ ∈ range D.disc.core := ⟨x₂, hEq.symm⟩
    rcases hm1 with (hC | hV) | hM
    · exact Set.disjoint_left.mp hD_disj_contr hm2 hC
    · exact Set.disjoint_left.mp hD_disj_Vseam hm2 hV
    · exact Set.disjoint_left.mp hD_disj_merid hm2 hM
  -- Step 6: Affine scaling `ψ q = (1/2 * ρ₀^2)⁻¹ • (q - y_D)` and its inverse `ψ_inv u = y_D + (1/2 * ρ₀^2) • u`!
  let c : ℝ := 1 / 2 * ρ₀ ^ 2
  have hc_pos : 0 < c := by positivity
  let ψ (q : Euc 2) : Euc 2 := c⁻¹ • (q - y_D)
  let ψ_inv (u : Euc 2) : Euc 2 := y_D + c • u
  have hψ_eq : ∀ q : Euc 2, ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)) = ψ q := fun q => by
    dsimp only [ψ, c]
    rw [smul_smul]
    congr 1
    field_simp
  have hψ_left : ∀ u : Euc 2, ψ (ψ_inv u) = u := fun u => by
    dsimp only [ψ, ψ_inv]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hψ_right : ∀ q : Euc 2, ψ_inv (ψ q) = q := fun q => by
    dsimp only [ψ, ψ_inv]
    rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul, add_sub_cancel]
  have hψ_norm : ∀ q : Euc 2, ‖ψ q‖ = c⁻¹ * ‖q - y_D‖ := fun q => by
    dsimp only [ψ]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc_pos]
  have hψinv_dist : ∀ u : Euc 2, ‖ψ_inv u - y_D‖ = c * ‖u‖ := fun u => by
    dsimp only [ψ_inv]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  -- Exact classification of EVERY double point `(x₁, x₂)` of `D'`!
  have hDP_cases : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D'.core x₁ = D'.core x₂ →
      (ρ₀ < ‖(x₁ : Euc 2) - y_D‖ ∧ ρ₀ < ‖(x₂ : Euc 2) - y_D‖ ∧ D.disc.core x₁ = D.disc.core x₂) ∨
      (‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧
        ‖ψ x₁.1‖ < 1 / 2 ∧ ‖ψ x₂.1‖ < 1 / 2 ∧
        discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1)) := by
    intro x₁ x₂ hne hEq
    -- Rule out Zone 2 for both `x₁` and `x₂`
    have hNotZ2 : ∀ a b : ClosedD2, a ≠ b → D'.core a = D'.core b →
        ¬ (1 / 2 * ρ₀ ≤ ‖(a : Euc 2) - y_D‖ ∧ ‖(a : Euc 2) - y_D‖ < ρ₀) := by
      intro a b hab hE ⟨ha1, ha2⟩
      by_cases hb1 : ρ₀ ≤ ‖(b : Euc 2) - y_D‖
      · exact hZ2_disj_Z1 a b ha1 ha2 hb1 (hE.trans (hZ1_eq b hb1))
      · by_cases hb2 : 1 / 2 * ρ₀ ≤ ‖(b : Euc 2) - y_D‖
        · exact hab (hZ2_inj ⟨ha1, ha2⟩ ⟨hb2, lt_of_not_ge hb1⟩ hE)
        · exact hZ2_disj_Z3 a b ha1 ha2 (lt_of_not_ge hb2) hE
    by_cases h1 : ρ₀ ≤ ‖(x₁ : Euc 2) - y_D‖
    · by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
      · left
        have hEqD : D.disc.core x₁ = D.disc.core x₂ := by
          rw [← hZ1_eq x₁ h1, ← hZ1_eq x₂ h2]; exact hEq
        have hgt1 : ρ₀ < ‖(x₁ : Euc 2) - y_D‖ := by
          have hm : (x₁ : Euc 2) ∈ S_dp := ⟨(x₁, x₂), ⟨hne, hEqD⟩, rfl⟩
          have hnotB : (x₁ : Euc 2) ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        have hgt2 : ρ₀ < ‖(x₂ : Euc 2) - y_D‖ := by
          have hm : (x₂ : Euc 2) ∈ S_dp := ⟨(x₂, x₁), ⟨hne.symm, hEqD.symm⟩, rfl⟩
          have hnotB : (x₂ : Euc 2) ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        exact ⟨hgt1, hgt2, hEqD⟩
      · have h2_lt : ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
          by_contra hge
          exact hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨le_of_not_gt hge, lt_of_not_ge h2⟩
        exact False.elim (hZ3_disj_Dcore x₂ x₁ h2_lt (hEq.symm.trans (hZ1_eq x₁ h1)))
    · have h1_lt : ‖(x₁ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
        by_contra hge
        exact hNotZ2 x₁ x₂ hne hEq ⟨le_of_not_gt hge, lt_of_not_ge h1⟩
      by_cases h2 : ρ₀ ≤ ‖(x₂ : Euc 2) - y_D‖
      · exact False.elim (hZ3_disj_Dcore x₁ x₂ h1_lt (hEq.trans (hZ1_eq x₂ h2)))
      · have h2_lt : ‖(x₂ : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := by
          by_contra hge
          exact hNotZ2 x₂ x₁ hne.symm hEq.symm ⟨le_of_not_gt hge, lt_of_not_ge h2⟩
        have h1_in : ‖(x₁ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          by_contra hge1
          by_cases hge2 : 1 / 4 * ρ₀ ^ 2 ≤ ‖(x₂ : Euc 2) - y_D‖
          · exact hne (hZ3b_inj ⟨le_of_not_gt hge1, h1_lt⟩ ⟨hge2, h2_lt⟩ hEq)
          · exact Set.disjoint_left.mp hZ3a_disj_Z3b
              ⟨x₂, lt_of_not_ge hge2, hEq.symm⟩ ⟨x₁, ⟨le_of_not_gt hge1, h1_lt⟩, rfl⟩
        have h2_in : ‖(x₂ : Euc 2) - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          by_contra hge2
          exact Set.disjoint_left.mp hZ3a_disj_Z3b
            ⟨x₁, h1_in, rfl⟩ ⟨x₂, ⟨le_of_not_gt hge2, h2_lt⟩, hEq.symm⟩
        have hψ1 : ‖ψ x₁.1‖ < 1 / 2 := by
          rw [hψ_norm]
          have hmul := mul_lt_mul_of_pos_left h1_in (inv_pos.mpr hc_pos)
          have hsimp : c⁻¹ * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by dsimp only [c]; field_simp; ring
          linarith
        have hψ2 : ‖ψ x₂.1‖ < 1 / 2 := by
          rw [hψ_norm]
          have hmul := mul_lt_mul_of_pos_left h2_in (inv_pos.mpr hc_pos)
          have hsimp : c⁻¹ * (1 / 4 * ρ₀ ^ 2) = 1 / 2 := by dsimp only [c]; field_simp; ring
          linarith
        have hEqC : discCoreMap4D D_cz.disc (ψ x₁.1) = discCoreMap4D D_cz.disc (ψ x₂.1) := by
          have e1 := hZ3a_eq x₁ (le_of_lt (h1_in.trans hQuarterSq_lt_inner))
          have e2 := hZ3a_eq x₂ (le_of_lt (h2_in.trans hQuarterSq_lt_inner))
          rw [hψ_eq] at e1 e2
          exact e1.symm.trans (hEq.trans e2)
        exact Or.inr ⟨h1_in, h2_in, hψ1, hψ2, hEqC⟩
  -- Step 7: Differentiability of `discCoreMap4D D_cz.disc` and sign transport on Zone 1 and Zone 3a!
  have hDcz_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_cz.disc) :=
    D_cz.disc.contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hDcz_diff_at : ∀ u : Euc 2,
      DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_cz.disc u) ∘ discCoreMap4D D_cz.disc) u := fun u => by
    let ch := chartAt Euc4 (discCoreMap4D D_cz.disc u)
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ch.open_source.mem_nhds (mem_chart_source _ _))).comp u
        hDcz_core_sm.contMDiffAt)).differentiableAt (by simp)
  have hψ_diff : ∀ q : Euc 2, DifferentiableAt ℝ ψ q := fun q =>
    (((hasFDerivAt_id q).sub_const y_D).const_smul c⁻¹).differentiableAt
  have hψ_det_pos : ∀ q : Euc 2, 0 < LinearMap.det (fderiv ℝ ψ q).toLinearMap := fun q =>
    det_fderiv_affInv2D_pos y_D hc_pos q
  have hZ3a_sign : ∀ x₁ x₂ : Euc 2,
      ‖x₁ - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖x₂ - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
      discCoreMap4D D_cz.disc (ψ x₁) = discCoreMap4D D_cz.disc (ψ x₂) →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁ x₂ =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc)
          (ψ x₁) (ψ x₂) := by
    intro x₁ x₂ hx₁ hx₂ hEq
    have hnh1 : discCoreMap4D D' =ᶠ[𝓝 x₁] (discCoreMap4D D_cz.disc) ∘ ψ := by
      filter_upwards [hZ3a_nhds x₁ (hx₁.trans hQuarterSq_lt_inner)] with q hq
      rw [hq, hψ_eq]; rfl
    have hnh2 : discCoreMap4D D' =ᶠ[𝓝 x₂] (discCoreMap4D D_cz.disc) ∘ ψ := by
      filter_upwards [hZ3a_nhds x₂ (hx₂.trans hQuarterSq_lt_inner)] with q hq
      rw [hq, hψ_eq]; rfl
    rw [manifoldTransverseSign4D_congr_nhds orient hnh1 hnh2]
    have h1 := manifoldTransverseSign4D_comp_diffeo_left orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc ∘ ψ) (h := ψ) (x := x₁) (y := x₂)
      (hDcz_diff_at (ψ x₁)) (hψ_diff x₁) (hψ_det_pos x₁).ne'
    have h2 := manifoldTransverseSign4D_comp_diffeo_right orient
      (α := discCoreMap4D D_cz.disc) (β := discCoreMap4D D_cz.disc) (h := ψ) (x := ψ x₁) (y := x₂)
      (by rw [hEq]; exact hDcz_diff_at (ψ x₂)) (hψ_diff x₂) (hψ_det_pos x₂).ne'
    rw [h1, h2, ite_eq_left (hψ_det_pos x₁), ite_eq_left (hψ_det_pos x₂), one_mul, one_mul]
  have hZ1_sign : ∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → D.disc.core x₁ = D.disc.core x₂ →
      ρ₀ < ‖(x₁ : Euc 2) - y_D‖ → ρ₀ < ‖(x₂ : Euc 2) - y_D‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') x₁.1 x₂.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x₁.1 x₂.1 := by
    intro x₁ x₂ hne hEq h1 h2
    obtain ⟨ho1, ho2⟩ := crossShell_cap_dp_in_openD2 D hne hEq
    exact manifoldTransverseSign4D_congr_nhds orient (hZ1_nhds x₁.1 ho1 h1) (hZ1_nhds x₂.1 ho2 h2)
  -- Step 8: Build the exact disjoint-sum equivalence `orderedDPSet4D D ⊕ orderedDPSet4D D_cz ≃ orderedDPSet4D D'`!
  have hS1_fin : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := by
    apply (hD_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]
    exact hEq
  have hS2_fin : (orderedDPSet4D (discCoreMap4D D_cz.disc)).Finite := by
    apply (hDcz_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]
    exact hEq
  let toDP : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) →
      orderedDPSet4D (discCoreMap4D D')
    | Sum.inl p =>
      ⟨p.1, by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        refine ⟨hu, hv, huv, ?_⟩
        rw [← crossShell_core_eq_discCoreMap4D D' ⟨u, hu⟩, ← crossShell_core_eq_discCoreMap4D D' ⟨v, hv⟩,
          hZ1_eq ⟨u, hu⟩ hu_gt.le, hZ1_eq ⟨v, hv⟩ hv_gt.le]
        exact hEqC⟩
    | Sum.inr p =>
      ⟨(ψ_inv p.1.1, ψ_inv p.1.2), by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.2.1]
        have hx1_mem : ψ_inv u ∈ ClosedD2 :=
          ball_subset_closedBall (hBall_open (by
            rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        have hx2_mem : ψ_inv v ∈ ClosedD2 :=
          ball_subset_closedBall (hBall_open (by
            rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith))
        refine ⟨hx1_mem, hx2_mem, fun h => huv (by have := congrArg ψ h; rwa [hψ_left, hψ_left] at this), ?_⟩
        rw [← crossShell_core_eq_discCoreMap4D D' ⟨ψ_inv u, hx1_mem⟩,
          ← crossShell_core_eq_discCoreMap4D D' ⟨ψ_inv v, hx2_mem⟩,
          hZ3a_eq ⟨ψ_inv u, hx1_mem⟩ (hx1_lt.trans hQuarterSq_lt_inner).le,
          hZ3a_eq ⟨ψ_inv v, hx2_mem⟩ (hx2_lt.trans hQuarterSq_lt_inner).le,
          hψ_eq, hψ_eq, hψ_left, hψ_left]
        exact hEq⟩
  let ofDP (p : orderedDPSet4D (discCoreMap4D D')) :
      orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) :=
    if h : ρ₀ ≤ ‖p.1.1 - y_D‖ then
      Sum.inl ⟨p.1, by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.core ⟨u, hu⟩ = D'.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_cases ⟨u, hu⟩ ⟨v, hv⟩ (fun h' => huv (congrArg Subtype.val h')) hEqC with
          ⟨_, _, hD⟩ | ⟨h1, _, _, _, _⟩
        · refine ⟨hu, hv, huv, ?_⟩
          rw [← crossShell_core_eq_discCoreMap4D D.disc ⟨u, hu⟩,
            ← crossShell_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]
          exact hD
        · exfalso; dsimp only at h; nlinarith⟩
    else
      Sum.inr ⟨(ψ p.1.1, ψ p.1.2), by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.core ⟨u, hu⟩ = D'.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_cases ⟨u, hu⟩ ⟨v, hv⟩ (fun h' => huv (congrArg Subtype.val h')) hEqC with
          ⟨h1, _, _⟩ | ⟨_, _, hψ1, hψ2, hC⟩
        · exfalso; exact h h1.le
        · refine ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr (by linarith),
            fun h' => huv (by have := congrArg ψ_inv h'; rwa [hψ_right, hψ_right] at this), hC⟩⟩
  let eDP : orderedDPSet4D (discCoreMap4D D.disc) ⊕ orderedDPSet4D (discCoreMap4D D_cz.disc) ≃
      orderedDPSet4D (discCoreMap4D D') :=
    { toFun := toDP
      invFun := ofDP
      left_inv := fun s => by
        cases s with
        | inl p =>
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
            rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
          have hu_gt : ρ₀ < ‖u - y_D‖ := by
            have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
            have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
            exact hρ₀_lt_rdp.trans_le hnotB
          simp only [toDP, ofDP, dite_eq_left hu_gt.le]
        | inr p =>
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
            rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
          have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
          have hlt : ¬ ρ₀ ≤ ‖ψ_inv u - y_D‖ := by
            rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
          simp only [toDP, ofDP, dite_eq_right hlt, hψ_left]
      right_inv := fun p => by
        rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        by_cases h : ρ₀ ≤ ‖u - y_D‖
        · simp only [ofDP, dite_eq_left h, toDP]
        · simp only [ofDP, dite_eq_right h, toDP, hψ_right] }
  have hS'_fin : (orderedDPSet4D (discCoreMap4D D')).Finite := by
    have := hS1_fin.to_subtype
    have := hS2_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ eDP)
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_out.disc.core p.1 = D_out.disc.core p.2}.Finite := by
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hS'_fin.preimage (hinj.injOn)).subset ?_
    rintro ⟨a, b⟩ ⟨hab, hEq⟩
    refine ⟨a.2, b.2, fun h => hab (Subtype.ext h), ?_⟩
    rw [← crossShell_core_eq_discCoreMap4D, ← crossShell_core_eq_discCoreMap4D]
    exact hEq
  -- Step 9: Exact balance preservation `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc`!
  have hBalEq : discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc := by
    have hAdd := discSelfInterSignSum_eq_add_of_equiv_sum orient hS1_fin hS2_fin hS'_fin eDP
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ₀ < ‖u - y_D‖ := by
          have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          have hnotB : u ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        have hv_gt : ρ₀ < ‖v - y_D‖ := by
          have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          have hnotB : v ∉ Metric.ball y_D r_dp := fun hb => hr_dp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
          exact hρ₀_lt_rdp.trans_le hnotB
        exact hZ1_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC hu_gt hv_gt)
      (fun ⟨⟨u, v⟩, hu, hv, huv, hEq⟩ => by
        have hEqC : D_cz.disc.core ⟨u, hu⟩ = D_cz.disc.core ⟨v, hv⟩ := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hEq
        have hbd := hDcz_dp ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC
        have hx1_lt : ‖ψ_inv u - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.1]
        have hx2_lt : ‖ψ_inv v - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          rw [hψinv_dist]; dsimp only [c]; nlinarith [hbd.2.1]
        change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') (ψ_inv u) (ψ_inv v) = _
        have hEq' : discCoreMap4D D_cz.disc (ψ (ψ_inv u)) = discCoreMap4D D_cz.disc (ψ (ψ_inv v)) := by
          rw [hψ_left, hψ_left]; exact hEq
        simpa [hψ_left] using hZ3a_sign (ψ_inv u) (ψ_inv v) hx1_lt hx2_lt hEq')
    change discSelfInterSignSum orient D' = discSelfInterSignSum orient D.disc
    rw [hAdd, hDcz_bal, add_zero]
  -- Step 10: Assemble all outputs!
  refine ⟨D_out, ?_, ?_, hD'_col, ?_, hD'_fin, ?_, hBalEq, ?_, ?_⟩
  · -- Open interior in `U_room`
    exact hD'_open.trans (union_subset (union_subset (union_subset (union_subset
      hD_open_U hUtube_in_U) hContr_U) hMerid_U) (hVs0_sub_Vseam.trans hVseam_U))
  · -- Range bound preserving `C_avoid`
    refine hD'_rng.trans (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_)
    · exact subset_union_left.trans (subset_union_left.trans subset_union_left)
    · exact fun x hx => Or.inr ⟨Or.inl (hUtube_in_F hx), hUtube_in_Usdiff hx⟩
    · exact subset_union_right.trans (subset_union_left.trans subset_union_left)
    · exact subset_union_right.trans subset_union_left
    · exact fun x hx => Or.inr ⟨Or.inr (hVs0_sub_Vseam hx), hVs0_in_Usdiff hx⟩
  · -- Self-transversality (`cap_sign`)
    intro x y hne hEq
    rcases hDP_cases x y hne hEq with ⟨h1, h2, hD⟩ | ⟨h1, h2, hψ1, hψ2, hC⟩
    · rw [hZ1_sign x y hne hD h1 h2]
      exact hD_sign x y hne hD
    · rw [hZ3a_sign x.1 y.1 h1 h2 hC]
      let u : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      let v : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have huv : u ≠ v := fun h => hne (Subtype.ext (by
        have h1' : ψ x.1 = ψ y.1 := congrArg Subtype.val h
        have h2' := congrArg ψ_inv h1'
        rwa [hψ_right, hψ_right] at h2'))
      have hC' : D_cz.disc.core u = D_cz.disc.core v := by
        rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hC
      exact (hDcz_dp u v huv hC').2.2
  · -- Triple-freeness (`cap_no_triple`)
    intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_cases x y hxy hEq1 with ⟨h1x, _, hD1⟩ | ⟨h1x, _, hψx, hψy, hC1⟩
    · rcases hDP_cases x z hxz hEq2 with ⟨_, _, hD2⟩ | ⟨h2x, _, _, _, _⟩
      · exact hD_nt x y z hxy hxz hyz hD1 hD2
      · nlinarith
    · rcases hDP_cases x z hxz hEq2 with ⟨h2x, _, _⟩ | ⟨_, _, _, hψz, hC2⟩
      · nlinarith
      · let ux : ClosedD2 := ⟨ψ x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uy : ClosedD2 := ⟨ψ y.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let uz : ClosedD2 := ⟨ψ z.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        have hne_fn : ∀ a b : ClosedD2, a ≠ b → ψ a.1 ≠ ψ b.1 := fun a b hab h =>
          hab (Subtype.ext (by have := congrArg ψ_inv h; rwa [hψ_right, hψ_right] at this))
        have hC1' : D_cz.disc.core ux = D_cz.disc.core uy := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hC1
        have hC2' : D_cz.disc.core ux = D_cz.disc.core uz := by
          rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hC2
        exact hDcz_nt ux uy uz
          (fun h => hne_fn x y hxy (congrArg Subtype.val h))
          (fun h => hne_fn x z hxz (congrArg Subtype.val h))
          (fun h => hne_fn y z hyz (congrArg Subtype.val h)) hC1' hC2'
  · -- Crossing elimination with `F`!
    intro x hxF hxNotContr
    rcases hxF with ⟨uF, huF⟩
    by_cases h1 : ρ₀ ≤ ‖(x : Euc 2) - y_D‖
    · refine ⟨⟨uF, huF.trans (hZ1_eq x h1)⟩, ?_⟩
      intro hxy
      rw [hxy, sub_self, norm_zero] at h1
      linarith
    · by_cases h2 : 1 / 2 * ρ₀ ≤ ‖(x : Euc 2) - y_D‖
      · exact False.elim (hZ2_disj_F x uF h2 (lt_of_not_ge h1) huF.symm)
      · have hx_lt : ‖(x : Euc 2) - y_D‖ < 1 / 2 * ρ₀ := lt_of_not_ge h2
        by_cases h3 : ‖(x : Euc 2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
        · exfalso
          apply hxNotContr
          change D'.core x ∈ range D_contr.disc.core
          rw [hZ3a_eq x h3, ← hDcz_co]
          let u : Euc 2 := ψ x.1
          have hu_le : ‖u‖ ≤ 1 := by
            rw [hψ_norm]
            have hmul := mul_le_mul_of_nonneg_left h3 (inv_pos.mpr hc_pos).le
            have hsimp : c⁻¹ * ((1 - δ_s) * (1 / 2 * ρ₀ ^ 2)) = 1 - δ_s := by dsimp only [c]; field_simp
            linarith
          rw [hψ_eq]
          exact ⟨⟨u, mem_closedBall_zero_iff.mpr hu_le⟩, crossShell_core_eq_discCoreMap4D D_cz.disc _⟩
        · by_cases h4 : ‖(x : Euc 2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
          · exact False.elim (Set.disjoint_left.mp hVseam_avoid_F
              (hVs0_sub_Vseam (hZ3_seam x (le_of_not_ge h3) h4)) ⟨uF, huF⟩)
          · by_cases h5 : ‖(x : Euc 2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
            · exact False.elim (Set.disjoint_left.mp hM_col_avoid_F
                (hZ3_col x (le_of_not_ge h4) h5) ⟨uF, huF⟩)
            · exfalso
              have hEqM := hZ3_merid x (le_of_not_ge h5) hx_lt
              let q : Euc 2 := (ρ₀ / 2)⁻¹ • ((x : Euc 2) - y_D)
              let w : Euc 2 := flipEuc2 flip_b (ρ₀ • circleInv2D q)
              have hq_pos : 0 < ‖q‖ := by
                dsimp only [q]
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
                have hgt : 5 / 8 * ρ₀ ^ 2 < ‖(x : Euc 2) - y_D‖ := lt_of_not_ge h5
                have hpos2 : 0 < ‖(x : Euc 2) - y_D‖ := by nlinarith
                exact mul_pos (inv_pos.mpr (by positivity)) hpos2
              have hq_lt1 : ‖q‖ < 1 := by
                dsimp only [q]
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
                have hmul := mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr (show (0 : ℝ) < ρ₀ / 2 by positivity))
                have hsimp : (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀) = 1 := by field_simp
                linarith
              have hw_gt : ρ₀ < ‖w‖ := by
                dsimp only [w]
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                  circleInv2D_norm (norm_pos_iff.mp hq_pos)]
                have hinv : 1 < ‖q‖⁻¹ := (one_lt_inv₀ hq_pos).mpr hq_lt1
                nlinarith
              have hw_le : ‖w‖ ≤ 1 := by
                dsimp only [w]
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
                  circleInv2D_norm (norm_pos_iff.mp hq_pos)]
                have hq_ge : 5 / 4 * ρ₀ ≤ ‖q‖ := by
                  dsimp only [q]
                  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < ρ₀ / 2)]
                  have hlt : 5 / 8 * ρ₀ ^ 2 < ‖(x : Euc 2) - y_D‖ := lt_of_not_ge h5
                  have hmul := mul_le_mul_of_nonneg_left hlt.le (inv_pos.mpr (show (0 : ℝ) < ρ₀ / 2 by positivity)).le
                  have hsimp : (ρ₀ / 2)⁻¹ * (5 / 8 * ρ₀ ^ 2) = 5 / 4 * ρ₀ := by field_simp; ring
                  linarith
                have hmul := mul_le_mul_of_nonneg_left
                  (inv_anti₀ (by nlinarith : 0 < (5 / 4 : ℝ) * ρ₀) hq_ge) hρ₀_pos.le
                have hsimp : ρ₀ * ((5 / 4 : ℝ) * ρ₀)⁻¹ = 4 / 5 := by field_simp
                linarith
              have hEqMF : D_merid.disc.core ⟨w, mem_closedBall_zero_iff.mpr hw_le⟩ = F.core uF := by
                rw [crossShell_core_eq_discCoreMap4D]
                exact hEqM.symm.trans huF.symm
              have hw0 : w = 0 := hM_only_all ⟨w, mem_closedBall_zero_iff.mpr hw_le⟩ uF hEqMF
              rw [hw0, norm_zero] at hw_gt
              linarith
  · exact ⟨ρ₀, hρ₀_pos, hρ₀_le_max, hZ1_eq, fun x hxO hxR => hZ1_nhds x.1 hxO hxR,
      fun x w hx hne hEq => by
        rcases hDP_cases x w hne hEq with ⟨_, _, hD⟩ | ⟨hlt, _⟩
        · exact hD
        · exfalso; nlinarith⟩

/-- Convenience wrapper of `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`
with default tube-cap radius bound `ρ_max = 1`. -/
theorem swarm_crossShell_exterior_eliminate_crossing_balanced_ST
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
    ∃ D_out : SmoothCap4D b_D,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.framing ⊆
        range D.disc.framing ∪ range D_contr.disc.framing ∪ range D_merid.disc.framing ∪
          (U_room \ C_avoid) ∧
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
  obtain ⟨D_out, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST orient F hF_bij D hD_sign
      hD_fin hD_nt D_merid hM_inj D_contr hC_disj_M hC_transv hC_fin hC_nt hC_bal
      hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D hDF_eq hDF_transv hMF_eq hMF_transv
      hF_arc_inj hF_no_self hD_avoid_arc hD_yD_simple hM_only hM_only_all
      hM_col_avoid_arc hM_col_avoid_F hC_avoid_arc V_seam hVseam_open hVseam_bdy hVseam_K
      hBdy_avoid_arc hVseam_avoid_F hD_disj_contr hD_disj_merid hD_disj_Vseam
      hbD_disj_contr hbD_disj_merid hbD_disj_Vseam hbD_disj_arc hC_cpt hC_disj hBdy_avoid_C
      hU_open hD_open_U hContr_U hMerid_U hVseam_U hFarc_U zero_lt_one
  exact ⟨D_out, h1, h2.trans (union_subset subset_union_left (inter_subset_right.trans subset_union_right)),
    h3, h4, h5, h6, h7, h8⟩

end BalancedExteriorTubing

/-! ## Part 3 — Unconditional Diffeomorphism Push Balance Preservation -/

section DiffeomorphismBalancePreservation

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma crossShell_diffeo_fderiv_det_ne_zero
    (Φ : SmoothDiffeo4D M) (p : M) :
    let e₁ := chartAt Euc4 p
    let e₂ := chartAt Euc4 (Φ p)
    LinearMap.det (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)).toLinearMap ≠ 0 := by
  intro e₁ e₂
  have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
  have hp₂ : Φ p ∈ e₂.source := mem_chart_source Euc4 (Φ p)
  have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
  have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ p)
  have hg_cd : ContDiffAt ℝ ∞ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hp₁))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ p)) :=
      Φ.contMDiff_fwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ p))) := by
      rw [e₁.left_inv hp₁]
      exact (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hp₂)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p) (h2.comp (e₁ p) h1))
  have hginv_cd : ContDiffAt ℝ ∞ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ p)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂.symm (e₂ (Φ p)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hp₂))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ p))) :=
      Φ.contMDiff_bwd.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ p)))) := by
      rw [e₂.left_inv hp₂, Φ.toHomeomorph.symm_apply_apply]
      exact (contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₂ (Φ p)) (h2.comp (e₂ (Φ p)) h1))
  have hev_id : ((e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) ∘ (e₂ ∘ Φ ∘ e₁.symm)) =ᶠ[𝓝 (e₁ p)] id := by
    let W : Set Euc4 := e₁.target ∩ e₁.symm ⁻¹' (e₁.source ∩ Φ ⁻¹' e₂.source)
    have hWo : IsOpen W :=
      e₁.continuousOn_symm.isOpen_inter_preimage e₁.open_target
        (e₁.open_source.inter (e₂.open_source.preimage Φ.toHomeomorph.continuous))
    have hWm : e₁ p ∈ W := by
      refine ⟨e₁.map_source hp₁, ?_⟩
      change e₁.symm (e₁ p) ∈ e₁.source ∧ Φ (e₁.symm (e₁ p)) ∈ e₂.source
      rw [e₁.left_inv hp₁]; exact ⟨hp₁, hp₂⟩
    filter_upwards [hWo.mem_nhds hWm] with y hy
    change e₁ (Φ.toHomeomorph.symm (e₂.symm (e₂ (Φ.toHomeomorph (e₁.symm y))))) = y
    rw [e₂.left_inv hy.2.2, Φ.toHomeomorph.symm_apply_apply, e₁.right_inv hy.1]
  have hgval : (e₂ ∘ Φ ∘ e₁.symm) (e₁ p) = e₂ (Φ p) := by
    change e₂ (Φ (e₁.symm (e₁ p))) = e₂ (Φ p); rw [e₁.left_inv hp₁]
  have hcomp := (hgval ▸ (hginv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e₁ p)
    (hg_cd.differentiableAt (by simp)).hasFDerivAt
  have hid : (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ p))).comp
      (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)) = ContinuousLinearMap.id ℝ Euc4 := by
    have h1 := hcomp.fderiv
    rw [hev_id.fderiv_eq, fderiv_id] at h1
    change ContinuousLinearMap.id ℝ Euc4 =
      (fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) ((e₂ ∘ Φ ∘ e₁.symm) (e₁ p))).comp
        (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)) at h1
    rw [hgval] at h1
    exact h1.symm
  have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hid
  rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
  change LinearMap.det ((fderiv ℝ (e₁ ∘ Φ.toHomeomorph.symm ∘ e₂.symm) (e₂ (Φ p))).toLinearMap.comp
    (fderiv ℝ (e₂ ∘ Φ ∘ e₁.symm) (e₁ p)).toLinearMap) = 1 at hdet
  rw [LinearMap.det_comp] at hdet
  exact right_ne_zero_of_mul_eq_one hdet

/-- **Unconditional Diffeomorphism Balance Preservation (`swarm_crossShell_mapDiffeoRel_preserves_invariants`)**:
For ANY `SmoothCap4D b` and ANY `SmoothDiffeo4D M` `Φ` (no orientation hypothesis required!),
`C' := C.mapDiffeoRel Φ hK hfix` preserves double points, `cap_sign`, `cap_finite`, `cap_no_triple`,
and multiplies `discSelfInterSignSum` by a constant sign `ε₀ ∈ {1, -1}` (computed via
`frameOrientSignAt4D_const`), so `discSelfInterSignSum orient C.disc = 0 → discSelfInterSignSum orient C'.disc = 0`! -/
theorem swarm_crossShell_mapDiffeoRel_preserves_invariants
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p) :
    let C' := C.mapDiffeoRel Φ hK hfix
    ∃ ε₀ : ℤ, (ε₀ = 1 ∨ ε₀ = -1) ∧
      (∀ u v : ClosedD2, C'.disc.core u = C'.disc.core v ↔ C.disc.core u = C.disc.core v) ∧
      (∀ u v : ClosedD2, C.disc.core u = C.disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u.1 v.1 =
          ε₀ * manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1) ∧
      discSelfInterSignSum orient C'.disc = ε₀ * discSelfInterSignSum orient C.disc := by
  classical
  intro C'
  have hC'_ext : C'.disc.extMap = Φ ∘ C.disc.extMap := rfl
  have hC'_coreMap : discCoreMap4D C'.disc = Φ ∘ discCoreMap4D C.disc := rfl
  have hC'_core : ∀ u : ClosedD2, C'.disc.core u = Φ (C.disc.core u) := fun _ => rfl
  have hBij1 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    C.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hBij2 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    C'.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let s₁ : ℤ := frameOrientSignAt4D orient C.disc.extMap 0
  let s₂ : ℤ := frameOrientSignAt4D orient C'.disc.extMap 0
  let ε₀ : ℤ := s₂ * s₁
  have hpm : ∀ {F : Euc4 → M},
      frameOrientSignAt4D orient F 0 = 1 ∨ frameOrientSignAt4D orient F 0 = -1 := by
    intro F
    unfold frameOrientSignAt4D
    have h1 := orient.chartSign_eq_pm_one (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))))
      (IsManifold.chart_mem_maximalAtlas _) (F (euc2ProdToEuc4 (0, 0))) (mem_chart_source _ _)
    rcases h1 with h1 | h1 <;>
      (dsimp only; by_cases hd : 0 < LinearMap.det (fderiv ℝ (chartAt Euc4 (F (euc2ProdToEuc4 (0, 0))) ∘ F)
          (euc2ProdToEuc4 (0, 0))).toLinearMap <;> simp [h1, hd])
  have hε₀_pm : ε₀ = 1 ∨ ε₀ = -1 := by
    rcases hpm (F := C.disc.extMap) with h1 | h1 <;>
    rcases hpm (F := C'.disc.extMap) with h2 | h2 <;>
    simp [ε₀, s₁, s₂, h1, h2]
  have hSignAt : ∀ u v : ClosedD2, C.disc.core u = C.disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u.1 v.1 =
        ε₀ * manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 := by
    intro u v hEq
    let z : Euc4 := euc2ProdToEuc4 (u.1, 0)
    let p : M := C.disc.extMap z
    have hp_eq : discCoreMap4D C.disc u.1 = p := rfl
    have hp_eq' : discCoreMap4D C.disc v.1 = p := by
      rw [← crossShell_core_eq_discCoreMap4D, ← hEq, crossShell_core_eq_discCoreMap4D]; rfl
    let e₁ := chartAt Euc4 p
    let e₂ := chartAt Euc4 (Φ p)
    let g : Euc4 → Euc4 := e₂ ∘ Φ ∘ e₁.symm
    have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
    have hp₂ : Φ p ∈ e₂.source := mem_chart_source Euc4 (Φ p)
    have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
    have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ p)
    have hg_cd : ContDiffAt ℝ ∞ g (e₁ p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ p) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_target.mem_nhds (e₁.map_source hp₁))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₁.symm (e₁ p)) := Φ.contMDiff_fwd.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ (Φ (e₁.symm (e₁ p))) := by
        rw [e₁.left_inv hp₁]
        exact (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hp₂)
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ p) (h2.comp (e₁ p) h1))
    have hF1_cd : ContDiffAt ℝ ∞ (e₁ ∘ C.disc.extMap) z :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp z
          C.disc.contMDiff_extMap.contMDiffAt)
    have hEv_ext : (e₂ ∘ C'.disc.extMap) =ᶠ[𝓝 z] g ∘ (e₁ ∘ C.disc.extMap) := by
      filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
        (e₁.open_source.mem_nhds hp₁)] with w hw
      change e₂ (Φ (C.disc.extMap w)) = e₂ (Φ (e₁.symm (e₁ (C.disc.extMap w))))
      rw [e₁.left_inv hw]
    have hfd_ext : fderiv ℝ (e₂ ∘ C'.disc.extMap) z =
        (fderiv ℝ g (e₁ p)).comp (fderiv ℝ (e₁ ∘ C.disc.extMap) z) := by
      rw [hEv_ext.fderiv_eq]
      exact fderiv_comp z (hg_cd.differentiableAt (by simp)) (hF1_cd.differentiableAt (by simp))
    have hdet_g_ne : LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap ≠ 0 :=
      crossShell_diffeo_fderiv_det_ne_zero Φ p
    have hdet_F1_ne : LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap ≠ 0 := by
      let L := LinearEquiv.ofBijective (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap (hBij1 u.1 u.2)
      have hmul : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
        rw [← LinearMap.det_comp]
        have hid : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext x; simp
        rw [hid, LinearMap.det_id]
      exact left_ne_zero_of_mul_eq_one hmul
    have hε₀_at : ε₀ = orient.chartSign e₂ (Φ p) * orient.chartSign e₁ p *
        (if 0 < LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap then (1 : ℤ) else -1) := by
      have hs1 : s₁ = frameOrientSignAt4D orient C.disc.extMap u.1 :=
        (frameOrientSignAt4D_const orient C.disc.contMDiff_extMap hBij1 u.2).symm
      have hs2 : s₂ = frameOrientSignAt4D orient C'.disc.extMap u.1 :=
        (frameOrientSignAt4D_const orient C'.disc.contMDiff_extMap hBij2 u.2).symm
      change s₂ * s₁ = _
      rw [hs1, hs2]
      unfold frameOrientSignAt4D
      have hdet_prod : LinearMap.det (fderiv ℝ (e₂ ∘ C'.disc.extMap) z).toLinearMap =
          LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap *
          LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap := by
        rw [hfd_ext]
        exact LinearMap.det_comp _ _
      change (orient.chartSign e₂ (Φ p) *
          (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ C'.disc.extMap) z).toLinearMap then (1 : ℤ) else -1)) *
        (orient.chartSign e₁ p *
          (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1)) = _
      rw [hdet_prod, sign_mul_nonzero_int_A8 hdet_g_ne hdet_F1_ne]
      have hsq : (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1) *
          (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1) = 1 := by
        split_ifs <;> norm_num
      calc
        orient.chartSign e₂ (Φ p) *
            ((if 0 < LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap then (1 : ℤ) else -1) *
              (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1)) *
            (orient.chartSign e₁ p *
              (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1))
            = orient.chartSign e₂ (Φ p) * orient.chartSign e₁ p *
              (if 0 < LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap then (1 : ℤ) else -1) *
              ((if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1) *
                (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) z).toLinearMap then (1 : ℤ) else -1)) := by ring
        _ = orient.chartSign e₂ (Φ p) * orient.chartSign e₁ p *
              (if 0 < LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap then (1 : ℤ) else -1) := by rw [hsq, mul_one]
    -- Now compute `transverseDiffMap` for `e₂ ∘ discCoreMap4D C'.disc` at `(u.1, v.1)`!
    have hCore_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.comp
        (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hCore_diff : ∀ w : Euc 2, discCoreMap4D C.disc w = p →
        DifferentiableAt ℝ (e₁ ∘ discCoreMap4D C.disc) w := fun w hw => by
      have hcd : ContDiffAt ℝ ∞ (e₁ ∘ discCoreMap4D C.disc) w :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
            (e₁.open_source.mem_nhds (hw ▸ hp₁))).comp w hCore_sm.contMDiffAt)
      exact hcd.differentiableAt (by simp)
    have hCore_ev : ∀ w : Euc 2, discCoreMap4D C.disc w = p →
        (e₂ ∘ discCoreMap4D C'.disc) =ᶠ[𝓝 w] g ∘ (e₁ ∘ discCoreMap4D C.disc) := fun w hw => by
      filter_upwards [hCore_sm.continuous.continuousAt.preimage_mem_nhds
        (e₁.open_source.mem_nhds (hw ▸ hp₁))] with q hq
      change e₂ (Φ (discCoreMap4D C.disc q)) = e₂ (Φ (e₁.symm (e₁ (discCoreMap4D C.disc q))))
      rw [e₁.left_inv hq]
    have hfd_u : fderiv ℝ (e₂ ∘ discCoreMap4D C'.disc) u.1 =
        (fderiv ℝ g (e₁ p)).comp (fderiv ℝ (e₁ ∘ discCoreMap4D C.disc) u.1) := by
      rw [(hCore_ev u.1 hp_eq).fderiv_eq]
      exact fderiv_comp u.1 (hg_cd.differentiableAt (by simp)) (hCore_diff u.1 hp_eq)
    have hfd_v : fderiv ℝ (e₂ ∘ discCoreMap4D C'.disc) v.1 =
        (fderiv ℝ g (e₁ p)).comp (fderiv ℝ (e₁ ∘ discCoreMap4D C.disc) v.1) := by
      rw [(hCore_ev v.1 hp_eq').fderiv_eq]
      have h1 : (e₁ ∘ discCoreMap4D C.disc) v.1 = e₁ p := congrArg e₁ hp_eq'
      have hfc := fderiv_comp v.1 (h1.symm ▸ hg_cd.differentiableAt (by simp)) (hCore_diff v.1 hp_eq')
      rwa [h1] at hfc
    have htd_eq : transverseDiffMap (by norm_num : 2 + 2 = 4)
        (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1 =
        (fderiv ℝ g (e₁ p)).comp (transverseDiffMap (by norm_num : 2 + 2 = 4)
          (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1) := by
      ext w
      simp only [transverseDiffMap, add_apply, ContinuousLinearMap.comp_apply,
        map_add, hfd_u, hfd_v]
    have hdet_td : LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
        (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap =
        LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap *
        LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
          (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap := by
      rw [htd_eq]; exact LinearMap.det_comp _ _
    have hcs1_sq : orient.chartSign e₁ p * orient.chartSign e₁ p = 1 := by
      rcases orient.chartSign_eq_pm_one e₁ he₁ p hp₁ with h | h <;> simp [h]
    unfold manifoldTransverseSign4D transverseSign
    change orient.chartSign e₂ (Φ p) *
        (if 0 < LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
            (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap then (1 : ℤ)
          else if LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
            (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap < 0 then -1 else 0) =
      ε₀ * (orient.chartSign e₁ p *
        (if 0 < LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
            (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap then (1 : ℤ)
          else if LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
            (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap < 0 then -1 else 0))
    rw [hdet_td, hε₀_at]
    set d₁ := LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap
    set d₂ := LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
      (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap
    have hSignMul : (if 0 < d₁ * d₂ then (1 : ℤ) else if d₁ * d₂ < 0 then -1 else 0) =
        (if 0 < d₁ then (1 : ℤ) else -1) *
        (if 0 < d₂ then (1 : ℤ) else if d₂ < 0 then -1 else 0) := by
      rcases lt_or_gt_of_ne hdet_g_ne with hg | hg
      · rcases lt_trichotomy d₂ 0 with hd | hd | hd
        · have hpos : 0 < d₁ * d₂ := mul_pos_of_neg_of_neg hg hd
          simp [hpos, not_lt.mpr hg.le, not_lt.mpr hd.le, hd]
        · simp [hd]
        · have hneg : d₁ * d₂ < 0 := mul_neg_of_neg_of_pos hg hd
          simp [not_lt.mpr hneg.le, hneg, not_lt.mpr hg.le, hd]
      · rcases lt_trichotomy d₂ 0 with hd | hd | hd
        · have hneg : d₁ * d₂ < 0 := mul_neg_of_pos_of_neg hg hd
          simp [not_lt.mpr hneg.le, hneg, hg, not_lt.mpr hd.le, hd]
        · simp [hd]
        · have hpos : 0 < d₁ * d₂ := mul_pos hg hd
          simp [hpos, hg, hd]
    rw [hSignMul]
    calc
      orient.chartSign e₂ (Φ p) *
          ((if 0 < d₁ then (1 : ℤ) else -1) *
            (if 0 < d₂ then (1 : ℤ) else if d₂ < 0 then -1 else 0))
          = orient.chartSign e₂ (Φ p) * (orient.chartSign e₁ p * orient.chartSign e₁ p) *
            ((if 0 < d₁ then (1 : ℤ) else -1) *
              (if 0 < d₂ then (1 : ℤ) else if d₂ < 0 then -1 else 0)) := by rw [hcs1_sq, mul_one]
      _ = orient.chartSign e₂ (Φ p) * orient.chartSign e₁ p *
            (if 0 < d₁ then (1 : ℤ) else -1) *
            (orient.chartSign e₁ p *
              (if 0 < d₂ then (1 : ℤ) else if d₂ < 0 then -1 else 0)) := by ring
  refine ⟨ε₀, hε₀_pm, fun u v => by rw [hC'_core u, hC'_core v]; exact Φ.injective.eq_iff, hSignAt, ?_⟩
  -- Sign-sum scaling identity `discSelfInterSignSum orient C'.disc = ε₀ * discSelfInterSignSum orient C.disc`!
  have hSetEq : orderedDPSet4D (discCoreMap4D C'.disc) = orderedDPSet4D (discCoreMap4D C.disc) := by
    ext ⟨u, v⟩
    simp only [orderedDPSet4D, mem_ofPred_eq, hC'_coreMap, Function.comp_apply, Φ.injective.eq_iff]
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [show (fun x : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C'.disc from rfl,
    show (fun x : Euc2 => C.disc.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D C.disc from rfl]
  by_cases hfin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite
  · have hfin' : (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := hSetEq ▸ hfin
    rw [dite_eq_left hfin', dite_eq_left hfin]
    have hFset : hfin'.toFinset = hfin.toFinset := by
      ext p; simp [hSetEq]
    rw [hFset]
    have hSumEq :
        (∑ p ∈ hfin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C'.disc)
          (discCoreMap4D C'.disc) p.1 p.2) =
        ε₀ * (∑ p ∈ hfin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D C.disc)
          (discCoreMap4D C.disc) p.1 p.2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hm : p ∈ orderedDPSet4D (discCoreMap4D C.disc) := (hfin.mem_toFinset).mp hp
      have hEqC : C.disc.core ⟨p.1, hm.1⟩ = C.disc.core ⟨p.2, hm.2.1⟩ := by
        rw [crossShell_core_eq_discCoreMap4D, crossShell_core_eq_discCoreMap4D]; exact hm.2.2.2
      exact hSignAt ⟨p.1, hm.1⟩ ⟨p.2, hm.2.1⟩ hEqC
    obtain ⟨m, hm⟩ := orderedDPSet4D_sum_even orient (discCoreMap4D C.disc) hfin
    rw [hSumEq, hm]
    rcases hε₀_pm with h | h <;> rw [h] <;> omega
  · have hfin' : ¬ (orderedDPSet4D (discCoreMap4D C'.disc)).Finite := by rwa [hSetEq]
    rw [dite_eq_right_of_eq_false (eq_false hfin'), dite_eq_right_of_eq_false (eq_false hfin), mul_zero]

/-- **Balanced Finite Core-Push Preservation (`swarm_crossShell_finiteCorePush_preserves_balance`)**:
Upgrades `exists_finite_coreSeparatedCaps` so that pushing ANY finite triple-free balanced batch
of smooth caps `C j` inside an open room `N` (containing their full frames and avoiding `K`)
produces pairwise core-disjoint caps `E j` preserving `cap_sign`, `cap_finite`, `cap_no_triple`,
AND **`discSelfInterSignSum orient (E j).disc = 0`**! -/
theorem swarm_crossShell_finiteCorePush_preserves_balance
    (orient : SmoothOrientation4D M) {K : Set M}
    {I : Type} [Finite I] (b : I → FramedDiskBoundary M K)
    (C : ∀ i, SmoothCap4D (b i))
    {N : Set M} (hNo : IsOpen N) (hNK : Disjoint N K)
    (hCN : ∀ i, range (C i).disc.framing ⊆ N)
    (hBoundary : ∀ i j, i ≠ j → Disjoint (range (C i).disc.core) (range (b j).map))
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C i).zeroSheetPush u = (C i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (C i).zeroSheetPush u ∈ range (C j).disc.core}.Finite)
    (hSingle : ∀ i j, i ≠ j → ∀ u ∈ ClosedD2,
      (C i).zeroSheetPush u ∈ range (C j).disc.core →
      ∀ v ∈ ClosedD2, (C i).zeroSheetPush u = (C i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (C i).disc.core ∩ range (C j).disc.core) (range (C l).disc.core))
    (hSign : ∀ i (u v : ClosedD2), u ≠ v → (C i).disc.core u = (C i).disc.core v →
      manifoldTransverseSign4D orient (discCoreMap4D (C i).disc) (discCoreMap4D (C i).disc) u.1 v.1 ≠ 0)
    (hFin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C i).disc.core p.1 = (C i).disc.core p.2}.Finite)
    (hNT : ∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
      (C i).disc.core x = (C i).disc.core y → (C i).disc.core x ≠ (C i).disc.core z)
    (hBal : ∀ i, discSelfInterSignSum orient (C i).disc = 0) :
    ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i (p : attachingRegion), Φ i ((b i).map p) = (b i).map p) ∧
      (∀ i (u v : ClosedD2), u ≠ v → (E i).disc.core u = (E i).disc.core v →
        manifoldTransverseSign4D orient (discCoreMap4D (E i).disc) (discCoreMap4D (E i).disc) u.1 v.1 ≠ 0) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (E i).disc.core p.1 = (E i).disc.core p.2}.Finite) ∧
      (∀ i (x y z : ClosedD2), x ≠ y → x ≠ z → y ≠ z →
        (E i).disc.core x = (E i).disc.core y → (E i).disc.core x ≠ (E i).disc.core z) ∧
      (∀ i, discSelfInterSignSum orient (E i).disc = 0) := by
  obtain ⟨E₀, Φ, hPw₀, hEN₀, hOut, hFix, hFr, hCo⟩ :=
    exists_finite_coreSeparatedCaps b C hNo hNK hCN hBoundary hSelfFin hCrossFin hSingle hNoTriple
  have hImgK : ∀ i, Disjoint (Φ i '' range (C i).disc.framing) K := fun i => by
    have hEq : Φ i '' range (C i).disc.framing = range (E₀ i).disc.framing := by
      ext x; constructor
      · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hFr i p⟩
      · rintro ⟨p, rfl⟩; exact ⟨(C i).disc.framing p, ⟨p, rfl⟩, (hFr i p).symm⟩
    exact hNK.mono_left (hEq ▸ hEN₀ i)
  let E (i : I) : SmoothCap4D (b i) := (C i).mapDiffeoRel (Φ i) (hImgK i) (hFix i)
  have hE_co : ∀ i, range (E i).disc.core = range (E₀ i).disc.core := fun i => by
    ext x; constructor
    · rintro ⟨u, rfl⟩; exact ⟨u, hCo i u⟩
    · rintro ⟨u, rfl⟩; exact ⟨u, (hCo i u).symm⟩
  have hE_fr : ∀ i, range (E i).disc.framing = range (E₀ i).disc.framing := fun i => by
    ext x; constructor
    · rintro ⟨p, rfl⟩; exact ⟨p, hFr i p⟩
    · rintro ⟨p, rfl⟩; exact ⟨p, (hFr i p).symm⟩
  have hInv (i : I) := swarm_crossShell_mapDiffeoRel_preserves_invariants orient (C i) (Φ i) (hImgK i) (hFix i)
  choose ε hε hIff hSignEq hBalEq using hInv
  refine ⟨E, Φ,
    fun i j hij => by dsimp only; rw [hE_co i, hE_co j]; exact hPw₀ hij,
    fun i => by rw [hE_fr i]; exact hEN₀ i,
    hOut, hFix, ?_, ?_, ?_, ?_⟩
  · intro i u v huv hEq
    have hEqC := (hIff i u v).mp hEq
    rw [hSignEq i u v hEqC]
    exact mul_ne_zero (by rcases hε i with h | h <;> simp [h]) (hSign i u v huv hEqC)
  · intro i
    exact (hFin i).subset fun p hp => ⟨hp.1, (hIff i p.1 p.2).mp hp.2⟩
  · intro i x y z hxy hxz hyz hEq1 hEq2
    exact hNT i x y z hxy hxz hyz ((hIff i x y).mp hEq1) ((hIff i x z).mp hEq2)
  · intro i
    rw [hBalEq i, hBal i, mul_zero]

end DiffeomorphismBalancePreservation

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.orderedDPSet4D_sum_even
#print axioms Poincare4DModern.Core.discSelfInterSignSum_eq_add_of_equiv_sum
#print axioms Poincare4DModern.Core.swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST
#print axioms Poincare4DModern.Core.swarm_crossShell_exterior_eliminate_crossing_balanced_ST
#print axioms Poincare4DModern.Core.swarm_crossShell_mapDiffeoRel_preserves_invariants
#print axioms Poincare4DModern.Core.swarm_crossShell_finiteCorePush_preserves_balance
