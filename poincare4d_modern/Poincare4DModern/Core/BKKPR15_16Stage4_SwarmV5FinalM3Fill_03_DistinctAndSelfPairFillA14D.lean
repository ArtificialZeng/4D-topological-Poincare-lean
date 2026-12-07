import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3Fill_02_ParallelCopyStabilityA14D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM3_04A_FillUpgrade4D

/-!
# AGY #73 — Frontier #2 Witness-Form M3.4 Part 03: Distinct-Pair & Self-Pair Clause-6 Closer (`SwarmV5FinalM3Fill_03_DistinctAndSelfPairFillA14D`)

Assembles the disjoint 4-block hit partition (`UU ⊔ SU ⊔ US ⊔ SS`) of `M3Fill_01` with the
unconditional parallel-copy stability and filling-disc upgrade package `SwarmV5FinalM3FillSpec_A1`
of `M3Fill_02` directly on frozen Amendment **A1** (`SwarmV5FinalM2_A1`):

- `SwarmV5FinalM3FillAtlasCompat`: minimal 5-field tolerance compatibility predicate linking any
  `SwarmV5FinalM3PipedAtlas` with `spec : SwarmV5FinalM3FillSpec_A1`.
- `swarmV5FinalM3Fill_cap_transverse`: full mutual & self transversality (`cap_transverse`, M3.3)
  for any spec-compatible piped-cap atlas.
- **`swarmV5FinalM3Fill_distinct_pair_fill`** : `SwarmV5FinalM3DistinctPairFill fb D_capA D_capB`
  (field #29).
- **`swarmV5FinalM3Fill_self_pair_fill`** : `SwarmV5FinalM3SelfPairFill fb D_capA D_capB`
  (field #30).
- **`swarmV5FinalM3Fill_tubedCaps_of_atlas`** : assembles literal `SwarmV5TubedCapsPackage m2.S3'`
  (all 30/30 fields!) from `SwarmV5FinalM3Thinned28_A1` + compatible `SwarmV5FinalM3PipedAtlas`.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

section CompatibilityAndHelpers

/-- Minimal tolerance-compatibility predicate between `SwarmV5FinalM3FillSpec_A1` and `SwarmV5FinalM3PipedAtlas`. -/
structure SwarmV5FinalM3FillAtlasCompat
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb} {m2 : SwarmV5FinalM2_A1 fb pre}
    {D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))}
    {D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S))}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB) : Prop where
  ψ_eq : ∀ k b, at_.ψ k b = spec.ψ k b
  ρ_lt_max : ∀ k b i, at_.ρ_exc k b i < spec.ρ_cap_max k b (at_.x_hit k b i)
  vOff_lt : ∀ k b i, ‖(at_.vOff k b i).1‖ < spec.ε_tol (at_.l_hit k b i)
  u_g_close : ∀ k b i, dist (at_.u_g k b i) symHitPole < spec.δ_pole (at_.l_hit k b i)
  c_small : ∀ k b i, 2 / (at_.c_cap k b i * at_.ρ_exc k b i) < spec.ρ_loc_max (at_.l_hit k b i)

/-- Unified off-diagonal hit set between piped caps `(k₁, b₁)` and `(k₂, b₂)`. -/
abbrev SwarmV5FinalM3FillPairSet {fb : SwarmV5FinalBase η_fill P A}
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool) : Set (ClosedD2 × ClosedD2) :=
  {p | (k₁, b₁, p.1) ≠ (k₂, b₂, p.2) ∧
    swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ p.1 = swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ p.2}

/-- Local oriented intersection sign on `SwarmV5FinalM3FillPairSet`. -/
abbrev swarmV5FinalM3FillPairSgn {fb : SwarmV5FinalBase η_fill P A}
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool)
    (p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂) : ℤ :=
  manifoldTransverseSign4D P.orient
    (swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁)
    (swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂) p.1.1.1 p.1.2.1

/-- Combined opposite-sign + `η_fill`-controlled filling-disc relation on a pair of hits. -/
def SwarmV5FinalM3FillPairRel {fb : SwarmV5FinalBase η_fill P A}
    (D_capA : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (D_capB : ∀ k : fb.B.S3.S.κ, CInfFramedDisc (preparedWeakenBoundary
      ((fb.B.S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (fb.B.S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle fb.B.S3.S)))
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool)
    (p q : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂) : Prop :=
  decide (0 < swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ q) =
    !(decide (0 < swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ p)) ∧
  ∃ D : C(ClosedD2, M),
    (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
      whitneySegLoop (swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁)
        (swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂)
        p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
    Disjoint (Set.range D) fb.B.S3.pkg.bodyObstacle_v4 ∧
    HasControlDiameter r η_fill (Set.range D)

private lemma conj_involution {α β : Type*} (e : α ≃ β) (invB : β → β)
    (hI : Function.Involutive invB) (hF : ∀ b, invB b ≠ b)
    (R : α → α → Prop) (hR : ∀ b, R (e.symm b) (e.symm (invB b))) :
    ∃ invA : α → α, Function.Involutive invA ∧ (∀ a, invA a ≠ a) ∧ ∀ a, R a (invA a) :=
  ⟨fun a => e.symm (invB (e a)),
   fun a => by dsimp only; rw [e.apply_symm_apply, hI (e a), e.symm_apply_apply],
   fun a ha => hF (e a) (e.symm.injective (ha.trans (e.symm_apply_apply a).symm)),
   fun a => by have h := hR (e a); rwa [e.symm_apply_apply] at h⟩

private lemma capMap_eq_capCore {fb : SwarmV5FinalBase η_fill P A} {D_capA D_capB}
    (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2) :
    swarmV5FinalM3FillCapMap D_capA D_capB k b x.1 = swarmV5FinalM3FillCapCore D_capA D_capB k b x := by
  cases b
  · exact discCoreMap4D_eq_core (D_capA k) x
  · exact discCoreMap4D_eq_core (D_capB k) x

private lemma diffeoOnD2_congr {ψ₁ ψ₂ : Euc 2 ≃ₜ Euc 2}
    {hf₁ : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ₁ u = u ∧ ψ₁.symm u = u}
    {hf₂ : ∀ u : Euc 2, (1 / 2 : ℝ) ≤ ‖u‖ → ψ₂ u = u ∧ ψ₂.symm u = u}
    (hψ : ψ₁ = ψ₂) (x : ClosedD2) :
    swarmV5FinalM3FillDiffeoOnD2 ψ₁ hf₁ x = swarmV5FinalM3FillDiffeoOnD2 ψ₂ hf₂ x :=
  Subtype.ext (by subst hψ; rfl)

private lemma closedD2Seg_norm_sub_le
    {x₁ x₂ : ClosedD2} {c : Euc 2} {ρ : ℝ}
    (h₁ : ‖x₁.1 - c‖ ≤ ρ) (h₂ : ‖x₂.1 - c‖ ≤ ρ) (t : Set.Icc (0 : ℝ) 1) :
    ‖(closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2).1 - c‖ ≤ ρ := by
  change ‖(1 - t.1) • x₁.1 + t.1 • x₂.1 - c‖ ≤ ρ
  have hrw : (1 - t.1) • x₁.1 + t.1 • x₂.1 - c =
      (1 - t.1) • (x₁.1 - c) + t.1 • (x₂.1 - c) := by module
  rw [hrw]
  calc ‖(1 - t.1) • (x₁.1 - c) + t.1 • (x₂.1 - c)‖
      ≤ ‖(1 - t.1) • (x₁.1 - c)‖ + ‖t.1 • (x₂.1 - c)‖ := norm_add_le _ _
    _ = (1 - t.1) * ‖x₁.1 - c‖ + t.1 * ‖x₂.1 - c‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
            Real.norm_of_nonneg t.2.1]
    _ ≤ (1 - t.1) * ρ + t.1 * ρ := by nlinarith [t.2.1, sub_nonneg.mpr t.2.2]
    _ = ρ := by ring

private lemma strict_outer_of_hitsOnU
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    {spec : SwarmV5FinalM3FillSpec_A1 fb pre m2}
    {at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB}
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    {k : fb.B.S3.S.κ} {b : Bool} {z : Euc 2}
    (hfar : ∀ h : swarmV5FinalM3FillHitsOnU_A1 m2 k b,
      spec.ρ_cap_max k b h.1.2.1 ≤ ‖z - (spec.ψ k b).symm h.1.2.1.1‖) :
    ∀ i : at_.Idx k b, at_.ρ_exc k b i < ‖z - at_.ctr k b i‖ := by
  intro i
  obtain ⟨y, hy⟩ := at_.hit_on_W' k b i
  have h1 := hfar ⟨(at_.l_hit k b i, at_.x_hit k b i, y), hy⟩
  have h2 := compat.ρ_lt_max k b i
  unfold SwarmV5FinalM3PipedAtlas.ctr
  rw [compat.ψ_eq k b]
  exact lt_of_lt_of_le h2 h1

private lemma cap_eq_U_on_segSet
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    {spec : SwarmV5FinalM3FillSpec_A1 fb pre m2}
    {at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB}
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k : fb.B.S3.S.κ) (b : Bool) (z : ClosedD2)
    (hz : z ∈ swarmV5FinalUSegSet fb k b) :
    (∀ i : at_.Idx k b, at_.ρ_exc k b i < ‖z.1 - at_.ctr k b i‖) ∧
      swarmV5FinalM3FillCapCore D_capA D_capB k b z = swarmV5FinalUCore fb k b z := by
  obtain ⟨_, hfix, _, hfar⟩ := spec.UU_fix_ev k b z hz
  have hst := strict_outer_of_hitsOnU compat hfar
  refine ⟨hst, ?_⟩
  rw [at_.core_outer k b z fun i => (hst i).le]
  congr 1
  exact Subtype.ext (by change (at_.ψ k b) z.1 = z.1; rw [compat.ψ_eq k b, hfix])

private lemma uu_outer_eq_self
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    {spec : SwarmV5FinalM3FillSpec_A1 fb pre m2}
    {at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB}
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x₁ x₂ : ClosedD2}
    (hne : (k₁, b₁, x₁) ≠ (k₂, b₂, x₂))
    (ho₁ : at_.IsOuter k₁ b₁ x₁) (ho₂ : at_.IsOuter k₂ b₂ x₂)
    (hEq : swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ x₁ =
      swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ x₂) :
    swarmV5FinalUCore fb k₁ b₁ x₁ = swarmV5FinalUCore fb k₂ b₂ x₂ := by
  rw [at_.core_outer k₁ b₁ x₁ ho₁, at_.core_outer k₂ b₂ x₂ ho₂] at hEq
  let x₁' := swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k₁ b₁) (at_.ψ_fix_outer k₁ b₁) x₁
  let x₂' := swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k₂ b₂) (at_.ψ_fix_outer k₂ b₂) x₂
  have hne' : (k₁, b₁, x₁') ≠ (k₂, b₂, x₂') := fun he => by
    have hk : k₁ = k₂ := congrArg Prod.fst he
    have hb : b₁ = b₂ := congrArg (fun t => t.2.1) he
    subst hk; subst hb
    exact hne (congrArg (fun z => (k₁, b₁, z))
      (Subtype.ext ((at_.ψ k₁ b₁).injective (congrArg (fun t => t.2.2.1) he))))
  have fix_pt : ∀ (k : fb.B.S3.S.κ) (b : Bool) (x : ClosedD2),
      swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k b) (at_.ψ_fix_outer k b) x ∈
        swarmV5FinalUSegSet fb k b →
      swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k b) (at_.ψ_fix_outer k b) x = x := fun k b x hs =>
    Subtype.ext (by
      have hf := (spec.UU_fix_ev k b _ hs).2.2.1
      change (spec.ψ k b).symm ((at_.ψ k b) x.1) = (at_.ψ k b) x.1 at hf
      rw [← compat.ψ_eq k b, (at_.ψ k b).symm_apply_apply] at hf; exact hf.symm)
  have hx1 := fix_pt k₁ b₁ x₁ (swarmV5FinalM3_U_dp_mem_segSet fb hne' hEq)
  have hx2 := fix_pt k₂ b₂ x₂ (swarmV5FinalM3_U_dp_mem_segSet fb hne'.symm hEq.symm)
  rwa [hx1, hx2] at hEq

private lemma uu_sign_eq
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    {spec : SwarmV5FinalM3FillSpec_A1 fb pre m2}
    {at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB}
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    {k₁ k₂ : fb.B.S3.S.κ} {b₁ b₂ : Bool} {x y : ClosedD2}
    (hne : (k₁, b₁, x) ≠ (k₂, b₂, y))
    (hEq : swarmV5FinalUCore fb k₁ b₁ x = swarmV5FinalUCore fb k₂ b₂ y) :
    manifoldTransverseSign4D P.orient
      (swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁)
      (swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂) x.1 y.1 =
    manifoldTransverseSign4D P.orient
      (swarmV5FinalM3FillUMap fb k₁ b₁) (swarmV5FinalM3FillUMap fb k₂ b₂) x.1 y.1 := by
  have hx_s := swarmV5FinalM3_U_dp_mem_segSet fb hne hEq
  have hy_s := swarmV5FinalM3_U_dp_mem_segSet fb hne.symm hEq.symm
  obtain ⟨hxh, hyh⟩ := swarmV5FinalM3_U_inter_lt_half fb hne hEq
  have hEvx : swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁ =ᶠ[𝓝 x.1]
      swarmV5FinalM3FillUMap fb k₁ b₁ := by
    refine (at_.coreMap_outer_ev k₁ b₁ x (by linarith)
      (cap_eq_U_on_segSet compat k₁ b₁ x hx_s).1).trans ?_
    rw [compat.ψ_eq k₁ b₁]
    exact (spec.UU_fix_ev k₁ b₁ x hx_s).1.fun_comp (swarmV5FinalM3FillUMap fb k₁ b₁)
  have hEvy : swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂ =ᶠ[𝓝 y.1]
      swarmV5FinalM3FillUMap fb k₂ b₂ := by
    refine (at_.coreMap_outer_ev k₂ b₂ y (by linarith)
      (cap_eq_U_on_segSet compat k₂ b₂ y hy_s).1).trans ?_
    rw [compat.ψ_eq k₂ b₂]
    exact (spec.UU_fix_ev k₂ b₂ y hy_s).1.fun_comp (swarmV5FinalM3FillUMap fb k₂ b₂)
  exact swarmV5FinalM3_sign_congr_nhds P.orient hEvx hEvy

private lemma innerLift_mem_inner
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    {spec : SwarmV5FinalM3FillSpec_A1 fb pre m2}
    {at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB}
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k : fb.B.S3.S.κ) (b : Bool) (i : at_.Idx k b) {u : SphereS2}
    (hdist : spec.poleSep (at_.l_hit k b i) / 2 ≤ dist u (at_.u_g k b i)) :
    let w : Euc 2 := swarmV5FinalM3FillInnerCapInv (at_.u_g k b i) (at_.flip_b k b i) (at_.c_cap k b i) u
    ‖w‖ < 1 / 2 * at_.ρ_exc k b i ∧ at_.ctr k b i + w ∈ ClosedD2 ∧ u ≠ at_.u_g k b i := by
  intro w
  have hp_pos : 0 < spec.poleSep (at_.l_hit k b i) := spec.poleSep_pos _
  have hsmall : 2 / (at_.c_cap k b i * at_.ρ_exc k b i) < (spec.poleSep (at_.l_hit k b i) / 2) / 2 := by
    have hcs := compat.c_small k b i
    rw [spec.ρ_loc_eq] at hcs
    linarith
  have hw_lt : ‖w‖ < 1 / 2 * at_.ρ_exc k b i :=
    swarmV5FinalM3Fill_innerCapInv_norm_lt (at_.c_pos k b i) (at_.ρ_pos k b i)
      (half_pos hp_pos) hsmall hdist
  have hmem_cb : at_.ctr k b i + w ∈ Metric.closedBall (at_.ctr k b i) (at_.ρ_exc k b i) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    linarith [at_.ρ_pos k b i]
  have hmem_half : at_.ctr k b i + w ∈ Metric.ball (0 : Euc 2) (1 / 2) :=
    at_.in_half k b i hmem_cb
  have hmem_d2 : at_.ctr k b i + w ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]; linarith [mem_ball_zero_iff.mp hmem_half]
  have hne : u ≠ at_.u_g k b i := fun he => by
    rw [he, dist_self] at hdist; linarith
  exact ⟨hw_lt, hmem_d2, hne⟩

end CompatibilityAndHelpers

section BlockFibers

/-! ## Section 1: Uniform `SU`, `US`, and `SS` Block Involutions & Filling Discs -/

private lemma fiber_su
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool) (i₁ : at_.Idx k₁ b₁) :
    ∃ invb :
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .su i₁} →
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .su i₁},
      Function.Involutive invb ∧
        (∀ x, invb x ≠ x ∧ swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ x.1 ≠ 0) ∧
        ∀ x, SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ x.1 (invb x).1 := by
  let l₁ := at_.l_hit k₁ b₁ i₁
  let v₁ := at_.vOff k₁ b₁ i₁
  let u₁ := at_.u_g k₁ b₁ i₁
  let fl₁ := at_.flip_b k₁ b₁ i₁
  let c₁ := at_.c_cap k₁ b₁ i₁
  let ctr₁ := at_.ctr k₁ b₁ i₁
  obtain ⟨invSU, hI, hNe, hSgnNe, hFlip, hPole, hEnd, hSeg, hFill⟩ :=
    spec.su_pair_fill l₁ k₂ b₂ v₁ (compat.vOff_lt k₁ b₁ i₁)
  have hlift : ∀ q : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁,
      ‖swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1‖ < 1 / 2 * at_.ρ_exc k₁ b₁ i₁ ∧
      ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1 ∈ ClosedD2 ∧
      q.1.1 ≠ u₁ :=
    fun q => innerLift_mem_inner compat k₁ b₁ i₁ (hPole q u₁ (compat.u_g_close k₁ b₁ i₁))
  let xOf : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁ → ClosedD2 := fun q =>
    ⟨ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1, (hlift q).2.1⟩
  have hxOf_in : ∀ q, at_.IsInner k₁ b₁ i₁ (xOf q) := fun q => by
    unfold SwarmV5FinalM3PipedAtlas.IsInner
    change ‖(ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1) - ctr₁‖ < _
    rw [add_sub_cancel_left]; exact (hlift q).1
  have hyOf_strict : ∀ q : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁,
      ∀ i₂ : at_.Idx k₂ b₂, at_.ρ_exc k₂ b₂ i₂ < ‖q.1.2.1 - at_.ctr k₂ b₂ i₂‖ :=
    fun q => strict_outer_of_hitsOnU compat (hEnd q).2.2.2.2
  have hxOf_map : ∀ q, swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ ((xOf q).1 - ctr₁) = q.1.1 := fun q => by
    change swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁
      ((ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1) - ctr₁) = q.1.1
    rw [add_sub_cancel_left]
    exact swarmV5FinalM3Fill_innerCap_right_inv u₁ fl₁ (at_.c_pos k₁ b₁ i₁) (hlift q).2.2
  let eSU : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁ ≃
      {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
        at_.hitBlock k₁ k₂ b₁ b₂ p = .su i₁} :=
    { toFun := fun q =>
        ⟨⟨(xOf q, q.1.2), at_.su_ne (hxOf_in q) (fun i₂ => (hyOf_strict q i₂).le), by
          rw [at_.core_inner k₁ b₁ i₁ (xOf q) (hxOf_in q).le,
              at_.core_outer k₂ b₂ q.1.2 (fun i₂ => (hyOf_strict q i₂).le)]
          have h1 : swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ ((xOf q).1 - ctr₁) = q.1.1 := hxOf_map q
          have h2 : swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k₂ b₂) (at_.ψ_fix_outer k₂ b₂) q.1.2 = q.1.2 :=
            Subtype.ext (by change (at_.ψ k₂ b₂) q.1.2.1 = q.1.2.1; rw [compat.ψ_eq k₂ b₂, (hEnd q).2.2.1])
          change (m2.sym l₁).sphere.parallelPushoff v₁
              (swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ ((xOf q).1 - ctr₁)) =
            swarmV5FinalUCore fb k₂ b₂
              (swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k₂ b₂) (at_.ψ_fix_outer k₂ b₂) q.1.2)
          rw [h1, h2]; exact q.2⟩,
         (at_.hitBlock_eq_iff _ _).mpr ⟨hxOf_in q, fun i₂ => (hyOf_strict q i₂).le⟩⟩
      invFun := fun p =>
        let hb := (at_.hitBlock_eq_iff p.1 (.su i₁)).mp p.2
        let u : SphereS2 := swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (p.1.1.1.1 - ctr₁)
        let y' : ClosedD2 := swarmV5FinalM3FillDiffeoOnD2 (at_.ψ k₂ b₂) (at_.ψ_fix_outer k₂ b₂) p.1.1.2
        have hEq' : (m2.sym l₁).sphere.parallelPushoff v₁ u = swarmV5FinalUCore fb k₂ b₂ y' := by
          have h := p.1.2.2
          rw [at_.core_inner k₁ b₁ i₁ p.1.1.1 hb.1.le, at_.core_outer k₂ b₂ p.1.1.2 hb.2] at h
          exact h
        have hy_eq : y' = p.1.1.2 := Subtype.ext (by
          have hsym := (hEnd ⟨(u, y'), hEq'⟩).2.2.2.1
          change (spec.ψ k₂ b₂).symm ((at_.ψ k₂ b₂) p.1.1.2.1) = (at_.ψ k₂ b₂) p.1.1.2.1 at hsym
          rw [← compat.ψ_eq k₂ b₂, (at_.ψ k₂ b₂).symm_apply_apply] at hsym
          exact hsym.symm)
        ⟨(u, p.1.1.2), by rwa [← hy_eq]⟩
      left_inv := fun q => Subtype.ext (Prod.ext (hxOf_map q) rfl)
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Subtype.ext (by
          change ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁
            (swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (p.1.1.1.1 - ctr₁)) = p.1.1.1.1
          rw [swarmV5FinalM3Fill_innerCap_left_inv u₁ fl₁ (at_.c_pos k₁ b₁ i₁)]
          exact add_sub_cancel ctr₁ p.1.1.1.1))
        rfl)) }
  let σ : ℤ := swarmV5FinalM3FillInnerSign P.orient u₁ fl₁
  let sgnA : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁ → ℤ := fun q =>
    manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D q.1.1 u, v₁.1))
      (swarmV5FinalM3FillUMap fb k₂ b₂) (sphereLocalCoord4D q.1.1) q.1.2.1
  have hs_eq : ∀ q : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁,
      swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ (eSU q).1 = σ * sgnA q := fun q => by
    have hEvy : swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂ =ᶠ[𝓝 q.1.2.1]
        swarmV5FinalM3FillUMap fb k₂ b₂ := by
      refine (at_.coreMap_outer_ev k₂ b₂ q.1.2 (by linarith [(hEnd q).1]) (hyOf_strict q)).trans ?_
      rw [compat.ψ_eq k₂ b₂]
      exact (hEnd q).2.1.fun_comp (swarmV5FinalM3FillUMap fb k₂ b₂)
    change manifoldTransverseSign4D P.orient
      (swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁)
      (swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂) (xOf q).1 q.1.2.1 = _
    rw [swarmV5FinalM3_sign_congr_nhds P.orient Filter.EventuallyEq.rfl hEvy,
        swarmV5FinalM3Fill_inner_cap_sign_left P.orient u₁ fl₁ (m2.sym l₁).sphere v₁.1
          (at_.c_pos k₁ b₁ i₁) ctr₁ _ _ (xOf q).1 q.1.2.1
          (at_.coreMap_inner_ev k₁ b₁ i₁ (xOf q) (hxOf_in q))]
    dsimp only [σ, sgnA]; rw [hxOf_map q]
  obtain ⟨htI, htNe, htFlip⟩ := swarmV5FinalM3Fill_transport_involution eSU sgnA
    (fun p => swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ p.1)
    (swarmV5FinalM3FillInnerSign_pm_one P.orient u₁ fl₁) hSgnNe hs_eq invSU hI hNe hFlip
  refine ⟨fun p => eSU (invSU (eSU.symm p)), htI, fun p => ⟨htNe p, by
    have hp := (eSU.apply_symm_apply p).symm; rw [hp, hs_eq]
    exact mul_ne_zero
      (by dsimp only [σ]; rcases swarmV5FinalM3FillInnerSign_pm_one P.orient u₁ fl₁ with h | h <;> rw [h] <;> decide)
      (hSgnNe (eSU.symm p))⟩,
    fun p => ⟨htFlip p, ?_⟩⟩
  suffices ∀ q : SwarmV5FinalM3SUv m2 l₁ k₂ b₂ v₁,
      SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ (eSU q).1 (eSU (invSU q)).1 by
    simpa only [eSU.apply_symm_apply] using (this (eSU.symm p)).2
  intro q; refine ⟨by simpa only [eSU.symm_apply_apply] using htFlip (eSU q), ?_⟩
  exact hFill q u₁ fl₁
    (swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁)
    (swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂)
    (xOf q) (xOf (invSU q))
    (c₁ • ((xOf q).1 - ctr₁)) (c₁ • ((xOf (invSU q)).1 - ctr₁))
    (eSU q).1.2.2 (eSU (invSU q)).1.2.2
    (compat.u_g_close k₁ b₁ i₁)
    (hxOf_map q) (hxOf_map (invSU q))
    (fun t => by
      have hseg_in : ‖(closedD2Seg (xOf q) (xOf (invSU q)) t.1 t.2.1 t.2.2).1 - ctr₁‖ ≤
          1 / 2 * at_.ρ_exc k₁ b₁ i₁ :=
        closedD2Seg_norm_sub_le (hxOf_in q).le (hxOf_in (invSU q)).le t
      rw [at_.core_inner k₁ b₁ i₁ _ hseg_in]
      change (m2.sym l₁).sphere.parallelPushoff v₁
        (swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁
          (c₁ • ((1 - t.1) • (xOf q).1 + t.1 • (xOf (invSU q)).1 - ctr₁)))) = _
      congr 3; module)
    (fun t => by
      have hseg_out : ∀ i₂ : at_.Idx k₂ b₂,
          at_.ρ_exc k₂ b₂ i₂ ≤ ‖(closedD2SegPath q.1.2 (invSU q).1.2 t).1 - at_.ctr k₂ b₂ i₂‖ :=
        fun i₂ => (strict_outer_of_hitsOnU compat (hSeg q t) i₂).le
      change swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ (closedD2SegPath q.1.2 (invSU q).1.2 t) = _
      rw [at_.core_outer k₂ b₂ _ hseg_out, diffeoOnD2_congr (compat.ψ_eq k₂ b₂)])

private lemma fiber_us
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool) (i₂ : at_.Idx k₂ b₂) :
    ∃ invb :
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .us i₂} →
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .us i₂},
      Function.Involutive invb ∧
        (∀ x, invb x ≠ x ∧ swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ x.1 ≠ 0) ∧
        ∀ x, SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ x.1 (invb x).1 := by
  obtain ⟨invSU, hI, hNe, hRel⟩ := fiber_su spec at_ compat k₂ k₁ b₂ b₁ i₂
  let eSw :
      {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
        at_.hitBlock k₁ k₂ b₁ b₂ p = .us i₂} ≃
      {q : SwarmV5FinalM3FillPairSet D_capA D_capB k₂ k₁ b₂ b₁ //
        at_.hitBlock k₂ k₁ b₂ b₁ q = .su i₂} :=
    { toFun := fun p =>
        let hb := (at_.hitBlock_eq_iff p.1 (.us i₂)).mp p.2
        ⟨⟨(p.1.1.2, p.1.1.1), p.1.2.1.symm, p.1.2.2.symm⟩,
         (at_.hitBlock_eq_iff _ (.su i₂)).mpr ⟨hb.2, hb.1⟩⟩
      invFun := fun q =>
        let hb := (at_.hitBlock_eq_iff q.1 (.su i₂)).mp q.2
        ⟨⟨(q.1.1.2, q.1.1.1), q.1.2.1.symm, q.1.2.2.symm⟩,
         (at_.hitBlock_eq_iff _ (.us i₂)).mpr ⟨hb.2, hb.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsgn_sw : ∀ p,
      swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ p.1 =
      swarmV5FinalM3FillPairSgn D_capA D_capB k₂ k₁ b₂ b₁ (eSw p).1 := fun p => by
    have hEq_m : swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁ p.1.1.1.1 =
        swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂ p.1.1.2.1 := by
      rw [capMap_eq_capCore, capMap_eq_capCore]; exact p.1.2.2
    exact manifoldTransverseSign4D_swap P.orient hEq_m.symm
  refine ⟨fun p => eSw.symm (invSU (eSw p)),
    fun p => by simp [hI (eSw p)],
    fun p => ⟨fun hp => (hNe (eSw p)).1 (eSw.symm.injective (hp.trans (eSw.symm_apply_apply p).symm)),
      by rw [hsgn_sw p]; exact (hNe (eSw p)).2⟩,
    fun p => ?_⟩
  obtain ⟨hflip, D, hDb, hDav, hDsm⟩ := hRel (eSw p)
  constructor
  · rw [hsgn_sw p, hsgn_sw (eSw.symm (invSU (eSw p))), eSw.apply_symm_apply]
    exact hflip
  · obtain ⟨D', hD'b, hD'sub⟩ := swarmV5FinalM3_swap_whitneySegLoop_disc D hDb
    exact ⟨D', hD'b, hDav.mono_left hD'sub, hDsm.mono hD'sub⟩

private lemma fiber_ss
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool) (i₁ : at_.Idx k₁ b₁) (i₂ : at_.Idx k₂ b₂) :
    ∃ invb :
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .ss i₁ i₂} →
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
          at_.hitBlock k₁ k₂ b₁ b₂ p = .ss i₁ i₂},
      Function.Involutive invb ∧
        (∀ x, invb x ≠ x ∧ swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ x.1 ≠ 0) ∧
        ∀ x, SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ x.1 (invb x).1 := by
  let l₁ := at_.l_hit k₁ b₁ i₁
  let l₂ := at_.l_hit k₂ b₂ i₂
  let v₁ := at_.vOff k₁ b₁ i₁
  let v₂ := at_.vOff k₂ b₂ i₂
  let u₁ := at_.u_g k₁ b₁ i₁
  let u₂ := at_.u_g k₂ b₂ i₂
  let fl₁ := at_.flip_b k₁ b₁ i₁
  let fl₂ := at_.flip_b k₂ b₂ i₂
  let c₁ := at_.c_cap k₁ b₁ i₁
  let c₂ := at_.c_cap k₂ b₂ i₂
  let ctr₁ := at_.ctr k₁ b₁ i₁
  let ctr₂ := at_.ctr k₂ b₂ i₂
  obtain ⟨invSS, hI, hNe, hSgnNe, hFlip, hPole, hFill⟩ :=
    spec.ss_pair_fill l₁ l₂ v₁ v₂ (compat.vOff_lt k₁ b₁ i₁) (compat.vOff_lt k₂ b₂ i₂)
  have hlift₁ : ∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      ‖swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1‖ < 1 / 2 * at_.ρ_exc k₁ b₁ i₁ ∧
      ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1 ∈ ClosedD2 ∧
      q.1.1 ≠ u₁ := fun q =>
    innerLift_mem_inner compat k₁ b₁ i₁
      (hPole q u₁ u₂ (compat.u_g_close k₁ b₁ i₁) (compat.u_g_close k₂ b₂ i₂)).1
  have hlift₂ : ∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      ‖swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂ q.1.2‖ < 1 / 2 * at_.ρ_exc k₂ b₂ i₂ ∧
      ctr₂ + swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂ q.1.2 ∈ ClosedD2 ∧
      q.1.2 ≠ u₂ := fun q =>
    innerLift_mem_inner compat k₂ b₂ i₂
      (hPole q u₁ u₂ (compat.u_g_close k₁ b₁ i₁) (compat.u_g_close k₂ b₂ i₂)).2
  let xOf : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ → ClosedD2 := fun q =>
    ⟨ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1, (hlift₁ q).2.1⟩
  let yOf : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ → ClosedD2 := fun q =>
    ⟨ctr₂ + swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂ q.1.2, (hlift₂ q).2.1⟩
  have hxOf_in : ∀ q, at_.IsInner k₁ b₁ i₁ (xOf q) := fun q => by
    unfold SwarmV5FinalM3PipedAtlas.IsInner
    change ‖(ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1) - ctr₁‖ < _
    rw [add_sub_cancel_left]; exact (hlift₁ q).1
  have hyOf_in : ∀ q, at_.IsInner k₂ b₂ i₂ (yOf q) := fun q => by
    unfold SwarmV5FinalM3PipedAtlas.IsInner
    change ‖(ctr₂ + swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂ q.1.2) - ctr₂‖ < _
    rw [add_sub_cancel_left]; exact (hlift₂ q).1
  have hxOf_map : ∀ q, swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ ((xOf q).1 - ctr₁) = q.1.1 := fun q => by
    change swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁
      ((ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁ q.1.1) - ctr₁) = q.1.1
    rw [add_sub_cancel_left]
    exact swarmV5FinalM3Fill_innerCap_right_inv u₁ fl₁ (at_.c_pos k₁ b₁ i₁) (hlift₁ q).2.2
  have hyOf_map : ∀ q, swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ ((yOf q).1 - ctr₂) = q.1.2 := fun q => by
    change swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂
      ((ctr₂ + swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂ q.1.2) - ctr₂) = q.1.2
    rw [add_sub_cancel_left]
    exact swarmV5FinalM3Fill_innerCap_right_inv u₂ fl₂ (at_.c_pos k₂ b₂ i₂) (hlift₂ q).2.2
  let eSS : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ ≃
      {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ //
        at_.hitBlock k₁ k₂ b₁ b₂ p = .ss i₁ i₂} :=
    { toFun := fun q =>
        ⟨⟨(xOf q, yOf q), fun hEq3 => by
            have hxy : xOf q = yOf q := congrArg (fun t => t.2.2) hEq3
            let SIdx := Σ kb : fb.B.S3.S.κ × Bool, at_.Idx kb.1 kb.2
            by_cases hidx : (⟨(k₁, b₁), i₁⟩ : SIdx) = ⟨(k₂, b₂), i₂⟩
            · have hm : ∀ (s₁ s₂ : SIdx), s₁ = s₂ → ∀ z₁ z₂ : Euc 2, z₁ = z₂ →
                  swarmV5FinalM3FillInnerCapMap (at_.u_g s₁.1.1 s₁.1.2 s₁.2) (at_.flip_b s₁.1.1 s₁.1.2 s₁.2)
                    (at_.c_cap s₁.1.1 s₁.1.2 s₁.2) (z₁ - at_.ctr s₁.1.1 s₁.1.2 s₁.2) =
                  swarmV5FinalM3FillInnerCapMap (at_.u_g s₂.1.1 s₂.1.2 s₂.2) (at_.flip_b s₂.1.1 s₂.1.2 s₂.2)
                    (at_.c_cap s₂.1.1 s₂.1.2 s₂.2) (z₂ - at_.ctr s₂.1.1 s₂.1.2 s₂.2) := by
                rintro _ _ rfl _ _ rfl; rfl
              have hq : q.1.1 = q.1.2 := by
                rw [← hxOf_map q, ← hyOf_map q]
                exact hm _ _ hidx (xOf q).1 (yOf q).1 (congrArg Subtype.val hxy)
              have hl : l₁ = l₂ := congrArg (fun s : SIdx => at_.l_hit s.1.1 s.1.2 s.2) hidx
              have hv : v₁ = v₂ := congrArg (fun s : SIdx => at_.vOff s.1.1 s.1.2 s.2) hidx
              exact q.2.1 (Prod.ext hl (Prod.ext hv hq))
            · exact at_.ss_ne_of_idx (hxOf_in q) (hyOf_in q) hidx hEq3,
          by
            rw [at_.core_inner k₁ b₁ i₁ (xOf q) (hxOf_in q).le,
                at_.core_inner k₂ b₂ i₂ (yOf q) (hyOf_in q).le]
            change (m2.sym l₁).sphere.parallelPushoff v₁
                (swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ ((xOf q).1 - ctr₁)) =
              (m2.sym l₂).sphere.parallelPushoff v₂
                (swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ ((yOf q).1 - ctr₂))
            rw [hxOf_map q, hyOf_map q]; exact q.2.2⟩,
         (at_.hitBlock_eq_iff _ _).mpr ⟨hxOf_in q, hyOf_in q⟩⟩
      invFun := fun p =>
        let hb := (at_.hitBlock_eq_iff p.1 (.ss i₁ i₂)).mp p.2
        ⟨(swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (p.1.1.1.1 - ctr₁),
          swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ (p.1.1.2.1 - ctr₂)),
         fun hEq3 => by
           let SIdx := Σ kb : fb.B.S3.S.κ × Bool, at_.Idx kb.1 kb.2
           have hidx : (⟨(k₁, b₁), i₁⟩ : SIdx) = ⟨(k₂, b₂), i₂⟩ :=
             at_.vOff_inj_global (congrArg Prod.fst hEq3) (congrArg (fun t => t.2.1) hEq3)
           have hinj : ∀ (s₁ s₂ : SIdx), s₁ = s₂ → ∀ z₁ z₂ : Euc 2,
               swarmV5FinalM3FillInnerCapMap (at_.u_g s₁.1.1 s₁.1.2 s₁.2) (at_.flip_b s₁.1.1 s₁.1.2 s₁.2)
                 (at_.c_cap s₁.1.1 s₁.1.2 s₁.2) (z₁ - at_.ctr s₁.1.1 s₁.1.2 s₁.2) =
               swarmV5FinalM3FillInnerCapMap (at_.u_g s₂.1.1 s₂.1.2 s₂.2) (at_.flip_b s₂.1.1 s₂.1.2 s₂.2)
                 (at_.c_cap s₂.1.1 s₂.1.2 s₂.2) (z₂ - at_.ctr s₂.1.1 s₂.1.2 s₂.2) → z₁ = z₂ := by
             rintro _ _ rfl z₁ z₂ h
             exact sub_left_injective (swarmV5FinalM3Fill_innerCap_injective _ _ (at_.c_pos _ _ _) h)
           have hxy : p.1.1.1 = p.1.1.2 :=
             Subtype.ext (hinj _ _ hidx p.1.1.1.1 p.1.1.2.1 (congrArg (fun t => t.2.2) hEq3))
           obtain ⟨hk, hb⟩ := Prod.mk.inj (congrArg Sigma.fst hidx)
           exact p.1.2.1 (Prod.ext hk (Prod.ext hb hxy)),
         by
           have h := p.1.2.2
           rw [at_.core_inner k₁ b₁ i₁ p.1.1.1 hb.1.le,
               at_.core_inner k₂ b₂ i₂ p.1.1.2 hb.2.le] at h
           exact h⟩
      left_inv := fun q => Subtype.ext (Prod.ext (hxOf_map q) (hyOf_map q))
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Subtype.ext (by
          change ctr₁ + swarmV5FinalM3FillInnerCapInv u₁ fl₁ c₁
            (swarmV5FinalM3FillInnerCapMap u₁ fl₁ c₁ (p.1.1.1.1 - ctr₁)) = p.1.1.1.1
          rw [swarmV5FinalM3Fill_innerCap_left_inv u₁ fl₁ (at_.c_pos k₁ b₁ i₁)]
          exact add_sub_cancel ctr₁ p.1.1.1.1))
        (Subtype.ext (by
          change ctr₂ + swarmV5FinalM3FillInnerCapInv u₂ fl₂ c₂
            (swarmV5FinalM3FillInnerCapMap u₂ fl₂ c₂ (p.1.1.2.1 - ctr₂)) = p.1.1.2.1
          rw [swarmV5FinalM3Fill_innerCap_left_inv u₂ fl₂ (at_.c_pos k₂ b₂ i₂)]
          exact add_sub_cancel ctr₂ p.1.1.2.1)))) }
  let σ : ℤ := swarmV5FinalM3FillInnerSign P.orient u₁ fl₁ *
    swarmV5FinalM3FillInnerSign P.orient u₂ fl₂
  let sgnA : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂ → ℤ := fun q =>
    manifoldTransverseSign4D P.orient
      (fun u => (m2.sym l₁).sphere.extMap (sphereLocalParam4D q.1.1 u, v₁.1))
      (fun u => (m2.sym l₂).sphere.extMap (sphereLocalParam4D q.1.2 u, v₂.1))
      (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  have hs_eq : ∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ (eSS q).1 = σ * sgnA q := fun q => by
    have hEq_m : swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁ (xOf q).1 =
        swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂ (yOf q).1 := by
      rw [capMap_eq_capCore, capMap_eq_capCore]; exact (eSS q).1.2.2
    change manifoldTransverseSign4D P.orient
      (swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁)
      (swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂) (xOf q).1 (yOf q).1 = _
    rw [swarmV5FinalM3Fill_inner_cap_sign_both P.orient u₁ u₂ fl₁ fl₂
          (m2.sym l₁).sphere (m2.sym l₂).sphere v₁.1 v₂.1
          (at_.c_pos k₁ b₁ i₁) (at_.c_pos k₂ b₂ i₂) ctr₁ ctr₂ _ _ (xOf q).1 (yOf q).1 hEq_m
          (at_.coreMap_inner_ev k₁ b₁ i₁ (xOf q) (hxOf_in q))
          (at_.coreMap_inner_ev k₂ b₂ i₂ (yOf q) (hyOf_in q))]
    dsimp only [σ, sgnA]; rw [hxOf_map q, hyOf_map q]
  obtain ⟨htI, htNe, htFlip⟩ := swarmV5FinalM3Fill_transport_involution eSS sgnA
    (fun p => swarmV5FinalM3FillPairSgn D_capA D_capB k₁ k₂ b₁ b₂ p.1)
    (swarmV5FinalM3Fill_pm_one_mul
      (swarmV5FinalM3FillInnerSign_pm_one P.orient u₁ fl₁)
      (swarmV5FinalM3FillInnerSign_pm_one P.orient u₂ fl₂))
    hSgnNe hs_eq invSS hI hNe hFlip
  refine ⟨fun p => eSS (invSS (eSS.symm p)), htI, fun p => ⟨htNe p, by
    have hp := (eSS.apply_symm_apply p).symm; rw [hp, hs_eq]
    exact mul_ne_zero
      (by dsimp only [σ]; rcases swarmV5FinalM3Fill_pm_one_mul
            (swarmV5FinalM3FillInnerSign_pm_one P.orient u₁ fl₁)
            (swarmV5FinalM3FillInnerSign_pm_one P.orient u₂ fl₂) with h | h <;> rw [h] <;> decide)
      (hSgnNe (eSS.symm p))⟩,
    fun p => ⟨htFlip p, ?_⟩⟩
  suffices ∀ q : SwarmV5FinalM3SSv m2 l₁ l₂ v₁ v₂,
      SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ (eSS q).1 (eSS (invSS q)).1 by
    simpa only [eSS.apply_symm_apply] using (this (eSS.symm p)).2
  intro q; refine ⟨by simpa only [eSS.symm_apply_apply] using htFlip (eSS q), ?_⟩
  exact hFill q u₁ u₂ fl₁ fl₂
    (swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁)
    (swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂)
    (xOf q) (xOf (invSS q)) (yOf q) (yOf (invSS q))
    (c₁ • ((xOf q).1 - ctr₁)) (c₁ • ((xOf (invSS q)).1 - ctr₁))
    (c₂ • ((yOf q).1 - ctr₂)) (c₂ • ((yOf (invSS q)).1 - ctr₂))
    (eSS q).1.2.2 (eSS (invSS q)).1.2.2
    (compat.u_g_close k₁ b₁ i₁) (compat.u_g_close k₂ b₂ i₂)
    (hxOf_map q) (hxOf_map (invSS q)) (hyOf_map q) (hyOf_map (invSS q))
    (fun t => by
      rw [at_.core_inner k₁ b₁ i₁ _ (closedD2Seg_norm_sub_le (hxOf_in q).le (hxOf_in (invSS q)).le t)]
      change (m2.sym l₁).sphere.parallelPushoff v₁
        (swarmW12SphereFlipHomeo u₁ fl₁ (swarmW10StereoAtInv u₁
          (c₁ • ((1 - t.1) • (xOf q).1 + t.1 • (xOf (invSS q)).1 - ctr₁)))) = _
      congr 3; module)
    (fun t => by
      rw [at_.core_inner k₂ b₂ i₂ _ (closedD2Seg_norm_sub_le (hyOf_in q).le (hyOf_in (invSS q)).le t)]
      change (m2.sym l₂).sphere.parallelPushoff v₂
        (swarmW12SphereFlipHomeo u₂ fl₂ (swarmW10StereoAtInv u₂
          (c₂ • ((1 - t.1) • (yOf q).1 + t.1 • (yOf (invSS q)).1 - ctr₂)))) = _
      congr 3; module)

end BlockFibers

section MainTheorems

/-! ## Section 2: Transversality (`cap_transverse`), Fields #29–30 & 30-Field Assembly -/

/-- **Full mutual & self transversality (`cap_transverse`, M3.3)** for any `spec`-compatible
`SwarmV5FinalM3PipedAtlas` directly on frozen Amendment **A1**. -/
theorem swarmV5FinalM3Fill_cap_transverse
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_) :
    ∀ k₁ k₂ (b₁ b₂ : Bool) (x₁ x₂ : ClosedD2), (k₁, b₁, x₁) ≠ (k₂, b₂, x₂) →
      IsManifoldTransverseAt 4
        (swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁)
        (swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂) x₁.1 x₂.1 := by
  intro k₁ k₂ b₁ b₂ x₁ x₂ hne
  by_cases hEq_m :
      swarmV5FinalM3FillCapMap D_capA D_capB k₁ b₁ x₁.1 =
        swarmV5FinalM3FillCapMap D_capA D_capB k₂ b₂ x₂.1
  · have hEq : swarmV5FinalM3FillCapCore D_capA D_capB k₁ b₁ x₁ =
        swarmV5FinalM3FillCapCore D_capA D_capB k₂ b₂ x₂ := by
      rwa [capMap_eq_capCore, capMap_eq_capCore] at hEq_m
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mp ?_
    let p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ := ⟨(x₁, x₂), hne, hEq⟩
    have hsp := at_.hitBlock_spec p
    cases hblk : at_.hitBlock k₁ k₂ b₁ b₂ p with
    | uu =>
      rw [hblk] at hsp
      have hU0 := uu_outer_eq_self compat hne hsp.1 hsp.2 hEq
      rw [uu_sign_eq compat hne hU0]
      have hU_m : swarmV5FinalM3FillUMap fb k₁ b₁ x₁.1 = swarmV5FinalM3FillUMap fb k₂ b₂ x₂.1 := by
        rw [← swarmV5FinalM3FillUDiscK_map, ← swarmV5FinalM3FillUDiscK_map,
            discCoreMap4D_eq_core, discCoreMap4D_eq_core,
            swarmV5FinalM3FillUDiscK_core, swarmV5FinalM3FillUDiscK_core]
        exact hU0
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hU_m).mpr
        (fb.U.cap_transverse k₁ k₂ b₁ b₂ x₁ x₂ hne)
    | su i₁ => exact ((fiber_su spec at_ compat k₁ k₂ b₁ b₂ i₁).choose_spec.2.1 ⟨p, hblk⟩).2
    | us i₂ => exact ((fiber_us spec at_ compat k₁ k₂ b₁ b₂ i₂).choose_spec.2.1 ⟨p, hblk⟩).2
    | ss i₁ i₂ => exact ((fiber_ss spec at_ compat k₁ k₂ b₁ b₂ i₁ i₂).choose_spec.2.1 ⟨p, hblk⟩).2
  · intro h; exact (hEq_m h).elim

private lemma glue_with_uu
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_)
    (k₁ k₂ : fb.B.S3.S.κ) (b₁ b₂ : Bool)
    (hUU : ∃ invb :
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ // at_.hitBlock k₁ k₂ b₁ b₂ p = .uu} →
        {p : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ // at_.hitBlock k₁ k₂ b₁ b₂ p = .uu},
      Function.Involutive invb ∧ (∀ x, invb x ≠ x) ∧
        ∀ x, SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ x.1 (invb x).1) :
    ∃ inv : SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂ →
        SwarmV5FinalM3FillPairSet D_capA D_capB k₁ k₂ b₁ b₂,
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        ∀ p, SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂ p (inv p) :=
  swarmV5FinalM3Fill_glue_block_involution (at_.hitBlock k₁ k₂ b₁ b₂)
    (SwarmV5FinalM3FillPairRel D_capA D_capB k₁ k₂ b₁ b₂) fun blk => by
    cases blk with
    | uu => exact hUU
    | su i₁ =>
      obtain ⟨invb, h1, h2, h3⟩ := fiber_su spec at_ compat k₁ k₂ b₁ b₂ i₁
      exact ⟨invb, h1, fun x => (h2 x).1, h3⟩
    | us i₂ =>
      obtain ⟨invb, h1, h2, h3⟩ := fiber_us spec at_ compat k₁ k₂ b₁ b₂ i₂
      exact ⟨invb, h1, fun x => (h2 x).1, h3⟩
    | ss i₁ i₂ =>
      obtain ⟨invb, h1, h2, h3⟩ := fiber_ss spec at_ compat k₁ k₂ b₁ b₂ i₁ i₂
      exact ⟨invb, h1, fun x => (h2 x).1, h3⟩

/-- **Field #29 (`swarmV5FinalM3Fill_distinct_pair_fill`)**:
Discharges `SwarmV5FinalM3DistinctPairFill fb D_capA D_capB` directly on frozen Amendment **A1**
for any `spec`-compatible `SwarmV5FinalM3PipedAtlas`. -/
theorem swarmV5FinalM3Fill_distinct_pair_fill
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_) :
    SwarmV5FinalM3DistinctPairFill fb D_capA D_capB := by
  intro k l b b' hne
  have hne3 : ∀ x y : ClosedD2, (k, b, x) ≠ (l, b', y) := fun _ _ h =>
    hne (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  obtain ⟨invP, hI, hF, hR⟩ := glue_with_uu spec at_ compat k l b b' <| by
    let invU := Classical.choose (fb.U.distinct_pair_fill k l b b' hne)
    obtain ⟨hUI, hUF, hUS, hUP⟩ := Classical.choose_spec (fb.U.distinct_pair_fill k l b b' hne)
    let eUU : {p : SwarmV5FinalM3FillPairSet D_capA D_capB k l b b' // at_.hitBlock k l b b' p = .uu} ≃
        {p : ClosedD2 × ClosedD2 | swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb l b' p.2} :=
      { toFun := fun q =>
          let hb := (at_.hitBlock_eq_iff q.1 .uu).mp q.2
          ⟨q.1.1, uu_outer_eq_self compat q.1.2.1 hb.1 hb.2 q.1.2.2⟩
        invFun := fun p =>
          let hxs := cap_eq_U_on_segSet compat k b p.1.1 (swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _) p.2)
          let hys := cap_eq_U_on_segSet compat l b' p.1.2 (swarmV5FinalM3_U_dp_mem_segSet fb (hne3 _ _).symm p.2.symm)
          ⟨⟨p.1, hne3 _ _, by rw [hxs.2, hys.2]; exact p.2⟩,
           (at_.hitBlock_eq_iff _ .uu).mpr ⟨fun i => (hxs.1 i).le, fun j => (hys.1 j).le⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine conj_involution eUU invU hUI hUF
      (fun q₁ q₂ => SwarmV5FinalM3FillPairRel D_capA D_capB k l b b' q₁.1 q₂.1) fun p => ⟨?_, ?_⟩
    · change decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5FinalM3FillCapMap D_capA D_capB k b) (swarmV5FinalM3FillCapMap D_capA D_capB l b')
          (invU p).1.1.1 (invU p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5FinalM3FillCapMap D_capA D_capB k b) (swarmV5FinalM3FillCapMap D_capA D_capB l b')
          p.1.1.1 p.1.2.1))
      rw [uu_sign_eq compat (hne3 _ _) (invU p).2, uu_sign_eq compat (hne3 _ _) p.2]; exact hUS p
    · obtain ⟨D, hDb, hDav, hDsm⟩ := hUP p
      refine ⟨D, fun z => ?_, hDav, hDsm⟩
      rw [hDb z]; unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      by_cases hz : (0 : ℝ) ≤ z.1 1
      · simp only [hz, ↓reduceIte]
        refine (cap_eq_U_on_segSet compat k b
          (closedD2SegPath p.1.1 (invU p).1.1 (swarmV5FinalBdyParam z)) ?_).2.symm
        left; left; exact mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨b', mem_iUnion.mpr
          ⟨hne, mem_iUnion.mpr ⟨p, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
      · simp only [hz, ↓reduceIte]
        refine (cap_eq_U_on_segSet compat l b'
          (closedD2SegPath p.1.2 (invU p).1.2 (swarmV5FinalBdyParam z)) ?_).2.symm
        left; right; exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨b, mem_iUnion.mpr
          ⟨hne, mem_iUnion.mpr ⟨p, ⟨swarmV5FinalBdyParam z, rfl⟩⟩⟩⟩⟩
  let eAll : {p : ClosedD2 × ClosedD2 |
        swarmV5FinalM3FillCapCore D_capA D_capB k b p.1 = swarmV5FinalM3FillCapCore D_capA D_capB l b' p.2} ≃
      SwarmV5FinalM3FillPairSet D_capA D_capB k l b b' :=
    { toFun := fun p => ⟨p.1, hne3 _ _, p.2⟩, invFun := fun p => ⟨p.1, p.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  obtain ⟨inv, h1, h2, h3⟩ := conj_involution eAll invP hI hF
    (fun p q => SwarmV5FinalM3FillPairRel D_capA D_capB k l b b' (eAll p) (eAll q))
    (fun p => hR p)
  exact ⟨inv, h1, h2, fun p => (h3 p).1, fun p => (h3 p).2⟩

/-- **Field #30 (`swarmV5FinalM3Fill_self_pair_fill`)**:
Discharges `SwarmV5FinalM3SelfPairFill fb D_capA D_capB` directly on frozen Amendment **A1**
for any `spec`-compatible `SwarmV5FinalM3PipedAtlas`. -/
theorem swarmV5FinalM3Fill_self_pair_fill
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre} {D_capA D_capB}
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 D_capA D_capB)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_) :
    SwarmV5FinalM3SelfPairFill fb D_capA D_capB := by
  intro k b
  have hne_iff : ∀ x y : ClosedD2, (k, b, x) ≠ (k, b, y) ↔ x ≠ y := fun _ _ =>
    ⟨fun h hxy => h (by rw [hxy]), fun h h3 => h (congrArg (fun t => t.2.2) h3)⟩
  obtain ⟨invP, hI, hF, hR⟩ := glue_with_uu spec at_ compat k k b b <| by
    let invU := Classical.choose (fb.U.self_pair_fill k b)
    obtain ⟨hUI, hUF, hUS, hUP⟩ := Classical.choose_spec (fb.U.self_pair_fill k b)
    let eUU : {p : SwarmV5FinalM3FillPairSet D_capA D_capB k k b b // at_.hitBlock k k b b p = .uu} ≃
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ swarmV5FinalUCore fb k b p.1 = swarmV5FinalUCore fb k b p.2} :=
      { toFun := fun q =>
          let hb := (at_.hitBlock_eq_iff q.1 .uu).mp q.2
          ⟨q.1.1, (hne_iff _ _).mp q.1.2.1, uu_outer_eq_self compat q.1.2.1 hb.1 hb.2 q.1.2.2⟩
        invFun := fun p =>
          let hne3 := (hne_iff _ _).mpr p.2.1
          let hxs := cap_eq_U_on_segSet compat k b p.1.1 (swarmV5FinalM3_U_dp_mem_segSet fb hne3 p.2.2)
          let hys := cap_eq_U_on_segSet compat k b p.1.2 (swarmV5FinalM3_U_dp_mem_segSet fb hne3.symm p.2.2.symm)
          ⟨⟨p.1, hne3, by rw [hxs.2, hys.2]; exact p.2.2⟩,
           (at_.hitBlock_eq_iff _ .uu).mpr ⟨fun i => (hxs.1 i).le, fun j => (hys.1 j).le⟩⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine conj_involution eUU invU hUI hUF
      (fun q₁ q₂ => SwarmV5FinalM3FillPairRel D_capA D_capB k k b b q₁.1 q₂.1) fun p => ⟨?_, ?_⟩
    · change decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5FinalM3FillCapMap D_capA D_capB k b) (swarmV5FinalM3FillCapMap D_capA D_capB k b)
          (invU p).1.1.1 (invU p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (swarmV5FinalM3FillCapMap D_capA D_capB k b) (swarmV5FinalM3FillCapMap D_capA D_capB k b)
          p.1.1.1 p.1.2.1))
      rw [uu_sign_eq compat ((hne_iff _ _).mpr (invU p).2.1) (invU p).2.2,
          uu_sign_eq compat ((hne_iff _ _).mpr p.2.1) p.2.2]; exact hUS p
    · obtain ⟨D, hDb, hDav, hDsm⟩ := hUP p
      refine ⟨D, fun z => ?_, hDav, hDsm⟩
      rw [hDb z]; unfold whitneySegLoop; dsimp only [ContinuousMap.coe_mk]
      by_cases hz : (0 : ℝ) ≤ z.1 1
      · simp only [hz, ↓reduceIte]
        refine (cap_eq_U_on_segSet compat k b
          (closedD2SegPath p.1.1 (invU p).1.1 (swarmV5FinalBdyParam z)) ?_).2.symm
        right; exact mem_iUnion.mpr ⟨p, Or.inl ⟨swarmV5FinalBdyParam z, rfl⟩⟩
      · simp only [hz, ↓reduceIte]
        refine (cap_eq_U_on_segSet compat k b
          (closedD2SegPath p.1.2 (invU p).1.2 (swarmV5FinalBdyParam z)) ?_).2.symm
        right; exact mem_iUnion.mpr ⟨p, Or.inr ⟨swarmV5FinalBdyParam z, rfl⟩⟩
  let eAll : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        swarmV5FinalM3FillCapCore D_capA D_capB k b p.1 = swarmV5FinalM3FillCapCore D_capA D_capB k b p.2} ≃
      SwarmV5FinalM3FillPairSet D_capA D_capB k k b b :=
    { toFun := fun p => ⟨p.1, (hne_iff _ _).mpr p.2.1, p.2.2⟩,
      invFun := fun p => ⟨p.1, (hne_iff _ _).mp p.2.1, p.2.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  obtain ⟨inv, h1, h2, h3⟩ := conj_involution eAll invP hI hF
    (fun p q => SwarmV5FinalM3FillPairRel D_capA D_capB k k b b (eAll p) (eAll q))
    (fun p => hR p)
  exact ⟨inv, h1, h2, fun p => (h3 p).1, fun p => (h3 p).2⟩

/-- **Complete 30/30 Assembly (`swarmV5FinalM3Fill_tubedCaps_of_atlas`)**:
Builds literal `SwarmV5TubedCapsPackage m2.S3'` from any 28-field `SwarmV5FinalM3Thinned28_A1`
and a compatible 3-zone `SwarmV5FinalM3PipedAtlas` directly on frozen Amendment **A1**. -/
theorem swarmV5FinalM3Fill_tubedCaps_of_atlas
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    {m2 : SwarmV5FinalM2_A1 fb pre}
    (t28 : SwarmV5FinalM3Thinned28_A1 fb pre m2)
    (at_ : SwarmV5FinalM3PipedAtlas fb pre m2 t28.D_capA t28.D_capB)
    (spec : SwarmV5FinalM3FillSpec_A1 fb pre m2)
    (compat : SwarmV5FinalM3FillAtlasCompat spec at_) :
    Nonempty (SwarmV5TubedCapsPackage m2.S3') :=
  ⟨swarmV5FinalM3_A1_build_tubedCapsPackage_thinned t28
    (swarmV5FinalM3Fill_distinct_pair_fill spec at_ compat)
    (swarmV5FinalM3Fill_self_pair_fill spec at_ compat)⟩

end MainTheorems

#print axioms swarmV5FinalM3Fill_cap_transverse
#print axioms swarmV5FinalM3Fill_distinct_pair_fill
#print axioms swarmV5FinalM3Fill_self_pair_fill
#print axioms swarmV5FinalM3Fill_tubedCaps_of_atlas

end Poincare4DModern.Core
