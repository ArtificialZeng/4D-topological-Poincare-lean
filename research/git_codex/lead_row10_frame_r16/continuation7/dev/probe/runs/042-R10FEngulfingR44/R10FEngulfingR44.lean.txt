import R10FProtectedEngulfingR43
import R10FLocalizedNullityR43
import R10FSmoothBallR43
import R10FNonVacuityR43

/-!
T3: Simultaneous finite protected smooth covers inside pairwise disjoint protected
`π₁`-nullity neighborhoods, smooth ambient-diffeomorphism transport of a single
Euclidean chart, and exact reduction of `ProtectedUpperCharts P` / `Engulfed P ε`
to per-component smooth engulfing and Freedman §5 (F:1683–1697) 1-complex spine
contraction + smooth spine engulfing.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualMitosis
open AdjunctionGroupGeneration (KillsPi1)
open R41 R42 R43

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- Simultaneous finite smooth cover inside pairwise disjoint protected `π₁`-nullity
neighborhoods (combining `exists_disjoint_protected_nullity_neighborhoods` and
`placedUpper_point_smooth_chart`). -/
theorem finite_protected_nullity_smooth_cover {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) :
    letI := G.smoothStage.charts
    ∃ U : Vertex P.tree 6 → Opens (Stage Q 5),
      (∀ v, placedBranchTwelve P v ⊆ U v) ∧
      (∀ v, (U v : Set (Stage Q 5)) ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)) ∧
      (∀ v, ∃ f : C(placedUpperSix P.into v, U v), (∀ x, (f x).val = x.val) ∧ KillsPi1 f) ∧
      ∀ v, ∃ (charts : placedUpperSix P.into v →
          PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E₄) (Stage Q 5) E₄ ∞)
        (F : Finset (placedUpperSix P.into v)),
        placedUpperSix P.into v ⊆ ⋃ x ∈ F, (U v : Set (Stage Q 5)) ∩ (charts x).source := by
  letI := G.smoothStage.charts
  obtain ⟨U, hUbranch, hUprot, hUdisj, hUnull⟩ := exists_disjoint_protected_nullity_neighborhoods P
  refine ⟨U, hUbranch, hUprot, hUdisj, hUnull, fun v => ?_⟩
  choose charts hcharts using placedUpper_point_smooth_chart P v
  let V (x : placedUpperSix P.into v) : Set (Stage Q 5) := U v ∩ (charts x).source
  have hV (x : placedUpperSix P.into v) : IsOpen (V x) :=
    (U v).isOpen.inter (charts x).open_source
  have hcov : placedUpperSix P.into v ⊆ ⋃ x, V x := by
    intro y hy
    obtain ⟨f, hf, _⟩ := hUnull v
    have hfy : (f ⟨y, hy⟩).val = y := hf ⟨y, hy⟩
    have hyU : y ∈ U v := by rw [← hfy]; exact (f ⟨y, hy⟩).property
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyU, hcharts ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_placedUpperSix P.into v).elim_finite_subcover V hV hcov
  exact ⟨charts, F, hF⟩

/-- Abstract chart transport on any manifold (with or without boundary): pulling back
a smooth Euclidean ball `B₀ ⊆ W` along a smooth diffeomorphism `Φ : W ≃ₘ W` that
sends `K` into `B₀` produces a single smooth Euclidean chart `O ⊆ W` containing `K`. -/
theorem euclidean_chart_of_diffeo_into_ball_abstract
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E₄ H)
    {X : Type} [TopologicalSpace X] [ChartedSpace H X]
    (W B₀ : Opens X) (hBW : (B₀ : Set X) ⊆ W) {K : Set X} (hKW : K ⊆ W)
    (e₀ : E₄ ≃ₘ⟮𝓘(ℝ, E₄), I⟯ B₀) (Φ : W ≃ₘ⟮I, I⟯ W)
    (hΦ : ∀ x (hx : x ∈ K), (Φ ⟨x, hKW hx⟩).val ∈ B₀) :
    ∃ O : Opens X, K ⊆ O ∧ (O : Set X) ⊆ W ∧ Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), I⟯ O) := by
  let B_W : Set W := Subtype.val ⁻¹' (B₀ : Set X)
  have hBW_open : IsOpen B_W := B₀.isOpen.preimage continuous_subtype_val
  let Oset : Set X := Subtype.val '' (Φ.symm '' B_W)
  have hOopen : IsOpen Oset :=
    W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (Φ.symm.toHomeomorph.isOpenMap _ hBW_open)
  let O : Opens X := ⟨Oset, hOopen⟩
  have hKO : K ⊆ O := by
    intro x hx
    refine ⟨Φ.symm (Φ ⟨x, hKW hx⟩), ⟨Φ ⟨x, hKW hx⟩, hΦ x hx, rfl⟩,
      congrArg Subtype.val (Φ.symm_apply_apply ⟨x, hKW hx⟩)⟩
  have hOW : (O : Set X) ⊆ W := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hOmem (x : O) : (Φ ⟨x.val, hOW x.property⟩).val ∈ B₀ := by
    obtain ⟨w, ⟨v, hv, hvw⟩, hwx⟩ := x.property
    have hsub : (⟨x.val, hOW x.property⟩ : W) = w := Subtype.ext hwx.symm
    rw [hsub, ← hvw, Φ.apply_symm_apply]
    exact hv
  let e : E₄ ≃ₘ⟮𝓘(ℝ, E₄), I⟯ O :=
    { toFun := fun u =>
        let y : W := ⟨(e₀ u).val, hBW (e₀ u).property⟩
        ⟨(Φ.symm y).val, ⟨Φ.symm y, ⟨y, (e₀ u).property, rfl⟩, rfl⟩⟩
      invFun := fun x => e₀.symm ⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩
      left_inv := fun u => by
        dsimp only
        refine (congrArg e₀.symm (Subtype.ext ?_)).trans (e₀.symm_apply_apply u)
        change (Φ (Φ.symm ⟨(e₀ u).val, hBW (e₀ u).property⟩)).val = (e₀ u).val
        rw [Φ.apply_symm_apply]
      right_inv := fun x => by
        apply Subtype.ext
        change (Φ.symm ⟨(e₀ (e₀.symm ⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩)).val, _⟩).val = x.val
        have h1 : (⟨(e₀ (e₀.symm ⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩)).val,
            hBW (e₀ (e₀.symm ⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩)).property⟩ : W) =
            Φ ⟨x.val, hOW x.property⟩ :=
          Subtype.ext (congrArg (Subtype.val : B₀ → X)
            (e₀.apply_symm_apply ⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩))
        rw [h1]
        exact congrArg Subtype.val (Φ.symm_apply_apply ⟨x.val, hOW x.property⟩)
      contMDiff_toFun := by
        apply (ContMDiff.subtypeVal_comp_iff O _).mp
        have h1 : ContMDiff 𝓘(ℝ, E₄) I ∞ (fun u => (⟨(e₀ u).val, hBW (e₀ u).property⟩ : W)) :=
          (ContMDiff.subtypeVal_comp_iff W _).mp
            ((contMDiff_subtype_val (U := B₀)).comp e₀.contMDiff)
        exact (contMDiff_subtype_val (U := W)).comp (Φ.symm.contMDiff.comp h1)
      contMDiff_invFun := by
        have h1 : ContMDiff I I ∞ (fun x : O => (⟨x.val, hOW x.property⟩ : W)) :=
          (ContMDiff.subtypeVal_comp_iff W _).mp (contMDiff_subtype_val (U := O))
        have h2 : ContMDiff I I ∞
            (fun x : O => (⟨(Φ ⟨x.val, hOW x.property⟩).val, hOmem x⟩ : B₀)) :=
          (ContMDiff.subtypeVal_comp_iff B₀ _).mp
            ((contMDiff_subtype_val (U := W)).comp (Φ.contMDiff.comp h1))
        exact e₀.symm.contMDiff.comp h2 }
  exact ⟨O, hKO, hOW, ⟨e⟩⟩

/-- Specialization of chart transport to `Stage Q m`. -/
theorem euclidean_chart_of_diffeo_into_ball {Q : LevelTree} {m : ℕ} (G : SmoothStage Q m)
    (W B₀ : Opens (Stage Q m)) (hBW : (B₀ : Set (Stage Q m)) ⊆ W)
    {K : Set (Stage Q m)} (hKW : K ⊆ W) :
    letI := G.charts
    (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B₀) →
    ∀ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      (∀ x (hx : x ∈ K), (Φ ⟨x, hKW hx⟩).val ∈ B₀) →
      ∃ O : Opens (Stage Q m), K ⊆ O ∧ (O : Set (Stage Q m)) ⊆ W ∧
        Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ O) := by
  letI := G.charts
  exact euclidean_chart_of_diffeo_into_ball_abstract (𝓡∂ 4) W B₀ hBW hKW

/-- Exact component-local smooth engulfing predicate inside a protected nullity
neighborhood `U`: a smooth diffeomorphism of `U` moves `placedUpperSix P.into v`
into some interior Euclidean ball `B₀ ⊆ U`. -/
def ComponentSmoothEngulfing {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (U : Opens (Stage Q 5)) (v : Vertex P.tree 6) : Prop :=
  letI := G.smoothStage.charts
  ∃ (B₀ : Opens (Stage Q 5)), (B₀ : Set (Stage Q 5)) ⊆ U ∧
    Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B₀) ∧
    ∃ (Φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U) (hU : placedUpperSix P.into v ⊆ U),
      ∀ x (hx : x ∈ placedUpperSix P.into v), (Φ ⟨x, hU hx⟩).val ∈ B₀

/-- Freedman §5 (F:1683–1697) 1-complex spine decomposition inside a single protected
nullity neighborhood `U`: (1) smooth contraction of the 6-stage component into any
open neighborhood `N` of a spine `S`, plus (2) smooth ambient engulfing of `S` into
an interior Euclidean ball `B₀ ⊆ U`. -/
def SpineSmoothEngulfing {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) (U : Opens (Stage Q 5)) (v : Vertex P.tree 6) : Prop :=
  letI := G.smoothStage.charts
  ∃ (S : Set (Stage Q 5)) (hSU : S ⊆ U) (hKU : placedUpperSix P.into v ⊆ U),
    (∀ N : Opens (Stage Q 5), S ⊆ N → (N : Set (Stage Q 5)) ⊆ U →
      ∃ ψ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U, ∀ x (hx : x ∈ placedUpperSix P.into v),
        (ψ ⟨x, hKU hx⟩).val ∈ N) ∧
    ∃ (B₀ : Opens (Stage Q 5)), (B₀ : Set (Stage Q 5)) ⊆ U ∧
      Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B₀) ∧
      ∃ φ : U ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ U, ∀ y (hy : y ∈ S), (φ ⟨y, hSU hy⟩).val ∈ B₀

/-- Spine contraction + smooth spine engulfing implies `ComponentSmoothEngulfing`. -/
theorem componentSmoothEngulfing_of_spine {Q : LevelTree} {G : GeometricTower Q 5}
    {P : PlacementThirteen G} {U : Opens (Stage Q 5)} {v : Vertex P.tree 6}
    (hS : SpineSmoothEngulfing P U v) : ComponentSmoothEngulfing P U v := by
  letI := G.smoothStage.charts
  obtain ⟨S, hSU, hKU, hcontract, B₀, hB₀U, ⟨e₀⟩, φ, hφ⟩ := hS
  let Nset : Set (Stage Q 5) := Subtype.val '' (φ.symm '' (Subtype.val ⁻¹' (B₀ : Set (Stage Q 5))))
  have hNopen : IsOpen Nset :=
    U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (φ.symm.toHomeomorph.isOpenMap _ (B₀.isOpen.preimage continuous_subtype_val))
  let N : Opens (Stage Q 5) := ⟨Nset, hNopen⟩
  have hSN : S ⊆ N := by
    intro y hy
    refine ⟨φ.symm (φ ⟨y, hSU hy⟩), ⟨φ ⟨y, hSU hy⟩, hφ y hy, rfl⟩,
      congrArg Subtype.val (φ.symm_apply_apply _)⟩
  have hNU : (N : Set (Stage Q 5)) ⊆ U := by rintro _ ⟨w, _, rfl⟩; exact w.property
  obtain ⟨ψ, hψ⟩ := hcontract N hSN hNU
  refine ⟨B₀, hB₀U, ⟨e₀⟩, ψ.trans φ, hKU, fun x hx => ?_⟩
  obtain ⟨w, ⟨z, hzB, hzw⟩, hwx⟩ := hψ x hx
  have hsub : ψ ⟨x, hKU hx⟩ = w := Subtype.ext hwx.symm
  change (φ (ψ ⟨x, hKU hx⟩)).val ∈ B₀
  rw [hsub, ← hzw, φ.apply_symm_apply]
  exact hzB

/-- Per-component smooth engulfing inside pairwise disjoint protected open sets
produces `ProtectedUpperCharts P`, hence `Engulfed P ε` with interior balls. -/
theorem protectedUpperCharts_of_component_engulfing {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G)
    (U : Vertex P.tree 6 → Opens (Stage Q 5))
    (hUprot : ∀ v, (U v : Set (Stage Q 5)) ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ)
    (hUdisj : Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)))
    (hEng : ∀ v, ComponentSmoothEngulfing P (U v) v) :
    Nonempty (ProtectedUpperCharts P) := by
  letI := G.smoothStage.charts
  have hchart (v : Vertex P.tree 6) :
      ∃ O : Opens (Stage Q 5), placedUpperSix P.into v ⊆ O ∧ (O : Set (Stage Q 5)) ⊆ U v ∧
        Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ O) := by
    obtain ⟨B₀, hB₀U, ⟨e₀⟩, Φ, hKU, hΦ⟩ := hEng v
    exact euclidean_chart_of_diffeo_into_ball G.smoothStage (U v) B₀ hB₀U hKU e₀ Φ hΦ
  choose O hOup hOU hOe using hchart
  exact ⟨{
    opens := O
    chart := fun v => (hOe v).some
    upper := hOup
    avoids_protected := fun v => (hOU v).trans (hUprot v)
    disjoint := fun v w hvw => (hUdisj hvw).mono (hOU v) (hOU w) }⟩

/-- Direct spine-engulfing producer of `ProtectedUpperCharts P` and interior-ball `Engulfed P ε`. -/
theorem protectedUpperCharts_of_spine_engulfing {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G)
    (U : Vertex P.tree 6 → Opens (Stage Q 5))
    (hUprot : ∀ v, (U v : Set (Stage Q 5)) ⊆
      (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ)
    (hUdisj : Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)))
    (hSpine : ∀ v, SpineSmoothEngulfing P (U v) v) :
    Nonempty (ProtectedUpperCharts P) :=
  protectedUpperCharts_of_component_engulfing P U hUprot hUdisj
    (fun v => componentSmoothEngulfing_of_spine (hSpine v))

/-- Non-vacuous Euclidean instantiation of `euclidean_chart_of_diffeo_into_ball_abstract`. -/
theorem euclidean_chart_transport_nonvacuous :
    ∃ (O : Opens E₄), (0 : E₄) ∈ O ∧ Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓘(ℝ, E₄)⟯ O) := by
  let W : Opens E₄ := ⟨univ, isOpen_univ⟩
  obtain ⟨O, hKO, _, he⟩ := euclidean_chart_of_diffeo_into_ball_abstract 𝓘(ℝ, E₄)
    W (unitOpen E₄) (subset_univ _) (K := {(0 : E₄)}) (subset_univ _) smoothUnitBall
    (Diffeomorph.refl 𝓘(ℝ, E₄) W ∞)
    (fun y hy => by
      have hy0 : y = 0 := mem_singleton_iff.mp hy
      change y ∈ ball (0 : E₄) 1
      rw [hy0]; exact mem_ball_self zero_lt_one)
  exact ⟨O, hKO (mem_singleton (0 : E₄)), he⟩

end Poincare4D.R10F.R44
