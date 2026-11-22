import R10FProtectedEngulfingR43
import R10FLocalizedNullityR43
import R10FSmoothBallR43
import R10FNonVacuityR43

/-!
T3 (Part 1): Smooth Euclidean ball charts inside arbitrary protected interior
open sets and finite protected smooth Euclidean covers of placed upper components.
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

/-- Abstract chart builder on any smooth 4-manifold-with-boundary: given a
`PartialDiffeomorph` into `E₄` at `x ∈ W`, shrink to an open smooth Euclidean
ball `B ⊆ W` around `x` with `E₄ ≃ₘ B`. -/
theorem exists_euclidean_chart_of_partialDiffeomorph {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (W : Opens X) {x : X} (hx : x ∈ W)
    (p : PartialDiffeomorph (𝓡∂ 4) 𝓘(ℝ, E₄) X E₄ ∞) (hpx : x ∈ p.source) :
    ∃ (B : Opens X), x ∈ B ∧ (B : Set X) ⊆ W ∧
      Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B) := by
  have hopen : IsOpen (p '' (p.source ∩ W)) :=
    p.toOpenPartialHomeomorph.isOpen_image_of_subset_source (p.open_source.inter W.isOpen)
      inter_subset_left
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (p x) ⟨x, ⟨hpx, hx⟩, rfl⟩
  let Bset : Set X := p.symm '' ball (p x) δ
  have hball_tar : ball (p x) δ ⊆ p.target :=
    hball.trans (by rintro _ ⟨y, hy, rfl⟩; exact p.map_source hy.1)
  have hBopen : IsOpen Bset :=
    p.toOpenPartialHomeomorph.isOpen_image_symm_of_subset_target isOpen_ball hball_tar
  let B : Opens X := ⟨Bset, hBopen⟩
  have hBW : (B : Set X) ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := hball hz
    rw [← hyz, p.left_inv hy.1]
    exact hy.2
  have hxB : x ∈ B := ⟨p x, mem_ball_self hδ, p.left_inv hpx⟩
  let aff (u : E₄) : E₄ := p x + δ • (smoothUnitBall u).val
  have haff_mem (u : E₄) : aff u ∈ ball (p x) δ := by
    rw [mem_ball, dist_eq_norm]
    have : aff u - p x = δ • (smoothUnitBall u).val := by simp [aff]
    rw [this, norm_smul, Real.norm_of_nonneg hδ.le]
    have hlt : ‖(smoothUnitBall u).val‖ < 1 := mem_ball_zero_iff.mp (smoothUnitBall u).property
    nlinarith
  have hinv_mem (y : B) : δ⁻¹ • (p y.val - p x) ∈ (unitOpen E₄ : Set E₄) := by
    obtain ⟨z, hz, hyz⟩ := y.property
    have hpy : p y.val = z := by rw [← hyz, p.right_inv (hball_tar hz)]
    change δ⁻¹ • (p y.val - p x) ∈ ball (0 : E₄) 1
    rw [hpy, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
    have hzd : ‖z - p x‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
    have : δ⁻¹ * ‖z - p x‖ < δ⁻¹ * δ := mul_lt_mul_of_pos_left hzd (inv_pos.mpr hδ)
    rwa [inv_mul_cancel₀ hδ.ne'] at this
  have hB_src : (B : Set X) ⊆ p.source := by
    rintro _ ⟨z, hz, rfl⟩; exact p.map_target (hball_tar hz)
  let e : E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B :=
    { toFun := fun u => ⟨p.symm (aff u), ⟨aff u, haff_mem u, rfl⟩⟩
      invFun := fun y => smoothUnitBall.symm ⟨δ⁻¹ • (p y.val - p x), hinv_mem y⟩
      left_inv := fun u => by
        have h1 : p (p.symm (aff u)) = aff u := p.right_inv (hball_tar (haff_mem u))
        have h2 : δ⁻¹ • (p (p.symm (aff u)) - p x) = (smoothUnitBall u).val := by
          rw [h1]; simp [aff, smul_smul, inv_mul_cancel₀ hδ.ne']
        have h3 : (⟨δ⁻¹ • (p (p.symm (aff u)) - p x), hinv_mem _⟩ : unitOpen E₄) =
            smoothUnitBall u := Subtype.ext h2
        change smoothUnitBall.symm ⟨δ⁻¹ • (p (p.symm (aff u)) - p x), _⟩ = u
        rw [h3, smoothUnitBall.symm_apply_apply]
      right_inv := fun y => by
        have h1 : (smoothUnitBall (smoothUnitBall.symm ⟨δ⁻¹ • (p y.val - p x), hinv_mem y⟩)).val =
            δ⁻¹ • (p y.val - p x) :=
          congrArg Subtype.val (smoothUnitBall.apply_symm_apply _)
        apply Subtype.ext
        change p.symm (p x + δ • (smoothUnitBall _).val) = y.val
        rw [h1, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel,
          p.left_inv (hB_src y.property)]
      contMDiff_toFun := by
        apply (ContMDiff.subtypeVal_comp_iff B _).mp
        have hlin : ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄) ∞ (fun z : E₄ => p x + δ • z) :=
          (contDiff_const.add (contDiff_const.smul contDiff_id)).contMDiff
        have haff_smooth : ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄) ∞ aff :=
          hlin.comp ((contMDiff_subtype_val (U := unitOpen E₄)).comp smoothUnitBall.contMDiff)
        exact p.contMDiffOn_invFun.comp_contMDiff haff_smooth (fun u => hball_tar (haff_mem u))
      contMDiff_invFun := by
        have hp_smooth : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E₄) ∞ (fun y : B => p y.val) :=
          p.contMDiffOn_toFun.comp_contMDiff contMDiff_subtype_val (fun y => hB_src y.property)
        have hlin : ContMDiff 𝓘(ℝ, E₄) 𝓘(ℝ, E₄) ∞ (fun z : E₄ => δ⁻¹ • (z - p x)) :=
          (contDiff_const.smul (contDiff_id.sub contDiff_const)).contMDiff
        have hsub : ContMDiff (𝓡∂ 4) 𝓘(ℝ, E₄) ∞ (fun y : B => δ⁻¹ • (p y.val - p x)) :=
          hlin.comp hp_smooth
        exact smoothUnitBall.symm.contMDiff.comp
          ((ContMDiff.subtypeVal_comp_iff (unitOpen E₄) _).mp hsub) }
  exact ⟨B, hxB, hBW, ⟨e⟩⟩

/-- Around any interior point `x` in an open set `W` avoiding `physicalBoundary Q m`,
there is an open smooth Euclidean chart `B ⊆ W` containing `x` with `E₄ ≃ₘ B`. -/
theorem exists_interior_euclidean_chart {Q : LevelTree} {m : ℕ} (G : SmoothStage Q m)
    (W : Opens (Stage Q m)) (hW : (W : Set (Stage Q m)) ⊆ (physicalBoundary Q m)ᶜ)
    {x : Stage Q m} (hx : x ∈ W) :
    letI := G.charts
    ∃ (B : Opens (Stage Q m)), x ∈ B ∧ (B : Set (Stage Q m)) ⊆ W ∧
      Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B) := by
  letI := G.charts
  obtain ⟨p, hpx⟩ := host_interior_partial_diffeomorph G (hW hx)
  exact exists_euclidean_chart_of_partialDiffeomorph W hx p hpx

/-- Finite protected smooth Euclidean-ball cover inside pairwise disjoint
protected `π₁`-nullity neighborhoods (sharpening `finite_protected_smooth_cover`). -/
theorem finite_protected_euclidean_cover {Q : LevelTree} {G : GeometricTower Q 5}
    (P : PlacementThirteen G) :
    letI := G.smoothStage.charts
    ∃ U : Vertex P.tree 6 → Opens (Stage Q 5),
      (∀ v, placedBranchTwelve P v ⊆ U v) ∧
      (∀ v, (U v : Set (Stage Q 5)) ⊆
        (physicalBoundary Q 5 ∪ lowerSpine G.spines ⟨2, by decide⟩)ᶜ) ∧
      Pairwise (fun v w => Disjoint (U v : Set (Stage Q 5)) (U w)) ∧
      (∀ v, ∃ f : C(placedUpperSix P.into v, U v), (∀ x, (f x).val = x.val) ∧ KillsPi1 f) ∧
      ∀ v, ∃ (B : placedUpperSix P.into v → Opens (Stage Q 5)) (F : Finset (placedUpperSix P.into v)),
        (∀ x, (B x : Set (Stage Q 5)) ⊆ U v) ∧
        (∀ x, Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B x)) ∧
        placedUpperSix P.into v ⊆ ⋃ x ∈ F, (B x : Set (Stage Q 5)) := by
  letI := G.smoothStage.charts
  obtain ⟨U, hUbranch, hUprot, hUdisj, hUnull⟩ := exists_disjoint_protected_nullity_neighborhoods P
  refine ⟨U, hUbranch, hUprot, hUdisj, hUnull, fun v => ?_⟩
  have hU_nb : (U v : Set (Stage Q 5)) ⊆ (physicalBoundary Q 5)ᶜ :=
    fun _ hx hb => hUprot v hx (Or.inl hb)
  have hpt (x : placedUpperSix P.into v) :
      ∃ B : Opens (Stage Q 5), x.val ∈ B ∧ (B : Set (Stage Q 5)) ⊆ U v ∧
        Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B) := by
    have hxU : x.val ∈ U v := by
      obtain ⟨f, hf, _⟩ := hUnull v
      exact (hf x) ▸ (f x).property
    exact exists_interior_euclidean_chart G.smoothStage (U v) hU_nb hxU
  choose B hBx hBU hBe using hpt
  have hcov : placedUpperSix P.into v ⊆ ⋃ x : placedUpperSix P.into v, (B x : Set (Stage Q 5)) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hBx ⟨y, hy⟩⟩
  obtain ⟨F, hF⟩ := (isCompact_placedUpperSix P.into v).elim_finite_subcover
    (fun x => (B x : Set (Stage Q 5))) (fun x => (B x).isOpen) hcov
  exact ⟨B, F, hBU, hBe, hF⟩

/-- Non-vacuous check on the actual unary 6-stage tower: an interior point exists
and admits a smooth Euclidean chart avoiding `physicalBoundary`. -/
theorem unary_interior_euclidean_chart_nonvacuous :
    let T := JointAssociation.unary
    let G := (ActualStableStage.definingData T R4NonVacuity.unary_nonterminal).smoothStage 5
    letI := G.charts
    ∃ (B : Opens (Stage T 5)), (B : Set (Stage T 5)).Nonempty ∧
      (B : Set (Stage T 5)) ⊆ (physicalBoundary T 5)ᶜ ∧
      Nonempty (E₄ ≃ₘ⟮𝓘(ℝ, E₄), 𝓡∂ 4⟯ B) := by
  intro T G
  letI := G.charts
  letI := G.manifold
  let W : Opens (Stage T 5) := ⟨(physicalBoundary T 5)ᶜ, (physicalBoundary_closed G).isOpen_compl⟩
  let x₀ : Stage T 5 := rootMark T 5 (actualRootCenter T)
  let e := (chartAt (EuclideanHalfSpace 4) x₀).trans
    ParentCollarLead.PCE.halfCoordinates.toOpenPartialHomeomorph
  have hx₀ : x₀ ∈ e.source := ⟨mem_chart_source _ x₀, mem_univ _⟩
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) (e.map_source hx₀)
  let y : ParentCollarLead.PCE.Half3 :=
    ((e x₀).1, ⟨(e x₀).2.val + δ / 2, by linarith [(e x₀).2.property]⟩)
  have hy_tar : y ∈ e.target := by
    apply hδball
    rw [Metric.mem_ball]
    change max (dist (e x₀).1 (e x₀).1) |((e x₀).2.val + δ / 2) - (e x₀).2.val| < δ
    rw [dist_self, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    exact max_lt hδ (half_lt_self hδ)
  have hnotb : e.symm y ∉ physicalBoundary T 5 := by
    rw [physicalBoundary_iff_chart_height G x₀ (e.map_target hy_tar).1]
    have heq : e (e.symm y) = y := e.right_inv hy_tar
    change (e (e.symm y)).2.val ≠ 0
    rw [heq]
    have hpos : 0 < (e x₀).2.val + δ / 2 := by linarith [(e x₀).2.property]
    exact hpos.ne'
  obtain ⟨B, hxB, hBW, he⟩ := exists_interior_euclidean_chart G W Subset.rfl hnotb
  exact ⟨B, ⟨e.symm y, hxB⟩, hBW, he⟩

end Poincare4D.R10F.R44
