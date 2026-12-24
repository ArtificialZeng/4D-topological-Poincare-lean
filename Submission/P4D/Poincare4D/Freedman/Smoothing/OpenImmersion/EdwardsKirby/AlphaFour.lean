import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaPlane

noncomputable section

/-! The actual four-dimensional Edwards--Kirby alpha, obtained by three
insertions of the proved planar map. Its source and target retain their
original product topologies; no alpha-chart certificate is an input. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function

abbrev AlphaFourSpace := Fin 4 → ℝ
abbrev AlphaFourTorus := Fin 3 → PeriodCircle
abbrev AlphaFourSource := AlphaInterval × AlphaFourTorus

def alphaCube (a : ℝ) : Set AlphaFourSpace := {x | ∀ i, |x i| ≤ a}

private theorem alphaFourAdvance_mem (p : AlphaInterval × PeriodCircle) :
    (alphaPlane p).1 ∈ alphaInterval := by
  obtain ⟨hl, hr⟩ := abs_lt.mp (alphaPlane_bounds p).1
  change -6 < (alphaPlane p).1 ∧ (alphaPlane p).1 < 6
  constructor <;> linarith

/-- Each actual planar first coordinate is again in the next input interval. -/
private def alphaFourAdvance : C(AlphaInterval × PeriodCircle, AlphaInterval) :=
  ⟨fun p => ⟨(alphaPlane p).1, alphaFourAdvance_mem p⟩,
    (continuous_fst.comp alphaPlane.continuous).subtype_mk alphaFourAdvance_mem⟩

private def alphaFourInput₁ : C(AlphaFourSource, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (p.1, p.2 0),
    continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)⟩

private def alphaFourInput₂ : C(AlphaFourSource, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (alphaFourAdvance (alphaFourInput₁ p), p.2 1),
    (alphaFourAdvance.continuous.comp alphaFourInput₁.continuous).prodMk
      ((continuous_apply 1).comp continuous_snd)⟩

private def alphaFourInput₃ : C(AlphaFourSource, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (alphaFourAdvance (alphaFourInput₂ p), p.2 2),
    (alphaFourAdvance.continuous.comp alphaFourInput₂.continuous).prodMk
      ((continuous_apply 2).comp continuous_snd)⟩

/-- Three actual real insertions, with the original ordered output coordinates. -/
def alphaFour : C(AlphaFourSource, AlphaFourSpace) :=
  ⟨fun p => ![(alphaPlane (alphaFourInput₃ p)).1,
      (alphaPlane (alphaFourInput₁ p)).2,
      (alphaPlane (alphaFourInput₂ p)).2,
      (alphaPlane (alphaFourInput₃ p)).2], by
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop⟩

theorem continuous_alphaFour : Continuous alphaFour := alphaFour.continuous

theorem injective_alphaFour : Injective alphaFour := by
  intro p q he
  have h₃ : alphaPlane (alphaFourInput₃ p) = alphaPlane (alphaFourInput₃ q) :=
    Prod.ext (congrFun he 0) (congrFun he 3)
  have hi₃ := injective_alphaPlane h₃
  have hc₃ := congrArg (fun z : AlphaInterval × PeriodCircle => (z.1 : ℝ)) hi₃
  change (alphaPlane (alphaFourInput₂ p)).1 = (alphaPlane (alphaFourInput₂ q)).1 at hc₃
  have h₂ : alphaPlane (alphaFourInput₂ p) = alphaPlane (alphaFourInput₂ q) :=
    Prod.ext hc₃ (congrFun he 2)
  have hi₂ := injective_alphaPlane h₂
  have hc₂ := congrArg (fun z : AlphaInterval × PeriodCircle => (z.1 : ℝ)) hi₂
  change (alphaPlane (alphaFourInput₁ p)).1 = (alphaPlane (alphaFourInput₁ q)).1 at hc₂
  have h₁ : alphaPlane (alphaFourInput₁ p) = alphaPlane (alphaFourInput₁ q) :=
    Prod.ext hc₂ (congrFun he 1)
  have hi₁ := injective_alphaPlane h₁
  apply Prod.ext
  · exact congrArg (fun z : AlphaInterval × PeriodCircle => z.1) hi₁
  · funext i
    fin_cases i
    · exact congrArg Prod.snd hi₁
    · exact congrArg Prod.snd hi₂
    · exact congrArg Prod.snd hi₃

/-- The entire actual image lies strictly in the original four-cube. -/
theorem alphaFour_bounds (p : AlphaFourSource) (i : Fin 4) : |alphaFour p i| < 4 := by
  fin_cases i
  · exact (alphaPlane_bounds (alphaFourInput₃ p)).1
  · exact (alphaPlane_bounds (alphaFourInput₁ p)).2
  · exact (alphaPlane_bounds (alphaFourInput₂ p)).2
  · exact (alphaPlane_bounds (alphaFourInput₃ p)).2

private theorem alphaFourCentral_mem (x : alphaCube 3) : x.1 0 ∈ alphaInterval := by
  have hx := abs_le.mp (x.property 0)
  change -6 < x.1 0 ∧ x.1 0 < 6
  constructor <;> linarith

/-- The actual quotient-coordinate inclusion of the central original cube. -/
def alphaFourCentralInput : C(alphaCube 3, AlphaFourSource) :=
  ⟨fun x => (⟨x.1 0, alphaFourCentral_mem x⟩,
      fun i => (x.1 i.succ : PeriodCircle)),
    (((continuous_apply 0).comp continuous_subtype_val).subtype_mk alphaFourCentral_mem).prodMk
      (continuous_pi fun i => (AddCircle.continuous_mk' (8 : ℝ)).comp
        ((continuous_apply i.succ).comp continuous_subtype_val))⟩

/-- Central identity is literal equality through the original three quotients. -/
theorem alphaFour_central (x : alphaCube 3) :
    alphaFour (alphaFourCentralInput x) = x.1 := by
  let p := alphaFourCentralInput x
  have h₁ : alphaPlane (alphaFourInput₁ p) = (x.1 0, x.1 1) := by
    change alphaPlane ((alphaFourCentralInput x).1, (x.1 1 : PeriodCircle)) = _
    exact alphaPlane_central _ (x.property 0) (x.property 1)
  have hc₁ : ((alphaFourInput₂ p).1 : ℝ) = x.1 0 := congrArg Prod.fst h₁
  have h₂ : alphaPlane (alphaFourInput₂ p) = (x.1 0, x.1 2) := by
    change alphaPlane ((alphaFourInput₂ p).1, (x.1 2 : PeriodCircle)) = _
    rw [alphaPlane_central _ (by rw [hc₁]; exact x.property 0) (x.property 2), hc₁]
  have hc₂ : ((alphaFourInput₃ p).1 : ℝ) = x.1 0 := congrArg Prod.fst h₂
  have h₃ : alphaPlane (alphaFourInput₃ p) = (x.1 0, x.1 3) := by
    change alphaPlane ((alphaFourInput₃ p).1, (x.1 3 : PeriodCircle)) = _
    rw [alphaPlane_central _ (by rw [hc₂]; exact x.property 0) (x.property 3), hc₂]
  funext i
  fin_cases i
  · exact congrArg Prod.fst h₃
  · exact congrArg Prod.snd h₁
  · exact congrArg Prod.snd h₂
  · exact congrArg Prod.snd h₃

/-- Each chosen zero circle phase gives its literal zero output coordinate. -/
theorem alphaFour_coordinate_eq_zero (p : AlphaFourSource) (i : Fin 3)
    (hi : p.2 i = 0) : alphaFour p i.succ = 0 := by
  fin_cases i
  · change (alphaPlane (p.1, p.2 0)).2 = 0
    change p.2 0 = 0 at hi
    rw [hi, alphaPlane_zero]
  · change (alphaPlane ((alphaFourInput₂ p).1, p.2 1)).2 = 0
    change p.2 1 = 0 at hi
    rw [hi, alphaPlane_zero]
  · change (alphaPlane ((alphaFourInput₃ p).1, p.2 2)).2 = 0
    change p.2 2 = 0 at hi
    rw [hi, alphaPlane_zero]

/-- The actual initial-coordinate flag image inclusion, without an unsupported
claim about the full inverse image of a coordinate plane. -/
theorem alphaFour_initialCoordinateFlag (q : Fin 4) (p : AlphaFourSource)
    (hzero : ∀ i : Fin 3, q.val ≤ i.val → p.2 i = 0) :
    ∀ j : Fin 4, q.val < j.val → alphaFour p j = 0 := by
  intro j hj
  fin_cases j
  · change q.val < 0 at hj
    omega
  · change q.val < 1 at hj
    exact alphaFour_coordinate_eq_zero p 0 (hzero 0 (by change q.val ≤ 0; omega))
  · change q.val < 2 at hj
    exact alphaFour_coordinate_eq_zero p 1 (hzero 1 (by change q.val ≤ 1; omega))
  · change q.val < 3 at hj
    exact alphaFour_coordinate_eq_zero p 2 (hzero 2 (by change q.val ≤ 2; omega))

/-- The concrete alpha is open by equal-dimensional manifold invariance of
domain, with native circle, finite-product and Euclidean charts. -/
theorem isOpenEmbedding_alphaFour : IsOpenEmbedding alphaFour := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₃ := Fin 3 → E₁
  let H := EuclideanSpace ℝ (Fin 4)
  let eCircle : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := eCircle.symm.chartedSpace
  let : ChartedSpace E₃ AlphaFourTorus :=
    inferInstanceAs <| ChartedSpace (ModelPi (fun _ : Fin 3 => E₁)) AlphaFourTorus
  let : ChartedSpace ℝ AlphaInterval := inferInstanceAs (ChartedSpace ℝ alphaInterval)
  let : ChartedSpace (ModelProd ℝ E₃) AlphaFourSource := inferInstance
  let eS : (ℝ × E₃) ≃L[ℝ] H :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [E₁, E₃, H, Module.finrank_pi_fintype])
  let eSmodel : ModelProd ℝ E₃ ≃ₜ H := eS.toHomeomorph
  let eT : AlphaFourSpace ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let : ChartedSpace H AlphaFourSource :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := AlphaFourSource) eSmodel
  let : ChartedSpace H AlphaFourSpace :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := AlphaFourSpace) eT.toHomeomorph
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨alphaFour.continuous, injective_alphaFour,
      DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
        (E := H) alphaFour.continuous injective_alphaFour⟩

end EdwardsKirbyPeriodization
