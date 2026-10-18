import TowerConsumer
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# A kinky immersion with exactly one transverse double point

The flat disk (`TowerConsumerInstances`) satisfies the double-point fields of `KinkyImmersion`
vacuously. Here the holomorphic disk `z ↦ (z², z³ − z/4)`, read in `ℝ⁴ = ℂ × ℂ`, is shown to be a
`KinkyImmersion Euclidean4` with the single double point `kinkMap (1/2) = kinkMap (−1/2)`: its
fibres are characterised exactly (`kinkPair_eq_iff`), its derivative `u ↦ (u·2z, u·(3z² − 1/4))` is
injective at every point, and the two tangent planes at the double point span `ℝ⁴`
(`kinkMap_transverse`). It is the holomorphic form of the example in Codex's review of
CL-005-STATEMENTS, and shows that the double-point, `noTriple` and transversality fields are jointly
satisfiable with the others, i.e. that `K0Statement` has kinky instances. Nothing about K0 itself
(the model neighbourhood) is proved.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.Consumers

open Set Topology Manifold
open scoped Manifold ContDiff

/-- Coordinate functionals of `(a, b) ↦ (re a, im a, re b, im b)`. -/
def pairCoords : Fin 4 → (ℂ × ℂ →L[ℝ] ℝ) :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)]

/-- The real-linear identification `ℂ × ℂ → ℝ⁴`. -/
def pairToE4 : ℂ × ℂ →L[ℝ] Euclidean4 :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm : (Fin 4 → ℝ) →L[ℝ] Euclidean4).comp
    (ContinuousLinearMap.pi pairCoords)

theorem pairToE4_injective : Function.Injective pairToE4 := by
  intro p q h
  have h' : (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm (ContinuousLinearMap.pi pairCoords p) =
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm (ContinuousLinearMap.pi pairCoords q) := h
  have h1 := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm.injective h'
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  have e2 := congrFun h1 2
  have e3 := congrFun h1 3
  simp [pairCoords] at e0 e1 e2 e3
  exact Prod.ext (Complex.ext e0 e1) (Complex.ext e2 e3)

theorem pairToE4_surjective : Function.Surjective pairToE4 := by
  intro y
  refine ⟨(⟨y 0, y 1⟩, ⟨y 2, y 3⟩), ?_⟩
  change (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℝ).symm
    (ContinuousLinearMap.pi pairCoords (⟨y 0, y 1⟩, ⟨y 2, y 3⟩)) = y
  rw [ContinuousLinearEquiv.symm_apply_eq]
  funext i
  fin_cases i <;> simp [pairCoords]

/-- The holomorphic kinky disk `z ↦ (z², z³ − z/4)`. -/
def kinkPair (z : ℂ) : ℂ × ℂ := (z ^ 2, z ^ 3 - z / 4)

/-- The kinky disk in `ℝ⁴`. -/
def kinkMap (z : ℂ) : Euclidean4 := pairToE4 (kinkPair z)

/-- Exact fibres: `kinkPair z = kinkPair w` iff `z = w`, or `w = −z` with `z² = 1/4`. -/
theorem kinkPair_eq_iff (z w : ℂ) : kinkPair z = kinkPair w ↔ z = w ∨ (w = -z ∧ z ^ 2 = 1 / 4) := by
  constructor
  · intro h
    have h1 : z ^ 2 = w ^ 2 := congrArg Prod.fst h
    have h2 : z ^ 3 - z / 4 = w ^ 3 - w / 4 := congrArg Prod.snd h
    rcases mul_eq_zero.1 (show (z - w) * (z + w) = 0 by linear_combination h1) with hzw | hzw
    · exact Or.inl (sub_eq_zero.1 hzw)
    · have hw : w = -z := by linear_combination hzw
      subst hw
      have h3 : z * (4 * z ^ 2 - 1) = 0 := by linear_combination 2 * h2
      rcases mul_eq_zero.1 h3 with hz | hz
      · exact Or.inl (by rw [hz, neg_zero])
      · exact Or.inr ⟨rfl, by linear_combination hz / 4⟩
  · rintro (rfl | ⟨rfl, hz⟩)
    · rfl
    · simp only [kinkPair, Prod.mk.injEq]
      exact ⟨by ring, by linear_combination (2 * z) * hz⟩

theorem kinkMap_eq_iff (z w : ℂ) : kinkMap z = kinkMap w ↔ z = w ∨ (w = -z ∧ z ^ 2 = 1 / 4) := by
  rw [← kinkPair_eq_iff]
  exact ⟨fun h => pairToE4_injective h, fun h => congrArg pairToE4 h⟩

/-- The (real) derivative of `kinkPair`: `u ↦ (u · 2z, u · (3z² − 1/4))`. -/
def kinkPair' (z : ℂ) : ℂ →L[ℝ] ℂ × ℂ :=
  ((ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).prod
    (ContinuousLinearMap.toSpanSingleton ℂ (3 * z ^ 2 - 1 / 4))).restrictScalars ℝ

theorem kinkPair'_apply (z u : ℂ) : kinkPair' z u = (u * (2 * z), u * (3 * z ^ 2 - 1 / 4)) := by
  simp [kinkPair', ContinuousLinearMap.toSpanSingleton_apply]

theorem hasFDerivAt_kinkPair (z : ℂ) : HasFDerivAt kinkPair (kinkPair' z) z := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun z : ℂ => z ^ 3 - z / 4) (3 * z ^ 2 - 1 / 4) z := by
    have h3 : HasDerivAt (fun z : ℂ => z ^ 3) (3 * z ^ 2) z := by simpa using hasDerivAt_pow 3 z
    have h4 : HasDerivAt (fun z : ℂ => z / 4) (1 / 4) z := by
      simpa using (hasDerivAt_id z).div_const (4 : ℂ)
    exact h3.sub h4
  exact ((hasDerivAt_iff_hasFDerivAt.1 h1).prodMk (hasDerivAt_iff_hasFDerivAt.1 h2)).restrictScalars ℝ

theorem kinkPair_contDiff : ContDiff ℝ ∞ kinkPair :=
  (((contDiff_id (𝕜 := ℂ)).pow 2).prodMk (((contDiff_id (𝕜 := ℂ)).pow 3).sub
    ((contDiff_id (𝕜 := ℂ)).div_const 4))).restrict_scalars ℝ

/-- The derivative of the kinky disk in `ℝ⁴`. -/
def kinkMap' (z : ℂ) : ℂ →L[ℝ] Euclidean4 := pairToE4.comp (kinkPair' z)

theorem hasFDerivAt_kinkMap (z : ℂ) : HasFDerivAt kinkMap (kinkMap' z) z :=
  pairToE4.hasFDerivAt.comp z (hasFDerivAt_kinkPair z)

theorem kinkMap_contDiff : ContDiff ℝ ∞ kinkMap := pairToE4.contDiff.comp kinkPair_contDiff

/-- The derivative is injective at every point: `2z = 0` and `3z² − 1/4 = 0` are incompatible. -/
theorem kinkMap'_injective (z : ℂ) : Function.Injective (kinkMap' z) := by
  intro u v h
  have h' : kinkPair' z u = kinkPair' z v := pairToE4_injective h
  rw [kinkPair'_apply, kinkPair'_apply, Prod.mk.injEq] at h'
  by_contra huv
  have hd : u - v ≠ 0 := sub_ne_zero.2 huv
  have hz : 2 * z = 0 :=
    (mul_eq_zero.1 (show (u - v) * (2 * z) = 0 by linear_combination h'.1)).resolve_left hd
  have hz2 : 3 * z ^ 2 - 1 / 4 = 0 :=
    (mul_eq_zero.1 (show (u - v) * (3 * z ^ 2 - 1 / 4) = 0 by linear_combination h'.2)).resolve_left hd
  have hz0 : z = 0 := by linear_combination hz / 2
  rw [hz0] at hz2
  norm_num at hz2

/-- Transversality at the double point: the tangent planes at `1/2` and `−1/2` span `ℝ⁴`. -/
theorem kinkMap_transverse_pos :
    Function.Surjective ((kinkMap' (1 / 2)).coprod (kinkMap' (-1 / 2))) := by
  intro y
  obtain ⟨⟨a, b⟩, rfl⟩ := pairToE4_surjective y
  refine ⟨(a / 2 + b, b - a / 2), ?_⟩
  change pairToE4 (kinkPair' (1 / 2) (a / 2 + b)) + pairToE4 (kinkPair' (-1 / 2) (b - a / 2)) =
    pairToE4 (a, b)
  rw [← map_add, kinkPair'_apply, kinkPair'_apply]
  congr 1
  ext <;> simp <;> ring

theorem kinkMap_transverse_neg :
    Function.Surjective ((kinkMap' (-1 / 2)).coprod (kinkMap' (1 / 2))) := by
  intro y
  obtain ⟨⟨a, b⟩, rfl⟩ := pairToE4_surjective y
  refine ⟨(b - a / 2, a / 2 + b), ?_⟩
  change pairToE4 (kinkPair' (-1 / 2) (b - a / 2)) + pairToE4 (kinkPair' (1 / 2) (a / 2 + b)) =
    pairToE4 (a, b)
  rw [← map_add, kinkPair'_apply, kinkPair'_apply]
  congr 1
  ext <;> simp <;> ring

theorem norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

theorem norm_neg_half : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
  rw [neg_div, norm_neg, norm_half]

theorem norm_quarter : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by norm_num)]

/-- The double points of the kinky disk are exactly the two ordered pairs `(1/2, −1/2)`, `(−1/2, 1/2)`. -/
theorem mem_doublePoints_kinkMap_iff (p : ℂ × ℂ) :
    p ∈ doublePoints Euclidean4 kinkMap ↔ p = (1 / 2, -1 / 2) ∨ p = (-1 / 2, 1 / 2) := by
  constructor
  · rintro ⟨-, -, hne, heq⟩
    rcases (kinkMap_eq_iff p.1 p.2).1 heq with h | ⟨h2, hz⟩
    · exact absurd h hne
    · rcases mul_eq_zero.1 (show (p.1 - 1 / 2) * (p.1 + 1 / 2) = 0 by linear_combination hz) with h1 | h1
      · left
        have hp1 : p.1 = 1 / 2 := sub_eq_zero.1 h1
        exact Prod.ext hp1 (by rw [h2, hp1]; ring)
      · right
        have hp1 : p.1 = -1 / 2 := by linear_combination h1
        exact Prod.ext hp1 (by rw [h2, hp1]; ring)
  · have hmem : ∀ z : ℂ, ‖z‖ = 1 / 2 → z ∈ Metric.closedBall (0 : ℂ) 1 := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, hz]; norm_num
    have hne : (1 / 2 : ℂ) ≠ -1 / 2 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rintro (rfl | rfl)
    · exact ⟨hmem _ norm_half, hmem _ norm_neg_half, hne,
        (kinkMap_eq_iff _ _).2 (Or.inr ⟨by ring, by norm_num⟩)⟩
    · exact ⟨hmem _ norm_neg_half, hmem _ norm_half, hne.symm,
        (kinkMap_eq_iff _ _).2 (Or.inr ⟨by ring, by norm_num⟩)⟩

/-- The kinky disk `z ↦ (z², z³ − z/4)` is a `KinkyImmersion` of `ℝ⁴` with one transverse double point. -/
def kinkyImmersion : KinkyImmersion Euclidean4 where
  f := kinkMap
  smooth := contMDiff_iff_contDiff.2 kinkMap_contDiff
  immersionAt := fun z _ =>
    DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_hasFDerivAt (n := ∞)
      (by simp) isOpen_univ (mem_univ z) kinkMap_contDiff.contDiffOn (hasFDerivAt_kinkMap z)
      (kinkMap'_injective z)
  injOn_sphere := by
    intro z hz w _ h
    rcases (kinkMap_eq_iff z w).1 h with h | ⟨_, hz2⟩
    · exact h
    · exfalso
      have hn : ‖z‖ ^ 2 = 1 / 4 := by
        have := congrArg norm hz2
        rwa [norm_pow, norm_quarter] at this
      rw [mem_sphere_zero_iff_norm.1 hz] at hn
      norm_num at hn
  doublePoints_finite := by
    refine Set.Finite.subset ((Set.finite_singleton ((-1 / 2 : ℂ), (1 / 2 : ℂ))).insert (1 / 2, -1 / 2)) ?_
    intro p hp
    rcases (mem_doublePoints_kinkMap_iff p).1 hp with h | h
    · exact Set.mem_insert_iff.2 (Or.inl h)
    · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 h))
  doublePoints_interior := by
    intro p hp
    rcases (mem_doublePoints_kinkMap_iff p).1 hp with rfl | rfl
    · show (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right, norm_half]; norm_num
    · show (-1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1
      rw [Metric.mem_ball, dist_zero_right, norm_neg_half]; norm_num
  noTriple := by
    intro x _ y _ z _ hxy hxz
    rcases (kinkMap_eq_iff x y).1 hxy with h | ⟨hy, -⟩
    · exact Or.inl h
    rcases (kinkMap_eq_iff x z).1 hxz with h | ⟨hz, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hy.trans hz.symm))
  transverse := by
    intro p hp
    -- rewrite the derivatives while the point is still abstract (concrete points in the tangent-space
    -- types would make `coprod` elaboration unify complex-number arithmetic)
    rw [(hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_kinkMap p.1)).mfderiv,
      (hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_kinkMap p.2)).mfderiv]
    rcases (mem_doublePoints_kinkMap_iff p).1 hp with h | h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rw [h1, h2]
      exact kinkMap_transverse_pos
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rw [h1, h2]
      exact kinkMap_transverse_neg

/-- The kinky disk has a double point: the double-point fields of `KinkyImmersion` are not vacuous. -/
theorem doublePoints_kinkyImmersion_nonempty : (doublePoints Euclidean4 kinkyImmersion.f).Nonempty :=
  ⟨(1 / 2, -1 / 2), (mem_doublePoints_kinkMap_iff _).2 (Or.inl rfl)⟩

end Poincare4D.Consumers

end
