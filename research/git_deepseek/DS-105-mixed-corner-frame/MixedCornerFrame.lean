import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
set_option autoImplicit false

open Function
namespace Poincare4D.MixedCornerFrame

/-- The actual Euclidean plane used by the DS103 consumer. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The fixed quarter-turn `(x₀,x₁) ↦ (-x₁,x₀)`. -/
def quarterTurn : E2 →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -a 1 else a 0)
      map_add' := by
        intro a b
        ext i
        fin_cases i <;> simp
        all_goals ring
      map_smul' := by
        intro c a
        ext i
        fin_cases i <;> simp }

@[simp] theorem quarterTurn_apply_zero (a : E2) : (quarterTurn a) 0 = -a 1 := by
  simp [quarterTurn]

@[simp] theorem quarterTurn_apply_one (a : E2) : (quarterTurn a) 1 = a 0 := by
  simp [quarterTurn]

/-- The coordinate map `(s,v) ↦ s • a + v • quarterTurn a`. -/
def frameMap (a : E2) : (ℝ × ℝ) →ₗ[ℝ] E2 where
  toFun p := p.1 • a + p.2 • quarterTurn a
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul,
      RingHom.id_apply]

/-- Explicit inverse coordinates in the frame `(a, quarterTurn a)`. -/
def frameInvMap (a : E2) : E2 →ₗ[ℝ] (ℝ × ℝ) where
  toFun x :=
    ( (x 0 * a 0 + x 1 * a 1) / (a 0 ^ 2 + a 1 ^ 2),
      (-a 1 * x 0 + a 0 * x 1) / (a 0 ^ 2 + a 1 ^ 2) )
  map_add' := by
    intro x y
    apply Prod.ext
    · simp only [Prod.fst_add, WithLp.ofLp_add, Pi.add_apply]
      rw [← add_div]
      congr 1
      ring
    · simp only [Prod.snd_add, WithLp.ofLp_add, Pi.add_apply]
      rw [← add_div]
      congr 1
      ring
  map_smul' := by
    intro c x
    apply Prod.ext
    · simp only [Prod.smul_fst, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      rw [← mul_div_assoc]
      congr 1
      ring_nf
    · simp only [Prod.smul_snd, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      rw [← mul_div_assoc]
      congr 1
      ring_nf

lemma sq_add_sq_ne_zero_of_ne_zero {a : E2} (ha : a ≠ 0) :
    a 0 ^ 2 + a 1 ^ 2 ≠ 0 := by
  intro h
  have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1)]
  apply ha
  ext i
  fin_cases i <;> simp [h0, h1]

lemma frameMap_frameInvMap (a : E2) (ha : a ≠ 0) (x : E2) :
    frameMap a (frameInvMap a x) = x := by
  have hD : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_ne_zero ha
  ext i
  fin_cases i
  · simp [frameMap, frameInvMap]
    field_simp [hD]
    ring
  · simp [frameMap, frameInvMap]
    field_simp [hD]
    ring

lemma frameInvMap_frameMap (a : E2) (ha : a ≠ 0) (p : ℝ × ℝ) :
    frameInvMap a (frameMap a p) = p := by
  have hD : a 0 ^ 2 + a 1 ^ 2 ≠ 0 := sq_add_sq_ne_zero_of_ne_zero ha
  apply Prod.ext
  · simp [frameInvMap, frameMap]
    field_simp [hD]
    ring
  · simp [frameInvMap, frameMap]
    field_simp [hD]
    ring

/-- The displayed mixed forward map, with the exact coordinate permutation. -/
def mixedFrameMap (a b : E2) : ((ℝ × ℝ) × (ℝ × ℝ)) →ₗ[ℝ] (E2 × E2) where
  toFun p :=
    (p.1.2 • b + p.2.1 • quarterTurn b,
      p.1.1 • a + p.2.2 • quarterTurn a)
  map_add' := by
    intro p q
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, add_smul]
      abel
  map_smul' := by
    intro c p
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul,
        RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul,
        RingHom.id_apply]

/-- The explicit inverse of `mixedFrameMap`. -/
def mixedFrameInvMap (a b : E2) :
    (E2 × E2) →ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun q :=
    ( ((frameInvMap a q.2).1, (frameInvMap b q.1).1),
      ((frameInvMap b q.1).2, (frameInvMap a q.2).2) )
  map_add' := by
    intro x y
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> simp [map_add]
    · apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> simp [map_add]
  map_smul' := by
    intro c x
    apply Prod.ext
    · apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> simp [map_smul]
    · apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> simp [map_smul]

lemma mixedFrameMap_mixedFrameInvMap (a b : E2) (ha : a ≠ 0) (hb : b ≠ 0)
    (q : E2 × E2) :
    mixedFrameMap a b (mixedFrameInvMap a b q) = q := by
  have hb' : (mixedFrameMap a b (mixedFrameInvMap a b q)).1 = q.1 := by
    change frameMap b (frameInvMap b q.1) = q.1
    exact frameMap_frameInvMap b hb q.1
  have ha' : (mixedFrameMap a b (mixedFrameInvMap a b q)).2 = q.2 := by
    change frameMap a (frameInvMap a q.2) = q.2
    exact frameMap_frameInvMap a ha q.2
  exact Prod.ext hb' ha'

lemma mixedFrameInvMap_mixedFrameMap (a b : E2) (ha : a ≠ 0) (hb : b ≠ 0)
    (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    mixedFrameInvMap a b (mixedFrameMap a b p) = p := by
  have hb' : frameInvMap b ((mixedFrameMap a b p).1) = (p.1.2, p.2.1) := by
    change frameInvMap b (frameMap b (p.1.2, p.2.1)) = (p.1.2, p.2.1)
    exact frameInvMap_frameMap b hb (p.1.2, p.2.1)
  have ha' : frameInvMap a ((mixedFrameMap a b p).2) = (p.1.1, p.2.2) := by
    change frameInvMap a (frameMap a (p.1.1, p.2.2)) = (p.1.1, p.2.2)
    exact frameInvMap_frameMap a ha (p.1.1, p.2.2)
  change (((frameInvMap a ((mixedFrameMap a b p).2)).1,
      (frameInvMap b ((mixedFrameMap a b p).1)).1),
    ((frameInvMap b ((mixedFrameMap a b p).1)).2,
      (frameInvMap a ((mixedFrameMap a b p).2)).2)) = p
  rw [hb', ha']

/-- The actual mixed frame continuous linear equivalence. -/
def mixedFrameEquiv (a b : E2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] (E2 × E2) :=
  (LinearEquiv.ofLinearMap (mixedFrameMap a b) (mixedFrameInvMap a b)
    (by
      apply LinearMap.ext
      intro q
      exact mixedFrameMap_mixedFrameInvMap a b ha hb q)
    (by
      apply LinearMap.ext
      intro p
      exact mixedFrameInvMap_mixedFrameMap a b ha hb p)).toContinuousLinearEquiv

theorem exists_mixed_frame_equiv (a b : E2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ L : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] (E2 × E2),
      ∀ s t u v : ℝ,
        L ((s, t), (u, v)) =
          (t • b + u • quarterTurn b,
            s • a + v • quarterTurn a) := by
  refine ⟨mixedFrameEquiv a b ha hb, ?_⟩
  intro s t u v
  change mixedFrameMap a b ((s, t), (u, v)) =
    (t • b + u • quarterTurn b, s • a + v • quarterTurn a)
  rfl

end Poincare4D.MixedCornerFrame
