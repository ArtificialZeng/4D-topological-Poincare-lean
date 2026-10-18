import RelativeConnectedFinger

/-! A genuine marked auxiliary disk for the one-sided Casson move.
Its entire lower edge is the stationary negative source arc. The incoming
positive-sheet intersection runs to that prescribed edge, rather than
leaving an unrelated disk boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.MarkedAuxiliaryDisk

open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)

def b : ℝ := 1 / 256
theorem b_pos : 0 < b := by norm_num [b]
theorem b_sq : b ^ 2 = a / 4 := by norm_num [b, a]

abbrev Disk := Icc (-b / 16) (b / 16) × Icc (0 : ℝ) (3 * a)

def raw (u q : ℝ) : Ambient :=
  (⟨1, b + u⟩, ⟨u * q, -((b + u) ^ 2 + a) + q⟩)

def diskMap : C(Disk, Ambient) where
  toFun p := raw p.1 p.2
  continuous_toFun := by
    have h₁ : Continuous (fun p : Disk => ((1 : ℝ), b + p.1.val)) := by fun_prop
    have h₂ : Continuous (fun p : Disk =>
        (p.1.val * p.2.val, -((b + p.1.val) ^ 2 + a) + p.2.val)) := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.comp h₁).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp h₂)

theorem injective_diskMap : Function.Injective diskMap := by
  intro p v he
  have hu := congrArg (fun z : Ambient => z.1.im) he
  have hq := congrArg (fun z : Ambient => z.2.im) he
  change b + p.1.val = b + v.1.val at hu
  have heu : p.1 = v.1 := Subtype.ext (add_left_cancel hu)
  change -((b + p.1.val) ^ 2 + a) + p.2.val =
    -((b + v.1.val) ^ 2 + a) + v.2.val at hq
  rw [heu] at hq
  exact Prod.ext heu (Subtype.ext (add_left_cancel hq))

theorem isClosedEmbedding_diskMap : IsClosedEmbedding diskMap :=
  diskMap.continuous.isClosedEmbedding injective_diskMap

def lowerPoint (u : Icc (-b / 16) (b / 16)) : Disk :=
  (u, ⟨0, le_rfl, by linarith [a_pos]⟩)

/-- Every parameter of the marked lower edge lies on the stationary
negative sheet of the original immersion. -/
theorem lower_edge (u : Icc (-b / 16) (b / 16)) :
    diskMap (lowerPoint u) =
      ConnectedFinger.map (-a) (ConnectedFinger.negativeSource (b + u)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [diskMap, lowerPoint, raw, ConnectedFinger.map, ConnectedFinger.negativeSource,
      -Complex.ofReal_pow]

def arcPoint (t : unitInterval) : Disk :=
  (⟨0, by constructor <;> linarith [b_pos]⟩,
    ⟨(1 - (t : ℝ)) * (5 * a / 2), by
      constructor
      · exact mul_nonneg (sub_nonneg.mpr t.property.2) (by linarith [a_pos])
      · nlinarith [t.property.1, t.property.2, a_pos]⟩)

def exitArc : Path (arcPoint 0) (arcPoint 1) where
  toFun := arcPoint
  continuous_toFun := by
    unfold arcPoint
    fun_prop
  source' := rfl
  target' := rfl

theorem injective_exitArc : Function.Injective exitArc := by
  intro t s he
  have hh := congrArg (fun p : Disk => (p.2 : ℝ)) he
  change (1 - (t : ℝ)) * (5 * a / 2) = (1 - (s : ℝ)) * (5 * a / 2) at hh
  apply Subtype.ext
  nlinarith [a_pos]

theorem exitArc_end : exitArc 1 = lowerPoint ⟨0, by constructor <;> linarith [b_pos]⟩ := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp [exitArc, arcPoint, lowerPoint]

theorem exitArc_interior {t : unitInterval} (ht : (t : ℝ) < 1) :
    -b / 16 < ((exitArc t).1 : ℝ) ∧ ((exitArc t).1 : ℝ) < b / 16 ∧
      0 < ((exitArc t).2 : ℝ) ∧ ((exitArc t).2 : ℝ) < 3 * a := by
  change -b / 16 < 0 ∧ 0 < b / 16 ∧
    0 < (1 - (t : ℝ)) * (5 * a / 2) ∧ (1 - (t : ℝ)) * (5 * a / 2) < 3 * a
  refine ⟨by linarith [b_pos], by linarith [b_pos],
    mul_pos (sub_pos.mpr ht) (by linarith [a_pos]), ?_⟩
  nlinarith [t.property.1, a_pos]

theorem height_in_plateau (u : Icc (-b / 16) (b / 16)) : |b + (u : ℝ)| ≤ 1 / 64 := by
  have hu := u.property
  norm_num [b] at hu ⊢
  exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

end Poincare4D.CoreReembedding.MarkedAuxiliaryDisk
