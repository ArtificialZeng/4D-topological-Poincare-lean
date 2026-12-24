import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.RadialFixedExterior
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Topology.Piecewise

noncomputable section

/-!
# Parametric identity extension from the closed four-dimensional handle slab

This is the explicit `h₄ → h₄'` identity extension in Edwards--Kirby, printed
p.69. The bounded slab homeomorphism family is an actual input; its production
by relative periodization is a separate obligation. All spaces carry their
native product/subspace topologies and sup metrics.
-/

noncomputable section
set_option autoImplicit false

open Set Topology

namespace HandleSlabIdentityExtension

abbrev E4 := Fin 4 → ℝ
abbrev R3 := Fin 3 → ℝ
abbrev Side := Icc (-1 : ℝ) 1
abbrev Slab := {x : E4 // |x 0| ≤ 1}

/-- The native `Fin.consLinearEquiv`, with its literal product sup-norm isometry. -/
def headTail : (ℝ × R3) ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := Fin.consLinearEquiv ℝ (fun _ : Fin 4 => ℝ)
  norm_map' z := by
    change ‖(Fin.cons z.1 z.2 : E4)‖ = ‖z‖
    rw [Prod.norm_def]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg
        ((norm_nonneg z.1).trans (le_max_left _ _))).mpr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact le_max_left _ _
      · exact (norm_le_pi_norm z.2 j).trans (le_max_right _ _)
    · apply max_le
      · exact norm_le_pi_norm ((Fin.cons z.1 z.2 : E4)) 0
      · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        intro j
        exact norm_le_pi_norm ((Fin.cons z.1 z.2 : E4)) j.succ

/-- Clamp the first coordinate, retaining all three tail coordinates. -/
def slabClamp (x : E4) : Slab :=
  ⟨headTail (max (-1) (min 1 (x 0)), fun j => x j.succ), by
    change |max (-1 : ℝ) (min 1 (x 0))| ≤ 1
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem continuous_slabClamp : Continuous slabClamp := by
  apply Continuous.subtype_mk
  exact headTail.continuous.comp
    ((continuous_const.max (continuous_const.min (continuous_apply 0))).prodMk
      (continuous_pi fun j => continuous_apply j.succ))

@[simp]
theorem slabClamp_val (x : Slab) : slabClamp x.1 = x := by
  apply Subtype.ext
  have hx := abs_le.mp x.2
  change Fin.cons (max (-1) (min 1 (x.1 0))) (Fin.tail x.1) = x.1
  rw [min_eq_right hx.2, max_eq_right hx.1]
  exact Fin.cons_self_tail x.1

private def extensionMap (h : Slab ≃ₜ Slab) (x : E4) : E4 := by
  classical
  exact if |x 0| ≤ 1 then (h (slabClamp x)).1 else x

private theorem extensionMap_apply_mem (h : Slab ≃ₜ Slab) (x : Slab) :
    extensionMap h x.1 = (h x).1 := by
  simp only [extensionMap, ite_eq_left x.2, slabClamp_val]

private theorem extensionMap_apply_notMem (h : Slab ≃ₜ Slab) {x : E4}
    (hx : ¬ |x 0| ≤ 1) : extensionMap h x = x := by
  simp only [extensionMap, ite_eq_right hx]

private theorem extensionMap_left_inv (h : Slab ≃ₜ Slab) :
    Function.LeftInverse (extensionMap h.symm) (extensionMap h) := by
  intro x
  by_cases hx : |x 0| ≤ 1
  · let y : Slab := ⟨x, hx⟩
    change extensionMap h.symm (extensionMap h y.1) = y.1
    rw [extensionMap_apply_mem, extensionMap_apply_mem, h.symm_apply_apply]
  · rw [extensionMap_apply_notMem h hx, extensionMap_apply_notMem h.symm hx]

/-- One closed-piece pasting proves joint continuity at both attaching faces,
with no compactness hypothesis on the parameter space. -/
private theorem continuous_extensionMap_family {P : Type*} [TopologicalSpace P]
    (h : P → Slab ≃ₜ Slab)
    (hh : Continuous (fun q : P × Slab => h q.1 q.2))
    (hfix : ∀ p x, |x.1 0| = 1 → h p x = x) :
    Continuous (fun q : P × E4 => extensionMap (h q.1) q.2) := by
  classical
  have hc : Continuous (fun q : P × E4 => (h q.1 (slabClamp q.2)).1) :=
    continuous_subtype_val.comp
      (hh.comp (continuous_fst.prodMk (continuous_slabClamp.comp continuous_snd)))
  apply hc.if_le continuous_snd ((continuous_apply 0).comp continuous_snd).abs
    continuous_const
  intro q hq
  let x : Slab := ⟨q.2, hq.le⟩
  have he : slabClamp q.2 = x := slabClamp_val x
  change (h q.1 (slabClamp q.2)).1 = q.2
  rw [he, hfix q.1 x hq]

/-- Actual extension by the identity, with the exact given slab map on the whole slab. -/
def identityExtension (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) : E4 ≃ₜ E4 where
  toFun := extensionMap h
  invFun := extensionMap h.symm
  left_inv := extensionMap_left_inv h
  right_inv := extensionMap_left_inv h.symm
  continuous_toFun := by
    have hc := continuous_extensionMap_family (P := Unit) (fun _ => h)
      (h.continuous.comp continuous_snd) (fun _ => hfix)
    exact hc.comp ((continuous_const : Continuous (fun _ : E4 => ())).prodMk continuous_id)
  continuous_invFun := by
    have hi : ∀ x : Slab, |x.1 0| = 1 → h.symm x = x := by
      intro x hx
      exact h.injective ((h.apply_symm_apply x).trans (hfix x hx).symm)
    have hc := continuous_extensionMap_family (P := Unit) (fun _ => h.symm)
      (h.symm.continuous.comp continuous_snd) (fun _ => hi)
    exact hc.comp ((continuous_const : Continuous (fun _ : E4 => ())).prodMk continuous_id)

@[simp]
theorem identityExtension_apply_mem (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) (x : Slab) :
    identityExtension h hfix x.1 = (h x).1 := extensionMap_apply_mem h x

@[simp]
theorem identityExtension_symm_apply_mem (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) (x : Slab) :
    (identityExtension h hfix).symm x.1 = (h.symm x).1 :=
  extensionMap_apply_mem h.symm x

theorem identityExtension_exterior (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) :
    EqOn (identityExtension h hfix) id {x | 1 ≤ |x 0|} ∧
      EqOn (identityExtension h hfix).symm id {x | 1 ≤ |x 0|} := by
  have hf : EqOn (identityExtension h hfix) id {x | 1 ≤ |x 0|} := by
    intro x hx
    by_cases hm : |x 0| ≤ 1
    · let y : Slab := ⟨x, hm⟩
      have he : |y.1 0| = 1 := le_antisymm hm hx
      change identityExtension h hfix y.1 = y.1
      rw [identityExtension_apply_mem, hfix y he]
    · exact extensionMap_apply_notMem h hm
  exact ⟨hf, (identityExtension h hfix).symm_eqOn_of_eqOn_id hf⟩

theorem identityExtension_bound (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) {C : ℝ}
    (hbound : ∀ x, ‖(h x).1 - x.1‖ ≤ C) (x : E4) :
    ‖identityExtension h hfix x - x‖ ≤ C ∧
      ‖(identityExtension h hfix).symm x - x‖ ≤ C := by
  have hC : 0 ≤ C := by
    let z : Slab := ⟨0, by simp⟩
    exact (norm_nonneg _).trans (hbound z)
  have forward (k : Slab ≃ₜ Slab) (hk : ∀ z, |z.1 0| = 1 → k z = z)
      (hb : ∀ z, ‖(k z).1 - z.1‖ ≤ C) (y : E4) :
      ‖identityExtension k hk y - y‖ ≤ C := by
    by_cases hy : |y 0| ≤ 1
    · exact (identityExtension_apply_mem k hk ⟨y, hy⟩) ▸ hb ⟨y, hy⟩
    · change ‖extensionMap k y - y‖ ≤ C
      rw [extensionMap_apply_notMem k hy, sub_self, norm_zero]
      exact hC
  have hbInv : ∀ z : Slab, ‖(h.symm z).1 - z.1‖ ≤ C := by
    intro z
    simpa only [h.apply_symm_apply, norm_sub_rev] using hbound (h.symm z)
  refine ⟨forward h hfix hbound x, ?_⟩
  by_cases hx : |x 0| ≤ 1
  · change ‖(identityExtension h hfix).symm (⟨x, hx⟩ : Slab).1 - x‖ ≤ C
    rw [identityExtension_symm_apply_mem]
    exact hbInv ⟨x, hx⟩
  · change ‖extensionMap h.symm x - x‖ ≤ C
    rw [extensionMap_apply_notMem h.symm hx, sub_self, norm_zero]
    exact hC

/-- The explicit extension preserves the identity parameter. -/
theorem identityExtension_eq_refl (h : Slab ≃ₜ Slab)
    (hfix : ∀ x, |x.1 0| = 1 → h x = x) (hh : h = Homeomorph.refl Slab) :
    identityExtension h hfix = Homeomorph.refl E4 := by
  apply Homeomorph.ext
  intro x
  by_cases hx : |x 0| ≤ 1
  · rw [identityExtension_apply_mem h hfix (⟨x, hx⟩ : Slab), hh]
    rfl
  · exact extensionMap_apply_notMem h hx

/-- Joint forward and inverse continuity for this same explicit extension family. -/
theorem continuous_identityExtension_family {P : Type*} [TopologicalSpace P]
    (h : P → Slab ≃ₜ Slab)
    (hh : Continuous (fun q : P × Slab => h q.1 q.2))
    (hhi : Continuous (fun q : P × Slab => (h q.1).symm q.2))
    (hfix : ∀ p x, |x.1 0| = 1 → h p x = x) :
    Continuous (fun q : P × E4 => identityExtension (h q.1) (hfix q.1) q.2) ∧
    Continuous (fun q : P × E4 => (identityExtension (h q.1) (hfix q.1)).symm q.2) := by
  refine ⟨continuous_extensionMap_family h hh hfix, ?_⟩
  apply continuous_extensionMap_family (fun p => (h p).symm) hhi
  intro p x hx
  exact (h p).injective (((h p).apply_symm_apply x).trans (hfix p x hx).symm)

/-- Native head/tail coordinate image of the actual `Side × R3` source. -/
def coordinateImage (z : Side × R3) : E4 := headTail (z.1.1, z.2)

/-- The coordinate image preserves the exact product sup distance. -/
theorem isometry_coordinateImage : Isometry coordinateImage := by
  intro z w
  exact headTail.isometry (z.1.1, z.2) (w.1.1, w.2)

/-- The genuine product/subspace homeomorphism to the closed coordinate slab. -/
def slabCoordinates : (Side × R3) ≃ₜ Slab where
  toFun z := ⟨coordinateImage z, by
    change |z.1.1| ≤ 1
    exact abs_le.mpr z.1.2⟩
  invFun x := (⟨x.1 0, abs_le.mp x.2⟩, fun j => x.1 j.succ)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv x := by
    apply Subtype.ext
    exact Fin.cons_self_tail x.1
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact headTail.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun :=
    (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_pi fun j => (continuous_apply j.succ).comp continuous_subtype_val)

/-- The actual page-69 producer for a bounded family on `Side × R3`. The given
family can mix all coordinates: only literal fixation of both attaching faces
is required. The same global bound transfers with no loss through the native
sup-norm coordinate identification and the actual identity extension. -/
theorem exists_sideSlab_identityExtension {P : Type*} [TopologicalSpace P]
    (h : P → (Side × R3) ≃ₜ (Side × R3))
    (hh : Continuous (fun q : P × (Side × R3) => h q.1 q.2))
    (hhi : Continuous (fun q : P × (Side × R3) => (h q.1).symm q.2))
    (hfix : ∀ p z, |z.1.1| = 1 → h p z = z) {C : ℝ}
    (hbound : ∀ p z, dist (h p z) z ≤ C) :
    ∃ H : P → E4 ≃ₜ E4,
      Continuous (fun q : P × E4 => H q.1 q.2) ∧
      Continuous (fun q : P × E4 => (H q.1).symm q.2) ∧
      (∀ p z, H p (coordinateImage z) = coordinateImage (h p z) ∧
        (H p).symm (coordinateImage z) = coordinateImage ((h p).symm z)) ∧
      (∀ p, EqOn (H p) id {x | 1 ≤ |x 0|} ∧
        EqOn (H p).symm id {x | 1 ≤ |x 0|}) ∧
      (∀ p x, ‖H p x - x‖ ≤ C ∧ ‖(H p).symm x - x‖ ≤ C) ∧
      (∀ p, h p = Homeomorph.refl (Side × R3) → H p = Homeomorph.refl E4) := by
  let e := slabCoordinates
  let k (p : P) : Slab ≃ₜ Slab := (e.symm.trans (h p)).trans e
  have hkc : Continuous (fun q : P × Slab => k q.1 q.2) :=
    e.continuous.comp (hh.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have hkic : Continuous (fun q : P × Slab => (k q.1).symm q.2) := by
    change Continuous (fun q : P × Slab => e ((h q.1).symm (e.symm q.2)))
    exact e.continuous.comp (hhi.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  have hkfix : ∀ (p : P) (x : Slab), |x.1 0| = 1 → k p x = x := by
    intro p x hx
    have hz : |(e.symm x).1.1| = 1 := hx
    change e (h p (e.symm x)) = x
    rw [hfix p (e.symm x) hz, e.apply_symm_apply]
  have hkbound : ∀ (p : P) (x : Slab), ‖(k p x).1 - x.1‖ ≤ C := by
    intro p x
    have hb := hbound p (e.symm x)
    rw [← isometry_coordinateImage.dist_eq (h p (e.symm x)) (e.symm x)] at hb
    change dist (e (h p (e.symm x))).1 (e (e.symm x)).1 ≤ C at hb
    change ‖(e (h p (e.symm x))).1 - x.1‖ ≤ C
    simpa only [e.apply_symm_apply, dist_eq_norm] using hb
  let H (p : P) : E4 ≃ₜ E4 := identityExtension (k p) (hkfix p)
  have hcont := continuous_identityExtension_family k hkc hkic hkfix
  refine ⟨H, hcont.1, hcont.2, ?_, ?_, ?_, ?_⟩
  · intro p z
    constructor
    · change identityExtension (k p) (hkfix p) (e z).1 = (e (h p z)).1
      rw [identityExtension_apply_mem]
      change (e (h p (e.symm (e z)))).1 = (e (h p z)).1
      rw [e.symm_apply_apply]
    · change (identityExtension (k p) (hkfix p)).symm (e z).1 =
        (e ((h p).symm z)).1
      rw [identityExtension_symm_apply_mem]
      change (e ((h p).symm (e.symm (e z)))).1 = (e ((h p).symm z)).1
      rw [e.symm_apply_apply]
  · intro p
    exact identityExtension_exterior (k p) (hkfix p)
  · intro p x
    exact identityExtension_bound (k p) (hkfix p) (hkbound p) x
  · intro p hp
    apply identityExtension_eq_refl (k p) (hkfix p)
    apply Homeomorph.ext
    intro x
    change e (h p (e.symm x)) = x
    rw [hp]
    exact e.apply_symm_apply x

end HandleSlabIdentityExtension
