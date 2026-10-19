import WhiteheadDiskNullity

/-!
# The product-radial `X_k` of the prototype and its boxes

Freedman 1982, p. 402: `X_n` is the radial thickening of the `n`-th stage over the `(n−1)`-st Cantor complement:
`X_1 = X_1 × [0,1]`, `X_2 = X_2⁰ × [0, 1/3] ∪ X_2² × [2/3, 1]`, and so on. In the chosen rotated prototype the spatial
stage does not depend on the branch, so
`protoX k = {x | (x.1, x.2.2) ∈ rotStage k ∧ x.2.1 ∈ preCantorSet (k − 1)}`.

* `interior_protoX_inter_openGap`: `int(X_{|e|+1}) ∩ (open gap e) = diagonalBox e`. Hence `middleThirdBoxes` is
  literally Freedman's `𝔅 = ⋃_k int(X_k) ∩ (k-th middle thirds)` for the prototype (`middleThirdBoxes_eq`).
* `protoX_inter_closedGap`: `X_{|e|} ∩ (closed gap e) = upperBox e`. Hence `futureUpperBoxes v` is Freedman's
  `J_{|v|+1}` (`futureUpperBoxes_eq`).
* `iInter_protoX`: `⋂ X_k = whSet`, the set whose components are the slices (`91edf7e8`).

Not claimed: the product-radial `X_n` of an arbitrary signed/ramified design (branch-dependent `X^e_n`), `holes⁺`,
the Casson pair, DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real Topology

section ProtoX

open DS045CantorGapIntervals Poincare4D.BingShrinking.Whitehead.CantorExit

/-- Freedman's `X_k` for the prototype: the `k`-th rotated stage over the `(k−1)`-st Cantor complement. -/
def protoX (k : ℕ) : Set Ambient := {x | (x.1, x.2.2) ∈ rotStage k ∧ x.2.1 ∈ preCantorSet (k - 1)}

/-- The coordinate split `Ambient ≃ₜ (Angle × ℂ) × ℝ`. -/
def splitHomeo : Ambient ≃ₜ (Real.Angle × ℂ) × ℝ where
  toFun := splitAmbient
  invFun := fun q => (q.1.1, q.2, q.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_splitAmbient
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst))

theorem protoX_eq_preimage (k : ℕ) : protoX k = splitHomeo ⁻¹' (rotStage k ×ˢ preCantorSet (k - 1)) := rfl

theorem interior_protoX (k : ℕ) :
    interior (protoX k) = {x | (x.1, x.2.2) ∈ interior (rotStage k) ∧ x.2.1 ∈ interior (preCantorSet (k - 1))} := by
  rw [protoX_eq_preimage, ← splitHomeo.preimage_interior, interior_prod_eq]
  rfl

/-- The open interval spanned by a cell lies in the cell. -/
theorem Ioo_wordMap_subset_cell (w : List Bool) : Ioo (wordMap w 0) (wordMap w 1) ⊆ cell w := by
  intro z ⟨h0, h1⟩
  have hp : (0 : ℝ) < 3 ^ w.length := by positivity
  rw [wordMap_eq, add_zero, div_lt_iff₀ hp] at h0
  rw [wordMap_eq, lt_div_iff₀ hp] at h1
  refine ⟨z * 3 ^ w.length - wordShift w, ⟨by linarith, by linarith⟩, ?_⟩
  rw [wordMap_eq]
  field_simp
  ring

/-- **The open gap lies in the interior of the pre-Cantor set of its depth.** -/
theorem openGap_subset_interior_preCantorSet (e : List Bool) : openGap e ⊆ interior (preCantorSet e.length) := by
  refine interior_maximal ?_ isOpen_Ioo
  intro z hz
  apply cell_subset_preCantorSet
  apply Ioo_wordMap_subset_cell
  exact ⟨lt_trans (wordMap_strictMono e (by norm_num)) hz.1, lt_trans hz.2 (wordMap_strictMono e (by norm_num))⟩

/-- **The open middle-third boxes are Freedman's.** `int(X_{|e|+1}) ∩ (open gap e) = diagonalBox e`. -/
theorem interior_protoX_inter_openGap (e : List Bool) :
    interior (protoX (e.length + 1)) ∩ {x | x.2.1 ∈ openGap e} = diagonalBox e := by
  rw [interior_protoX]
  ext x
  constructor
  · rintro ⟨⟨hs, -⟩, hg⟩
    exact ⟨hs, hg⟩
  · rintro ⟨hs, hg⟩
    refine ⟨⟨hs, ?_⟩, hg⟩
    rw [Nat.add_sub_cancel]
    exact openGap_subset_interior_preCantorSet e hg

theorem middleThirdBoxes_eq :
    middleThirdBoxes = {x | ∃ e : List Bool, x ∈ interior (protoX (e.length + 1)) ∧ x.2.1 ∈ openGap e} := by
  ext x
  constructor
  · rintro ⟨e, he⟩
    rw [← interior_protoX_inter_openGap] at he
    exact ⟨e, he.1, he.2⟩
  · rintro ⟨e, h1, h2⟩
    exact ⟨e, (interior_protoX_inter_openGap e) ▸ ⟨h1, h2⟩⟩

theorem closedGap_subset_cell (e : List Bool) : closedGap e ⊆ cell e := by
  intro z hz
  apply Ioo_wordMap_subset_cell
  exact ⟨lt_of_lt_of_le (wordMap_strictMono e (by norm_num)) hz.1,
    lt_of_le_of_lt hz.2 (wordMap_strictMono e (by norm_num))⟩

/-- **The upper-diagonal boxes are Freedman's.** `X_{|e|} ∩ (closed gap e) = upperBox e`. -/
theorem protoX_inter_closedGap (e : List Bool) :
    protoX e.length ∩ {x | x.2.1 ∈ closedGap e} = upperBox e := by
  ext x
  constructor
  · rintro ⟨⟨hs, -⟩, hg⟩
    exact ⟨hs, hg⟩
  · rintro ⟨hs, hg⟩
    refine ⟨⟨hs, ?_⟩, hg⟩
    exact preCantorSet_antitone (Nat.sub_le _ 1) (cell_subset_preCantorSet e (closedGap_subset_cell e hg))

theorem futureUpperBoxes_eq (v : List Bool) :
    futureUpperBoxes v = {x | ∃ e : List Bool, v.length < e.length ∧ x ∈ protoX e.length ∧ x.2.1 ∈ closedGap e} := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    rw [← protoX_inter_closedGap] at hx
    exact ⟨e, he, hx.1, hx.2⟩
  · rintro ⟨e, he, h1, h2⟩
    exact ⟨e, he, (protoX_inter_closedGap e) ▸ ⟨h1, h2⟩⟩

/-- **`⋂ X_k = whSet`**: the spatial Whitehead continuum times the Cantor set. -/
theorem iInter_protoX : ⋂ k, protoX k = whSet := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h
    refine ⟨mem_iInter.2 fun n => (h n).1, mem_iInter.2 fun n => ?_⟩
    have := (h (n + 1)).2
    rwa [Nat.add_sub_cancel] at this
  · rintro ⟨hs, hc⟩ k
    exact ⟨mem_iInter.1 hs k, mem_iInter.1 hc (k - 1)⟩

end ProtoX

end Poincare4D.BingShrinking.Whitehead
