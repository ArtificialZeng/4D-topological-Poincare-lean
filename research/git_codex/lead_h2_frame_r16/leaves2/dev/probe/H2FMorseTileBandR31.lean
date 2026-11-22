import H2FMorseTileRetimeR31

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.H2F

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def regularTileBaseR31 : Set (E×F) := {x | tileHeightR31 x = -1 ∧ tileProductR31 x ∈ Icc 1 2}
def regularTileBandR31 : Set (E×F) := {x | tileHeightR31 x ∈ Icc (-1) 1 ∧ tileProductR31 x ∈ Icc 1 2}

private theorem base_product_pos (x : regularTileBaseR31 (E := E) (F := F)) :
    0 < tileProductR31 x.val := zero_lt_one.trans_le x.property.2.1
private theorem band_product_pos (x : regularTileBandR31 (E := E) (F := F)) :
    0 < tileProductR31 x.val := zero_lt_one.trans_le x.property.2.1

private abbrev BandSource (E F : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
  Icc (-1 : ℝ) 1 × (regularTileBaseR31 : Set (E×F))

private def bandForward : C(BandSource E F,(regularTileBandR31 : Set (E×F))) := by
  let f (q : BandSource E F) := tileRetimeR31 q.1.val q.2.val
  have hf : Continuous f := tileRetime_continuousOn_R31.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) (fun q => base_product_pos q.2)
  have hm (q : BandSource E F) : f q ∈ (regularTileBandR31 : Set (E×F)) := by
    change tileHeightR31 (tileRetimeR31 q.1.val q.2.val) ∈ Icc (-1) 1 ∧
      tileProductR31 (tileRetimeR31 q.1.val q.2.val) ∈ Icc 1 2
    rw [tileRetime_height_R31 _ (base_product_pos q.2),tileRetime_product_R31 _ (base_product_pos q.2)]
    exact ⟨q.1.property,q.2.property.2⟩
  exact ⟨fun q => ⟨f q,hm q⟩,hf.subtype_mk hm⟩

private def bandBackward : C((regularTileBandR31 : Set (E×F)),BandSource E F) := by
  let f (x : (regularTileBandR31 : Set (E×F))) := tileRetimeR31 (-1) x.val
  have hf : Continuous f := tileRetime_continuousOn_R31.comp_continuous
    (continuous_const.prodMk continuous_subtype_val) (fun x => band_product_pos x)
  let h (x : (regularTileBandR31 : Set (E×F))) : ℝ := tileHeightR31 x.val
  have hh : Continuous h := by unfold h tileHeightR31; fun_prop
  have hm (x : (regularTileBandR31 : Set (E×F))) : f x ∈ (regularTileBaseR31 : Set (E×F)) := by
    change tileHeightR31 (tileRetimeR31 (-1) x.val) = -1 ∧ tileProductR31 (tileRetimeR31 (-1) x.val) ∈ Icc 1 2
    rw [tileRetime_height_R31 _ (band_product_pos x),tileRetime_product_R31 _ (band_product_pos x)]
    exact ⟨rfl,x.property.2⟩
  have ht (x : (regularTileBandR31 : Set (E×F))) : h x ∈ Icc (-1 : ℝ) 1 := x.property.1
  exact ⟨fun x => (⟨h x,ht x⟩,⟨f x,hm x⟩),(hh.subtype_mk ht).prodMk (hf.subtype_mk hm)⟩

/-- The entire closed regular sector is a literal product of the lower
sector and the height interval. Its inner radius meets the saddle tile
only at the specified foot. -/
def regularTileCollarR31 : BandSource E F ≃ₜ (regularTileBandR31 : Set (E×F)) where
  toFun := bandForward
  invFun := bandBackward
  left_inv q := by
    have h := base_product_pos q.2
    apply Prod.ext
    · exact Subtype.ext (tileRetime_height_R31 _ h)
    · apply Subtype.ext
      change tileRetimeR31 (-1) (tileRetimeR31 q.1.val q.2.val) = q.2.val
      rw [tileRetime_comp_R31 _ _ h]
      exact (congrArg (fun t => tileRetimeR31 t q.2.val) q.2.property.1.symm).trans
        (tileRetime_initial_R31 h)
  right_inv x := by
    apply Subtype.ext
    change tileRetimeR31 (tileHeightR31 x.val) (tileRetimeR31 (-1) x.val) = x.val
    rw [tileRetime_comp_R31 _ _ (band_product_pos x),tileRetime_initial_R31 (band_product_pos x)]
  continuous_toFun := bandForward.continuous
  continuous_invFun := bandBackward.continuous

theorem native_model_seam_exact_R31 (x : E×F) (hx : x ∈ (quadraticTileR31 : Set (E×F))) :
    (tileHeightR31 x ≤ -1 ∨ x ∈ (regularTileBandR31 : Set (E×F))) ↔
    tileHeightR31 x = -1 ∨ tileProductR31 x = 1 := by
  have hA : |tileHeightR31 x| ≤ 1 := (le_max_left _ _).trans hx
  have hP : tileProductR31 x ≤ 1 := (le_max_right _ _).trans hx
  constructor
  · rintro (h | h)
    · exact Or.inl (le_antisymm h (abs_le.mp hA).1)
    · exact Or.inr (le_antisymm hP h.2.1)
  · rintro (h | h)
    · exact Or.inl h.le
    · exact Or.inr ⟨abs_le.mp hA,h.symm.le,h.le.trans (by norm_num)⟩

end Poincare4D.H2F
