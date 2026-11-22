import I5CPi1DiskSubdiv

/-! The punctured retraction detects loops based outside the disk component. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5C.DiskAttachment

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] {M : Set Z} (A : DiskAttachment E Z M)

theorem pi1_null_off_component (x : M) (hj : ¬ Joined (x : Z) (A.f 0))
    (g : FundamentalGroup M x)
    (hg : (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M, Z)) x) g = 1) :
    g = 1 := by
  obtain ⟨H, hH0, hH1, hHfix⟩ := A.puncturedRetract
  let r : C(({A.f 0}ᶜ : Set Z), M) := ⟨fun z => ⟨(H (1, z)).val, hH1 z⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr_left : ∀ m : M, r ⟨m.val, fun h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ m.property⟩ = m := fun m =>
    Subtype.ext (congrArg (Subtype.val : ({A.f 0}ᶜ : Set Z) → Z) (hHfix 1 ⟨m.val, fun h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ m.property⟩ m.property))
  rcases g with ⟨g⟩
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have hhomZ : (p.map continuous_subtype_val).Homotopic (Path.refl x.val) :=
    Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom hg)
  obtain ⟨F⟩ := hhomZ
  have hF_miss : ∀ q : unitInterval × unitInterval, F q ≠ A.f 0 := fun q h0 => by
    apply hj
    refine ⟨{
      toFun := fun s => F (⟨s.val * q.1.val, mul_nonneg s.property.1 q.1.property.1,
          mul_le_one₀ s.property.2 q.1.property.1 q.1.property.2⟩,
        ⟨s.val * q.2.val, mul_nonneg s.property.1 q.2.property.1,
          mul_le_one₀ s.property.2 q.2.property.1 q.2.property.2⟩)
      continuous_toFun := F.continuous.comp
        (((continuous_subtype_val.mul continuous_const).subtype_mk _).prodMk
          ((continuous_subtype_val.mul continuous_const).subtype_mk _))
      source' := by
        have hz : F (0, 0) = x.val := (F.apply_zero 0).trans (congrArg Subtype.val p.source)
        simpa using hz
      target' := by simpa using h0 }⟩
  apply CategoryTheory.End.ext
  apply Path.Homotopic.Quotient.eq.mpr
  refine ⟨{
    toFun := fun q => r ⟨F q, hF_miss q⟩
    continuous_toFun := r.continuous.comp (F.continuous.subtype_mk hF_miss)
    map_zero_left := fun t => by
      have hz : F (0, t) = (p t).val := F.apply_zero t
      have hpm : (p t).val ≠ A.f 0 := fun h =>
        disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ (p t).property
      have : (⟨F (0, t), hF_miss (0, t)⟩ : ({A.f 0}ᶜ : Set Z)) = ⟨(p t).val, hpm⟩ := Subtype.ext hz
      change r ⟨F (0, t), hF_miss (0, t)⟩ = p t
      rw [this]; exact hr_left (p t)
    map_one_left := fun t => by
      have h1 : F (1, t) = x.val := F.apply_one t
      have hxm : x.val ≠ A.f 0 := fun h =>
        disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ x.property
      have : (⟨F (1, t), hF_miss (1, t)⟩ : ({A.f 0}ᶜ : Set Z)) = ⟨x.val, hxm⟩ := Subtype.ext h1
      change r ⟨F (1, t), hF_miss (1, t)⟩ = x
      rw [this]; exact hr_left x
    prop' := fun u t ht => by
      have hfix : F (u, t) = (p t).val := F.prop' u t ht
      have hpm : (p t).val ≠ A.f 0 := fun h =>
        disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ (p t).property
      have : (⟨F (u, t), hF_miss (u, t)⟩ : ({A.f 0}ᶜ : Set Z)) = ⟨(p t).val, hpm⟩ := Subtype.ext hfix
      change r ⟨F (u, t), hF_miss (u, t)⟩ = p t
      rw [this]; exact hr_left (p t) }⟩

end Poincare4D.H1.Handle.I5C.DiskAttachment
