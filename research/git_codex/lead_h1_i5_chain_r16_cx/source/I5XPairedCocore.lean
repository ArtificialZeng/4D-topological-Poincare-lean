import I5CPi1Sphere

/-!
Port of the paired I5CPi1Cocore draft for the canonical I5 chain.

# §10 H1 Improvement 5 — `π₁`-isomorphism for attaching a disk along a simply connected sphere

Proves `DiskAttachment.pi1_bijective`: when `SimplyConnectedSpace (sphere (0 : E) 1)`, the
inclusion `M ↪ Z` induces a bijection on `FundamentalGroup` at every basepoint `x : M`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped ContinuousMap
namespace Poincare4D.H1.Handle.I5C
open DifferentialGeometry.Topology
namespace DiskAttachment

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace Z] [T2Space Z] {M : Set Z} (A : DiskAttachment E Z M)

include A in
theorem pi1_bijective [SimplyConnectedSpace (sphere (0 : E) 1)] (x : M) :
    Bijective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(M, Z)) x) := by
  refine ⟨?_, A.pi1_surjective x⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨H, hH0, hH1, hHfix⟩ := A.puncturedRetract
  let r : C(({A.f 0}ᶜ : Set Z), M) := ⟨fun z => ⟨(H (1, z)).val, hH1 z⟩,
    (continuous_subtype_val.comp (H.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hr_left : ∀ m : M, r ⟨m.val, fun h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ m.property⟩ = m := fun m =>
    Subtype.ext (congrArg (Subtype.val : ({A.f 0}ᶜ : Set Z) → Z) (hHfix 1 ⟨m.val, fun h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ m.property⟩ m.property))
  by_cases hj : Joined (x : Z) (A.f 0)
  · let C : Set Z := pathComponent (A.f 0)
    have hxC : (x : Z) ∈ C := hj.symm
    let U₁' : Set C := Subtype.val ⁻¹' ({A.f 0}ᶜ : Set Z)
    let U₂' : Set C := Subtype.val ⁻¹' (A.f '' ball (0 : E) 1)
    have hU₁' : IsOpen U₁' := isOpen_compl_singleton.preimage continuous_subtype_val
    have hU₂' : IsOpen U₂' := A.isOpen_interior.preimage continuous_subtype_val
    have hcov' : U₁' ∪ U₂' = univ := by
      ext z; simp only [mem_union, mem_preimage, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true, U₁', U₂']
      by_cases h : z.val = A.f 0
      · exact Or.inr (h.symm ▸ ⟨0, mem_ball_self zero_lt_one, rfl⟩)
      · exact Or.inl h
    have hball_C : ∀ v ∈ ball (0 : E) 1, A.f v ∈ C := fun v hv => by
      have hseg : Joined (0 : E) v := ((convex_ball (0 : E) 1).isPathConnected
        ⟨0, mem_ball_self zero_lt_one⟩).joinedIn 0 (mem_ball_self zero_lt_one) v hv |>.joined
      exact hseg.map A.hf
    let eU₂ : ball (0 : E) 1 ≃ₜ U₂' :=
      { toFun := fun v => ⟨⟨A.f v.val, hball_C v.val v.property⟩, ⟨v.val, v.property, rfl⟩⟩
        invFun := fun z => ⟨(A.closedBallHomeo.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).val,
          by obtain ⟨v, hv, hvz⟩ := z.property
             have heq : (A.closedBallHomeo.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property⟩).val = v :=
               A.hinj (A.closedBallHomeo.symm _).property (ball_subset_closedBall hv)
                 ((A.closedBallHomeo_symm_apply _).trans hvz.symm)
             rwa [heq]⟩
        left_inv := fun v => Subtype.ext (A.hinj (A.closedBallHomeo.symm _).property (ball_subset_closedBall v.property)
          (A.closedBallHomeo_symm_apply _))
        right_inv := fun z => Subtype.ext (Subtype.ext (A.closedBallHomeo_symm_apply _))
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (A.hf.comp continuous_subtype_val))
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.comp (A.closedBallHomeo.symm.continuous.comp
          (((continuous_subtype_val : Continuous (Subtype.val : C → Z)).comp
            (continuous_subtype_val : Continuous (Subtype.val : U₂' → C))).subtype_mk
            (fun (z : U₂') => image_mono ball_subset_closedBall z.property))) }
    let : ContractibleSpace (ball (0 : E) 1) :=
      (convex_ball (0 : E) 1).contractibleSpace ⟨0, mem_ball_self zero_lt_one⟩
    let : SimplyConnectedSpace (ball (0 : E) 1) := SimplyConnectedSpace.ofContractible _
    let : SimplyConnectedSpace U₂' := eU₂.symm.toHomotopyEquiv.simplyConnectedSpace
    let eInter : (ball (0 : E) 1 \ {0} : Set E) ≃ₜ ↥(U₁' ∩ U₂') :=
      { toFun := fun v => ⟨⟨A.f v.val, hball_C v.val v.property.1⟩,
          ⟨fun h0 => v.property.2 (A.hinj (ball_subset_closedBall v.property.1) (mem_closedBall_self zero_le_one) h0),
            ⟨v.val, v.property.1, rfl⟩⟩⟩
        invFun := fun z => ⟨(A.closedBallHomeo.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property.2⟩).val,
          by obtain ⟨v, hv, hvz⟩ := z.property.2
             have heq : (A.closedBallHomeo.symm ⟨z.val.val, image_mono ball_subset_closedBall z.property.2⟩).val = v :=
               A.hinj (A.closedBallHomeo.symm _).property (ball_subset_closedBall hv)
                 ((A.closedBallHomeo_symm_apply _).trans hvz.symm)
             rw [heq]; exact ⟨hv, fun h0 => z.property.1 (by rw [← hvz, mem_singleton_iff.mp h0]; exact mem_singleton _)⟩⟩
        left_inv := fun v => Subtype.ext (A.hinj (A.closedBallHomeo.symm _).property
          (ball_subset_closedBall v.property.1) (A.closedBallHomeo_symm_apply _))
        right_inv := fun z => Subtype.ext (Subtype.ext (A.closedBallHomeo_symm_apply _))
        continuous_toFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr (A.hf.comp continuous_subtype_val))
        continuous_invFun := by
          apply Continuous.subtype_mk
          exact continuous_subtype_val.comp (A.closedBallHomeo.symm.continuous.comp
          (((continuous_subtype_val : Continuous (Subtype.val : C → Z)).comp
            (continuous_subtype_val : Continuous (Subtype.val : ↥(U₁' ∩ U₂') → C))).subtype_mk
            (fun (z : ↥(U₁' ∩ U₂')) => image_mono ball_subset_closedBall z.property.2))) }
    obtain ⟨heq_sp⟩ := puncturedBall_homotopyEquiv_sphere E
    let : SimplyConnectedSpace (↑(U₁' ∩ U₂')) :=
      (eInter.symm.toHomotopyEquiv.trans heq_sp).simplyConnectedSpace
    let c₀_sub : ↑(U₁' ∩ U₂') := Classical.choice inferInstance
    let c₀ : C := c₀_sub.val
    have hc₀ : c₀ ∈ U₁' ∩ U₂' := c₀_sub.property
    let : PathConnectedSpace U₁' := by
      refine ⟨⟨⟨c₀, hc₀.1⟩⟩, fun a b => ?_⟩
      obtain ⟨γ⟩ := a.val.property.symm.trans b.val.property
      obtain ⟨σ, hσ, _⟩ := A.path_homotopic_off_center a.property b.property γ
      refine ⟨{
        toFun := fun t => ⟨⟨σ t, a.val.property.trans ⟨{
          toFun := fun s => σ ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
            (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩
          continuous_toFun := σ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by simp [σ.source]
          target' := by simp }⟩⟩, hσ t⟩
        continuous_toFun := (σ.continuous.subtype_mk _).subtype_mk _
        source' := Subtype.ext (Subtype.ext σ.source)
        target' := Subtype.ext (Subtype.ext σ.target) }⟩
    have hinj_vk := vanKampen_left_injective U₁' U₂' hU₁' hU₂' hcov' c₀ hc₀
    have hxU₁' : (⟨x.val, hxC⟩ : C) ∈ U₁' := fun h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ x.property
    let xU₁' : U₁' := ⟨⟨x.val, hxC⟩, hxU₁'⟩
    let i_U₁C : C(U₁', C) := ⟨Subtype.val, continuous_subtype_val⟩
    rcases g with ⟨g⟩
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    have hp_C : ∀ t, (p t).val ∈ C := fun t => hxC.trans ⟨{
      toFun := fun s => (p ⟨s.val * t.val, mul_nonneg s.property.1 t.property.1,
        (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩).val
      continuous_toFun := continuous_subtype_val.comp (p.continuous.comp
        ((continuous_subtype_val.mul continuous_const).subtype_mk _))
      source' := by simpa using congrArg (Subtype.val : M → Z) p.source
      target' := by simp }⟩
    have hp_U₁' : ∀ t, (⟨(p t).val, hp_C t⟩ : C) ∈ U₁' := fun t h =>
      disjoint_left.mp A.hdisj ⟨0, mem_ball_self zero_lt_one, h.symm⟩ (p t).property
    let pU₁' : Path xU₁' xU₁' :=
      { toFun := fun t => ⟨⟨(p t).val, hp_C t⟩, hp_U₁' t⟩
        continuous_toFun := ((continuous_subtype_val.comp p.continuous).subtype_mk _).subtype_mk _
        source' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : M → Z) p.source))
        target' := Subtype.ext (Subtype.ext (congrArg (Subtype.val : M → Z) p.target)) }
    have hnull_C : FundamentalGroup.map i_U₁C xU₁' (CategoryTheory.End.of ⟦pU₁'⟧) = 1 := by
      have hhomZ : (p.map continuous_subtype_val).Homotopic (Path.refl x.val) :=
        Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom hg)
      obtain ⟨F⟩ := hhomZ
      have hFC : ∀ q : unitInterval × unitInterval, F q ∈ C := fun q =>
        hxC.trans ⟨{
          toFun := fun s => F (⟨s.val * q.1.val, mul_nonneg s.property.1 q.1.property.1,
              mul_le_one₀ s.property.2 q.1.property.1 q.1.property.2⟩,
            ⟨s.val * q.2.val, mul_nonneg s.property.1 q.2.property.1,
              mul_le_one₀ s.property.2 q.2.property.1 q.2.property.2⟩)
          continuous_toFun := F.continuous.comp
            (((continuous_subtype_val.mul continuous_const).subtype_mk _).prodMk
              ((continuous_subtype_val.mul continuous_const).subtype_mk _))
          source' := by
            have h0 : F (0, 0) = x.val := (F.apply_zero 0).trans (congrArg Subtype.val p.source)
            simpa using h0
          target' := by simp }⟩
      apply CategoryTheory.End.ext
      apply Path.Homotopic.Quotient.eq.mpr
      refine ⟨{
        toFun := fun q => ⟨F q, hFC q⟩
        continuous_toFun := F.continuous.subtype_mk hFC
        map_zero_left := fun t => Subtype.ext (F.apply_zero t)
        map_one_left := fun t => Subtype.ext (F.apply_one t)
        prop' := fun u t ht => Subtype.ext (F.prop' u t ht) }⟩
    let β : Path (VanKampen.leftBasepoint U₁' c₀ hc₀.1) xU₁' := PathConnectedSpace.somePath _ _
    have hconj_null : (VanKampen.fundamentalGroupLeftToAmbient U₁' c₀ hc₀.1).hom
        (fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦pU₁'⟧)) = 1 := by
      have hEq : (VanKampen.fundamentalGroupLeftToAmbient U₁' c₀ hc₀.1).hom
          (fundamentalGroupChangeBasepoint β (CategoryTheory.End.of ⟦pU₁'⟧)) =
          fundamentalGroupChangeBasepoint (β.map i_U₁C.continuous)
            (FundamentalGroup.map i_U₁C xU₁' (CategoryTheory.End.of ⟦pU₁'⟧)) := by
        have hvk (g : FundamentalGroup U₁' (VanKampen.leftBasepoint U₁' c₀ hc₀.1)) :
            (VanKampen.fundamentalGroupLeftToAmbient U₁' c₀ hc₀.1).hom g =
              FundamentalGroup.map i_U₁C (VanKampen.leftBasepoint U₁' c₀ hc₀.1) g := by
          change FundamentalGroup.mapOfEq i_U₁C (rfl : i_U₁C (VanKampen.leftBasepoint U₁' c₀ hc₀.1) = c₀) g = _
          rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
          rfl
        rw [hvk]
        apply CategoryTheory.End.ext
        let a : FundamentalGroupoid.mk (VanKampen.leftBasepoint U₁' c₀ hc₀.1) ⟶
            FundamentalGroupoid.mk xU₁' := ⟦β⟧
        let L := FundamentalGroupoid.map i_U₁C
        let d : FundamentalGroupoid.mk xU₁' ⟶ FundamentalGroupoid.mk xU₁' := ⟦pU₁'⟧
        change L.map ((a ≫ d) ≫ Groupoid.inv a) =
          (L.map a ≫ L.map d) ≫ Groupoid.inv (L.map a)
        simp
      rw [hEq, hnull_C, map_one]
    have hU₁'_null : CategoryTheory.End.of ⟦pU₁'⟧ = (1 : FundamentalGroup U₁' xU₁') :=
      (fundamentalGroupChangeBasepoint β).injective (hinj_vk (by simp only [hconj_null, map_one]))
    have hhomU₁' : pU₁'.Homotopic (Path.refl xU₁') :=
      Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom hU₁'_null)
    let rC : C(U₁', M) := ⟨fun u => r ⟨u.val.val, u.property⟩,
      r.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    have hhomM : (pU₁'.map rC.continuous).Homotopic ((Path.refl xU₁').map rC.continuous) :=
      hhomU₁'.map rC
    have hrx : rC xU₁' = x := hr_left x
    have hcast : ((pU₁'.map rC.continuous).cast hrx.symm hrx.symm).Homotopic
        (((Path.refl xU₁').map rC.continuous).cast hrx.symm hrx.symm) := by
      have : ∀ {a₁ b₁ a₂ b₂ : M} {u v : Path a₁ b₁}, u.Homotopic v → (h₁ : a₂ = a₁) → (h₂ : b₂ = b₁) →
          (u.cast h₁ h₂).Homotopic (v.cast h₁ h₂) := by rintro _ _ _ _ _ _ h rfl rfl; exact h
      exact this hhomM hrx.symm hrx.symm
    have hp_eq : (pU₁'.map rC.continuous).cast hrx.symm hrx.symm = p := by
      ext t; exact congrArg Subtype.val (hr_left (p t))
    have hrefl_eq : ((Path.refl xU₁').map rC.continuous).cast hrx.symm hrx.symm = Path.refl x := by
      ext t; exact congrArg Subtype.val hrx
    apply CategoryTheory.End.ext
    apply Path.Homotopic.Quotient.eq.mpr
    rwa [hp_eq, hrefl_eq] at hcast
  · rcases g with ⟨g⟩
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

end DiskAttachment
end Poincare4D.H1.Handle.I5C
