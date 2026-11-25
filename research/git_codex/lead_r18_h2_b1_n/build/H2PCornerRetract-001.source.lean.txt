import H2NA2R2
import H2NChamberFacesR2

/-! Generic `CornerRetractionR2` combinators:
1. `productBandCornerRetraction`: collapses a product `RelTriad` side band
   onto its endpoint inside a closed target face `F`.
2. `transportCornerRetraction`: transports a corner retraction through an
   ambient homeomorphism `W U ≃ₜ W U`.
3. `extendCornerRetractionLeft`: extends a corner retraction across a
   `disjointTriadUnion` by the identity on the disjoint closed summand. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H1.Handle H1.Handle.H1F H2K B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private def slideUnit (t₀ t u : unitInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) * (t₀ : ℝ) + (t : ℝ) * (u : ℝ),
    by nlinarith [t₀.property.1, t.property.1, t.property.2, u.property.1],
    by nlinarith [t₀.property.2, t.property.1, t.property.2, u.property.2]⟩

private theorem continuous_slideUnit (t₀ : unitInterval) :
    Continuous (fun p : unitInterval × unitInterval => slideUnit t₀ p.1 p.2) :=
  (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- Collapse a product `RelTriad` band `B.side` onto its `t₀`-slice inside a closed face `F ⊆ Z.carrier`. -/
def productBandCornerRetraction {Z B : RelTriad U} {F : Set (W U)}
    (hF : F ⊆ Z.carrier) (hF_closed : IsClosed F) (hB : B.side ⊆ Z.carrier)
    (t₀ : unitInterval) (hmatch : ∀ x : B.side, x.val ∈ F ↔ (B.side_chart x).2 = t₀) :
    CornerRetractionR2 Z F hF := by
  classical
  let D : Set Z.carrier := {x | x.val ∈ F ∪ B.side}
  let φ : unitInterval × B.side → B.side := fun p =>
    B.side_chart.symm ((B.side_chart p.2).1, slideUnit t₀ p.1 (B.side_chart p.2).2)
  have hφ_cont : Continuous φ :=
    B.side_chart.symm.continuous.comp
      ((continuous_fst.comp (B.side_chart.continuous.comp continuous_snd)).prodMk
        ((continuous_slideUnit t₀).comp (continuous_fst.prodMk
          (continuous_snd.comp (B.side_chart.continuous.comp continuous_snd)))))
  let Hfun : unitInterval × D → Z.carrier := fun p =>
    if h : p.2.val.val ∈ B.side then
      ⟨(φ (p.1, ⟨p.2.val.val, h⟩)).val, hB (φ (p.1, ⟨p.2.val.val, h⟩)).property⟩
    else p.2.val
  have hH_on_face : ∀ (p : unitInterval × D), p.2.val.val ∈ F → Hfun p = p.2.val := fun p hf => by
    dsimp only [Hfun]
    split_ifs with hs
    · have ht : (B.side_chart ⟨p.2.val.val, hs⟩).2 = t₀ := (hmatch ⟨p.2.val.val, hs⟩).1 hf
      apply Subtype.ext
      have hsl : slideUnit t₀ p.1 (B.side_chart ⟨p.2.val.val, hs⟩).2 =
          (B.side_chart ⟨p.2.val.val, hs⟩).2 := by
        rw [ht]; apply Subtype.ext; change (1 - (p.1 : ℝ)) * (t₀ : ℝ) + (p.1 : ℝ) * (t₀ : ℝ) = (t₀ : ℝ); ring
      change (B.side_chart.symm ((B.side_chart ⟨p.2.val.val, hs⟩).1,
        slideUnit t₀ p.1 (B.side_chart ⟨p.2.val.val, hs⟩).2)).val = p.2.val.val
      rw [hsl, Prod.mk.eta, B.side_chart.symm_apply_apply]
    · rfl
  have hH_cont : Continuous Hfun := by
    let C₁ : Set (unitInterval × D) := {p | p.2.val.val ∈ B.side}
    let C₂ : Set (unitInterval × D) := {p | p.2.val.val ∈ F}
    have hval : Continuous (fun p : unitInterval × D => p.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hC₁ : IsClosed C₁ := B.side_compact.isClosed.preimage hval
    have hC₂ : IsClosed C₂ := hF_closed.preimage hval
    have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun p => p.2.property.symm
    have hc₁ : ContinuousOn Hfun C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun q : C₁ =>
          (⟨(φ (q.val.1, ⟨q.val.2.val.val, q.property⟩)).val,
            hB (φ (q.val.1, ⟨q.val.2.val.val, q.property⟩)).property⟩ : Z.carrier)) :=
        (continuous_subtype_val.comp (hφ_cont.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((hval.comp continuous_subtype_val).subtype_mk _)))).subtype_mk _
      refine hcont.congr fun q => ?_
      change _ = Hfun q.val
      have hq : q.val.2.val.val ∈ B.side := q.property
      dsimp only [Hfun]; rw [dite_eq_left hq]
    have hc₂ : ContinuousOn Hfun C₂ :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => hH_on_face p hp
    have hu := hc₁.union_of_isClosed hc₂ hC₁ hC₂
    rw [hcov] at hu
    exact continuousOn_univ.1 hu
  have h0_mem : ∀ x : D, (Hfun (0, x)).val ∈ F := fun x => by
    dsimp only [Hfun]
    split_ifs with hs
    · refine (hmatch (φ (0, ⟨x.val.val, hs⟩))).2 ?_
      change (B.side_chart (B.side_chart.symm _)).2 = t₀
      rw [B.side_chart.apply_symm_apply]
      apply Subtype.ext; change (1 - (0 : ℝ)) * (t₀ : ℝ) + (0 : ℝ) * _ = (t₀ : ℝ); ring
    · exact x.property.resolve_right hs
  refine
    { region := D
      contains := fun x _ => Or.inl x.property
      retract := ⟨fun x => ⟨(Hfun (0, x)).val, h0_mem x⟩,
        (continuous_subtype_val.comp (hH_cont.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
      fixes := fun x => by
        apply Subtype.ext
        change (Hfun (0, ⟨inc F Z.carrier hF x, Or.inl x.property⟩)).val = x.val
        exact congrArg Subtype.val (hH_on_face (0, ⟨inc F Z.carrier hF x, Or.inl x.property⟩) x.property)
      deform :=
        { toFun := Hfun
          continuous_toFun := hH_cont
          map_zero_left := fun _ => rfl
          map_one_left := fun x => by
            dsimp only [Hfun]
            split_ifs with hs
            · apply Subtype.ext
              have hsl : slideUnit t₀ 1 (B.side_chart ⟨x.val.val, hs⟩).2 =
                  (B.side_chart ⟨x.val.val, hs⟩).2 := by
                apply Subtype.ext; change (1 - (1 : ℝ)) * (t₀ : ℝ) + (1 : ℝ) * _ = _; ring
              change (B.side_chart.symm ((B.side_chart ⟨x.val.val, hs⟩).1,
                slideUnit t₀ 1 (B.side_chart ⟨x.val.val, hs⟩).2)).val = x.val.val
              rw [hsl, Prod.mk.eta, B.side_chart.symm_apply_apply]
            · rfl } }

/-- Transport a `CornerRetractionR2` along an ambient homeomorphism `e : W U ≃ₜ W U`. -/
def transportCornerRetraction {A B : RelTriad U} (e : W U ≃ₜ W U)
    (hC : B.carrier = e '' A.carrier) {FA FB : Set (W U)}
    (hFA : FA ⊆ A.carrier) (hFB : FB ⊆ B.carrier) (hF : FB = e '' FA)
    (R : CornerRetractionR2 A FA hFA) :
    CornerRetractionR2 B FB hFB := by
  let eC : A.carrier ≃ₜ B.carrier :=
    { toFun := fun x => ⟨e x.val, hC ▸ mem_image_of_mem e x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        have hy : y.val ∈ e '' A.carrier := hC ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy
        have : e.symm y.val = x := by rw [← hxy, e.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => by
        change e.symm y.val ∈ A.carrier
        have hy : y.val ∈ e '' A.carrier := hC ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy
        have : e.symm y.val = x := by rw [← hxy, e.symm_apply_apply]
        rwa [this] }
  let eF : FA ≃ₜ FB :=
    { toFun := fun x => ⟨e x.val, hF ▸ mem_image_of_mem e x.property⟩
      invFun := fun y => ⟨e.symm y.val, by
        have hy : y.val ∈ e '' FA := hF ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy
        have : e.symm y.val = x := by rw [← hxy, e.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun y => by
        change e.symm y.val ∈ FA
        have hy : y.val ∈ e '' FA := hF ▸ y.property
        obtain ⟨x, hx, hxy⟩ := hy
        have : e.symm y.val = x := by rw [← hxy, e.symm_apply_apply]
        rwa [this] }
  let D : Set B.carrier := eC.symm ⁻¹' R.region
  refine
    { region := D
      contains := fun x _ => by
        change eC.symm ⟨x.val, hFB x.property⟩ ∈ R.region
        have heq : eC.symm ⟨x.val, hFB x.property⟩ = inc FA A.carrier hFA (eF.symm x) := rfl
        rw [heq]; exact R.contains (mem_univ _)
      retract := ⟨fun y => eF (R.retract ⟨eC.symm y.val, y.property⟩),
        eF.continuous.comp (R.retract.continuous.comp
          ((eC.symm.continuous.comp continuous_subtype_val).subtype_mk _))⟩
      fixes := fun x => by
        change eF (R.retract ⟨eC.symm ⟨x.val, hFB x.property⟩, _⟩) = x
        have heq : (⟨eC.symm ⟨x.val, hFB x.property⟩, _⟩ : R.region) =
            ⟨inc FA A.carrier hFA (eF.symm x), R.contains (mem_univ _)⟩ := rfl
        rw [heq, R.fixes, eF.apply_symm_apply]
      deform :=
        { toFun := fun p => eC (R.deform (p.1, ⟨eC.symm p.2.val, p.2.property⟩))
          continuous_toFun := eC.continuous.comp (R.deform.continuous.comp
            (continuous_fst.prodMk ((eC.symm.continuous.comp
              (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
          map_zero_left := fun y => by
            apply Subtype.ext
            change e (R.deform (0, ⟨eC.symm y.val, y.property⟩)).val = e (R.retract ⟨eC.symm y.val, y.property⟩).val
            exact congrArg e (congrArg Subtype.val (R.deform.map_zero_left ⟨eC.symm y.val, y.property⟩))
          map_one_left := fun y => by
            apply Subtype.ext
            change e (R.deform (1, ⟨eC.symm y.val, y.property⟩)).val = y.val.val
            have h1 : (R.deform (1, ⟨eC.symm y.val, y.property⟩)).val = (eC.symm y.val).val :=
              congrArg Subtype.val (R.deform.map_one_left ⟨eC.symm y.val, y.property⟩)
            rw [h1]
            exact e.apply_symm_apply y.val.val } }

/-- Extend a `CornerRetractionR2` on `A` by the identity on the disjoint closed summand `B`. -/
def extendCornerRetractionLeft {A B : RelTriad U} (hd : Disjoint A.carrier B.carrier)
    {FA FB : Set (W U)} (hFA : FA ⊆ A.carrier) (hFB : FB ⊆ B.carrier)
    (R : CornerRetractionR2 A FA hFA) :
    CornerRetractionR2 (disjointTriadUnion A B hd) (FA ∪ FB)
      (union_subset (hFA.trans subset_union_left) (hFB.trans subset_union_right)) := by
  classical
  let Z := disjointTriadUnion A B hd
  let D : Set Z.carrier := {x | (∃ hx : x.val ∈ A.carrier, ⟨x.val, hx⟩ ∈ R.region) ∨ x.val ∈ FB}
  have hret_mem : ∀ x : D,
      (if hx : x.val.val ∈ A.carrier then
        (R.retract ⟨⟨x.val.val, hx⟩, (x.property.resolve_right (fun hb => disjoint_left.1 hd hx (hFB hb))).2⟩).val
       else x.val.val) ∈ FA ∪ FB := fun x => by
    split_ifs with hx
    · exact Or.inl (R.retract _).property
    · exact Or.inr (x.property.resolve_left (fun h => hx h.1))
  let retFun : D → (FA ∪ FB : Set (W U)) := fun x =>
    ⟨if hx : x.val.val ∈ A.carrier then
      (R.retract ⟨⟨x.val.val, hx⟩, (x.property.resolve_right (fun hb => disjoint_left.1 hd hx (hFB hb))).2⟩).val
     else x.val.val, hret_mem x⟩
  let defFun : unitInterval × D → Z.carrier := fun p =>
    if hx : p.2.val.val ∈ A.carrier then
      ⟨(R.deform (p.1, ⟨⟨p.2.val.val, hx⟩,
        (p.2.property.resolve_right (fun hb => disjoint_left.1 hd hx (hFB hb))).2⟩)).val,
        Or.inl (R.deform _).property⟩
    else p.2.val
  have hdef_cont : Continuous defFun := by
    let C₁ : Set (unitInterval × D) := {p | p.2.val.val ∈ A.carrier}
    let C₂ : Set (unitInterval × D) := {p | p.2.val.val ∈ B.carrier}
    have hval : Continuous (fun p : unitInterval × D => p.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hC₁ : IsClosed C₁ := A.compact.isClosed.preimage hval
    have hC₂ : IsClosed C₂ := B.compact.isClosed.preimage hval
    have hcov : C₁ ∪ C₂ = univ := eq_univ_of_forall fun p => p.2.val.property
    have hc₁ : ContinuousOn defFun C₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun q : C₁ =>
          (⟨(R.deform (q.val.1, ⟨⟨q.val.2.val.val, q.property⟩,
            (q.val.2.property.resolve_right (fun hb => disjoint_left.1 hd q.property (hFB hb))).2⟩)).val,
            Or.inl (R.deform _).property⟩ : Z.carrier)) :=
        (continuous_subtype_val.comp (R.deform.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (((hval.comp continuous_subtype_val).subtype_mk _).subtype_mk _)))).subtype_mk _
      refine hcont.congr fun q => ?_
      change _ = defFun q.val
      have hq : q.val.2.val.val ∈ A.carrier := q.property
      dsimp only [defFun]; rw [dite_eq_left hq]
    have hc₂ : ContinuousOn defFun C₂ :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun p hp => by
        have hp' : p.2.val.val ∈ B.carrier := hp
        dsimp only [defFun]; rw [dite_eq_right (fun ha => disjoint_left.1 hd ha hp')]; rfl
    have hu := hc₁.union_of_isClosed hc₂ hC₁ hC₂
    rw [hcov] at hu
    exact continuousOn_univ.1 hu
  have hret_eq : ∀ x : D, (retFun x).val = (defFun (0, x)).val := fun x => by
    dsimp only [retFun, defFun]
    split_ifs with hx
    · exact (congrArg Subtype.val (R.deform.map_zero_left _)).symm
    · rfl
  have hret_cont : Continuous retFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.comp (hdef_cont.comp (continuous_const.prodMk continuous_id))).congr
      fun x => (hret_eq x).symm
  refine
    { region := D
      contains := fun x _ => by
        rcases x.property with ha | hb
        · exact Or.inl ⟨hFA ha, R.contains (mem_univ ⟨x.val, ha⟩)⟩
        · exact Or.inr hb
      retract := ⟨retFun, hret_cont⟩
      fixes := fun x => by
        apply Subtype.ext
        change (retFun ⟨inc (FA ∪ FB) Z.carrier _ x, _⟩).val = x.val
        dsimp only [retFun]
        split_ifs with hx
        · have hxa : x.val ∈ FA := x.property.resolve_right (fun hb => disjoint_left.1 hd hx (hFB hb))
          exact congrArg Subtype.val (R.fixes ⟨x.val, hxa⟩)
        · rfl
      deform :=
        { toFun := defFun
          continuous_toFun := hdef_cont
          map_zero_left := fun x => Subtype.ext (hret_eq x).symm
          map_one_left := fun x => by
            apply Subtype.ext
            change (defFun (1, x)).val = x.val.val
            dsimp only [defFun]
            split_ifs with hx
            · exact congrArg (fun z : A.carrier => z.val) (R.deform.map_one_left ⟨⟨x.val.val, hx⟩,
                (x.property.resolve_right (fun hb => disjoint_left.1 hd hx (hFB hb))).2⟩)
            · rfl } }

end Poincare4D.H2N
