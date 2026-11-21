import I4SArchPreserve
import I4CSingleInv3
import I4SPathControl

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval Classical
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

private def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  (max 1 ‖v‖)⁻¹ • v

private theorem clampBall_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Continuous (clampBall (E := E)) :=
  ((continuous_const.max continuous_norm).inv₀
    (fun v => ((zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left 1 ‖v‖)).ne')).smul continuous_id

private theorem clampBall_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    clampBall v ∈ closedBall (0 : E) 1 := by
  have hp : 0 < max 1 ‖v‖ := (zero_lt_one : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff,clampBall,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  rw [inv_mul_eq_div,div_le_iff₀ hp,one_mul]
  exact le_max_right _ _

private theorem clampBall_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ∈ closedBall (0 : E) 1) : clampBall v = v := by
  simp [clampBall,max_eq_left (mem_closedBall_zero_iff.mp hv)]

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem trace_inside_band {X B O : Set (W U)} {N : NeatFrontier U X}
    {S : Fin 1 → HandleSiteR2 X N .subtract}
    (Res : HandleResultR2 X N .subtract S O)
    (hF : frontier X ⊆ B) (hO : closure O ⊆ B) :
    trace .subtract X Res.tail ⊆ B := by
  intro w hw
  by_cases hW : w ∈ closure O
  · exact hO hW
  · have hY : w ∈ Res.tail := by
      have h : w ∈ X \ O := ⟨hw.1,fun ho => hW (subset_closure ho)⟩
      rw [← Res.outside] at h
      exact h.1
    exact hF ((frontier_eq_off_support Res hW).mp
      (Res.closed.frontier_eq.symm ▸ ⟨hY,hw.2⟩))

/-- The old source band retains its relative path straightening after a
single interior subtraction. The trace need only be in the output band. -/
theorem bandRelPi1From_after_single_interior {s : Side} {X B₁ B₂ : Set (W U)}
    (N : NeatFrontier U X) (hB₂ : IsOpen B₂) (hF : frontier X ⊆ B₂)
    (hBand : BandRelPi1From s B₁ B₂ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (hO : closure O ⊆ B₂) (hOi : O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) :
    BandRelPi1From s B₁ B₂ Res.tail := by
  obtain ⟨hB12,hrel⟩ := hBand
  let Y := Res.tail
  let T := trace .subtract X Y
  have hT : T ⊆ B₂ := trace_inside_band Res hF hO
  let C := (Res.cocore 0).set
  have hC : C ⊆ B₂ := (Res.cocore 0).in_support.trans (subset_closure.trans hO)
  have hSide := (single_interior_side_eq hOi Res s).1
  let YB : Set B₂ := {w | w.val ∈ Y}
  let C₀ := Res.cocore 0
  have hDom : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by
    rw [hp]
    rfl
  let c : CD (S 0).k → B₂ := fun z => ⟨C₀.map (clampBall z),
    hC (mem_image_of_mem _ (hDom.symm ▸ clampBall_mem z))⟩
  have hc : Continuous c := (C₀.continuous.comp clampBall_cont).subtype_mk _
  let e : YB ≃ₜ (Y ∩ B₂ : Set (W U)) := {
    toFun := fun z => ⟨z.val.val,z.property,z.val.property⟩
    invFun := fun z => ⟨⟨z.val,z.property.2⟩,z.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eOpen : YB ≃ₜ ({w : Y | w.val ∈ B₂} : Set Y) := {
    toFun := fun z => ⟨⟨z.val.val,z.property⟩,z.val.property⟩
    invFun := fun z => ⟨⟨z.val.val,z.property⟩,z.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let : LocallyPathConnectedSpace Y := H1I2.neat_locallyPathConnected Res.neat
  let : LocallyPathConnectedSpace ({w : Y | w.val ∈ B₂} : Set Y) :=
    (hB₂.preimage continuous_subtype_val).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace YB := eOpen.symm.isQuotientMap.locallyPathConnectedSpace
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) :=
    simplyConnectedSpace_cdSphere _ (S 0).one_le (S 0).le_two
  have hInj : InjOn c (closedBall 0 1) := by
    intro v hv w hw he
    apply (hDom ▸ C₀.injOn) hv hw
    have he' : C₀.map (clampBall v) = C₀.map (clampBall w) := congrArg Subtype.val he
    simpa only [clampBall_eq hv,clampBall_eq hw] using he'
  have hcF : c '' sphere 0 1 ⊆ YB := by
    rintro _ ⟨v,hv,rfl⟩
    have hv' := sphere_subset_closedBall hv
    change C₀.map (clampBall v) ∈ Y
    rw [clampBall_eq hv']
    exact Res.closed.frontier_subset (C₀.boundary ⟨v,⟨hv,hDom.symm ▸ hv'⟩,rfl⟩)
  have hcD : c '' ball 0 1 ⊆ YBᶜ := by
    rintro _ ⟨v,hv,rfl⟩ hy
    have hv' := ball_subset_closedBall hv
    have hy' : C₀.map v ∈ Y := by
      change C₀.map (clampBall v) ∈ Y at hy
      rwa [clampBall_eq hv'] at hy
    have h := C₀.inside ⟨v,⟨hv,hDom.symm ▸ hv'⟩,rfl⟩
    exact h.2 (Res.closed.frontier_eq.symm ▸ ⟨hy',h.1.2⟩)
  obtain ⟨_,_,reflect⟩ := diskAttachment_reflects (Y := YB)
    (Res.closed.preimage continuous_subtype_val) c hc hInj hcF hcD
  let K := YB ∪ c '' closedBall 0 1
  obtain ⟨_,H,_,hStay,hEnd,hFix,_,_⟩ := Res.retract_cocore
  let D₂ := (X ∩ B₂ : Set (W U))
  let raw (z : D₂) := if hz : z.val ∈ T then H (1,⟨z.val,hz⟩) else z.val
  have hfix (z : D₂) (hz : z.val ∈ Y) : raw z = z.val := by
    unfold raw
    split_ifs with h
    · exact hFix 1 ⟨z.val,h⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hz,h.2⟩))
    · rfl
  have hrawc : Continuous raw := by
    let L : Set D₂ := {z | z.val ∈ T}
    let M : Set D₂ := {z | z.val ∈ Y}
    have hc₁ : IsClosed L := ((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val
    have hc₂ : IsClosed M := Res.closed.preimage continuous_subtype_val
    have hcov : L ∪ M = univ := eq_univ_of_forall fun z =>
      if hy : z.val ∈ Y then Or.inr hy else Or.inl ⟨z.property.1,fun h => hy (interior_subset h)⟩
    apply continuousOn_univ.mp
    rw [← hcov]
    refine ContinuousOn.union_of_isClosed ?_
      (continuous_subtype_val.continuousOn.congr hfix) hc₁ hc₂
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H.continuous.comp (continuous_const.prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
      change H (1,⟨w.val.val,w.property⟩) = raw w.val
      unfold raw
      have hw : w.val.val ∈ T := w.property
      rw [dite_eq_left hw]
  have hrawB (z : D₂) : raw z ∈ B₂ := by
    unfold raw
    split_ifs with h
    · exact hT (hStay 1 ⟨z.val,h⟩)
    · exact z.property.2
  have hrawK (z : D₂) : (⟨raw z,hrawB z⟩ : B₂) ∈ K := by
    unfold raw
    split_ifs with h
    · rcases hEnd ⟨z.val,h⟩ with he | he
      · exact Or.inl (Res.closed.frontier_subset he)
      · obtain ⟨i,hi⟩ := mem_iUnion.mp he
        have heq : i = 0 := Subsingleton.elim _ _
        rw [heq] at hi
        obtain ⟨v,hv,hv'⟩ := hi
        exact Or.inr ⟨v,hDom ▸ hv,Subtype.ext (by
          change C₀.map (clampBall v) = H (1,⟨z.val,h⟩)
          rw [clampBall_eq (hDom ▸ hv),hv'])⟩
    · apply Or.inl
      change z.val ∈ Y
      by_contra hn
      exact h ⟨z.property.1,fun hi => hn (interior_subset hi)⟩
  let r : C(D₂,K) :=
    ⟨fun z => ⟨⟨raw z,hrawB z⟩,hrawK z⟩,(hrawc.subtype_mk _).subtype_mk _⟩
  refine ⟨hB12,?_⟩
  intro x y γ
  let xX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) :=
    ⟨x.val,⟨Res.nested x.property.1.1,x.property.1.2⟩,x.property.2⟩
  let yX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) :=
    ⟨y.val,⟨Res.nested y.property.1.1,y.property.1.2⟩,y.property.2⟩
  let iYX : C((Y ∩ B₁ : Set (W U)),(X ∩ B₁ : Set (W U))) :=
    subMap (fun _ z => ⟨Res.nested z.1,z.2⟩)
  let γX := γ.map iYX.continuous
  obtain ⟨_,δ,hδ⟩ := hrel xX yX γX
  let toY : C((X ∩ B₂ ∩ sideSet U s : Set (W U)),
      (Y ∩ B₂ ∩ sideSet U s : Set (W U))) :=
    ⟨fun z => ⟨z.val,⟨(hSide.symm.subset ⟨z.property.1.1,z.property.2⟩).1,z.property.1.2⟩,
      z.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  let δY := δ.map toY.continuous
  refine ⟨hB12,δY,?_⟩
  let i : C((Y ∩ B₁ : Set (W U)),(Y ∩ B₂ : Set (W U))) :=
    ⟨fun z => ⟨z.val,z.property.1,hB12 z.property.2⟩,continuous_subtype_val.subtype_mk _⟩
  let j : C((Y ∩ B₂ ∩ sideSet U s : Set (W U)),(Y ∩ B₂ : Set (W U))) :=
    ⟨fun z => ⟨z.val,z.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  let p := (γ.map i.continuous).map e.symm.continuous
  let q := (δY.map j.continuous).map e.symm.continuous
  have h : (p.map (subMap (subset_union_left : YB ⊆ K)).continuous).Homotopic
      (q.map (subMap (subset_union_left : YB ⊆ K)).continuous) := by
    obtain ⟨H⟩ := hδ
    refine ⟨{
      toFun := fun z => r (H z)
      continuous_toFun := r.continuous.comp H.continuous
      map_zero_left := fun t => Subtype.ext (Subtype.ext (by
        change raw (H (0,t)) = (γ t).val
        rw [H.apply_zero]
        exact hfix _ (γ t).property.1))
      map_one_left := fun t => Subtype.ext (Subtype.ext (by
        change raw (H (1,t)) = (δ t).val
        rw [H.apply_one]
        exact hfix _ (toY (δ t)).property.1.1))
      prop' := fun a t ht => Subtype.ext (Subtype.ext (by
        change raw (H (a,t)) = (γ t).val
        rw [H.eq_fst a ht]
        exact hfix _ (γ t).property.1)) }⟩
  exact (reflect _ _ p q h).map ⟨e,e.continuous⟩

end Poincare4D.H1.Handle.I4S
