import I4CBandSideJoin

/-! `BandRelPi1From` preservation under single `.interior` subtractions (`I4CBandHelpers`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap CategoryTheory
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Preserves `BandRelPi1From s B₁ B₂` across ANY single `.interior` (`k ∈ {1, 2}`) subtraction inside `B₁`. -/
theorem bandRelPi1From_of_single_interior {s : Side} {X B₁ B₂ : Set (W U)} (N : NeatFrontier U X)
    (hB₂ : IsOpen B₂) (hfrX : frontier X ⊆ B₁) (hBand : BandRelPi1From s B₁ B₂ X)
    {S : Fin 1 → HandleSiteR2 X N .subtract} (hp : (S 0).placement = .interior)
    {O : Set (W U)} (hO_cl : closure O ⊆ B₁) (hO_int : O ⊆ interiorStratum U)
    (Res : HandleResultR2 X N .subtract S O) :
    BandRelPi1From s B₁ B₂ Res.tail := by
  obtain ⟨hB12, hrel⟩ := hBand
  refine ⟨hB12, fun x y γ => ?_⟩
  have hT_sub : trace .subtract X Res.tail ⊆ B₂ := (trace_subset_of_closure_subset N hfrX hO_cl Res).trans hB12
  let xX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨x.val, ⟨Res.nested x.property.1.1, x.property.1.2⟩, x.property.2⟩
  let yX : (X ∩ B₁ ∩ sideSet U s : Set (W U)) := ⟨y.val, ⟨Res.nested y.property.1.1, y.property.1.2⟩, y.property.2⟩
  let γX : Path (⟨xX.val, xX.property.1⟩ : (X ∩ B₁ : Set (W U))) ⟨yX.val, yX.property.1⟩ :=
    γ.map (continuous_subtype_val.subtype_mk fun z => ⟨Res.nested z.property.1, z.property.2⟩)
  obtain ⟨_, δX, ⟨H⟩⟩ := hrel xX yX γX
  have huC : (⋃ i : Fin 1, (Res.cocore i).set) = (Res.cocore 0).set := by
    ext z; simp only [mem_iUnion]; exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i 0 ▸ hi, fun h => ⟨0, h⟩⟩
  obtain ⟨_, Hc, -, hTc, hc1, hcfix, hcbot, hctop⟩ := Res.retract_cocore
  rw [huC] at hc1 hcfix
  let T := trace .subtract X Res.tail
  let rC (w : (X ∩ B₂ : Set (W U))) : W U := if hw : w.val ∈ T then Hc (1, ⟨w.val, hw⟩) else w.val
  have hrC_Y (w : (X ∩ B₂ : Set (W U))) (hy : w.val ∈ Res.tail) : rC w = w.val := by
    dsimp only [rC]; split_ifs with ht
    · exact hcfix 1 ⟨w.val, ht⟩ (Or.inl (Res.closed.frontier_eq.symm ▸ ⟨hy, ht.2⟩))
    · rfl
  have hrC_cont : Continuous rC := by
    let E1 : Set (X ∩ B₂ : Set (W U)) := {w | w.val ∈ T}
    let E2 : Set (X ∩ B₂ : Set (W U)) := {w | w.val ∈ Res.tail}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun w => if hy : w.val ∈ Res.tail then Or.inr hy else Or.inl ⟨w.property.1, fun hi => hy (interior_subset hi)⟩ : E1 ∪ E2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ (continuous_subtype_val.continuousOn.congr hrC_Y)
        (((neat_isClosed N).sdiff isOpen_interior).preimage continuous_subtype_val)
        (Res.closed.preimage continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Hc.continuous.comp ((continuous_const (y := (1 : unitInterval))).prodMk
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).congr fun w => by
        change Hc (1, ⟨w.val.val, w.property⟩) = rC w.val; dsimp only [rC]
        split_ifs with ht <;> [rfl; exact False.elim (ht w.property)]
  have hside_eq : Res.tail ∩ sideSet U s = X ∩ sideSet U s := (single_interior_side_eq hO_int Res s).1
  let δY : Path (⟨x.val, ⟨x.property.1.1, hB12 x.property.1.2⟩, x.property.2⟩ : (Res.tail ∩ B₂ ∩ sideSet U s : Set (W U)))
      ⟨y.val, ⟨y.property.1.1, hB12 y.property.1.2⟩, y.property.2⟩ :=
    ⟨⟨fun t => ⟨(δX t).val, ⟨(hside_eq.symm.subset ⟨(δX t).property.1.1, (δX t).property.2⟩).1, (δX t).property.1.2⟩, (δX t).property.2⟩,
      (continuous_subtype_val.comp δX.continuous).subtype_mk _⟩,
      Subtype.ext (congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.source),
      Subtype.ext (congrArg (fun z : (X ∩ B₂ ∩ sideSet U s : Set (W U)) => z.val) δX.target)⟩
  refine ⟨hB12, δY, ?_⟩
  let c := Res.cocore 0
  have hdom : cocoreDom (S 0).placement (S 0).k = closedBall (0 : CD (S 0).k) 1 := by rw [hp]; rfl
  let YB : Set B₂ := {z : B₂ | z.val ∈ Res.tail}
  let fB : CD (S 0).k → B₂ := fun v => ⟨c.map (radClamp' v),
    hB12 (hO_cl (subset_closure (c.in_support ⟨radClamp' v, hdom.symm ▸ radClamp'_mem v, rfl⟩)))⟩
  let : LocallyPathConnectedSpace Res.tail := H1I2.neat_locallyPathConnected Res.neat
  let : LocallyPathConnectedSpace YB := lpc_inter_open hB₂
  have : SimplyConnectedSpace (sphere (0 : CD (S 0).k) 1) := simplyConnectedSpace_cdSphere (S 0).k (S 0).one_le (S 0).le_two
  obtain ⟨_, _, hrefh⟩ := diskAttachment_reflects (Y := YB) (Res.closed.preimage continuous_subtype_val) fB
    ((c.continuous.comp radClamp'_cont).subtype_mk _)
    (fun u hu v hv huv => (hdom ▸ c.injOn) hu hv (by simpa only [fB, Subtype.ext_iff, radClamp'_eq hu, radClamp'_eq hv] using huv))
    (by rintro _ ⟨v, hv, rfl⟩; change c.map (radClamp' v) ∈ Res.tail; rw [radClamp'_eq (sphere_subset_closedBall hv)]
        exact Res.closed.frontier_subset (c.boundary ⟨v, ⟨hv, hdom.symm ▸ sphere_subset_closedBall hv⟩, rfl⟩))
    (by rintro _ ⟨v, hv, rfl⟩ hy; change c.map (radClamp' v) ∈ Res.tail at hy; rw [radClamp'_eq (ball_subset_closedBall hv)] at hy
        have hin := c.inside ⟨v, ⟨hv, hdom.symm ▸ ball_subset_closedBall hv⟩, rfl⟩; exact hin.2 (Res.closed.frontier_eq.symm ▸ ⟨hy, hin.1.2⟩))
  have hrC_in_K (w : (X ∩ B₂ : Set (W U))) : rC w ∈ B₂ ∧
      (⟨rC w, by dsimp only [rC]; split_ifs with ht; exact hT_sub (hTc 1 ⟨w.val, ht⟩); exact w.property.2⟩ : B₂) ∈
        YB ∪ fB '' closedBall 0 1 := by
    dsimp only [rC]; split_ifs with ht
    · refine ⟨hT_sub (hTc 1 ⟨w.val, ht⟩), ?_⟩
      rcases hc1 ⟨w.val, ht⟩ with hfr | ⟨v, hv, hfv⟩
      · exact Or.inl (Res.closed.frontier_subset hfr)
      · exact Or.inr ⟨v, hdom ▸ hv, Subtype.ext (by change c.map (radClamp' v) = _; rw [radClamp'_eq (hdom ▸ hv), hfv])⟩
    · exact ⟨w.property.2, Or.inl (by by_contra hn; exact ht ⟨w.property.1, fun hi => hn (show w.val ∈ Res.tail from interior_subset hi)⟩)⟩
  let eY : YB ≃ₜ (Res.tail ∩ B₂ : Set (W U)) :=
    { toFun := fun z => ⟨z.val.val, z.property, z.val.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.2⟩, z.property.1⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let p1 : Path (eY.symm ⟨x.val, x.property.1.1, hB12 x.property.1.2⟩) (eY.symm ⟨y.val, y.property.1.1, hB12 y.property.1.2⟩) :=
    (γ.map (continuous_subtype_val.subtype_mk fun z => ⟨z.property.1, hB12 z.property.2⟩)).map eY.symm.continuous
  let p2 : Path (eY.symm ⟨x.val, x.property.1.1, hB12 x.property.1.2⟩) (eY.symm ⟨y.val, y.property.1.1, hB12 y.property.1.2⟩) :=
    (δY.map (continuous_subtype_val.subtype_mk fun z => z.property.1)).map eY.symm.continuous
  have hK_hom : Path.Homotopic
      (p1.map (continuous_subtype_val.subtype_mk (fun z : YB => Or.inl z.property) : Continuous (fun z : YB => (⟨z.val, Or.inl z.property⟩ : (YB ∪ fB '' closedBall 0 1 : Set B₂)))))
      (p2.map (continuous_subtype_val.subtype_mk (fun z : YB => Or.inl z.property))) :=
    ⟨{ toFun := fun q => ⟨⟨rC (H q), (hrC_in_K _).1⟩, (hrC_in_K _).2⟩
       continuous_toFun := ((hrC_cont.comp H.continuous).subtype_mk _).subtype_mk _
       map_zero_left := fun t => Subtype.ext (Subtype.ext (by
         have h0 := H.apply_zero t; change rC (H (0, t)) = (γ t).val
         rw [h0]; exact hrC_Y _ (γ t).property.1))
       map_one_left := fun t => Subtype.ext (Subtype.ext (by
         have h1 := H.apply_one t; change rC (H (1, t)) = (δX t).val
         rw [h1]; exact hrC_Y _ (hside_eq.symm.subset ⟨(δX t).property.1.1, (δX t).property.2⟩).1))
       prop' := fun t u hu => Subtype.ext (Subtype.ext (by
         have hfix := H.eq_fst t hu; change rC (H (t, u)) = (γ u).val
         rw [hfix]; exact hrC_Y _ (γ u).property.1)) }⟩
  exact (hrefh _ _ p1 p2 hK_hom).map ⟨eY, eY.continuous⟩

end Poincare4D.H1.Handle.I4C
