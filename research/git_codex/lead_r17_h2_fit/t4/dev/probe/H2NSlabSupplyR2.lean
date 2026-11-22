import H2NSlabBandsR2

/-! T4(b), short slabs (complete `ComponentCollarData` + seeds for every single
coordinate-ball slab, and assembled across all four roles on `designedFitR2` at
every index including zero). -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S DifferentialGeometry.Topology NativeRelativeCriticalSwap
open Poincare4D.H2K.CoordinateFootprint
open CompactTriadInterface (Corner5 triadModel CollaredFace)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance : IsManifold fiveModel ∞ (W U) := instIsManifoldFiveModel

/-- Transfer `ComponentCollarData` between two `RelTriad`s with identical face sets
and identical height coordinate on `side`. -/
def ComponentCollarData.castEq {A B : RelTriad U} (CA : ComponentCollarData A)
    (hC : A.carrier = B.carrier) (hL : A.lower = B.lower) (hU : A.upper = B.upper)
    (hS : A.side = B.side) (hB : A.boundary = B.boundary)
    (hH : ∀ x : B.side, ((A.side_chart ⟨x.val,hS.symm.subset x.property⟩).2 : ℝ) = ((B.side_chart x).2 : ℝ)) :
    ComponentCollarData B := by
  let eC : A.carrier ≃ₜ B.carrier := Homeomorph.setCongr hC
  letI := CA.piece.charts
  haveI : IsManifold triadModel ∞ A.carrier := CA.piece.manifold
  let pB : CorneredPiece B.carrier := by
    letI : ChartedSpace Corner5 B.carrier := TriadContractR5.carrierCharts (H := Corner5) eC
    haveI hM : IsManifold triadModel ∞ B.carrier := TriadContractR5.carrier_manifold triadModel eC
    let hD := TriadContractR5.carrierDiffeomorph triadModel eC
    have hv : (Subtype.val : B.carrier → W U) = Subtype.val ∘ hD.symm := funext fun _ => rfl
    refine ⟨inferInstance,hM,by rw [hv]; exact CA.piece.inclusion_smooth.comp hD.symm.contMDiff,?_⟩
    intro x u v huv
    have h1 := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := nativeModel) x
      ((CA.piece.inclusion_smooth (hD.symm x)).mdifferentiableAt (by simp))
      ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
    rw [← hv] at h1
    have hmid := CA.piece.inclusion_tangent (hD.symm x)
      ((congrArg (fun L => L u) h1).symm.trans (huv.trans (congrArg (fun L => L v) h1)))
    have hinv := mfderiv_comp (I := triadModel) (I' := triadModel) (I'' := triadModel) x
      ((hD.contMDiff (hD.symm x)).mdifferentiableAt (by simp)) ((hD.symm.contMDiff x).mdifferentiableAt (by simp))
    rw [show (hD ∘ hD.symm) = id from funext hD.apply_symm_apply,mfderiv_id] at hinv
    exact (congrArg (fun L => L u) hinv).trans
      ((congrArg (mfderiv triadModel triadModel hD (hD.symm x)) hmid).trans (congrArg (fun L => L v) hinv).symm)
  let cF {FA FB : Set (W U)} (hF : FA = FB) (CF : CollaredFace A.carrier {x | x.val ∈ FA}) :
      letI := pB.charts; CollaredFace B.carrier {x | x.val ∈ FB} :=
    transportCollaredFace eC (fun x => by change x.val ∈ FB ↔ x.val ∈ FA; rw [hF]) CF
  let G : A3ProductGerm B :=
    { height := CA.germ.height
      smooth := CA.germ.smooth
      height_range := fun x hx => CA.germ.height_range x (hC ▸ hx)
      height_low := fun x hx => CA.germ.height_low x (hL ▸ hx)
      height_high := fun x hx => CA.germ.height_high x (hU ▸ hx)
      height_side := fun x => (CA.germ.height_side ⟨x.val,hS.symm.subset x.property⟩).trans (hH x)
      V := CA.germ.V
      V_smooth := CA.germ.V_smooth
      tangent := fun x hx => by
        have hx' : x ∈ A.side \ (A.lower ∪ A.upper) := ⟨hS ▸ hx.1,fun h => hx.2 (h.imp (fun a => hL ▸ a) (fun a => hU ▸ a))⟩
        obtain ⟨c,hc,hc0,⟨ε,hε,hcs⟩,hcv⟩ := CA.germ.tangent x hx'
        exact ⟨c,hc,hc0,⟨ε,hε,fun t ht => hS ▸ hcs t ht⟩,hcv⟩ }
  let Bnds : A3ProtectedBands G :=
    { near := CA.bands.near
      marked_in := hB ▸ CA.bands.marked_in
      frontier_marked := hC ▸ hB ▸ CA.bands.frontier_marked
      δ := CA.bands.δ
      δ_pos := CA.bands.δ_pos
      δ_lt_half := CA.bands.δ_lt_half
      low := CA.bands.low
      high := CA.bands.high
      side := CA.bands.side
      partition := hC ▸ CA.bands.partition
      low_height := CA.bands.low_height
      high_height := CA.bands.high_height
      low_descent := CA.bands.low_descent
      high_descent := CA.bands.high_descent
      side_unit := CA.bands.side_unit
      low_fiber := fun x hx => by
        obtain ⟨T,hT,l,h0,hL',hm,hi⟩ := CA.bands.low_fiber x hx
        exact ⟨T,hT,l,h0,hL ▸ hL',hm,hi⟩
      high_fiber := fun x hx => by
        obtain ⟨T,hT,l,h0,hU',hm,hi⟩ := CA.bands.high_fiber x hx
        exact ⟨T,hT,l,h0,hU ▸ hU',hm,hi⟩
      side_fiber := CA.bands.side_fiber }
  exact ⟨pB,cF hL CA.lower,cF hU CA.upper,cF hS CA.side,G,Bnds⟩

theorem ballSlab_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (B : H2L.CoordinateFootprint (P ⊕ U)) (hBside : B.carrier ⊆ endBases U (slabSide O i j)) :
    ∃ C : ComponentCollarData (ballSlab O i B),
      C.germ.height = slabHeight O i j ∧
      ∃ s ∈ interior (ballSlab O i B).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  let S := ballSlab O i B
  let d := shortDepth O i
  have hd : 0 < (d : ℝ) := shortDepth_pos O i
  have hd2 : (d : ℝ) < 2 := mark_slab_depth_lt_two O i
  obtain ⟨V,hV_sm,hV_df,hV_ic,hV_tan⟩ := ballSlab_field_exists O i j B hBside
  let H : BallCyl → W U := fun x => (ballSlabHomeo O i B x).val
  have hH_ht : ∀ x : BallCyl, slabHeight O i j (H x) = (x.2 : ℝ) := fun x => by
    change slabHeight O i j ((boundaryCollar U).map (ballToBase B x.1,unitToWidth d hd x.2)) = (x.2 : ℝ)
    rw [slabHeight,stripDepth_on (hBside (ballToBase_mem B x.1))]
    change ((d : ℝ) * (x.2 : ℝ)) / (d : ℝ) = (x.2 : ℝ); exact mul_div_cancel_left₀ _ hd.ne'
  let G : A3ProductGerm S :=
    { height := slabHeight O i j
      smooth := slabHeight_smooth O i j
      height_range := fun x hx => by
        obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hx⟩
        have hxy : H y = x := congrArg Subtype.val hy
        rw [← hxy,hH_ht]; exact y.2.property
      height_low := by
        rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩
        rw [slabHeight,stripDepth_on (hBside hp)]; exact zero_div _
      height_high := by
        rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩
        rw [slabHeight,stripDepth_on (hBside hp)]; exact div_self hd.ne'
      height_side := fun x => by
        let C := frontier B.carrier ×ˢ Icc collarZero d
        let E := (boundaryCollar U).embedding.homeomorphImage C
        obtain ⟨q,rfl⟩ := E.surjective x
        have hp := B.compact.isClosed.frontier_subset q.property.1
        change slabHeight O i j ((boundaryCollar U).map (q.val.1,q.val.2)) =
          (((E.symm (E q)).val.2 : ℝ) - (collarZero : ℝ)) / ((d : ℝ) - (collarZero : ℝ))
        rw [slabHeight,stripDepth_on (hBside hp),E.symm_apply_apply]
        change (q.val.2 : ℝ) / (d : ℝ) = ((q.val.2 : ℝ) - 0) / ((d : ℝ) - 0); simp
      V := toFiveField V
      V_smooth := toFiveField_smooth V hV_sm
      tangent := hV_tan }
  let K_b : Set Ball4 := {u : Ball4 | ‖u.val‖ ≤ 1/2}
  let K_t : Set unitInterval := {t : unitInterval | (1/4 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3/4}
  have hKb_cl : IsClosed K_b := isClosed_le continuous_subtype_val.norm continuous_const
  have hKt_cl : IsClosed K_t := (isClosed_le continuous_const continuous_subtype_val).inter
    (isClosed_le continuous_subtype_val continuous_const)
  let K_mid : Set (W U) := H '' (K_b ×ˢ K_t)
  have hK_mid_cpt : IsCompact K_mid := (hKb_cl.isCompact.prod hKt_cl.isCompact).image
    (continuous_subtype_val.comp (ballSlabHomeo O i B).continuous)
  let U_b : Set Ball4 := {u : Ball4 | ‖u.val‖ < 1/2}
  let U_t : Set unitInterval := {t : unitInterval | (1/4 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 3/4}
  let U_mid : Set (W U) := H '' (U_b ×ˢ U_t)
  have hU_mid_open : IsOpen U_mid := by
    let e := chartAt Euclidean4 B.centre
    have hB_open : IsOpen (ballToBase B '' U_b) := by
      have heq : ballToBase B '' U_b = e.symm '' Metric.ball (e B.centre) (B.radius / 2) := by
        ext p; constructor
        · rintro ⟨u,hu,rfl⟩
          refine ⟨e B.centre + B.radius • u.val,?_,rfl⟩
          rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg B.positive.le]
          have : ‖u.val‖ < 1/2 := hu; linarith [mul_lt_mul_of_pos_left this B.positive]
        · rintro ⟨z,hz,rfl⟩
          have hz' : ‖z - e B.centre‖ < B.radius / 2 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
          let u : Ball4 := ⟨B.radius⁻¹ • (z - e B.centre),by
            rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 B.positive.le)]
            have h1 : B.radius⁻¹ * ‖z - e B.centre‖ < B.radius⁻¹ * (B.radius / 2) :=
              mul_lt_mul_of_pos_left hz' (inv_pos.2 B.positive)
            have h2 : B.radius⁻¹ * (B.radius / 2) = 1/2 := by field_simp [B.positive.ne']
            linarith⟩
          refine ⟨u,?_,?_⟩
          · change ‖B.radius⁻¹ • (z - e B.centre)‖ < 1/2
            rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 B.positive.le)]
            have h1 : B.radius⁻¹ * ‖z - e B.centre‖ < B.radius⁻¹ * (B.radius / 2) :=
              mul_lt_mul_of_pos_left hz' (inv_pos.2 B.positive)
            have h2 : B.radius⁻¹ * (B.radius / 2) = 1/2 := by field_simp [B.positive.ne']
            linarith
          · dsimp only [ballToBase,u]; rw [smul_smul,mul_inv_cancel₀ B.positive.ne',one_smul,add_sub_cancel]
      rw [heq]
      refine e.isOpen_image_symm_of_subset_target Metric.isOpen_ball ?_
      exact (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.positive]))).trans B.target
    have hT_open : IsOpen (unitToWidth d hd '' U_t) := by
      have heq : unitToWidth d hd '' U_t = {a : WidthTwo | (d : ℝ) / 4 < (a : ℝ) ∧ (a : ℝ) < 3 * (d : ℝ) / 4} := by
        ext a; constructor
        · rintro ⟨t,ht,rfl⟩; exact ⟨by change (d : ℝ) / 4 < (d : ℝ) * (t : ℝ); linarith [mul_lt_mul_of_pos_left ht.1 hd],
            by change (d : ℝ) * (t : ℝ) < 3 * (d : ℝ) / 4; linarith [mul_lt_mul_of_pos_left ht.2 hd]⟩
        · rintro ⟨h1,h2⟩
          let t : unitInterval := ⟨(a : ℝ) / (d : ℝ),⟨by positivity [a.property.1,hd.le],
            (div_le_one hd).2 (by linarith)⟩⟩
          refine ⟨t,⟨by change (1/4 : ℝ) < (a : ℝ) / (d : ℝ); rw [lt_div_iff₀ hd]; linarith,
            by change (a : ℝ) / (d : ℝ) < 3/4; rw [div_lt_iff₀ hd]; linarith⟩,?_⟩
          apply Subtype.ext; change (d : ℝ) * ((a : ℝ) / (d : ℝ)) = (a : ℝ); exact mul_div_cancel₀ _ hd.ne'
      rw [heq]
      exact (isOpen_lt continuous_const continuous_subtype_val).inter (isOpen_lt continuous_subtype_val continuous_const)
    have hUeq : U_mid = (boundaryCollar U).map '' ((ballToBase B '' U_b) ×ˢ (unitToWidth d hd '' U_t)) := by
      ext x; constructor
      · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩; exact ⟨(ballToBase B u,unitToWidth d hd t),⟨⟨u,hu,rfl⟩,⟨t,ht,rfl⟩⟩,rfl⟩
      · rintro ⟨⟨p,a⟩,⟨⟨u,hu,rfl⟩,⟨t,ht,rfl⟩⟩,rfl⟩; exact ⟨(u,t),⟨hu,ht⟩,rfl⟩
    rw [hUeq]
    refine collar_open_image_shallow (hB_open.prod hT_open) ?_
    rintro ⟨p,a⟩ ⟨_,⟨t,_,rfl⟩⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le t.property.2) hd2
  let near : Opens (W U) := ⟨K_midᶜ,hK_mid_cpt.isClosed.isOpen_compl⟩
  let low : Set (W U) := H '' (univ ×ˢ {t : unitInterval | (t : ℝ) ≤ 1/4})
  let high : Set (W U) := H '' (univ ×ˢ {t : unitInterval | (3/4 : ℝ) ≤ (t : ℝ)})
  let side : Set (W U) := H '' ({u : Ball4 | 1/2 ≤ ‖u.val‖} ×ˢ univ)
  have hH_inj : Injective H := Subtype.val_injective.comp (ballSlabHomeo O i B).injective
  have hU_sub_K : U_mid ⊆ K_mid := image_mono fun y hy =>
    ⟨show ‖y.1.val‖ ≤ 1/2 from le_of_lt hy.1,show (1/4 : ℝ) ≤ (y.2 : ℝ) from le_of_lt hy.2.1,
      show (y.2 : ℝ) ≤ 3/4 from le_of_lt hy.2.2⟩
  have hpart : closure (near : Set (W U)) ∩ S.carrier = low ∪ high ∪ side := by
    ext x; constructor
    · rintro ⟨hxCl,hxS⟩
      obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hxS⟩
      have hxy : H y = x := congrArg Subtype.val hy
      have hnotU : x ∉ U_mid := fun hU => by
        obtain ⟨z,hzU,hzN⟩ := mem_closure_iff.1 hxCl U_mid hU_mid_open hU
        exact hzN (hU_sub_K hzU)
      by_cases ht1 : (y.2 : ℝ) ≤ 1/4
      · exact Or.inl (Or.inl ⟨y,⟨trivial,ht1⟩,hxy⟩)
      · by_cases ht2 : (3/4 : ℝ) ≤ (y.2 : ℝ)
        · exact Or.inl (Or.inr ⟨y,⟨trivial,ht2⟩,hxy⟩)
        · by_cases hu : 1/2 ≤ ‖y.1.val‖
          · exact Or.inr ⟨y,⟨hu,trivial⟩,hxy⟩
          · exact (hnotU ⟨y,⟨not_le.1 hu,not_le.1 ht1,not_le.1 ht2⟩,hxy⟩).elim
    · intro hx
      have hxS : x ∈ S.carrier := by
        rcases hx with (⟨y,_,rfl⟩ | ⟨y,_,rfl⟩) | ⟨y,_,rfl⟩ <;> exact (ballSlabHomeo O i B y).property
      refine ⟨?_,hxS⟩
      rw [mem_closure_iff]; intro W hW hxW
      obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hxS⟩
      have hxy : H y = x := congrArg Subtype.val hy
      have hW_pre : IsOpen (H ⁻¹' W) := hW.preimage (continuous_subtype_val.comp (ballSlabHomeo O i B).continuous)
      rcases hx with (⟨y',hy',hy'x⟩ | ⟨y',hy',hy'x⟩) | ⟨y',hy',hy'x⟩
      · have hyEq : y' = y := hH_inj (hy'x.trans hxy.symm); subst hyEq
        have hlt : (y'.2 : ℝ) ≤ 1/4 := hy'.2
        by_cases hlt' : (y'.2 : ℝ) < 1/4
        · exact ⟨H y',hxy.symm ▸ hxW,by rintro ⟨z,hz,he⟩; have := hH_inj he; subst this; linarith [hz.2.1]⟩
        · have heq : (y'.2 : ℝ) = 1/4 := le_antisymm hlt (not_lt.1 hlt')
          have hcont : ContinuousAt (fun r : ℝ => (y'.1,projIcc (0 : ℝ) 1 zero_le_one r) : ℝ → BallCyl) (1/4) :=
            (continuous_const.prodMk continuous_projIcc).continuousAt
          have hmem : (y'.1,projIcc (0 : ℝ) 1 zero_le_one (1/4)) ∈ H ⁻¹' W := by
            have : projIcc (0 : ℝ) 1 zero_le_one (1/4) = y'.2 := Subtype.ext (by
              rw [show (projIcc (0 : ℝ) 1 zero_le_one (1/4) : ℝ) = 1/4 from
                congrArg Subtype.val (projIcc_of_mem zero_le_one (by norm_num)),heq])
            rw [this]; exact hxy.symm ▸ hxW
          obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (hW_pre.preimage (continuous_const.prodMk continuous_projIcc)) (1/4) hmem
          let r0 : ℝ := max 0 (1/4 - δ / 2)
          have hr0 : r0 ∈ Metric.ball (1/4 : ℝ) δ := by
            rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [le_max_left 0 (1/4 - δ/2),le_max_right 0 (1/4 - δ/2)]
          refine ⟨H (y'.1,projIcc 0 1 zero_le_one r0),hball hr0,?_⟩
          rintro ⟨z,hz,he⟩; have hzy := hH_inj he; subst hzy
          have hr0_eq : (projIcc (0 : ℝ) 1 zero_le_one r0 : ℝ) = r0 :=
            congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_max_left _ _,max_le (by norm_num) (by linarith)⟩)
          have h14 : (1/4 : ℝ) ≤ r0 := hr0_eq ▸ hz.2.1
          linarith [max_lt (by norm_num : (0 : ℝ) < 1/4) (by linarith : 1/4 - δ/2 < 1/4)]
      · have hyEq : y' = y := hH_inj (hy'x.trans hxy.symm); subst hyEq
        have hgt : (3/4 : ℝ) ≤ (y'.2 : ℝ) := hy'.2
        by_cases hgt' : (3/4 : ℝ) < (y'.2 : ℝ)
        · exact ⟨H y',hxy.symm ▸ hxW,by rintro ⟨z,hz,he⟩; have := hH_inj he; subst this; linarith [hz.2.2]⟩
        · have heq : (y'.2 : ℝ) = 3/4 := le_antisymm (not_lt.1 hgt') hgt
          have hmem : (y'.1,projIcc (0 : ℝ) 1 zero_le_one (3/4)) ∈ H ⁻¹' W := by
            have : projIcc (0 : ℝ) 1 zero_le_one (3/4) = y'.2 := Subtype.ext (by
              rw [show (projIcc (0 : ℝ) 1 zero_le_one (3/4) : ℝ) = 3/4 from
                congrArg Subtype.val (projIcc_of_mem zero_le_one (by norm_num)),heq])
            rw [this]; exact hxy.symm ▸ hxW
          obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (hW_pre.preimage (continuous_const.prodMk continuous_projIcc)) (3/4) hmem
          let r0 : ℝ := min 1 (3/4 + δ / 2)
          have hr0 : r0 ∈ Metric.ball (3/4 : ℝ) δ := by
            rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [min_le_left 1 (3/4 + δ/2),min_le_right 1 (3/4 + δ/2)]
          refine ⟨H (y'.1,projIcc 0 1 zero_le_one r0),hball hr0,?_⟩
          rintro ⟨z,hz,he⟩; have hzy := hH_inj he; subst hzy
          have hr0_eq : (projIcc (0 : ℝ) 1 zero_le_one r0 : ℝ) = r0 :=
            congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨le_min (by norm_num) (by linarith),min_le_left _ _⟩)
          have h34 : r0 ≤ 3/4 := hr0_eq ▸ hz.2.2
          linarith [lt_min (by norm_num : (3/4 : ℝ) < 1) (by linarith : 3/4 < 3/4 + δ/2)]
      · have hyEq : y' = y := hH_inj (hy'x.trans hxy.symm); subst hyEq
        have hge : 1/2 ≤ ‖y'.1.val‖ := hy'.1
        by_cases hgt : 1/2 < ‖y'.1.val‖
        · exact ⟨H y',hxy.symm ▸ hxW,by rintro ⟨z,hz,he⟩; have := hH_inj he; subst this; linarith [hz.1]⟩
        · have heq : ‖y'.1.val‖ = 1/2 := le_antisymm (not_lt.1 hgt) hge
          let f : ℝ → BallCyl := fun r =>
            (⟨min 1 (max 0 r) • (2 • y'.1.val),by
              rw [mem_closedBall_zero_iff,norm_smul,norm_smul,heq,Real.norm_of_nonneg (by norm_num),
                Real.norm_of_nonneg (le_min zero_le_one (le_max_left 0 r))]
              linarith [min_le_left 1 (max 0 r)]⟩,y'.2)
          have hf_cont : Continuous f :=
            (Continuous.subtype_mk ((continuous_const.min (continuous_const.max continuous_id)).smul continuous_const) _).prodMk continuous_const
          have hf_half : f (1/2) = y' := by
            apply Prod.ext _ rfl; apply Subtype.ext
            change min 1 (max 0 (1/2 : ℝ)) • ((2 : ℝ) • y'.1.val) = y'.1.val
            rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1/2),min_eq_right (by norm_num : (1/2 : ℝ) ≤ 1),smul_smul]; norm_num
          obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (hW_pre.preimage hf_cont) (1/2) (by rw [hf_half]; exact hxy.symm ▸ hxW)
          let r0 : ℝ := min 1 (1/2 + δ / 2)
          have hr0 : r0 ∈ Metric.ball (1/2 : ℝ) δ := by
            rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [min_le_left 1 (1/2 + δ/2),min_le_right 1 (1/2 + δ/2)]
          refine ⟨H (f r0),hball hr0,?_⟩
          rintro ⟨z,hz,he⟩; have hzy := hH_inj he; subst hzy
          have h12 : ‖(f r0).1.val‖ ≤ 1/2 := hz.1
          have hr0_norm : ‖(f r0).1.val‖ = r0 := by
            change ‖min 1 (max 0 r0) • ((2 : ℝ) • y'.1.val)‖ = r0
            have h0 : 0 ≤ r0 := le_min zero_le_one (by linarith)
            have h1 : r0 ≤ 1 := min_le_left _ _
            rw [max_eq_right h0,min_eq_right h1,norm_smul,norm_smul,heq,
              Real.norm_of_nonneg h0,Real.norm_of_nonneg (by norm_num)]; ring
          linarith [lt_min (by norm_num : (1/2 : ℝ) < 1) (by linarith : 1/2 < 1/2 + δ/2)]
  let Bnds : A3ProtectedBands G :=
    { near := near
      marked_in := by
        intro x hx; rw [S.boundary_eq] at hx
        rintro ⟨y,hy,rfl⟩
        rcases hx with (hx | hx) | hx
        · obtain ⟨⟨p,a⟩,⟨hp,rfl⟩,he⟩ := hx
          have := congrArg (fun z => slabHeight O i j z) he
          rw [hH_ht,slabHeight,stripDepth_on (hBside hp),zero_div] at this
          linarith [hy.2.1]
        · obtain ⟨⟨p,a⟩,⟨hpF,_⟩,he⟩ := hx
          have hp : ballToBase B y.1 = p := (congrArg Prod.fst ((boundaryCollar U).embedding.injective he)).symm
          have h1 : ‖y.1.val‖ = 1 := (ballToBase_frontier_iff B y.1).1 (hp.symm ▸ hpF)
          linarith [hy.1]
        · obtain ⟨⟨p,a⟩,⟨hp,rfl⟩,he⟩ := hx
          have := congrArg (fun z => slabHeight O i j z) he
          rw [hH_ht,slabHeight,stripDepth_on (hBside hp),div_self hd.ne'] at this
          linarith [hy.2.2]
      frontier_marked := by
        intro x hx
        have hxS : x ∈ S.carrier := S.compact.isClosed.frontier_subset hx
        obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hxS⟩
        have hxy : H y = x := congrArg Subtype.val hy
        rw [← hxy,S.boundary_eq]
        by_cases h0 : (y.2 : ℝ) = 0
        · left; left; refine ⟨(ballToBase B y.1,collarZero),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
          change (boundaryCollar U).map _ = (boundaryCollar U).map _
          congr 1; apply Prod.ext rfl; apply Subtype.ext; simp [unitToWidth,h0,collarZero]
        · by_cases h1 : (y.2 : ℝ) = 1
          · right; refine ⟨(ballToBase B y.1,d),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
            change (boundaryCollar U).map _ = (boundaryCollar U).map _
            congr 1; apply Prod.ext rfl; apply Subtype.ext; simp [unitToWidth,h1]
          · by_cases hb : ‖y.1.val‖ = 1
            · left; right
              exact ⟨(ballToBase B y.1,unitToWidth d hd y.2),⟨(ballToBase_frontier_iff B y.1).2 hb,
                mul_nonneg hd.le y.2.property.1,mul_le_of_le_one_right hd.le y.2.property.2⟩,rfl⟩
            · exfalso; apply hx.2
              have hlt1 : ‖y.1.val‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 y.1.property) hb
              have ht0 : 0 < (y.2 : ℝ) := lt_of_le_of_ne y.2.property.1 (Ne.symm h0)
              have ht1 : (y.2 : ℝ) < 1 := lt_of_le_of_ne y.2.property.2 h1
              have hpin : ballToBase B y.1 ∈ interior B.carrier := by
                apply markFootprintDepth_positive_interior B (mark_footprint_source B (ballToBase_mem B y.1))
                unfold markFootprintDepth
                have hdiff : chartAt Euclidean4 B.centre (ballToBase B y.1) - chartAt Euclidean4 B.centre B.centre =
                    B.radius • y.1.val := by
                  dsimp only [ballToBase]; rw [(chartAt Euclidean4 B.centre).right_inv (ballToBase_mem_target B y.1),add_sub_cancel_left]
                rw [hdiff,norm_smul,Real.norm_of_nonneg B.positive.le]
                have hn : 0 ≤ ‖y.1.val‖ := norm_nonneg y.1.val
                nlinarith only [B.positive,hn,hlt1]
              have hopen : IsOpen ((boundaryCollar U).map '' (interior B.carrier ×ˢ Ioo collarZero d)) :=
                collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo) fun q hq => lt_trans hq.2.2 hd2
              have hsub : (boundaryCollar U).map '' (interior B.carrier ×ˢ Ioo collarZero d) ⊆ S.carrier :=
                image_mono fun q hq => ⟨interior_subset hq.1,Ioo_subset_Icc_self hq.2⟩
              exact interior_maximal hsub hopen ⟨(ballToBase B y.1,unitToWidth d hd y.2),
                ⟨hpin,by change 0 < (d : ℝ) * (y.2 : ℝ); positivity,
                  by change (d : ℝ) * (y.2 : ℝ) < (d : ℝ); linarith [mul_lt_mul_of_pos_left ht1 hd]⟩,hxy⟩
      δ := 1/4
      δ_pos := by norm_num
      δ_lt_half := by norm_num
      low := low
      high := high
      side := side
      partition := hpart
      low_height := by rintro _ ⟨y,hy,rfl⟩; rw [hH_ht]; exact hy.2
      high_height := by rintro _ ⟨y,hy,rfl⟩; rw [hH_ht]; linarith [hy.2]
      low_descent := by rintro _ ⟨y,_,rfl⟩; rw [hV_df _ (ballSlabHomeo O i B y).property]; norm_num
      high_descent := by rintro _ ⟨y,_,rfl⟩; rw [hV_df _ (ballSlabHomeo O i B y).property]; norm_num
      side_unit := by rintro _ ⟨y,_,rfl⟩; exact hV_df _ (ballSlabHomeo O i B y).property
      low_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        refine ⟨(y.2 : ℝ),y.2.property.1,slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),?_,?_,?_,?_⟩
        · dsimp only [slabLine,H]; rw [ballSlabHomeo_val,mul_zero,sub_zero,
            projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (unitToWidth d hd y.2).property]
        · refine ⟨(ballToBase B y.1,collarZero),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
          dsimp only [slabLine]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
          change (0 : ℝ) = (projIcc (0 : ℝ) 2 (by norm_num) ((d : ℝ) * (y.2 : ℝ) - (d : ℝ) * (y.2 : ℝ)) : ℝ)
          rw [sub_self]; exact (congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).symm
        · intro r hr
          let t' : unitInterval := ⟨(y.2 : ℝ) - r,⟨by linarith [hr.2],by linarith [hr.1,y.2.property.2]⟩⟩
          refine ⟨(y.1,t'),⟨trivial,by change (y.2 : ℝ) - r ≤ 1/4; linarith [hr.1,hy.2]⟩,?_⟩
          dsimp only [slabLine,H]; rw [ballSlabHomeo_val]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
          have h1 : (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r = (d : ℝ) * ((y.2 : ℝ) - r) := by ring
          have h2 : (d : ℝ) * ((y.2 : ℝ) - r) ∈ Icc (0 : ℝ) 2 :=
            ⟨mul_nonneg hd.le t'.property.1,(mul_le_of_le_one_right hd.le t'.property.2).trans d.property.2⟩
          change (d : ℝ) * ((y.2 : ℝ) - r) = _; rw [h1]; exact (congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) h2)).symm
        · apply hV_ic _ (ballToBase_mem B y.1) _ ⟨mul_nonneg hd.le y.2.property.1,mul_le_of_le_one_right hd.le y.2.property.2⟩
            0 (y.2 : ℝ) y.2.property.1
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact ⟨by linarith [hr.1,y.2.property.2],hr.2⟩
      high_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        refine ⟨(y.2 : ℝ) - 1,sub_nonpos.2 y.2.property.2,slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),?_,?_,?_,?_⟩
        · dsimp only [slabLine,H]; rw [ballSlabHomeo_val,mul_zero,sub_zero,
            projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (unitToWidth d hd y.2).property]
        · refine ⟨(ballToBase B y.1,d),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
          dsimp only [slabLine]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
          change (d : ℝ) = (projIcc (0 : ℝ) 2 (by norm_num) ((d : ℝ) * (y.2 : ℝ) - (d : ℝ) * ((y.2 : ℝ) - 1)) : ℝ)
          rw [show (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * ((y.2 : ℝ) - 1) = (d : ℝ) by ring]
          exact (congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) d.property)).symm
        · intro r hr
          let t' : unitInterval := ⟨(y.2 : ℝ) - r,⟨by linarith [hr.2,y.2.property.1],by linarith [hr.1]⟩⟩
          refine ⟨(y.1,t'),⟨trivial,by change (3/4 : ℝ) ≤ (y.2 : ℝ) - r; linarith [hr.2,hy.2]⟩,?_⟩
          dsimp only [slabLine,H]; rw [ballSlabHomeo_val]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
          have h1 : (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r = (d : ℝ) * ((y.2 : ℝ) - r) := by ring
          have h2 : (d : ℝ) * ((y.2 : ℝ) - r) ∈ Icc (0 : ℝ) 2 :=
            ⟨mul_nonneg hd.le t'.property.1,(mul_le_of_le_one_right hd.le t'.property.2).trans d.property.2⟩
          change (d : ℝ) * ((y.2 : ℝ) - r) = _; rw [h1]; exact (congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) h2)).symm
        · apply hV_ic _ (ballToBase_mem B y.1) _ ⟨mul_nonneg hd.le y.2.property.1,mul_le_of_le_one_right hd.le y.2.property.2⟩
            ((y.2 : ℝ) - 1) 0 (sub_nonpos.2 y.2.property.2)
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact ⟨hr.1,by linarith [hr.2,y.2.property.1]⟩
      side_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        refine ⟨slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),?_,?_,?_,?_⟩
        · dsimp only [slabLine,H]; rw [ballSlabHomeo_val,mul_zero,sub_zero,
            projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) (unitToWidth d hd y.2).property]
        · intro r hr; rw [hH_ht] at hr
          let t' : unitInterval := ⟨(y.2 : ℝ) - r,⟨by linarith [hr.2],by linarith [hr.1]⟩⟩
          refine ⟨(y.1,t'),⟨hy.1,trivial⟩,?_⟩
          dsimp only [slabLine,H]; rw [ballSlabHomeo_val]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
          have h1 : (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r = (d : ℝ) * ((y.2 : ℝ) - r) := by ring
          have h2 : (d : ℝ) * ((y.2 : ℝ) - r) ∈ Icc (0 : ℝ) 2 :=
            ⟨mul_nonneg hd.le t'.property.1,(mul_le_of_le_one_right hd.le t'.property.2).trans d.property.2⟩
          change (d : ℝ) * ((y.2 : ℝ) - r) = _; rw [h1]; exact (congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) h2)).symm
        · rw [hH_ht]
          apply hV_ic _ (ballToBase_mem B y.1) _ ⟨mul_nonneg hd.le y.2.property.1,mul_le_of_le_one_right hd.le y.2.property.2⟩
            ((y.2 : ℝ) - 1) (y.2 : ℝ) (by linarith)
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact hr
        · intro r hr; rw [hH_ht] at hr ⊢
          let t' : unitInterval := ⟨(y.2 : ℝ) - r,⟨by linarith [hr.2],by linarith [hr.1]⟩⟩
          have h1 : (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r = (d : ℝ) * ((y.2 : ℝ) - r) := by ring
          have h2 : (d : ℝ) * ((y.2 : ℝ) - r) ∈ Icc (0 : ℝ) 2 :=
            ⟨mul_nonneg hd.le t'.property.1,(mul_le_of_le_one_right hd.le t'.property.2).trans d.property.2⟩
          have heq : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) r = H (y.1,t') := by
            dsimp only [slabLine,H]; rw [ballSlabHomeo_val]; apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
            change (projIcc (0 : ℝ) 2 (by norm_num) ((d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r) : ℝ) = (d : ℝ) * ((y.2 : ℝ) - r)
            rw [h1]; exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) h2)
          rw [heq,hH_ht] }
  let y0 : BallCyl := (⟨0,by simp⟩,⟨1/2,by norm_num⟩)
  refine ⟨⟨ballSlab_piece O i B,ballSlab_lowerCollar O i B,ballSlab_upperCollar O i B,
    ballSlab_sideCollar O i B,G,Bnds⟩,rfl,H y0,?_,hH_ht y0,?_⟩
  · exact interior_maximal (by rintro _ ⟨y,_,rfl⟩; exact (ballSlabHomeo O i B y).property)
      hU_mid_open ⟨y0,⟨by simp,by norm_num⟩,rfl⟩
  · rintro ⟨z,hz,he⟩; have := hH_inj he; subst this
    have : 1/2 ≤ ‖(0 : Euclidean4)‖ := hz.1; simp at this; linarith

end Poincare4D.H2N
