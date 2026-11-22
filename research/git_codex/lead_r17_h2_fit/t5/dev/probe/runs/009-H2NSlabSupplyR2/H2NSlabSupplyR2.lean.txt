import H2NSlabBandsR2

/-! T1 (layer 1): `ComponentCollarData.castEq` and complete `ComponentCollarData`
with interior half-height off-side seed on every single coordinate-ball short slab
`ballSlab O i B`. -/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace WithLp
open scoped Manifold ContDiff

namespace Poincare4D.H2N
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K ProperMorseHandleCharts B2S
open DifferentialGeometry.Topology NativeRelativeCriticalSwap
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
      height_range := fun x hx => CA.germ.height_range x (hC.symm.subset hx)
      height_low := fun x hx => CA.germ.height_low x (hL.symm.subset hx)
      height_high := fun x hx => CA.germ.height_high x (hU.symm.subset hx)
      height_side := fun x => (CA.germ.height_side ⟨x.val,hS.symm.subset x.property⟩).trans (hH x)
      V := CA.germ.V
      V_smooth := CA.germ.V_smooth
      tangent := fun x hx => by
        have hx' : x ∈ A.side \ (A.lower ∪ A.upper) :=
          ⟨hS.symm.subset hx.1,fun h => hx.2 (h.imp (fun a => hL.subset a) (fun a => hU.subset a))⟩
        obtain ⟨c,hc,hc0,⟨ε,hε,hcs⟩,hcv⟩ := CA.germ.tangent x hx'
        exact ⟨c,hc,hc0,⟨ε,hε,fun t ht => hS.subset (hcs t ht)⟩,hcv⟩ }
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
        exact ⟨T,hT,l,h0,hL.subset hL',hm,hi⟩
      high_fiber := fun x hx => by
        obtain ⟨T,hT,l,h0,hU',hm,hi⟩ := CA.bands.high_fiber x hx
        exact ⟨T,hT,l,h0,hU.subset hU',hm,hi⟩
      side_fiber := CA.bands.side_fiber }
  exact ⟨pB,cF hL CA.lower,cF hU CA.upper,cF hS CA.side,G,Bnds⟩

private def midBallClosed : Set Ball4 := {u : Ball4 | ‖u.val‖ ≤ 1/2}
private def midTimeClosed : Set unitInterval := {t : unitInterval | (1/4 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 3/4}
private def midBallOpen : Set Ball4 := {u : Ball4 | ‖u.val‖ < 1/2}
private def midTimeOpen : Set unitInterval := {t : unitInterval | (1/4 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 3/4}

private theorem ballSlab_midOpen_isOpen (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) :
    IsOpen ((fun x => (ballSlabHomeo O i B x).val) '' (midBallOpen ×ˢ midTimeOpen)) := by
  let d := shortDepth O i
  have hd : 0 < (d : ℝ) := shortDepth_pos O i
  have hd2 : (d : ℝ) < 2 := mark_slab_depth_lt_two O i
  let e := chartAt Euclidean4 B.centre
  have hB_open : IsOpen (ballToBase B '' midBallOpen) := by
    have heq : ballToBase B '' midBallOpen = e.symm '' Metric.ball (e B.centre) (B.radius / 2) := by
      ext p; constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨e B.centre + B.radius • u.val,?_,rfl⟩
        rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg B.positive.le]
        linarith [mul_lt_mul_of_pos_left (show ‖u.val‖ < 1/2 from hu) B.positive]
      · rintro ⟨z,hz,rfl⟩
        have hz' : ‖z - e B.centre‖ < B.radius / 2 := by simpa [Metric.mem_ball,dist_eq_norm] using hz
        have hbn : B.radius⁻¹ * ‖z - e B.centre‖ < 1/2 := by
          have h1 := mul_lt_mul_of_pos_left hz' (inv_pos.2 B.positive)
          have h2 : B.radius⁻¹ * (B.radius / 2) = 1/2 := by field_simp [B.positive.ne']
          linarith
        let u : Ball4 := ⟨B.radius⁻¹ • (z - e B.centre),by
          rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 B.positive.le)]; linarith⟩
        have hu : u ∈ midBallOpen := by
          change ‖B.radius⁻¹ • (z - e B.centre)‖ < 1/2
          rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.2 B.positive.le)]; exact hbn
        refine ⟨u,hu,?_⟩
        dsimp only [ballToBase,u]; rw [smul_smul,mul_inv_cancel₀ B.positive.ne',one_smul,add_sub_cancel]
    rw [heq]
    exact e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith [B.positive]))).trans B.target)
  have hT_open : IsOpen (unitToWidth d hd '' midTimeOpen) := by
    have heq : unitToWidth d hd '' midTimeOpen = {a : WidthTwo | (d : ℝ) / 4 < (a : ℝ) ∧ (a : ℝ) < 3 * (d : ℝ) / 4} := by
      ext a; constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨by change (d : ℝ) / 4 < (d : ℝ) * (t : ℝ); linarith [mul_lt_mul_of_pos_left ht.1 hd],
          by change (d : ℝ) * (t : ℝ) < 3 * (d : ℝ) / 4; linarith [mul_lt_mul_of_pos_left ht.2 hd]⟩
      · rintro ⟨h1,h2⟩
        let t : unitInterval := ⟨(a : ℝ) / (d : ℝ),⟨div_nonneg a.property.1 hd.le,(div_le_one hd).2 (by linarith)⟩⟩
        refine ⟨t,⟨by change (1/4 : ℝ) < (a : ℝ) / (d : ℝ); rw [lt_div_iff₀ hd]; linarith,
          by change (a : ℝ) / (d : ℝ) < 3/4; rw [div_lt_iff₀ hd]; linarith⟩,?_⟩
        apply Subtype.ext; change (d : ℝ) * ((a : ℝ) / (d : ℝ)) = (a : ℝ); exact mul_div_cancel₀ _ hd.ne'
    rw [heq]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter (isOpen_lt continuous_subtype_val continuous_const)
  have hUeq : (fun x => (ballSlabHomeo O i B x).val) '' (midBallOpen ×ˢ midTimeOpen) =
      (boundaryCollar U).map '' ((ballToBase B '' midBallOpen) ×ˢ (unitToWidth d hd '' midTimeOpen)) := by
    ext x; constructor
    · rintro ⟨⟨u,t⟩,⟨hu,ht⟩,rfl⟩; exact ⟨(ballToBase B u,unitToWidth d hd t),⟨⟨u,hu,rfl⟩,⟨t,ht,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨p,a⟩,⟨⟨u,hu,rfl⟩,⟨t,ht,rfl⟩⟩,rfl⟩; exact ⟨(u,t),⟨hu,ht⟩,rfl⟩
  rw [hUeq]
  refine collar_open_image_shallow (hB_open.prod hT_open) ?_
  rintro ⟨p,a⟩ ⟨_,⟨t,_,rfl⟩⟩
  exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le t.property.2) hd2

private theorem ballSlab_partition (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) :
    let H : BallCyl → W U := fun x => (ballSlabHomeo O i B x).val
    closure ((H '' (midBallClosed ×ˢ midTimeClosed))ᶜ) ∩ (ballSlab O i B).carrier =
      H '' (univ ×ˢ {t : unitInterval | (t : ℝ) ≤ 1/4}) ∪
      H '' (univ ×ˢ {t : unitInterval | (3/4 : ℝ) ≤ (t : ℝ)}) ∪
      H '' ({u : Ball4 | 1/2 ≤ ‖u.val‖} ×ˢ univ) := by
  intro H
  have hH_cont : Continuous H := continuous_subtype_val.comp (ballSlabHomeo O i B).continuous
  have hH_inj : Injective H := Subtype.val_injective.comp (ballSlabHomeo O i B).injective
  have hU_open := ballSlab_midOpen_isOpen O i B
  have hU_sub : H '' (midBallOpen ×ˢ midTimeOpen) ⊆ H '' (midBallClosed ×ˢ midTimeClosed) :=
    image_mono fun y hy => ⟨show ‖y.1.val‖ ≤ 1/2 from le_of_lt hy.1,
      show (1/4 : ℝ) ≤ (y.2 : ℝ) from le_of_lt hy.2.1,show (y.2 : ℝ) ≤ 3/4 from le_of_lt hy.2.2⟩
  ext x; constructor
  · rintro ⟨hxCl,hxS⟩
    obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hxS⟩
    have hxy : H y = x := congrArg Subtype.val hy
    have hnotU : x ∉ H '' (midBallOpen ×ˢ midTimeOpen) := fun hU => by
      obtain ⟨z,hzU,hzN⟩ := mem_closure_iff.1 hxCl _ hU_open hU
      exact hzN (hU_sub hzU)
    by_cases ht1 : (y.2 : ℝ) ≤ 1/4
    · exact Or.inl (Or.inl ⟨y,⟨trivial,ht1⟩,hxy⟩)
    · by_cases ht2 : (3/4 : ℝ) ≤ (y.2 : ℝ)
      · exact Or.inl (Or.inr ⟨y,⟨trivial,ht2⟩,hxy⟩)
      · by_cases hu : 1/2 ≤ ‖y.1.val‖
        · exact Or.inr ⟨y,⟨hu,trivial⟩,hxy⟩
        · exact (hnotU ⟨y,⟨not_le.1 hu,not_le.1 ht1,not_le.1 ht2⟩,hxy⟩).elim
  · intro hx
    have hxS : x ∈ (ballSlab O i B).carrier := by
      rcases hx with (⟨y,_,rfl⟩ | ⟨y,_,rfl⟩) | ⟨y,_,rfl⟩ <;> exact (ballSlabHomeo O i B y).property
    refine ⟨?_,hxS⟩
    rcases hx with (⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩) | ⟨y,hy,rfl⟩
    · by_cases hlt : (y.2 : ℝ) < 1/4
      · exact subset_closure fun ⟨z,hz,he⟩ => by have := hH_inj he; subst this; linarith [show (1/4 : ℝ) ≤ (z.2 : ℝ) from hz.2.1]
      · have heq : (y.2 : ℝ) = 1/4 := le_antisymm hy.2 (not_lt.1 hlt)
        let seq : ℕ → BallCyl := fun n => (y.1,⟨1/4 - 1/((n : ℝ) + 5),
          ⟨by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; rw [sub_nonneg,div_le_iff₀ (by linarith)]; linarith,
           by have hpos : (0 : ℝ) < 1/((n : ℝ) + 5) := div_pos zero_lt_one (by positivity); linarith⟩⟩)
        have htend : Tendsto (fun n => H (seq n)) atTop (𝓝 (H y)) := by
          refine hH_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [heq] using tendsto_const_nhds.sub h0
        exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ⟨z,hz,he⟩ => by
          have := hH_inj he; subst this
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
          have : (1/4 : ℝ) ≤ 1/4 - 1/((n : ℝ) + 5) := hz.2.1; linarith)
    · by_cases hgt : (3/4 : ℝ) < (y.2 : ℝ)
      · exact subset_closure fun ⟨z,hz,he⟩ => by have := hH_inj he; subst this; linarith [show (z.2 : ℝ) ≤ 3/4 from hz.2.2]
      · have heq : (y.2 : ℝ) = 3/4 := le_antisymm (not_lt.1 hgt) hy.2
        let seq : ℕ → BallCyl := fun n => (y.1,⟨3/4 + 1/((n : ℝ) + 5),
          ⟨by positivity,
           by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              have hle : (1 : ℝ)/((n : ℝ) + 5) ≤ 1/4 := by
                rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              linarith⟩⟩)
        have htend : Tendsto (fun n => H (seq n)) atTop (𝓝 (H y)) := by
          refine hH_cont.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds ?_)
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 5)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [heq] using tendsto_const_nhds.add h0
        exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ⟨z,hz,he⟩ => by
          have := hH_inj he; subst this
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 5) := by positivity
          have : 3/4 + 1/((n : ℝ) + 5) ≤ (3/4 : ℝ) := hz.2.2; linarith)
    · by_cases hgt : 1/2 < ‖y.1.val‖
      · exact subset_closure fun ⟨z,hz,he⟩ => by have := hH_inj he; subst this; linarith [show ‖z.1.val‖ ≤ 1/2 from hz.1]
      · have heq : ‖y.1.val‖ = 1/2 := le_antisymm (not_lt.1 hgt) hy.1
        let seq : ℕ → BallCyl := fun n =>
          (⟨(1 + 1/((n : ℝ) + 2)) • y.1.val,by
            rw [mem_closedBall_zero_iff,norm_smul,heq,Real.norm_of_nonneg (by positivity)]
            have : (1 : ℝ)/((n : ℝ) + 2) ≤ 1/2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith⟩,y.2)
        have htend : Tendsto (fun n => H (seq n)) atTop (𝓝 (H y)) := by
          refine hH_cont.continuousAt.tendsto.comp (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
          rw [tendsto_subtype_rng]
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).smul_const y.1.val
        exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ⟨z,hz,he⟩ => by
          have := hH_inj he; subst this
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          have h1 : ‖(1 + 1/((n : ℝ) + 2)) • y.1.val‖ ≤ 1/2 := hz.1
          rw [norm_smul,heq,Real.norm_of_nonneg (by positivity)] at h1; linarith)

private theorem ballSlab_frontier_marked (O : AnchoredOutput seed) (i : ℕ)
    (B : H2L.CoordinateFootprint (P ⊕ U)) :
    frontier (ballSlab O i B).carrier ⊆ (ballSlab O i B).boundary := by
  let S := ballSlab O i B
  let d := shortDepth O i
  have hd : 0 < (d : ℝ) := shortDepth_pos O i
  have hd2 : (d : ℝ) < 2 := mark_slab_depth_lt_two O i
  intro x hx
  have hxS : x ∈ S.carrier := S.compact.isClosed.frontier_subset hx
  obtain ⟨y,hy⟩ := (ballSlabHomeo O i B).surjective ⟨x,hxS⟩
  have hxy : (ballSlabHomeo O i B y).val = x := congrArg Subtype.val hy
  rw [← hxy,S.boundary_eq]
  by_cases h0 : (y.2 : ℝ) = 0
  · left; left; refine ⟨(ballToBase B y.1,collarZero),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
    rw [ballSlabHomeo_val]
    exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by simp [unitToWidth,h0,collarZero])))
  · by_cases h1 : (y.2 : ℝ) = 1
    · right; refine ⟨(ballToBase B y.1,d),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
      rw [ballSlabHomeo_val]
      exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by
        change (d : ℝ) = (d : ℝ) * (y.2 : ℝ); rw [h1,mul_one])))
    · by_cases hb : ‖y.1.val‖ = 1
      · left; right
        refine ⟨(ballToBase B y.1,unitToWidth d hd y.2),⟨(ballToBase_frontier_iff B y.1).2 hb,
          mul_nonneg hd.le y.2.property.1,mul_le_of_le_one_right hd.le y.2.property.2⟩,(ballSlabHomeo_val O i B y).symm⟩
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
          have hbr : B.radius * ‖y.1.val‖ < B.radius := by simpa using mul_lt_mul_of_pos_left hlt1 B.positive
          have hbr0 : 0 ≤ B.radius * ‖y.1.val‖ := mul_nonneg B.positive.le hn
          nlinarith only [B.positive,hbr,hbr0]
        have hopen : IsOpen ((boundaryCollar U).map '' (interior B.carrier ×ˢ Ioo collarZero d)) :=
          collar_open_image_shallow (isOpen_interior.prod isOpen_Ioo) fun q hq => lt_trans hq.2.2 hd2
        have hsub : (boundaryCollar U).map '' (interior B.carrier ×ˢ Ioo collarZero d) ⊆ S.carrier :=
          image_mono fun q hq => ⟨interior_subset hq.1,Ioo_subset_Icc_self hq.2⟩
        have hmul : (d : ℝ) * (y.2 : ℝ) < (d : ℝ) := by simpa using mul_lt_mul_of_pos_left ht1 hd
        exact interior_maximal hsub hopen ⟨(ballToBase B y.1,unitToWidth d hd y.2),
          ⟨hpin,by change 0 < (d : ℝ) * (y.2 : ℝ); positivity,hmul⟩,(ballSlabHomeo_val O i B y).symm.trans hxy⟩

theorem ballSlab_collarData_exists (O : AnchoredOutput seed) (i : ℕ) (j : SlabRole)
    (B : H2L.CoordinateFootprint (P ⊕ U)) (hBside : B.carrier ⊆ endBases U (slabSide O i j)) :
    ∃ C : ComponentCollarData (ballSlab O i B),
      C.germ.height = slabHeight O i j ∧
      ∃ s ∈ interior (ballSlab O i B).carrier,
        C.germ.height s = 1/2 ∧ s ∉ C.bands.side := by
  let S := ballSlab O i B
  let d := shortDepth O i
  have hd : 0 < (d : ℝ) := shortDepth_pos O i
  obtain ⟨V,hV_sm,hV_df,hV_ic,hV_tan⟩ := ballSlab_field_exists O i j B hBside
  let H : BallCyl → W U := fun x => (ballSlabHomeo O i B x).val
  have hH_inj : Injective H := Subtype.val_injective.comp (ballSlabHomeo O i B).injective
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
        rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩; rw [slabHeight,stripDepth_on (hBside hp)]; exact zero_div _
      height_high := by
        rintro _ ⟨⟨p,a⟩,⟨hp,rfl⟩,rfl⟩; rw [slabHeight,stripDepth_on (hBside hp)]; exact div_self hd.ne'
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
  have hK_mid_cpt : IsCompact (H '' (midBallClosed ×ˢ midTimeClosed)) :=
    ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact.prod
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)).isCompact).image
      (continuous_subtype_val.comp (ballSlabHomeo O i B).continuous)
  have hLine_eq : ∀ (y : BallCyl) (r : ℝ) (h0 : 0 ≤ (y.2 : ℝ) - r) (h1 : (y.2 : ℝ) - r ≤ 1),
      slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) r = H (y.1,⟨(y.2 : ℝ) - r,⟨h0,h1⟩⟩) := by
    intro y r h0 h1
    dsimp only [slabLine,H]; rw [ballSlabHomeo_val]
    apply congrArg (boundaryCollar U).map; refine Prod.ext rfl (Subtype.ext ?_)
    have heq : (d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r = (d : ℝ) * ((y.2 : ℝ) - r) := by ring
    have hmem : (d : ℝ) * ((y.2 : ℝ) - r) ∈ Icc (0 : ℝ) 2 :=
      ⟨mul_nonneg hd.le h0,(mul_le_of_le_one_right hd.le h1).trans d.property.2⟩
    change (projIcc (0 : ℝ) 2 (by norm_num) ((d : ℝ) * (y.2 : ℝ) - (d : ℝ) * r) : ℝ) = _
    rw [heq]; exact congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 2) hmem)
  let Bnds : A3ProtectedBands G :=
    { near := ⟨(H '' (midBallClosed ×ˢ midTimeClosed))ᶜ,hK_mid_cpt.isClosed.isOpen_compl⟩
      marked_in := by
        intro x hx; rw [S.boundary_eq] at hx
        rintro ⟨y,hy,rfl⟩
        rcases hx with (⟨⟨p,a⟩,⟨hp,rfl⟩,he⟩ | ⟨⟨p,a⟩,⟨hpF,_⟩,he⟩) | ⟨⟨p,a⟩,⟨hp,rfl⟩,he⟩
        · have he' := congrArg (slabHeight O i j) he
          rw [hH_ht,slabHeight,stripDepth_on (hBside hp)] at he'
          change (0 : ℝ) / (d : ℝ) = (y.2 : ℝ) at he'; rw [zero_div] at he'
          linarith [show (1/4 : ℝ) ≤ (y.2 : ℝ) from hy.2.1]
        · have hp : ballToBase B y.1 = p := (congrArg Prod.fst ((boundaryCollar U).embedding.injective he)).symm
          have h1 : ‖y.1.val‖ = 1 := (ballToBase_frontier_iff B y.1).1 (hp.symm ▸ hpF)
          linarith [show ‖y.1.val‖ ≤ 1/2 from hy.1]
        · have he' := congrArg (slabHeight O i j) he
          rw [hH_ht,slabHeight,stripDepth_on (hBside hp),div_self hd.ne'] at he'
          linarith [show (y.2 : ℝ) ≤ 3/4 from hy.2.2]
      frontier_marked := ballSlab_frontier_marked O i B
      δ := 1/4
      δ_pos := by norm_num
      δ_lt_half := by norm_num
      low := H '' (univ ×ˢ {t : unitInterval | (t : ℝ) ≤ 1/4})
      high := H '' (univ ×ˢ {t : unitInterval | (3/4 : ℝ) ≤ (t : ℝ)})
      side := H '' ({u : Ball4 | 1/2 ≤ ‖u.val‖} ×ˢ univ)
      partition := ballSlab_partition O i B
      low_height := by rintro _ ⟨y,hy,rfl⟩; change slabHeight O i j (H y) ≤ 1/4; rw [hH_ht]; exact hy.2
      high_height := by rintro _ ⟨y,hy,rfl⟩; change 1 - 1/4 ≤ slabHeight O i j (H y); rw [hH_ht]; linarith [show (3/4 : ℝ) ≤ (y.2 : ℝ) from hy.2]
      low_descent := by rintro _ ⟨y,_,rfl⟩; rw [hV_df _ (ballSlabHomeo O i B y).property]; norm_num
      high_descent := by rintro _ ⟨y,_,rfl⟩; rw [hV_df _ (ballSlabHomeo O i B y).property]; norm_num
      side_unit := by rintro _ ⟨y,_,rfl⟩; exact hV_df _ (ballSlabHomeo O i B y).property
      low_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        have hmem_a : unitToWidth d hd y.2 ∈ Icc collarZero d :=
          ⟨show (0 : ℝ) ≤ (d : ℝ) * (y.2 : ℝ) from mul_nonneg hd.le y.2.property.1,
           show (d : ℝ) * (y.2 : ℝ) ≤ (d : ℝ) from mul_le_of_le_one_right hd.le y.2.property.2⟩
        have h0 : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) 0 = H y :=
          (hLine_eq y 0 (by linarith [y.2.property.1]) (by linarith [y.2.property.2])).trans
            (congrArg H (Prod.ext rfl (Subtype.ext (sub_zero _))))
        have hL : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) (y.2 : ℝ) ∈ S.lower := by
          refine ⟨(ballToBase B y.1,collarZero),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
          rw [hLine_eq y (y.2 : ℝ) (by linarith) (by linarith)]; dsimp only [H]; rw [ballSlabHomeo_val]
          exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by
            change (0 : ℝ) = (d : ℝ) * ((y.2 : ℝ) - (y.2 : ℝ)); ring)))
        have hI : Icc (0 : ℝ) (y.2 : ℝ) ⊆ Icc ((unitToWidth d hd y.2 : ℝ) / (d : ℝ) - 1) ((unitToWidth d hd y.2 : ℝ) / (d : ℝ)) := by
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact ⟨by linarith [hr.1,y.2.property.2],hr.2⟩
        refine ⟨(y.2 : ℝ),y.2.property.1,slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),h0,hL,
          fun r hr => ⟨(y.1,⟨(y.2 : ℝ) - r,⟨by linarith [hr.2],by linarith [hr.1,y.2.property.2]⟩⟩),
            ⟨trivial,by change (y.2 : ℝ) - r ≤ 1/4; linarith [hr.1,show (y.2 : ℝ) ≤ 1/4 from hy.2]⟩,
            (hLine_eq y r (by linarith [hr.2]) (by linarith [hr.1,y.2.property.2])).symm⟩,
          hV_ic _ (ballToBase_mem B y.1) _ hmem_a 0 (y.2 : ℝ) y.2.property.1 hI⟩
      high_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        have hmem_a : unitToWidth d hd y.2 ∈ Icc collarZero d :=
          ⟨show (0 : ℝ) ≤ (d : ℝ) * (y.2 : ℝ) from mul_nonneg hd.le y.2.property.1,
           show (d : ℝ) * (y.2 : ℝ) ≤ (d : ℝ) from mul_le_of_le_one_right hd.le y.2.property.2⟩
        have h0 : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) 0 = H y :=
          (hLine_eq y 0 (by linarith [y.2.property.1]) (by linarith [y.2.property.2])).trans
            (congrArg H (Prod.ext rfl (Subtype.ext (sub_zero _))))
        have hU : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) ((y.2 : ℝ) - 1) ∈ S.upper := by
          refine ⟨(ballToBase B y.1,d),⟨ballToBase_mem B y.1,rfl⟩,?_⟩
          rw [hLine_eq y ((y.2 : ℝ) - 1) (by linarith) (by linarith)]; dsimp only [H]; rw [ballSlabHomeo_val]
          exact congrArg (boundaryCollar U).map (Prod.ext rfl (Subtype.ext (by
            change (d : ℝ) = (d : ℝ) * ((y.2 : ℝ) - ((y.2 : ℝ) - 1)); ring)))
        have hI : Icc ((y.2 : ℝ) - 1) 0 ⊆ Icc ((unitToWidth d hd y.2 : ℝ) / (d : ℝ) - 1) ((unitToWidth d hd y.2 : ℝ) / (d : ℝ)) := by
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact ⟨hr.1,by linarith [hr.2,y.2.property.1]⟩
        refine ⟨(y.2 : ℝ) - 1,sub_nonpos.2 y.2.property.2,slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),h0,hU,
          fun r hr => ⟨(y.1,⟨(y.2 : ℝ) - r,⟨by linarith [hr.2,y.2.property.1],by linarith [hr.1]⟩⟩),
            ⟨trivial,by change (3/4 : ℝ) ≤ (y.2 : ℝ) - r; linarith [hr.2,show (3/4 : ℝ) ≤ (y.2 : ℝ) from hy.2]⟩,
            (hLine_eq y r (by linarith [hr.2,y.2.property.1]) (by linarith [hr.1])).symm⟩,
          hV_ic _ (ballToBase_mem B y.1) _ hmem_a ((y.2 : ℝ) - 1) 0 (sub_nonpos.2 y.2.property.2) hI⟩
      side_fiber := by
        rintro _ ⟨y,hy,rfl⟩
        have hmem_a : unitToWidth d hd y.2 ∈ Icc collarZero d :=
          ⟨show (0 : ℝ) ≤ (d : ℝ) * (y.2 : ℝ) from mul_nonneg hd.le y.2.property.1,
           show (d : ℝ) * (y.2 : ℝ) ≤ (d : ℝ) from mul_le_of_le_one_right hd.le y.2.property.2⟩
        have h0 : slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2) 0 = H y :=
          (hLine_eq y 0 (by linarith [y.2.property.1]) (by linarith [y.2.property.2])).trans
            (congrArg H (Prod.ext rfl (Subtype.ext (sub_zero _))))
        have hI : Icc ((y.2 : ℝ) - 1) (y.2 : ℝ) ⊆ Icc ((unitToWidth d hd y.2 : ℝ) / (d : ℝ) - 1) ((unitToWidth d hd y.2 : ℝ) / (d : ℝ)) := by
          intro r hr; change r ∈ Icc (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ) - 1) (((d : ℝ) * (y.2 : ℝ)) / (d : ℝ))
          rw [mul_div_cancel_left₀ _ hd.ne']; exact hr
        have hic : IsMIntegralCurveOn (I := fiveModel) (slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2))
            G.V (Icc (G.height (H y) - 1) (G.height (H y))) := by
          change IsMIntegralCurveOn (I := fiveModel) _ (toFiveField V) (Icc (slabHeight O i j (H y) - 1) (slabHeight O i j (H y)))
          rw [hH_ht]
          exact hV_ic _ (ballToBase_mem B y.1) _ hmem_a ((y.2 : ℝ) - 1) (y.2 : ℝ) (by linarith) hI
        refine ⟨slabLine O i (ballToBase B y.1) (unitToWidth d hd y.2),h0,
          fun r hr => by
            change r ∈ Icc (slabHeight O i j (H y) - 1) (slabHeight O i j (H y)) at hr; rw [hH_ht] at hr
            exact ⟨(y.1,⟨(y.2 : ℝ) - r,⟨by linarith [hr.2],by linarith [hr.1]⟩⟩),⟨hy.1,trivial⟩,
              (hLine_eq y r (by linarith [hr.2]) (by linarith [hr.1])).symm⟩,
          hic,
          fun r hr => by
            change r ∈ Icc (slabHeight O i j (H y) - 1) (slabHeight O i j (H y)) at hr; rw [hH_ht] at hr
            change slabHeight O i j _ = slabHeight O i j (H y) - r
            rw [hLine_eq y r (by linarith [hr.2]) (by linarith [hr.1]),hH_ht,hH_ht]⟩ }
  let y0 : BallCyl := (⟨0,by simp⟩,⟨1/2,by norm_num⟩)
  refine ⟨⟨ballSlab_piece O i B,ballSlab_lowerCollar O i B,ballSlab_upperCollar O i B,
    ballSlab_sideCollar O i B,G,Bnds⟩,rfl,H y0,?_,hH_ht y0,?_⟩
  · exact interior_maximal (by rintro _ ⟨y,_,rfl⟩; exact (ballSlabHomeo O i B y).property)
      (ballSlab_midOpen_isOpen O i B) ⟨y0,⟨by simp [midBallOpen,y0],by norm_num [midTimeOpen,y0]⟩,rfl⟩
  · rintro ⟨z,hz,he⟩; have := hH_inj he; subst this
    have : 1/2 ≤ ‖(0 : Euclidean4)‖ := hz.1; simp at this; linarith

end Poincare4D.H2N
