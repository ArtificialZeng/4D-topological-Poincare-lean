import R11FReferenceBeltsR3

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Filter Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval Topology
open Section10Skeleton
open Section10SkeletonR2 (PlaneR2)

private def levelCoords : commonLevel ≃ₜ (unitInterval × ℝ) × Sphere2 where
  toFun p := ((p.val.1,p.val.2.1),p.val.2.2.2)
  invFun p := ⟨(p.1.1,p.1.2,1-p.1.1.val,p.2),by change p.1.1.val+(1-p.1.1.val)=1; ring⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext
        · have h := p.property
          change p.val.1.val+p.val.2.2.1=1 at h
          change 1-p.val.1.val=p.val.2.2.1
          linarith
        · rfl
  right_inv := fun _ => rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_const.sub (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
          continuous_snd))).subtype_mk ?_

private def clip (u : ℝ) : unitInterval :=
  ⟨max 0 (min 1 u),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private def horizontalRaw : OpenPartialHomeomorph (unitInterval × ℝ) (ℝ × ℝ) where
  toFun p := (p.1.val,p.2)
  invFun p := (clip p.1,p.2)
  source := {p | 0 < p.1.val ∧ p.1.val < 1} ∩
    {p | 1/2 < p.2 ∧ p.2 < 3/2}
  target := Ioo (0:ℝ) 1 ×ˢ Ioo (1/2:ℝ) (3/2)
  map_source' := fun _ hp => hp
  map_target' := by
    intro p hp
    have h : (clip p.1).val = p.1 := by
      change max 0 (min 1 p.1) = p.1
      rw [min_eq_right hp.1.2.le,max_eq_right hp.1.1.le]
    change (0 < (clip p.1).val ∧ (clip p.1).val < 1) ∧ _ 
    rw [h]
    exact hp
  left_inv' := by
    intro p hp
    have h : (clip p.1.val).val = p.1.val := by
      change max 0 (min 1 p.1.val) = p.1.val
      rw [min_eq_right hp.1.2.le,max_eq_right hp.1.1.le]
    exact Prod.ext (Subtype.ext h) rfl
  right_inv' := by
    intro p hp
    apply Prod.ext
    · change max 0 (min 1 p.1) = p.1
      rw [min_eq_right hp.1.2.le,max_eq_right hp.1.1.le]
    · rfl
  open_source := (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_Ioo.preimage continuous_snd)
  open_target := isOpen_Ioo.prod isOpen_Ioo
  continuousOn_toFun := (continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).continuousOn
  continuousOn_invFun := by
    have hc : Continuous clip :=
      (continuous_const.max (continuous_const.min continuous_id)).subtype_mk
        (fun u => (clip u).property)
    exact ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn

private def planeEquiv : (ℝ × ℝ) ≃L[ℝ] PlaneR2 :=
  (LinearEquiv.ofFinrankEq (ℝ × ℝ) PlaneR2 (by simp [Module.finrank_prod])).toContinuousLinearEquiv

private def horizontal : OpenPartialHomeomorph (unitInterval × ℝ) PlaneR2 :=
  horizontalRaw.trans ((Homeomorph.addRight (-(horizontalRaw (clock 1 half,1)))).trans
    planeEquiv.toHomeomorph).toOpenPartialHomeomorph

private theorem horizontal_center : horizontal (clock 1 half,1) = 0 := by
  change planeEquiv (horizontalRaw (clock 1 half,1) + - horizontalRaw (clock 1 half,1)) = 0
  rw [add_neg_cancel]
  exact planeEquiv.map_zero

private theorem horizontal_source : horizontal.source = horizontalRaw.source := by
  unfold horizontal
  rw [OpenPartialHomeomorph.trans_source]
  simp

private theorem horizontal_center_mem : (clock 1 half,(1:ℝ)) ∈ horizontal.source := by
  rw [horizontal_source]
  have hlo : 0 < (clock 1 half).val := by rw [clock_half]; positivity
  exact ⟨⟨hlo,clock_half_lt_one 1⟩,by norm_num,by norm_num⟩

/-- The reference X sheet has the exact common-level crossing from the
generated plus belt. Both local axes are full carriers on the chart. -/
theorem reference_transverse : modelTransverse (range (beltAt 1)) descender (beltAt 1 north) := by
  let c := chartAt PlaneR2 north
  let k := c.trans (Homeomorph.addRight (-c north)).toOpenPartialHomeomorph
  have hk : k.source = c.source := by simp [k]
  have hn : north ∈ k.source := by rw [hk]; exact mem_chart_source _ _
  have hz : k north = 0 := by change c north + -c north = 0; simp
  let hp := beltAt_level 1 (mem_range_self north)
  let p : commonLevel := ⟨beltAt 1 north,hp⟩
  let rev := levelCoords.trans (Homeomorph.prodComm (unitInterval × ℝ) Sphere2)
  let e := rev.toOpenPartialHomeomorph.trans (k.prod horizontal)
  have hr : rev p = (north,(clock 1 half,1)) := rfl
  refine ⟨hp,⟨⟨e,?_,?_,?_⟩⟩⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_univ _,?_⟩
    change rev p ∈ (k.prod horizontal).source
    rw [hr,OpenPartialHomeomorph.prod_source]
    exact ⟨hn,horizontal_center_mem⟩
  · change (k north,horizontal (clock 1 half,1)) = (0,0)
    rw [hz,horizontal_center]
  · intro y hy
    have hsrc : rev y ∈ (k.prod horizontal).source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.2
    rw [OpenPartialHomeomorph.prod_source] at hsrc
    have hh : (y.val.1,y.val.2.1) ∈ horizontalRaw.source := by
      rw [← horizontal_source]
      exact hsrc.2
    have ha : y.val ∈ range (beltAt 1) ↔ (y.val.1,y.val.2.1) = (clock 1 half,1) := by
      constructor
      · rintro ⟨s,hs⟩
        exact (congrArg (fun x : State => (x.1,x.2.1)) hs).symm
      · intro h
        refine ⟨y.val.2.2.2,?_⟩
        have hx := congrArg Prod.fst h
        have ht := congrArg Prod.snd h
        have hlev := y.property
        change y.val.1.val+y.val.2.2.1=1 at hlev
        have hyp : (clock 1 half).val = y.val.1.val := congrArg Subtype.val hx.symm
        have hrate : rate = y.val.2.2.1 := by unfold rate; linarith
        exact Prod.ext hx.symm (Prod.ext ht.symm (Prod.ext hrate rfl))
    have hg : y.val ∈ descender ↔ y.val.2.2.2 = north :=
      ⟨fun h => h.2.1,fun h => ⟨y.property,h,hh.2.1,hh.2.2⟩⟩
    change (y.val ∈ range (beltAt 1) ↔ horizontal (y.val.1,y.val.2.1)=0) ∧
      (y.val ∈ descender ↔ k y.val.2.2.2=0)
    refine ⟨ha.trans ?_,hg.trans ?_⟩
    · exact ⟨fun h => h.symm ▸ horizontal_center,
        fun h => horizontal.injOn hsrc.2 horizontal_center_mem (h.trans horizontal_center.symm)⟩
    · exact ⟨fun h => h.symm ▸ hz,fun h => k.injOn hsrc.1 hn (h.trans hz.symm)⟩

theorem model_final_pairing : FinalPairingR3 world () windows.belts := by
  intro i k a
  change descender ∩ range (windows.belts.belt i a) = descender ∩ range (ascender a) ∧
    (Sum.inr (Sum.inl ()) = a → ∀ p, descender ∩ range (ascender a) = {p} →
      modelTransverse (range (windows.belts.belt i a)) descender p)
  rw [model_belts_eq]
  refine ⟨rfl,?_⟩
  rintro rfl p hp
  change descender ∩ range (beltAt 1) = {p} at hp
  have he : ({p} : Set State) = {beltAt 1 north} := hp.symm.trans descender_pair_plus
  have h : p = beltAt 1 north := by
    have hm : p ∈ ({p} : Set State) := by simp
    rwa [he,mem_singleton_iff] at hm
  rw [h]
  exact reference_transverse

def modelOutput : H5OutputR3 world :=
  H5OutputR3.ofWindows () windows
    (fun i a => by
      rw [model_belts_eq]
      rcases a with j | (c | c)
      · exact (beltAt_embedding 3).isEmbedding
      · exact (beltAt_embedding 1).isEmbedding
      · exact (beltAt_embedding 2).isEmbedding)
    model_final_pairing

theorem retained_crossing_at_window_end :
    (modelOutput.belts.plus 0 ()).time north = 1 ∧
      descender ∩ range (modelOutput.belts.belt 0 (Sum.inr (Sum.inl ()))) = {beltAt 1 north} := by
  constructor
  · change ((modelBand 0).band.exitClock (plusSource_clear world () 0 ()) north).val * 1 = 1
    rw [model_exitClock]
    norm_num
  · change descender ∩ range (windows.belts.belt 0 (Sum.inr (Sum.inl ()))) = _
    rw [model_belts_eq]
    exact descender_pair_plus

theorem active_reference_h5OutputR3 :
    ∃ out : H5OutputR3 world,
      plusSource world out.b 0 () north ≠ rawPlus north ∧
      rawPlus north ∈ obstacles ∩ range rawPlus ∧
      (∀ t : ℝ, modelMap t (rawPlus north) ∉ commonLevel) ∧
      Tendsto (fun t : ℝ => modelMap t (rawPlus north)) atBot (nhds ((0,0,0,north) : State)) ∧
      Tendsto (fun t : ℝ => modelMap t (rawPlus north)) atTop (nhds ((1,0,0,north) : State)) := by
  refine ⟨modelOutput,?_,original_two_connector_hits.1,
    original_plus_never_arrives north,(original_connecting_orbit north).1,(original_connecting_orbit north).2⟩
  intro h
  change plusSource world () 0 () north = rawPlus north at h
  rw [plusSource_model] at h
  have e := congrArg (fun x : State => x.2.1) h
  change (1:ℝ)=0 at e
  norm_num at e

end Poincare4D.R11F.R3.Reference
