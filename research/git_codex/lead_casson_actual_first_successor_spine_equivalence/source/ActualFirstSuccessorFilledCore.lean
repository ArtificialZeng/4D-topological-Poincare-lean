import ActualFirstSuccessorCircleTrace
import ActualFirstSuccessorDiskCone

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkCoreGraph FiniteKinkFundamentalGroup FinitePinchedNullity

variable (T : LevelTree) (v : Vertex T 6)

local notation "N" => T.kinkCount 6 v
local notation "W" => BranchVertex T v 1
local notation "Q" => FirstFilledCircleParent T v
local notation "ι₀" => firstCircleIndex T v
local notation "μ" => firstCircleMark T v

def firstPortEquiv : W ≃ Fin N :=
  Equiv.ofBijective (firstPort T v) ⟨firstPort_injective T v,firstPort_surjective T v⟩

def firstCircleConeMap (w : W) : C(FirstCircleCone,Q) :=
  mappingCylinderDesc firstCircleConst
    ⟨fun p => cell ι₀ μ (mappingCylinderProduct ι₀ ((w,p.1),p.2)),
      (cell ι₀ μ).continuous.comp ((mappingCylinderProduct ι₀).continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩
    (ContinuousMap.const Unit (cell ι₀ μ (mappingCylinderOriginal ι₀ w)))
    (fun z => by
      change cell ι₀ μ (mappingCylinderProduct ι₀ ((w,z),0)) =
        cell ι₀ μ (mappingCylinderOriginal ι₀ w)
      rw [mappingCylinder_seam]
      rfl)

theorem firstCircleConeMap_rim (w : W) (z : loopCircle) :
    firstCircleConeMap T v w (freeEnd firstCircleConst z) =
      lower ι₀ μ (pinchedCircle N (firstPort T v w) z) :=
  seam ι₀ μ (w,z)

def firstPortMotion (k : Fin N) (u : I) (a : FirstCircleCone) : Q :=
  firstCircleConeMap T v ((firstPortEquiv T v).symm k) (firstCircleConeMotion (u,a))

theorem firstPortMotion_fixed (k : Fin N) (u : I) :
    firstPortMotion T v k u firstCircleConeRim =
      lower ι₀ μ (pinchedCircle N k 0) := by
  rw [firstPortMotion,firstCircleConeMotion_fixed,firstCircleConeRim,firstCircleConeMap_rim]
  exact congrArg (fun j => lower ι₀ μ (pinchedCircle N j 0)) ((firstPortEquiv T v).apply_symm_apply k)

def firstAxisMotionPiece : ∀ i : Option (Fin N), C(motionPiece N i,Q)
  | none => ⟨fun p => lower ι₀ μ (quotientMap N p.val.2),
      (lower ι₀ μ).continuous.comp ((quotientMap N).continuous.comp
        (continuous_snd.comp continuous_subtype_val))⟩
  | some k => ⟨fun p => firstPortMotion T v k p.val.1
        (freeEnd firstCircleConst ((loopParameter k p.val.2 : ℝ) : loopCircle)),
      (firstCircleConeMap T v ((firstPortEquiv T v).symm k)).continuous.comp
        (firstCircleConeMotion.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((freeEnd firstCircleConst).continuous.comp
              ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp
                ((continuous_loopParameter k).comp
                  (continuous_snd.comp continuous_subtype_val)))))))⟩

private theorem firstAxisMotion_piece_overlap (k : Fin N) (u : I) (s : AxisInterval N)
    (hb : s ∈ bridgePiece N) (hs : (s : ℝ) ∈ loopSegment k) :
    firstPortMotion T v k u (freeEnd firstCircleConst ((loopParameter k s : ℝ) : loopCircle)) =
      lower ι₀ μ (quotientMap N s) := by
  have he : pinchedCircle N k ((loopParameter k s : ℝ) : loopCircle) = quotientMap N s := by
    rw [pinchedCircle_interval,parameterPoint_loopParameter k s hs]
  have hz : (loopParameter k s : loopCircle) = 0 := by
    rcases hb k with h | h
    · have h0 : (loopParameter k s : ℝ) = 0 := by
        rw [loopParameter_of_mem k s hs]
        have h₀ := hs.1
        change loopLeft k.val ≤ (s : ℝ) at h₀
        linarith
      rw [h0]
      rfl
    · have h1 : (loopParameter k s : ℝ) = 1 := by
        rw [loopParameter_of_mem k s hs]
        have h₁ := hs.2
        change (s : ℝ) ≤ loopRight k.val at h₁
        unfold loopLeft loopRight at *
        linarith
      rw [h1]
      exact AddCircle.coe_period (1 : ℝ)
  rw [← he, hz]
  exact firstPortMotion_fixed T v k u

private theorem firstAxisMotion_compatible (i j : Option (Fin N)) (p : I × AxisInterval N)
    (hi : p ∈ motionPiece N i) (hj : p ∈ motionPiece N j) :
    firstAxisMotionPiece T v i ⟨p,hi⟩ = firstAxisMotionPiece T v j ⟨p,hj⟩ := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some k => exact (firstAxisMotion_piece_overlap T v k p.1 p.2 hi hj).symm
  | some k =>
    cases j with
    | none => exact firstAxisMotion_piece_overlap T v k p.1 p.2 hj hi
    | some j =>
      by_cases h : k = j
      · subst j
        rfl
      · exact (disjoint_left.mp (disjoint_loopSegments N h) hi hj).elim

def firstAxisMotion : C(I × AxisInterval N,Q) :=
  ContinuousMap.liftClosedCover (motionPiece N) (firstAxisMotionPiece T v)
    (firstAxisMotion_compatible T v) (motionPiece_cover N) (isClosed_motionPiece N) (locallyFinite_of_finite _)

theorem firstAxisMotion_loop (k : Fin N) (u : I) (s : AxisInterval N)
    (hs : (s : ℝ) ∈ loopSegment k) :
    firstAxisMotion T v (u,s) =
      firstPortMotion T v k u (freeEnd firstCircleConst ((loopParameter k s : ℝ) : loopCircle)) :=
  ContinuousMap.liftClosedCover_coe (i := some k) ⟨(u,s),hs⟩

theorem firstAxisMotion_bridge (u : I) (s : AxisInterval N) (hs : s ∈ bridgePiece N) :
    firstAxisMotion T v (u,s) = lower ι₀ μ (quotientMap N s) :=
  ContinuousMap.liftClosedCover_coe (i := none) ⟨(u,s),hs⟩

theorem firstAxisMotion_centers (u : I) (k : Fin N) (b : Bool) :
    firstAxisMotion T v (u,centerParameter (k,b)) = lower ι₀ μ (pinchedCircle N k 0) := by
  rw [firstAxisMotion_loop T v k u _ (center_mem_loopSegment k b)]
  cases b
  · have h := loopParameter_parameterPoint k (1 : I)
    rw [parameterPoint_one] at h
    rw [h]
    change firstPortMotion T v k u (freeEnd firstCircleConst ((1:ℝ) : loopCircle)) = _
    rw [AddCircle.coe_period]
    exact firstPortMotion_fixed T v k u
  · have h := loopParameter_parameterPoint k (0 : I)
    rw [parameterPoint_zero] at h
    rw [h]
    exact firstPortMotion_fixed T v k u

def firstCircleParentMotion : C(I × PinchedInterval N,Q) :=
  ⟨fun p => Quotient.lift (fun s => firstAxisMotion T v (p.1,s))
    (by
      intro s t h
      rcases h with rfl | ⟨k,b,rfl,rfl⟩
      · rfl
      · rw [firstAxisMotion_centers,firstAxisMotion_centers]) p.2,
    isQuotientMap_quotient_mk'.continuous_lift_prod_right (firstAxisMotion T v).continuous⟩

theorem firstCircleParentMotion_mark (u : I) (w : W) (z : loopCircle) :
    firstCircleParentMotion T v (u,μ (w,z)) =
      firstCircleConeMap T v w (firstCircleConeMotion (u,freeEnd firstCircleConst z)) := by
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  change firstCircleParentMotion T v (u,pinchedCircle N (firstPort T v w) ((t : ℝ) : loopCircle)) = _
  rw [pinchedCircle_interval]
  change firstAxisMotion T v (u,parameterPoint N (firstPort T v w) t) = _
  rw [firstAxisMotion_loop _ _ _ _ _ (parameterPoint_mem_segment _ _),loopParameter_parameterPoint,
    firstPortMotion]
  change firstCircleConeMap T v ((firstPortEquiv T v).symm (firstPortEquiv T v w)) _ = _
  rw [Equiv.symm_apply_apply]

theorem firstCircleParentMotion_zero (p : PinchedInterval N) :
    firstCircleParentMotion T v (0,p) = lower ι₀ μ p := by
  induction p using Quotient.inductionOn with
  | _ s =>
    change firstAxisMotion T v (0,s) = lower ι₀ μ (quotientMap N s)
    rcases source_cases s with h | ⟨k,h⟩
    · exact firstAxisMotion_bridge T v 0 s h
    · rw [firstAxisMotion_loop T v k 0 s h,firstPortMotion,Homotopy.apply_zero]
      simp only [ContinuousMap.id_apply,firstCircleConeMap_rim]
      have hs := (firstPortEquiv T v).apply_symm_apply k
      change firstPort T v ((firstPortEquiv T v).symm k) = k at hs
      rw [hs,pinchedCircle_interval,parameterPoint_loopParameter k s h]

def firstCircleParentEndAxis : C(AxisInterval N,Q) :=
  (firstAxisMotion T v).comp ⟨fun s => (1,s),continuous_const.prodMk continuous_id⟩

theorem firstCircleParentEndAxis_segment (k : Fin N) (s : AxisInterval N)
    (hs : (s : ℝ) ∈ loopSegment k) :
    firstCircleParentEndAxis T v s = lower ι₀ μ (pinchedCircle N k 0) := by
  change firstAxisMotion T v (1,s) = _
  rw [firstAxisMotion_loop T v k 1 s hs,firstPortMotion,Homotopy.apply_one]
  exact (firstCircleConeMap_rim T v _ 0).trans
    (congrArg (fun j => lower ι₀ μ (pinchedCircle N j 0)) ((firstPortEquiv T v).apply_symm_apply k))

private theorem firstCircleParentEndAxis_factors :
    FactorsThrough (firstCircleParentEndAxis T v) (collapseAxis N) := by
    intro s t h
    have he : collapse N (s : ℝ) = collapse N (t : ℝ) := congrArg Subtype.val h
    rcases collapse_fibers N he with he | ⟨k,hs,ht⟩
    · exact congrArg (firstCircleParentEndAxis T v) (Subtype.ext he)
    · rw [firstCircleParentEndAxis_segment T v k s hs,firstCircleParentEndAxis_segment T v k t ht]

def firstCircleBackboneMap : C(CollapsedRange N,Q) :=
  (isQuotientMap_collapseAxis N).lift (firstCircleParentEndAxis T v)
    (firstCircleParentEndAxis_factors T v)

theorem firstCircleBackboneMap_axis (s : AxisInterval N) :
    firstCircleBackboneMap T v (collapseAxis N s) = firstCircleParentEndAxis T v s :=
  DFunLike.congr_fun ((isQuotientMap_collapseAxis N).lift_comp (firstCircleParentEndAxis T v) (firstCircleParentEndAxis_factors T v)) s

theorem firstCircleParentMotion_one (p : PinchedInterval N) :
    firstCircleParentMotion T v (1,p) = firstCircleBackboneMap T v (collapseQuotient N p) := by
  induction p using Quotient.inductionOn with
  | _ s => exact (firstCircleBackboneMap_axis T v s).symm

def firstCirclePortBackbone (w : W) : CollapsedRange N :=
  collapseAxis N (parameterPoint N (firstPort T v w) 0)

theorem firstCircleMark_collapse (a : FirstCircleTrace T v) :
    collapseQuotient N (μ a) = firstCirclePortBackbone T v a.1 := by
  rcases a with ⟨w,z⟩
  obtain ⟨t,rfl⟩ := unitInterval_to_loopCircle_surjective z
  change collapseQuotient N (pinchedCircle N (firstPort T v w) ((t:ℝ) : loopCircle)) = _
  rw [pinchedCircle_interval,collapseQuotient_mk]
  apply Subtype.ext
  exact collapse_same_segment N (firstPort T v w) (parameterPoint_mem_segment _ _)
    (parameterPoint_mem_segment _ _)

def firstCircleCoreProjection : C(Q,CollapsedRange N) := by
  let F : C(MappingCylinder ι₀,CollapsedRange N) := mappingCylinderDesc ι₀
    ⟨fun p => firstCirclePortBackbone T v p.1.1,
      (show Continuous (firstCirclePortBackbone T v) from continuous_of_discreteTopology).comp
        (continuous_fst.comp continuous_fst)⟩
    ⟨firstCirclePortBackbone T v,continuous_of_discreteTopology⟩
    (fun _ => rfl)
  have h (a : FirstCircleTrace T v) : F (freeEnd ι₀ a) = collapseQuotient N (μ a) :=
    (firstCircleMark_collapse T v a).symm
  exact ⟨Quot.lift (Sum.elim F (collapseQuotient N)) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact h a
      · exact (h a).symm),
    continuous_adjunction_lift _ _ _ (F.continuous.sumElim (collapseQuotient N).continuous)⟩

private def circleConeMotionMap (w : W) : C(I × FirstCircleCone,Q) :=
  (firstCircleConeMap T v w).comp firstCircleConeMotion.toContinuousMap

private def circleCylinderMotion : C(I × MappingCylinder ι₀,Q) := by
  let F : C(I × (FirstCircleTrace T v × I),Q) :=
    ⟨fun p => circleConeMotionMap T v p.2.1.1
        (p.1,mappingCylinderProduct firstCircleConst (p.2.1.2,p.2.2)), by
      let e : I × ((W × loopCircle) × I) ≃ₜ W × (I × (loopCircle × I)) :=
        ((Homeomorph.refl I).prodCongr (Homeomorph.prodAssoc W loopCircle I)).trans
          ((Homeomorph.prodAssoc I W (loopCircle × I)).symm.trans
          (((Homeomorph.prodComm I W).prodCongr (Homeomorph.refl (loopCircle × I))).trans
            (Homeomorph.prodAssoc W I (loopCircle × I))))
      change Continuous ((fun p : W × (I × (loopCircle × I)) =>
        circleConeMotionMap T v p.1 (p.2.1,mappingCylinderProduct firstCircleConst p.2.2)) ∘ e)
      apply Continuous.comp _ e.continuous
      rw [continuous_prod_of_discrete_left]
      exact fun w => (circleConeMotionMap T v w).continuous.comp
        (continuous_fst.prodMk ((mappingCylinderProduct firstCircleConst).continuous.comp continuous_snd))⟩
  let G : C(I × W,Q) :=
    ⟨fun p => circleConeMotionMap T v p.2 (p.1,mappingCylinderOriginal firstCircleConst ()), by
      change Continuous ((fun q : W × I => circleConeMotionMap T v q.1
        (q.2,mappingCylinderOriginal firstCircleConst ())) ∘ Prod.swap)
      apply Continuous.comp _ continuous_swap
      rw [continuous_prod_of_discrete_left]
      exact fun w => (circleConeMotionMap T v w).continuous.comp (continuous_id.prodMk continuous_const)⟩
  exact ParametricAdjunction.desc (fun a : FirstCircleTrace T v => (a,(0:I))) ι₀ F G (fun u a => by
    change circleConeMotionMap T v a.1 (u,mappingCylinderProduct firstCircleConst (a.2,0)) =
      circleConeMotionMap T v a.1 (u,mappingCylinderOriginal firstCircleConst ())
    rw [mappingCylinder_seam])

def firstFilledCircleMotion : C(I × Q,Q) :=
  ParametricAdjunction.desc (freeEnd ι₀) μ (circleCylinderMotion T v) (firstCircleParentMotion T v)
    (fun u a => (firstCircleParentMotion_mark T v u a.1 a.2).symm)

theorem firstCircleBackboneMap_port (w : W) :
    firstCircleBackboneMap T v (firstCirclePortBackbone T v w) =
      firstCircleConeMap T v w firstCircleConeRim := by
  rw [firstCirclePortBackbone,firstCircleBackboneMap_axis,
    firstCircleParentEndAxis_segment T v _ _ (parameterPoint_mem_segment _ _),
    firstCircleConeRim,firstCircleConeMap_rim]

def firstFilledCircleCollapse :
    (ContinuousMap.id Q).Homotopy
      ((firstCircleBackboneMap T v).comp (firstCircleCoreProjection T v)) where
  toFun := firstFilledCircleMotion T v
  continuous_toFun := (firstFilledCircleMotion T v).continuous
  map_zero_left p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · induction p using Quot.ind with
        | mk p =>
          rcases p with ⟨⟨w,z⟩,t⟩ | w
          · change firstCircleConeMap T v w (firstCircleConeMotion
              (0,mappingCylinderProduct firstCircleConst (z,t))) = _
            rw [Homotopy.apply_zero]
            rfl
          · change firstCircleConeMap T v w (firstCircleConeMotion
              (0,mappingCylinderOriginal firstCircleConst ())) = _
            rw [Homotopy.apply_zero]
            rfl
      · exact firstCircleParentMotion_zero T v p
  map_one_left p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with p | p
      · induction p using Quot.ind with
        | mk p =>
          rcases p with ⟨⟨w,z⟩,t⟩ | w
          · change firstCircleConeMap T v w (firstCircleConeMotion
              (1,mappingCylinderProduct firstCircleConst (z,t))) =
                firstCircleBackboneMap T v (firstCirclePortBackbone T v w)
            rw [Homotopy.apply_one,firstCircleBackboneMap_port]
            rfl
          · change firstCircleConeMap T v w (firstCircleConeMotion
              (1,mappingCylinderOriginal firstCircleConst ())) =
                firstCircleBackboneMap T v (firstCirclePortBackbone T v w)
            rw [Homotopy.apply_one,firstCircleBackboneMap_port]
            rfl
      · exact firstCircleParentMotion_one T v p

theorem firstFilledCircleParent_contractible : ContractibleSpace Q := by
  apply (contractible_iff_id_nullhomotopic Q).mpr
  obtain ⟨p,hp⟩ := ((id_nullhomotopic (CollapsedRange N)).comp_right
    (firstCircleBackboneMap T v)).comp_left (firstCircleCoreProjection T v)
  exact ⟨p,(show (ContinuousMap.id Q).Homotopic _ from ⟨firstFilledCircleCollapse T v⟩).trans hp⟩

theorem firstFilledParent_contractible : ContractibleSpace (FirstFilledParent T v) := by
  let _ := firstFilledCircleParent_contractible T v
  exact (firstFilledParentCircleEquiv T v).contractibleSpace

end Poincare4D.ActualMitosis
