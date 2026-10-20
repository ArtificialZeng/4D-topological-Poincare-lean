import ActualWholeCalibratedHalfhandleLaws

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHalfhandleSeparation
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U)

/-- CP1: separation of the two actual whole bottom half-handle images follows
from disjointness of the original closed physical tube ranges.  The same
literal ambient `W` is used, with possibly different bottom levels, endpoints,
tube parameters, collars and retimings. -/
theorem bottom_images_disjoint
    {D₁ D₂ : Set P} {p₁ q₁ p₂ q₂ : P}
    {T₁ : RegularArcTube D₁ p₁ q₁} {T₂ : RegularArcTube D₂ p₂ q₂}
    {a₁ a₂ : ℝ}
    {C₁ : CollaredNeatTube T₁ R.bottom_function a₁
      {x | bottom (U:Set P) x ∈ retained {y | a₁ ≤ R.function y}}}
    {C₂ : CollaredNeatTube T₂ R.bottom_function a₂
      {x | bottom (U:Set P) x ∈ retained {y | a₂ ≤ R.function y}}}
    {H₁ : RetainedHalfspaceChart C₁ R.function (bottom (U:Set P))}
    {H₂ : RetainedHalfspaceChart C₂ R.function (bottom (U:Set P))}
    (F₁ : BottomWholeCalibratedHalfhandle R C₁ H₁)
    (F₂ : BottomWholeCalibratedHalfhandle R C₂ H₂)
    (hC : Disjoint (range C₁.neat.map) (range C₂.neat.map)) :
    Disjoint (range F₁.map) (range F₂.map) := by
  rw [Set.disjoint_left] at hC ⊢
  rintro a ⟨q₁, rfl⟩ ⟨q₂, heq⟩
  refine hC (F₁.native_base_range q₁) ?_
  rw [show (F₁.map q₁).val.1 = (F₂.map q₂).val.1 from
    (congrArg (fun w : CappedCylinder (U:Set P) => w.val.1) heq).symm]
  exact F₂.native_base_range q₂

/-- CP2: separation of the two actual whole top half-handle images, where the
native base is the actual `U`-valued original tube point.  Equality of `W`
points first gives equality of the ambient `P` coordinates and then, by
`Subtype.ext`, equality of the actual `U` points, so original closed-tube
disjointness genuinely separates the entire `W` images. -/
theorem top_images_disjoint
    {D₁ D₂ : Set U} {p₁ q₁ p₂ q₂ : U}
    {T₁ : RegularArcTube D₁ p₁ q₁} {T₂ : RegularArcTube D₂ p₂ q₂}
    {a₁ a₂ : ℝ}
    {C₁ : CollaredNeatTube T₁ R.top_function a₁
      {x | top (U:Set P) x ∈ retained {y | a₁ ≤ R.function y}}}
    {C₂ : CollaredNeatTube T₂ R.top_function a₂
      {x | top (U:Set P) x ∈ retained {y | a₂ ≤ R.function y}}}
    {H₁ : RetainedHalfspaceChart C₁ R.function (top (U:Set P))}
    {H₂ : RetainedHalfspaceChart C₂ R.function (top (U:Set P))}
    (F₁ : TopWholeCalibratedHalfhandle R C₁ H₁)
    (F₂ : TopWholeCalibratedHalfhandle R C₂ H₂)
    (hC : Disjoint (range C₁.neat.map) (range C₂.neat.map)) :
    Disjoint (range F₁.map) (range F₂.map) := by
  rw [Set.disjoint_left] at hC ⊢
  rintro a ⟨q₁, rfl⟩ ⟨q₂, heq⟩
  have hbase : F₁.base_point q₁ = F₂.base_point q₂ := by
    apply Subtype.ext
    calc
      (F₁.base_point q₁).val = (F₁.map q₁).val.1 := (F₁.native_base q₁).symm
      _ = (F₂.map q₂).val.1 :=
        (congrArg (fun w : CappedCylinder (U:Set P) => w.val.1) heq).symm
      _ = (F₂.base_point q₂).val := F₂.native_base q₂
  refine hC (F₁.base_original_range q₁) ?_
  rw [hbase]
  exact F₂.base_original_range q₂

/-- CP3: the actual bottom and top whole images are automatically disjoint on
the same literal `W`, with no cross-end physical disjointness hypothesis.  The
exact native times `width*s` and `1 - width*s`, together with `width < 1/2`,
put every bottom point strictly below time `1/2` and every top point strictly
above it. -/
theorem bottom_top_images_disjoint
    {Db : Set P} {pb qb : P} {Tb : RegularArcTube Db pb qb} {ab : ℝ}
    {Cb : CollaredNeatTube Tb R.bottom_function ab
      {x | bottom (U:Set P) x ∈ retained {y | ab ≤ R.function y}}}
    {Hb : RetainedHalfspaceChart Cb R.function (bottom (U:Set P))}
    (Fb : BottomWholeCalibratedHalfhandle R Cb Hb)
    {Dt : Set U} {pt qt : U} {Tt : RegularArcTube Dt pt qt} {atop : ℝ}
    {Ct : CollaredNeatTube Tt R.top_function atop
      {x | top (U:Set P) x ∈ retained {y | atop ≤ R.function y}}}
    {Ht : RetainedHalfspaceChart Ct R.function (top (U:Set P))}
    (Ft : TopWholeCalibratedHalfhandle R Ct Ht) :
    Disjoint (range Fb.map) (range Ft.map) := by
  rw [Set.disjoint_left]
  rintro a ⟨q₁, rfl⟩ ⟨q₂, heq⟩
  have ht : ((Ft.map q₂).val.2 : ℝ) = ((Fb.map q₁).val.2 : ℝ) :=
    congrArg (fun w : CappedCylinder (U:Set P) => ((w.val.2 : unitInterval) : ℝ)) heq
  rw [Ft.native_time, Fb.native_time] at ht
  have hb : Fb.parameters.width * (q₁.2 : ℝ) < 1 / 2 := by
    have hs : (q₁.2 : ℝ) ≤ 1 := q₁.2.property.2
    have hw : 0 < Fb.parameters.width := Fb.parameters.width_pos
    have hle : Fb.parameters.width * (q₁.2 : ℝ) ≤ Fb.parameters.width := by
      simpa using mul_le_mul_of_nonneg_left hs hw.le
    exact hle.trans_lt Fb.parameters.width_small
  have htop : 1 / 2 < 1 - Ft.parameters.width * (q₂.2 : ℝ) := by
    have hs : (q₂.2 : ℝ) ≤ 1 := q₂.2.property.2
    have hw : 0 < Ft.parameters.width := Ft.parameters.width_pos
    have hle : Ft.parameters.width * (q₂.2 : ℝ) ≤ Ft.parameters.width := by
      simpa using mul_le_mul_of_nonneg_left hs hw.le
    linarith [hle.trans_lt Ft.parameters.width_small]
  linarith

/-- CP4: finite-family producer for the actual finite handle exchange.  From
already supplied actual bottom/top tubes, collars, saved charts, signed
original axis derivatives, and the existing pairwise-disjoint original closed
physical tube ranges on each physical end, choose the whole calibrated
half-handles internally and return both actual families together with the
single `PairwiseDisjoint` family of whole `W` ranges indexed by `Sum Ib Jt`.
The cross pairs are discharged by CP3 and need no cross-end source input.
The original zero faces and the exact positive native times are preserved. -/
theorem finite_whole_halfhandle_separation
    {Ib Jt : Type} [Fintype Ib] [Fintype Jt]
    {Db : Ib → Set P} {pb qb : Ib → P}
    (Tb : ∀ i, RegularArcTube (Db i) (pb i) (qb i))
    (ab : Ib → ℝ)
    (Cb : ∀ i, CollaredNeatTube (Tb i) R.bottom_function (ab i)
      {x | bottom (U:Set P) x ∈ retained {y | ab i ≤ R.function y}})
    (Hb : ∀ i, RetainedHalfspaceChart (Cb i) R.function (bottom (U:Set P)))
    (hdb0 : ∀ i, deriv (fun t => R.bottom_function ((Tb i).center t)) 0 < 0)
    (hdb1 : ∀ i, 0 < deriv (fun t => R.bottom_function ((Tb i).center t)) 1)
    (hCb : Pairwise fun (i : Ib) (j : Ib) =>
      Disjoint (range (Cb i).neat.map) (range (Cb j).neat.map))
    {Dt : Jt → Set U} {pt qt : Jt → U}
    (Tt : ∀ j : Jt, RegularArcTube (Dt j) (pt j) (qt j))
    (atop : Jt → ℝ)
    (Ct : ∀ j : Jt, CollaredNeatTube (Tt j) R.top_function (atop j)
      {x | top (U:Set P) x ∈ retained {y | atop j ≤ R.function y}})
    (Ht : ∀ j : Jt, RetainedHalfspaceChart (Ct j) R.function (top (U:Set P)))
    (hdt0 : ∀ j : Jt, deriv (fun t => R.top_function ((Tt j).center t)) 0 < 0)
    (hdt1 : ∀ j : Jt, 0 < deriv (fun t => R.top_function ((Tt j).center t)) 1)
    (hCt : Pairwise fun (i : Jt) (j : Jt) =>
      Disjoint (range (Ct i).neat.map) (range (Ct j).neat.map)) :
    ∃ Fb : ∀ i : Ib, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i),
      ∃ Ft : ∀ j : Jt, TopWholeCalibratedHalfhandle R (Ct j) (Ht j),
        (∀ i (z : ClosedArcTubeDomain (Fb i).base.radius),
          (Fb i).map (z, 0) = bottom (U:Set P)
            ((Cb i).neat.map
              (NeatTubeAmbientChart.tubeDomainInclusion (Fb i).base.radius_le z))) ∧
        (∀ j (z : ClosedArcTubeDomain (Ft j).base.radius),
          (Ft j).map (z, 0) = top (U:Set P)
            ((Ct j).neat.map
              (NeatTubeAmbientChart.tubeDomainInclusion (Ft j).base.radius_le z))) ∧
        (∀ i (q : WholeHalfHandleDomain (Fb i).base.radius),
          ((Fb i).map q).val.2 = (Fb i).parameters.width * (q.2 : ℝ)) ∧
        (∀ j (q : WholeHalfHandleDomain (Ft j).base.radius),
          ((Ft j).map q).val.2 = 1 - (Ft j).parameters.width * (q.2 : ℝ)) ∧
        (∀ i, 0 < (Fb i).parameters.width) ∧
        (∀ j, 0 < (Ft j).parameters.width) ∧
        Set.univ.PairwiseDisjoint (fun s : Sum Ib Jt =>
          match s with
          | Sum.inl i => range (Fb i).map
          | Sum.inr j => range (Ft j).map) := by
  classical
  let Fb : ∀ i, BottomWholeCalibratedHalfhandle R (Cb i) (Hb i) := fun i =>
    Classical.choice
      (exists_original_bottom_whole_calibrated_halfhandle R
        (Cb i) (Hb i) (hdb0 i) (hdb1 i))
  let Ft : ∀ j, TopWholeCalibratedHalfhandle R (Ct j) (Ht j) := fun j =>
    Classical.choice
      (exists_original_top_whole_calibrated_halfhandle R
        (Ct j) (Ht j) (hdt0 j) (hdt1 j))
  refine ⟨Fb, Ft, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i z
    exact (Fb i).zero_original z
  · intro j z
    exact (Ft j).zero_original z
  · intro i q
    exact (Fb i).native_time q
  · intro j q
    exact (Ft j).native_time q
  · intro i
    exact (Fb i).parameters.width_pos
  · intro j
    exact (Ft j).parameters.width_pos
  · intro s _ t _ hst
    rcases s with i | j <;> rcases t with i' | j'
    · exact bottom_images_disjoint R (Fb i) (Fb i')
        (hCb (fun h => hst (by rw [h])))
    · exact bottom_top_images_disjoint R (Fb i) (Ft j')
    · exact (bottom_top_images_disjoint R (Fb i') (Ft j)).symm
    · exact top_images_disjoint R (Ft j) (Ft j')
        (hCt (fun h => hst (by rw [h])))

end Poincare4D.ActualWholeHalfhandleSeparation
