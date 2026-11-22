import GPLCompactTileStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

private theorem transition_differentiable {Z V : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : OrientedCharts V Z) (i j x : Z)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    DifferentiableAt ℝ ((C.chart j) ∘ (C.chart i).symm) (C.chart i x) := by
  let u := C.chart i
  let w := C.chart j
  have ho : IsOpen (u.target ∩ u.symm ⁻¹' w.source) := (u.symm.trans w).open_source
  have hx : u x ∈ u.target ∩ u.symm ⁻¹' w.source :=
    ⟨u.map_source hi, by change u.symm (u x) ∈ w.source; rwa [u.left_inv hi]⟩
  exact ((C.smooth_transition i j).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

/-- Differentiate the actual inverse identity on the open chart overlap. -/
private theorem transition_derivative_leftInverse {Z V : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : OrientedCharts V Z) (i j x : Z)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    Function.LeftInverse
      (fderiv ℝ ((C.chart i) ∘ (C.chart j).symm) (C.chart j x))
      (fderiv ℝ ((C.chart j) ∘ (C.chart i).symm) (C.chart i x)) := by
  let u := C.chart i
  let w := C.chart j
  let F := w ∘ u.symm
  let G := u ∘ w.symm
  have hF : DifferentiableAt ℝ F (u x) := transition_differentiable C i j x hi hj
  have hG : DifferentiableAt ℝ G (F (u x)) := by
    change DifferentiableAt ℝ G (w (u.symm (u x)))
    rw [u.left_inv hi]
    exact transition_differentiable C j i x hj hi
  have hout : u.symm (u x) ∈ w.source := by rw [u.left_inv hi]; exact hj
  have hlocal : G ∘ F =ᶠ[nhds (u x)] id := by
    filter_upwards [u.open_target.mem_nhds (u.map_source hi),
      (u.symm.continuousAt (u.map_source hi)).eventually (w.open_source.mem_nhds hout)] with z hz hw
    change u (w.symm (w (u.symm z))) = z
    rw [w.left_inv hw, u.right_inv hz]
  have he := (hG.hasFDerivAt.comp (u x) hF.hasFDerivAt).fderiv
  have hlin : (fderiv ℝ G (F (u x))).comp (fderiv ℝ F (u x)) =
      ContinuousLinearMap.id ℝ V := by
    rw [← he, hlocal.fderiv_eq, fderiv_id]
  have hbase : F (u x) = w x := by
    change w (u.symm (u x)) = w x
    rw [u.left_inv hi]
  rw [hbase] at hlin
  intro v
  exact congrArg (fun L : V →L[ℝ] V => L v) hlin

private theorem transition_derivative_bijective {Z V : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (C : OrientedCharts V Z) (i j x : Z)
    (hi : x ∈ (C.chart i).source) (hj : x ∈ (C.chart j).source) :
    Function.Bijective (fderiv ℝ ((C.chart j) ∘ (C.chart i).symm) (C.chart i x)) :=
  ⟨(transition_derivative_leftInverse C i j x hi hj).injective,
    (transition_derivative_leftInverse C j i x hj hi).surjective⟩

/-- Express the point-centred native derivative by actual source and ambient
transition derivatives and the common-chart derivative. -/
private theorem native_derivative_formula {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (M : IntersectionAmbient X) (U : OrientedCharts Plane A) (f : C(A, X))
    (a p : A) (j : M.Space) (y : X) (hy : f a = y)
    (ha : a ∈ U.regular) (hp : a ∈ (U.chart p).source)
    (hj : M.into y ∈ (M.charts.chart j).source)
    (Φ : Plane → FourSpace)
    (hΦd : DifferentiableAt ℝ Φ (U.chart p a))
    (hΦ : Φ =ᶠ[nhds (U.chart p a)] (M.charts.chart j) ∘ M.into ∘ f ∘ (U.chart p).symm) :
    fderiv ℝ (sheetCoordinates M U f a y) (U.chart a a) =
      (fderiv ℝ ((M.charts.chart (M.into y)) ∘ (M.charts.chart j).symm)
        (M.charts.chart j (M.into y))).comp
      ((fderiv ℝ Φ (U.chart p a)).comp
        (fderiv ℝ ((U.chart p) ∘ (U.chart a).symm) (U.chart a a))) := by
  let u := U.chart a
  let w := U.chart p
  let e := M.charts.chart j
  let c := M.charts.chart (M.into y)
  let A := w ∘ u.symm
  let B := c ∘ e.symm
  have hu := U.mem_source a ha
  have hc := M.charts.mem_source (M.into y) (M.charts.source_subset j hj)
  have hA : DifferentiableAt ℝ A (u a) := transition_differentiable U a p a hu hp
  have hB : DifferentiableAt ℝ B (e (M.into y)) :=
    transition_differentiable M.charts j (M.into y) (M.into y) hj hc
  have hAu : A (u a) = w a := by change w (u.symm (u a)) = w a; rw [u.left_inv hu]
  have hΦw : Φ (w a) = e (M.into y) := by
    have h := hΦ.eq_of_nhds
    change Φ (w a) = e (M.into (f (w.symm (w a)))) at h
    rwa [w.left_inv hp, hy] at h
  have hΦA : DifferentiableAt ℝ Φ (A (u a)) := by rwa [hAu]
  have hBΦ : DifferentiableAt ℝ B (Φ (A (u a))) := by rwa [hAu, hΦw]
  have hder := (hBΦ.hasFDerivAt.comp (u a) (hΦA.hasFDerivAt.comp (u a) hA.hasFDerivAt)).fderiv
  rw [hAu, hΦw] at hder
  have huw := u.symm.continuousAt (u.map_source hu)
  have hwp : u.symm (u a) ∈ w.source := by rwa [u.left_inv hu]
  have hxe : M.into (f (u.symm (u a))) ∈ e.source := by rwa [u.left_inv hu, hy]
  have hf := (M.into.continuous.comp f.continuous).continuousAt.comp huw
  have hf' : ContinuousAt (fun z => M.into (f (u.symm z))) (u a) := hf
  have hAΦ : ∀ᶠ z in nhds (u a), Φ (A z) = e (M.into (f (w.symm (A z)))) := by
    have hT : Filter.Tendsto A (nhds (u a)) (nhds (w a)) := hAu ▸ hA.continuousAt
    exact hT.eventually hΦ
  have heq : B ∘ (Φ ∘ A) =ᶠ[nhds (u a)] sheetCoordinates M U f a y := by
    filter_upwards [hAΦ, huw.eventually (w.open_source.mem_nhds hwp),
      hf'.eventually (e.open_source.mem_nhds hxe)] with z hz hw he
    change c (e.symm (Φ (A z))) = c (M.into (f (u.symm z)))
    rw [hz]
    change c (e.symm (e (M.into (f (w.symm (w (u.symm z))))))) = _
    rw [w.left_inv hw, e.left_inv he]
  exact heq.fderiv_eq.symm.trans hder

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space}

/-- Native transversality implies rank of these exact refreshed coordinate
germs. The source transition derivatives are surjective and the ambient
transition is the same on the two sheets. -/
private theorem piece_rank_of_native (p : Piece D S) (q : Piece D T)
    (hs : q.slot = p.slot) (z : E)
    (hp : z.1 ∈ p.parameterOpen) (hq : z.2 ∈ q.parameterOpen)
    (htr : TransverseAt S T ((S.source.chart p.center).symm z.1)
      ((T.source.chart q.center).symm z.2)) :
    SheetTransverse p.extension q.extension z.1 z.2 := by
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let a := u.symm z.1
  let b := w.symm z.2
  let y := f a
  let j := D.atlas.anchor p.slot
  let c := M.charts.chart j
  let L := fderiv ℝ ((M.charts.chart (M.into y)) ∘ c.symm) (c (M.into y))
  let R := fderiv ℝ (u ∘ (S.source.chart a).symm) (S.source.chart a a)
  let Q := fderiv ℝ (w ∘ (T.source.chart b).symm) (T.source.chart b b)
  have ha : a ∈ u.source := u.map_target (p.in_target hp)
  have hb : b ∈ w.source := w.map_target (q.in_target hq)
  have hf : u a = z.1 := u.right_inv (p.in_target hp)
  have hg : w b = z.2 := w.right_inv (q.in_target hq)
  have he : M.into y ∈ c.source := p.image_in_chart _ hp
  have h₁ : p.extension =ᶠ[nhds (u a)] c ∘ M.into ∘ f ∘ u.symm := by
    have h : u a ∈ p.parameterOpen := hf.symm ▸ hp
    filter_upwards [p.open_parameter.mem_nhds h] with s hps
    exact p.coordinates hps
  have h₂ : q.extension =ᶠ[nhds (w b)] c ∘ M.into ∘ g ∘ w.symm := by
    have h : w b ∈ q.parameterOpen := hg.symm ▸ hq
    filter_upwards [q.open_parameter.mem_nhds h] with s hqs
    have hh := q.coordinates hqs
    rwa [hs] at hh
  have hR : Function.Bijective R := transition_derivative_bijective S.source a p.center a
    (S.source.mem_source a htr.first_regular) ha
  have hQ : Function.Bijective Q := transition_derivative_bijective T.source b q.center b
    (T.source.mem_source b htr.second_regular) hb
  have hdF : fderiv ℝ (sheetCoordinates M S.source f a y) (S.source.chart a a) =
      L.comp ((fderiv ℝ p.extension z.1).comp R) := by
    rw [← hf]
    exact native_derivative_formula M S.source f a p.center j y rfl htr.first_regular ha he
      p.extension (p.smooth_extension.differentiable (by simp) _) h₁
  have hdG : fderiv ℝ (sheetCoordinates M T.source g b y) (T.source.chart b b) =
      L.comp ((fderiv ℝ q.extension z.2).comp Q) := by
    rw [← hg]
    exact native_derivative_formula M T.source g b q.center j y htr.incidence.symm htr.second_regular hb he
      q.extension (q.smooth_extension.differentiable (by simp) _) h₂
  have hN : Function.Injective (intersectionDerivative S T a b) :=
    derivative_injective_of_det_ne htr.determinant_ne
  unfold intersectionDerivative at hN
  change Function.Injective ((fderiv ℝ (sheetCoordinates M S.source f a y) (S.source.chart a a)).coprod
    (fderiv ℝ (sheetCoordinates M T.source g b y) (T.source.chart b b))) at hN
  rw [hdF, hdG] at hN
  apply det_ne_of_injective
  intro l r hh
  obtain ⟨l₁, hl₁⟩ := hR.2 l.1
  obtain ⟨r₁, hr₁⟩ := hR.2 r.1
  obtain ⟨l₂, hl₂⟩ := hQ.2 l.2
  obtain ⟨r₂, hr₂⟩ := hQ.2 r.2
  have heq : (L.comp ((fderiv ℝ p.extension z.1).comp R)).coprod
        (L.comp ((fderiv ℝ q.extension z.2).comp Q)) (l₁, l₂) =
      (L.comp ((fderiv ℝ p.extension z.1).comp R)).coprod
        (L.comp ((fderiv ℝ q.extension z.2).comp Q)) (r₁, r₂) := by
    simpa only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply,
      hl₁, hr₁, hl₂, hr₂, ← map_add] using congrArg L hh
  have hi := hN heq
  exact Prod.ext (hl₁.symm.trans ((congrArg (fun h : E => R h.1) hi).trans hr₁))
    (hl₂.symm.trans ((congrArg (fun h : E => Q h.2) hi).trans hr₂))

/-- A genuine tile on the whole product of the two compact chart images. Its
preparation is checked at actual incidences using the native derivative. -/
def preparedTileProduct (p : Piece D S) (q : Piece D T) (hs : q.slot = p.slot)
    (B₀ : Set B) (hB : IsCompact B₀) (hBq : B₀ ⊆ q.compactSet)
    (htr : ∀ a ∈ p.compactSet, ∀ b ∈ B₀, f a = g b → TransverseAt S T a b) :
    PreparedTile S T D where
  first := p
  second := q
  same_slot := hs
  pairs := ((S.source.chart p.center) '' p.compactSet) ×ˢ ((T.source.chart q.center) '' B₀)
  compact :=
    (p.compact.image_of_continuousOn ((S.source.chart p.center).continuousOn.mono p.in_source)).prod
      (hB.image_of_continuousOn ((T.source.chart q.center).continuousOn.mono (hBq.trans q.in_source)))
  source_pairs := fun _ hz => ⟨hz.1, image_mono hBq hz.2⟩
  prepared := by
    intro z hz hEq
    let u := S.source.chart p.center
    let w := T.source.chart q.center
    let c := M.charts.chart (D.atlas.anchor p.slot)
    have hp := p.parameter_cover hz.1
    have hq := q.parameter_cover (image_mono hBq hz.2)
    obtain ⟨a, ha, hea⟩ := hz.1
    obtain ⟨b, hb, heb⟩ := hz.2
    have hu : u.symm z.1 = a := by rw [← hea, u.left_inv (p.in_source ha)]
    have hw : w.symm z.2 = b := by rw [← heb, w.left_inv (q.in_source (hBq hb))]
    have haS := p.image_in_chart z.1 hp
    change M.into (f (u.symm z.1)) ∈ c.source at haS
    rw [hu] at haS
    have hbS := q.image_in_chart z.2 hq
    change M.into (g (w.symm z.2)) ∈ (M.charts.chart (D.atlas.anchor q.slot)).source at hbS
    rw [hw, hs] at hbS
    have haE := p.coordinates hp
    change p.extension z.1 = c (M.into (f (u.symm z.1))) at haE
    rw [hu] at haE
    have hbE := q.coordinates hq
    change q.extension z.2 = (M.charts.chart (D.atlas.anchor q.slot)) (M.into (g (w.symm z.2))) at hbE
    rw [hw, hs] at hbE
    have hab : f a = g b := M.embedding.injective
      (c.injOn haS hbS (haE.symm.trans (hEq.trans hbE)))
    apply piece_rank_of_native p q hs z hp hq
    change TransverseAt S T (u.symm z.1) (w.symm z.2)
    rw [hu, hw]
    exact htr a ha b hb hab

theorem preparedTileProduct_carries (p : Piece D S) (q : Piece D T) (hs : q.slot = p.slot)
    (B₀ : Set B) (hB : IsCompact B₀) (hBq : B₀ ⊆ q.compactSet)
    (htr : ∀ a ∈ p.compactSet, ∀ b ∈ B₀, f a = g b → TransverseAt S T a b)
    {a : A} {b : B} (ha : a ∈ p.compactSet) (hb : b ∈ B₀) :
    (preparedTileProduct p q hs B₀ hB hBq htr).carries a b :=
  ⟨p.in_source ha, q.in_source (hBq hb), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩⟩

end Poincare4D.GPL.Global
