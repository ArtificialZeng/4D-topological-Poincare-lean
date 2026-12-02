import GPLFixedPlanStepStatements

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

/-- The tile-refresh argument for the actual smooth marked family, with
no centre-incidence requirement on the ambient chart of the move. -/
theorem PreparedTile.refresh_after_marked
    (I : PreparedTile S T D) {k : X ≃ₜ X}
    (S₁ : ImmersedSurface M (moved k f)) (hSame : S₁.source = S.source)
    (H : ℝ → M.Space ≃ₜ M.Space) (hsmooth : SmoothCharts M H)
    (hmark : ∀ y, M.into (k y) = H 1 (M.into y))
    (V : SupportedVariation P) (v : E) (hv : V.lift v = k)
    (hstable : I.preserves V v) :
    ∃ J : PreparedTile S₁ T D, J.pairs = I.pairs ∧ J.second = I.second ∧
      J.first.center = I.first.center ∧ J.first.slot = I.first.slot ∧
      J.first.compactSet =
        (S.source.chart I.first.center).symm '' (Prod.fst '' I.pairs) := by
  let p := I.first
  let q := I.second
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let f₁ := moved (k) f
  let c := M.charts.chart (D.atlas.anchor p.slot)
  let L := Prod.fst '' I.pairs
  let K := u.symm '' L
  have hpar {z : ℂ} (hz : z ∈ L) : z ∈ u '' p.compactSet := by
    obtain ⟨b, hb, rfl⟩ := hz
    exact (I.source_pairs hb).1
  have ht : L ⊆ u.target := fun _ hz => p.in_target (p.parameter_cover (hpar hz))
  have hK : IsCompact K :=
    (I.compact.image continuous_fst).image_of_continuousOn (u.continuousOn_symm.mono ht)
  have hsub : K ⊆ p.compactSet := by
    rintro a ⟨z, hz, rfl⟩
    obtain ⟨a₀, ha₀, rfl⟩ := hpar hz
    rwa [u.left_inv (p.in_source ha₀)]
  let p₀ : Piece D S := { p with
    compactSet := K
    compact := hK
    in_source := hsub.trans p.in_source
    parameter_cover := (image_mono hsub).trans p.parameter_cover
  }
  have hchart (a : A) (ha : a ∈ K) : H 1 (M.into (f a)) ∈ c.source := by
    obtain ⟨z, ⟨b, hb, rfl⟩, rfl⟩ := ha
    have h := (hstable b hb).1
    change M.into (V.lift v (f (u.symm b.1))) ∈ c.source at h
    rwa [hv, hmark] at h
  obtain ⟨p₁, hK₁, hc₁, hs₁⟩ :=
    refresh_firstPiece (S' := S₁) p₀ hSame H hsmooth
      (hmark) hchart
  have hu : S₁.source.chart p₁.center = u := by
    change S₁.source.chart p₁.center = S.source.chart p.center
    rw [hSame, hc₁]
  have hS₁ : q.slot = p₁.slot := I.same_slot.trans hs₁.symm
  have hNative := I.native_of_preserves V v hstable
  rw [hv] at hNative
  have hTrans := hNative S₁ hSame
  have hPair (b : E) (hb : b ∈ I.pairs) :
      b.1 ∈ (S₁.source.chart p₁.center) '' p₁.compactSet ∧
      b.2 ∈ w '' q.compactSet := by
    have hbL : b.1 ∈ L := ⟨b, hb, rfl⟩
    rw [hu, hK₁]
    exact ⟨⟨u.symm b.1, ⟨b.1, hbL, rfl⟩, u.right_inv (ht hbL)⟩, (I.source_pairs hb).2⟩
  refine ⟨{
    first := p₁
    second := q
    same_slot := hS₁
    pairs := I.pairs
    compact := I.compact
    source_pairs := hPair
    prepared := ?_
  }, rfl, rfl, hc₁, hs₁, hK₁⟩
  intro b hb hEq
  have hp := p₁.parameter_cover (hPair b hb).1
  have hq := q.parameter_cover (hPair b hb).2
  let z₁ := (S₁.source.chart p₁.center).symm b.1
  let z₂ := w.symm b.2
  let e := M.charts.chart (D.atlas.anchor p₁.slot)
  have hz₁ : M.into (f₁ z₁) ∈ e.source := p₁.image_in_chart b.1 hp
  have hz₂ : M.into (g z₂) ∈ e.source := by
    have h := q.image_in_chart b.2 hq
    rwa [hS₁] at h
  have he₁ : p₁.extension b.1 = e (M.into (f₁ z₁)) := p₁.coordinates hp
  have he₂ : q.extension b.2 = e (M.into (g z₂)) := by
    have h := q.coordinates hq
    rwa [hS₁] at h
  have hi : f₁ z₁ = g z₂ :=
    M.embedding.injective (e.injOn hz₁ hz₂ (he₁.symm.trans (hEq.trans he₂)))
  have hSource : u.symm b.1 = z₁ := by
    change u.symm b.1 = (S₁.source.chart p₁.center).symm b.1
    rw [hu]
  have hi' : f₁ (u.symm b.1) = g z₂ := by rwa [hSource]
  have hz := hTrans b hb hi'
  apply piece_rank_of_native p₁ q hS₁ b hp hq
  rw [hu]
  exact hz

/-- Convert actual transverse rank in the common chart to the native
point-centred determinant on the same two immersed surfaces. -/
theorem native_transverse_of_common_germs {k : X ≃ₜ X}
    (S₁ : ImmersedSurface M (moved k f)) (hSame : S₁.source = S.source)
    (p : Piece D S) (q : Piece D T)
    (a : A) (b : B) (ha : a ∈ p.compactSet) (hb : b ∈ q.compactSet)
    (j : M.Space) (hab : moved k f a = g b)
    (hy : M.into (g b) ∈ (M.charts.chart j).source)
    (F G : Plane → FourSpace)
    (hdF : DifferentiableAt ℝ F (S.source.chart p.center a))
    (hdG : DifferentiableAt ℝ G (T.source.chart q.center b))
    (hF : F =ᶠ[nhds (S.source.chart p.center a)]
      (M.charts.chart j) ∘ M.into ∘ moved k f ∘ (S.source.chart p.center).symm)
    (hG : G =ᶠ[nhds (T.source.chart q.center b)]
      (M.charts.chart j) ∘ M.into ∘ g ∘ (T.source.chart q.center).symm)
    (htr : SheetTransverse F G (S.source.chart p.center a) (T.source.chart q.center b)) :
    TransverseAt S₁ T a b := by
  let z := S.source.chart p.center a
  let w := T.source.chart q.center b
  let y := g b
  let L := fderiv ℝ ((M.charts.chart (M.into y)) ∘ (M.charts.chart j).symm)
    (M.charts.chart j (M.into y))
  let R := fderiv ℝ ((S.source.chart p.center) ∘ (S.source.chart a).symm) (S.source.chart a a)
  let Q := fderiv ℝ ((T.source.chart q.center) ∘ (T.source.chart b).symm) (T.source.chart b b)
  have hSa := S.source.source_subset p.center (p.in_source ha)
  have hTb := T.source.source_subset q.center (q.in_source hb)
  have hL : Function.Bijective L := transition_derivative_bijective M.charts j (M.into y) (M.into y)
    hy (M.charts.mem_source _ (M.charts.source_subset _ hy))
  have hR : Function.Bijective R := transition_derivative_bijective S.source a p.center a
    (S.source.mem_source a hSa) (p.in_source ha)
  have hQ : Function.Bijective Q := transition_derivative_bijective T.source b q.center b
    (T.source.mem_source b hTb) (q.in_source hb)
  have hda : fderiv ℝ (sheetCoordinates M S.source (moved k f) a y)
        (S.source.chart a a) = L.comp ((fderiv ℝ F z).comp R) :=
    native_derivative_formula M S.source (moved k f) a p.center j y hab hSa
      (p.in_source ha) hy F hdF hF
  have hdb : fderiv ℝ (sheetCoordinates M T.source g b y)
        (T.source.chart b b) = L.comp ((fderiv ℝ G w).comp Q) :=
    native_derivative_formula M T.source g b q.center j y rfl hTb
      (q.in_source hb) hy G hdG hG
  have hI : Function.Injective ((fderiv ℝ F z).coprod (fderiv ℝ G w)) :=
    derivative_injective_of_det_ne htr
  refine ⟨by rwa [hSame], hTb, hab, ?_⟩
  unfold intersectionDerivative
  rw [hSame, hab, hda, hdb]
  apply det_ne_of_injective
  intro m n hmn
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ← map_add] at hmn
  have hpre : (R m.1, Q m.2) = (R n.1, Q n.2) := hI (hL.1 hmn)
  exact Prod.ext (hR.1 (congrArg Prod.fst hpre)) (hQ.1 (congrArg Prod.snd hpre))

end Poincare4D.GPL.Global
