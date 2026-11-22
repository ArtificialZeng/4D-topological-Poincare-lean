import GPLFixedSardFamily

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
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g} {P : Problem D S T}

/-- Each original tile has an honest open domain for the jointly smooth
literal first native read, containing its full zero-parameter fibre. -/
theorem PreparedTile.native_read_domain (I : PreparedTile S T D) (V : SupportedVariation P) :
    let u := S.source.chart I.first.center
    let c := M.charts.chart (D.atlas.anchor I.first.slot)
    ∃ O : Set (E × ℂ), IsOpen O ∧ ({0} : Set E) ×ˢ (Prod.fst '' I.pairs) ⊆ O ∧
      (∀ vz ∈ O, M.into (moved (V.lift vz.1) f (u.symm vz.2)) ∈ c.source) ∧
      (∀ v ∈ V.parameters, ∀ z ∈ Prod.fst '' I.pairs,
        M.into (moved (V.lift v) f (u.symm z)) ∈ c.source → (v, z) ∈ O) ∧
      ContDiffOn ℝ ∞ (fun vz : E × ℂ =>
        c (M.into (moved (V.lift vz.1) f (u.symm vz.2)))) O := by
  let p := I.first
  let u := S.source.chart p.center
  let j := D.atlas.anchor p.slot
  let c := M.charts.chart j
  let read : ℂ → M.Space := M.into ∘ f ∘ u.symm
  let act : E × E → E := fun vz => c (V.H vz.1 (c.symm vz.2))
  let newPoint : E × ℂ → M.Space := fun vz => V.H vz.1 (read vz.2)
  let F : E × ℂ → E := c ∘ newPoint
  let O₀ : Set (E × ℂ) := Prod.fst ⁻¹' V.parameters ∩ Prod.snd ⁻¹' p.parameterOpen
  let O := O₀ ∩ newPoint ⁻¹' c.source
  let K := Prod.fst '' I.pairs
  have hparam (z : ℂ) (hz : z ∈ K) : z ∈ p.parameterOpen := by
    obtain ⟨a, ha, rfl⟩ := hz
    exact p.parameter_cover (I.source_pairs ha).1
  have hread : ContinuousOn read p.parameterOpen :=
    (M.into.continuous.comp f.continuous).comp_continuousOn
      (u.continuousOn_symm.mono p.in_target)
  have hnew : ContinuousOn newPoint O₀ :=
    V.joint.comp_continuousOn
      (continuous_fst.continuousOn.prodMk
        (hread.comp continuous_snd.continuousOn (fun _ hz => hz.2)))
  have hO₀ : IsOpen O₀ :=
    (V.parameters_open.preimage continuous_fst).inter (p.open_parameter.preimage continuous_snd)
  have hO : IsOpen O := hnew.isOpen_inter_preimage hO₀ c.open_source
  have h0 : ({0} : Set E) ×ˢ K ⊆ O := by
    rintro ⟨v, z⟩ ⟨hv, hz⟩
    have hv0 : v = 0 := hv
    subst v
    have hpz := hparam z hz
    refine ⟨⟨V.zero_mem, hpz⟩, ?_⟩
    change V.H 0 (read z) ∈ c.source
    rw [V.initial]
    exact p.image_in_chart z hpz
  have hF : ContDiffOn ℝ ∞ F O := by
    intro vz hvz
    have ho : read vz.2 ∈ c.source := p.image_in_chart vz.2 hvz.1.2
    have hn : V.H vz.1 (read vz.2) ∈ c.source := hvz.2
    have he : p.extension vz.2 = c (read vz.2) := p.coordinates hvz.1.2
    have ha : ContDiffAt ℝ ∞ act (vz.1, c (read vz.2)) :=
      V.smooth_chart vz.1 hvz.1.1 j (read vz.2) ho hn
    rw [← he] at ha
    have hpull : ContDiff ℝ ∞ (fun y : E × ℂ => (y.1, p.extension y.2)) :=
      contDiff_fst.prodMk (p.smooth_extension.comp contDiff_snd)
    apply ((ha.comp vz hpull.contDiffAt).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [(p.open_parameter.preimage continuous_snd).mem_nhds hvz.1.2] with y hy
    have hy' : y.2 ∈ p.parameterOpen := hy
    have he' : p.extension y.2 = c (read y.2) := p.coordinates hy'
    have ho' : read y.2 ∈ c.source := p.image_in_chart y.2 hy'
    change c (V.H y.1 (read y.2)) = c (V.H y.1 (c.symm (p.extension y.2)))
    rw [he', c.left_inv ho']
  have hmark (vz : E × ℂ) :
      M.into (moved (V.lift vz.1) f (u.symm vz.2)) = newPoint vz :=
    V.marking vz.1 (f (u.symm vz.2))
  refine ⟨O, hO, h0, (fun vz hvz => ?_), (fun v hv z hz hchart => ?_), ?_⟩
  · change M.into (moved (V.lift vz.1) f (u.symm vz.2)) ∈ c.source
    rw [hmark]
    exact hvz.2
  · have he : M.into (moved (V.lift v) f (u.symm z)) = newPoint (v, z) := hmark (v, z)
    rw [he] at hchart
    exact ⟨⟨hv, hparam z hz⟩, hchart⟩
  · change ContDiffOn ℝ ∞ (fun vz : E × ℂ =>
      c (M.into (moved (V.lift vz.1) f (u.symm vz.2)))) O
    have he : (fun vz : E × ℂ => c (M.into (moved (V.lift vz.1) f (u.symm vz.2)))) = F :=
      funext (fun vz => congrArg c (hmark vz))
    rw [he]
    exact hF

/-- Transfer the actual post-move common-chart rank to the point-centred
native determinant on every pair in the prepared tile. -/
theorem PreparedTile.native_of_preserves (I : PreparedTile S T D) (V : SupportedVariation P)
    (v : E) (hpres : I.preserves V v)
    (S' : ImmersedSurface M (moved (V.lift v) f)) (hSame : S'.source = S.source) :
    I.nativePreserves S' := by
  intro z hz hi
  let p := I.first
  let q := I.second
  let u := S.source.chart p.center
  let w := T.source.chart q.center
  let j := D.atlas.anchor p.slot
  let c := M.charts.chart j
  let a := u.symm z.1
  let b := w.symm z.2
  let y := g b
  let f' := moved (V.lift v) f
  let F : Plane → FourSpace := c ∘ M.into ∘ f' ∘ u.symm
  let G : Plane → FourSpace := c ∘ M.into ∘ g ∘ w.symm
  have hab : f' a = g b := hi
  have hfsource : M.into (f' a) ∈ c.source := (hpres z hz).1
  have he : M.into y ∈ c.source := by rwa [hab] at hfsource
  have ht : SheetTransverse F G z.1 z.2 := (hpres z hz).2 hi
  have hJ : Function.Injective ((fderiv ℝ F z.1).coprod (fderiv ℝ G z.2)) :=
    derivative_injective_of_det_ne ht
  have hF : DifferentiableAt ℝ F z.1 := by
    by_contra h
    have hzero := fderiv_zero_of_not_differentiableAt h
    have heq : ((fderiv ℝ F z.1).coprod (fderiv ℝ G z.2)) ((1 : ℂ), 0) =
        ((fderiv ℝ F z.1).coprod (fderiv ℝ G z.2)) (0, 0) := by
      simp [hzero, ContinuousLinearMap.coprod_apply]
    exact one_ne_zero (congrArg Prod.fst (hJ heq))
  have hG : DifferentiableAt ℝ G z.2 := by
    by_contra h
    have hzero := fderiv_zero_of_not_differentiableAt h
    have heq : ((fderiv ℝ F z.1).coprod (fderiv ℝ G z.2)) (0, (1 : ℂ)) =
        ((fderiv ℝ F z.1).coprod (fderiv ℝ G z.2)) (0, 0) := by
      simp [hzero, ContinuousLinearMap.coprod_apply]
    exact one_ne_zero (congrArg Prod.snd (hJ heq))
  have hz₁ : z.1 ∈ u.target := p.in_target (p.parameter_cover (I.source_pairs hz).1)
  have hz₂ : z.2 ∈ w.target := q.in_target (q.parameter_cover (I.source_pairs hz).2)
  have ha : a ∈ u.source := u.map_target hz₁
  have hb : b ∈ w.source := w.map_target hz₂
  have hSa : a ∈ S.source.regular := S.source.source_subset p.center ha
  have hTb : b ∈ T.source.regular := T.source.source_subset q.center hb
  have hAz : u a = z.1 := u.right_inv hz₁
  have hBz : w b = z.2 := w.right_inv hz₂
  let L := fderiv ℝ ((M.charts.chart (M.into y)) ∘ c.symm) (c (M.into y))
  let R := fderiv ℝ (u ∘ (S.source.chart a).symm) (S.source.chart a a)
  let Q := fderiv ℝ (w ∘ (T.source.chart b).symm) (T.source.chart b b)
  have hL : Function.Bijective L := transition_derivative_bijective M.charts j (M.into y)
    (M.into y) he (M.charts.mem_source _ (M.charts.source_subset j he))
  have hR : Function.Bijective R :=
    transition_derivative_bijective S.source a p.center a (S.source.mem_source a hSa) ha
  have hQ : Function.Bijective Q :=
    transition_derivative_bijective T.source b q.center b (T.source.mem_source b hTb) hb
  have hfD : fderiv ℝ (sheetCoordinates M S.source f' a y) (S.source.chart a a) =
      L.comp ((fderiv ℝ F z.1).comp R) := by
    rw [← hAz]
    exact native_derivative_formula M S.source f' a p.center j y hab hSa ha he F
      (hAz.symm ▸ hF) (Filter.EventuallyEq.rfl)
  have hgD : fderiv ℝ (sheetCoordinates M T.source g b y) (T.source.chart b b) =
      L.comp ((fderiv ℝ G z.2).comp Q) := by
    rw [← hBz]
    exact native_derivative_formula M T.source g b q.center j y rfl hTb hb he G
      (hBz.symm ▸ hG) (Filter.EventuallyEq.rfl)
  change TransverseAt S' T a b
  refine ⟨by rwa [hSame], hTb, hab, ?_⟩
  unfold intersectionDerivative
  rw [hSame, hab, hfD, hgD]
  apply det_ne_of_injective
  intro m n hmn
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ← map_add] at hmn
  have hh : (R m.1, Q m.2) = (R n.1, Q n.2) := hJ (hL.1 hmn)
  exact Prod.ext (hR.1 (congrArg Prod.fst hh)) (hQ.1 (congrArg Prod.snd hh))

end Poincare4D.GPL.Global
