import GPLOneCommonMove

noncomputable section
set_option autoImplicit false
open Set Topology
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
  {S : ImmersedSurface M f} {T : ImmersedSurface M g}
  {P : Problem D S T} {x : M.Space} {C : CommonCapture P x} {ε : ℝ}

/-- Transfer the active common-chart rank to the point-centred native charts. -/
theorem OneCommonMove.transverseAt (W : OneCommonMove C ε) (a : A) (b : B)
    (hab : moved (W.lift 1) f a = g b) (hy : M.into (g b) ∈ C.moveNeighborhood W.r) :
    TransverseAt W.immersion T a b := by
  obtain ⟨ha, hb, i, j, hai, hbj, _, _, htr, hF, hG⟩ := W.active a b hab hy
  let p := C.first.piece i
  let q := C.second.piece j
  let F := movedSheet p.extension (W.ρ ∘ p.extension) W.v
  let G := q.extension
  let z := S.source.chart p.center a
  let w := T.source.chart q.center b
  let j₀ := D.atlas.anchor C.slot
  let y := g b
  let L := fderiv ℝ ((M.charts.chart (M.into y)) ∘ (M.charts.chart j₀).symm)
    (M.charts.chart j₀ (M.into y))
  let R := fderiv ℝ ((S.source.chart p.center) ∘ (S.source.chart a).symm) (S.source.chart a a)
  let Q := fderiv ℝ ((T.source.chart q.center) ∘ (T.source.chart b).symm) (T.source.chart b b)
  have hSa := P.first.regular ha
  have hTb := P.second.regular hb
  have he : M.into y ∈ (M.charts.chart j₀).source := hy.1
  have hl : Function.Bijective L := transition_derivative_bijective M.charts j₀ (M.into y) (M.into y)
    he (M.charts.mem_source _ (M.charts.source_subset _ he))
  have hR : Function.Bijective R :=
    transition_derivative_bijective S.source a p.center a (S.source.mem_source a hSa) (p.in_source hai)
  have hQ : Function.Bijective Q :=
    transition_derivative_bijective T.source b q.center b (T.source.mem_source b hTb) (q.in_source hbj)
  have hFd : DifferentiableAt ℝ F z := movedSheet_differentiable
    (p.smooth_extension.differentiable (by simp))
    ((W.cutoff.1.comp p.smooth_extension).differentiable (by simp)) W.v z
  have hGd : DifferentiableAt ℝ G w := q.smooth_extension.differentiable (by simp) w
  have hda : fderiv ℝ (sheetCoordinates M S.source (moved (W.lift 1) f) a y)
        (S.source.chart a a) = L.comp ((fderiv ℝ F z).comp R) :=
    native_derivative_formula M S.source (moved (W.lift 1) f) a p.center j₀ y hab hSa
      (p.in_source hai) he F hFd hF
  have hdb : fderiv ℝ (sheetCoordinates M T.source g b y)
        (T.source.chart b b) = L.comp ((fderiv ℝ G w).comp Q) :=
    native_derivative_formula M T.source g b q.center j₀ y rfl hTb
      (q.in_source hbj) he G hGd hG
  have hI : Function.Injective ((fderiv ℝ F z).coprod (fderiv ℝ G w)) :=
    derivative_injective_of_det_ne htr
  refine ⟨by rwa [W.same_source], hTb, hab, ?_⟩
  unfold intersectionDerivative
  rw [W.same_source, hab, hda, hdb]
  apply det_ne_of_injective
  intro m n hmn
  simp only [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.comp_apply, ← map_add] at hmn
  have hpre : (R m.1, Q m.2) = (R n.1, Q n.2) := hI (hl.1 hmn)
  exact Prod.ext (hR.1 (congrArg Prod.fst hpre)) (hQ.1 (congrArg Prod.snd hpre))

/-- One supported move with native transversality at every true hit in the inner neighborhood. -/
theorem oneCommonNative_holds (P : Problem D S T) (x : M.Space) (ε : ℝ) :
    oneCommonNativeTarget P x ε := by
  intro hx ha hb hε
  obtain ⟨C, ⟨W⟩⟩ := oneCommonMove_holds P x ε hx ha hb hε
  exact ⟨C, W, W.transverseAt⟩

end Poincare4D.GPL.Global
