import H3TargetR2
import H3CornerChart

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2
  (IntersectionAmbient ImmersedSurface sheetCoordinates intersectionDerivative)

namespace Poincare4D.H3.OriginalCorner

variable {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
  {M : IntersectionAmbient X} {f : C(A, X)}

def orientedReadDomain (F : ImmersedSurface M f) (a : A) (q : X) : Set ℂ :=
  (F.source.chart a).target ∩
    (M.into ∘ f ∘ (F.source.chart a).symm) ⁻¹' (M.charts.chart (M.into q)).source

theorem orientedReadDomain_open (F : ImmersedSurface M f) (a : A) (q : X) :
    IsOpen (orientedReadDomain F a q) :=
  ((M.into.continuous.comp f.continuous).comp_continuousOn
    (F.source.chart a).symm.continuousOn).isOpen_inter_preimage
    (F.source.chart a).open_target (M.charts.chart (M.into q)).open_source

theorem orientedRead_smooth (F : ImmersedSurface M f) (a : A) (q : X) :
    ContDiffOn ℝ ∞ (sheetCoordinates M F.source f a q) (orientedReadDomain F a q) := by
  intro z hz
  let c := F.source.chart a
  let p := c.symm z
  let cp := F.source.chart p
  let y := M.into (f p)
  let e := M.charts.chart (M.into q)
  let ey := M.charts.chart y
  have hp : p ∈ c.source := c.map_target hz.1
  have hpr : p ∈ F.source.regular := F.source.source_subset a hp
  have hcp : p ∈ cp.source := F.source.mem_source p hpr
  have hey : y ∈ ey.source := M.charts.mem_source y (F.image_regular p hpr)
  have he : y ∈ e.source := hz.2
  have hcs : ContinuousAt c.symm z :=
    c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hz.1)
  have hcps : ContinuousAt (M.into ∘ f ∘ c.symm) z :=
    (M.into.continuous.comp f.continuous).continuousAt.comp hcs
  let sourceChange : ℂ → ℂ := cp ∘ c.symm
  let ambientChange : Four → Four := e ∘ ey.symm
  let inside := sheetCoordinates M F.source f p (f p)
  have hSource : ContDiffAt ℝ ∞ sourceChange z :=
    (F.source.smooth_transition a p).contDiffAt
      ((c.isOpen_inter_preimage_symm cp.open_source).mem_nhds ⟨hz.1, hcp⟩)
  have hInside : ContDiffAt ℝ ∞ inside (sourceChange z) := F.smooth p hpr
  have hAt : inside (sourceChange z) = ey y := by
    change ey (M.into (f (cp.symm (cp p)))) = ey y
    rw [cp.left_inv hcp]
  have hAmbient : ContDiffAt ℝ ∞ ambientChange (inside (sourceChange z)) := by
    rw [hAt]
    exact (M.charts.smooth_transition y (M.into q)).contDiffAt
      ((ey.isOpen_inter_preimage_symm e.open_source).mem_nhds
        ⟨ey.map_source hey, by
          change ey.symm (ey y) ∈ e.source
          rwa [ey.left_inv hey]⟩)
  have hEq : sheetCoordinates M F.source f a q =ᶠ[𝓝 z] ambientChange ∘ inside ∘ sourceChange := by
    filter_upwards [hcs.preimage_mem_nhds (cp.open_source.mem_nhds hcp),
      hcps.preimage_mem_nhds (ey.open_source.mem_nhds hey)] with w hw hw'
    have hw₁ : c.symm w ∈ cp.source := hw
    have hw₂ : M.into (f (c.symm w)) ∈ ey.source := hw'
    change e (M.into (f (c.symm w))) =
      e (ey.symm (ey (M.into (f (cp.symm (cp (c.symm w)))))))
    rw [cp.left_inv hw₁, ey.left_inv hw₂]
  exact ((hAmbient.comp z (hInside.comp z hSource)).congr_of_eventuallyEq hEq).contDiffWithinAt

end Poincare4D.H3.OriginalCorner

namespace Poincare4D.H3.OriginalCorner
open Poincare4D.Section10Skeleton (W Sphere2)

abbrev EuclideanChange (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞

/-- The literal read under compatible source and ambient chart changes on an
open neighborhood. The ambient change is common to both branches. -/
structure ReadChange (K : EuclideanChange Four) (old new : ℂ → Four)
    (oldRoom : Set ℂ) (xOld xNew : ℂ) where
  source : EuclideanChange ℂ
  room : Set ℂ
  room_open : IsOpen room
  center : xNew ∈ room
  in_source : room ⊆ source.source
  center_eq : source xNew = xOld
  in_old : MapsTo source room oldRoom
  in_ambient : MapsTo (old ∘ source) room K.source
  formula : EqOn new (K ∘ old ∘ source) room

theorem ReadChange.smooth {K : EuclideanChange Four} {old new : ℂ → Four}
    {V : Set ℂ} {x y : ℂ} (C : ReadChange K old new V x y)
    (h : ContDiffOn ℝ ∞ old V) : ContDiffOn ℝ ∞ new C.room := by
  have hsrc : ContDiffOn ℝ ∞ C.source C.room :=
    (C.source.contMDiffOn.mono C.in_source).contDiffOn
  exact (K.contMDiffOn.contDiffOn.comp (h.comp hsrc C.in_old) C.in_ambient).congr C.formula

private theorem euclideanChangeDerivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : EuclideanChange V) {x : V} (hx : x ∈ e.source) :
    ∃ L : V ≃L[ℝ] V, HasFDerivAt e L.toContinuousLinearMap x := by
  let m := PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ e hx
  let L : V ≃L[ℝ] V := m.mfderivToContinuousLinearEquiv (by simp)
  have he : L.toContinuousLinearMap = fderiv ℝ e x := by
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) e x : V →L[ℝ] V) = _
    rw [mfderiv_eq_fderiv]
    rfl
  refine ⟨L, ?_⟩
  rw [he]
  exact ((e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).contDiffAt.differentiableAt
    (by simp)).hasFDerivAt

private theorem ReadChange.derivative {K : EuclideanChange Four} {old new : ℂ → Four}
    {V : Set ℂ} {x y : ℂ} (C : ReadChange K old new V x y)
    (h : HasFDerivAt old (fderiv ℝ old x) x)
    {H : Four ≃L[ℝ] Four} (hH : HasFDerivAt K H.toContinuousLinearMap (old x)) :
    ∃ L : ℂ ≃L[ℝ] ℂ,
      fderiv ℝ new y = H.toContinuousLinearMap.comp ((fderiv ℝ old x).comp L.toContinuousLinearMap) := by
  obtain ⟨L, hL⟩ := euclideanChangeDerivative C.source (C.in_source C.center)
  have ho : HasFDerivAt old (fderiv ℝ old x) (C.source y) := C.center_eq.symm ▸ h
  have hK : HasFDerivAt K H.toContinuousLinearMap ((old ∘ C.source) y) := by
    change HasFDerivAt K H.toContinuousLinearMap (old (C.source y))
    rwa [C.center_eq]
  have hcomp := hK.comp y (ho.comp y hL)
  refine ⟨L, ?_⟩
  exact (hcomp.congr_of_eventuallyEq (C.formula.eventuallyEq_of_mem (C.room_open.mem_nhds
    C.center))).fderiv

section Sheets
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
  {S : Set (W U)} [ChartedSpace (EuclideanHalfSpace 4) S] {κ ι : Type}
  {d : κ → C(Sphere2, S)} {a : ι → C(Sphere2, S)}
  {M : IntersectionAmbient S}

/-- If the R2 oriented sheets are supplied on these very maps, compatible
actual chart changes provide the required native smooth and transverse germs. -/
theorem nativeGerms_of_orientedSheets (O : OrientedSheets M d a) {k : κ} {j : ι}
    (p : SheetHit d a k j) (χd χa : OriginalSheetPair.NativeChart) (x y : ℂ)
    (e : LevelChart (S := S)) (hq : d k p.x ∈ e.source)
    (hi : (𝓡∂ 4).IsInteriorPoint (d k p.x)) (K : EuclideanChange Four)
    (D : ReadChange K (sheetCoordinates M (O.D k).source (d k) p.x (d k p.x))
      (e ∘ d k ∘ χd.e.symm) (orientedReadDomain (O.D k) p.x (d k p.x))
      ((O.D k).source.chart p.x p.x) x)
    (A : ReadChange K (sheetCoordinates M (O.A j).source (a j) p.y (d k p.x))
      (e ∘ a j ∘ χa.e.symm) (orientedReadDomain (O.A j) p.y (d k p.x))
      ((O.A j).source.chart p.y p.y) y) :
    ∃ G : SheetGerms (d k ∘ χd.e.symm) (a j ∘ χa.e.symm) x y (d k p.x), G.chart = e := by
  let f := sheetCoordinates M (O.D k).source (d k) p.x (d k p.x)
  let g := sheetCoordinates M (O.A j).source (a j) p.y (d k p.x)
  let u := (O.D k).source.chart p.x p.x
  let v := (O.A j).source.chart p.y p.y
  have hm : u ∈ orientedReadDomain (O.D k) p.x (d k p.x) := by
    have h := D.in_old D.center
    change D.source x ∈ _ at h
    rwa [D.center_eq] at h
  have hn : v ∈ orientedReadDomain (O.A j) p.y (d k p.x) := by
    have h := A.in_old A.center
    change A.source y ∈ _ at h
    rwa [A.center_eq] at h
  have hfs := orientedRead_smooth (O.D k) p.x (d k p.x)
  have hgs := orientedRead_smooth (O.A j) p.y (d k p.x)
  have hf := ((hfs.contDiffAt ((orientedReadDomain_open (O.D k) p.x _).mem_nhds hm)).differentiableAt
    (by simp)).hasFDerivAt
  have hg := ((hgs.contDiffAt ((orientedReadDomain_open (O.A j) p.y _).mem_nhds hn)).differentiableAt
    (by simp)).hasFDerivAt
  have hK : f u ∈ K.source := by
    have h := D.in_ambient D.center
    change f (D.source x) ∈ K.source at h
    rwa [D.center_eq] at h
  have hfg : f u = g v := by
    unfold f g u v sheetCoordinates
    simp only [Function.comp_apply,
      (O.D k).source.chart p.x |>.left_inv ((O.D k).source.mem_source p.x (O.D_regular k p.x)),
      (O.A j).source.chart p.y |>.left_inv ((O.A j).source.mem_source p.y (O.A_regular j p.y)),
      p.equal]
  obtain ⟨H, hH⟩ := euclideanChangeDerivative K hK
  obtain ⟨LD, hLD⟩ := D.derivative hf hH
  obtain ⟨LA, hLA⟩ := A.derivative hg (hfg ▸ hH)
  let J := (fderiv ℝ f u).coprod (fderiv ℝ g v)
  have hdet : LinearMap.det J.toLinearMap ≠ 0 := (O.transverse k j p).determinant_ne
  have hunit : IsUnit J := ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr
    ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  obtain ⟨J', hJ'⟩ := hunit
  let L := (LD.prodCongr LA).trans ((ContinuousLinearEquiv.ofUnit J').trans H)
  refine ⟨⟨e, hq, hi, D.room, A.room, D.room_open, A.room_open, D.center, A.center,
    D.smooth hfs, A.smooth hgs, ⟨L, ?_⟩⟩, rfl⟩
  change L.toContinuousLinearMap = _
  rw [hLD, hLA]
  apply ContinuousLinearMap.ext
  intro z
  change H ((J' : Four →L[ℝ] Four) (LD z.1, LA z.2)) = _
  rw [hJ']
  change H (fderiv ℝ f u (LD z.1) + fderiv ℝ g v (LA z.2)) = _
  rw [map_add]
  rfl

end Sheets
end Poincare4D.H3.OriginalCorner
