import H3AdmittedCharts

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient ImmersedSurface sheetCoordinates)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.Section10Skeleton (W Sphere2)
open Poincare4D.H3.OriginalSheetPair (NativeChart ChartArc)

namespace Poincare4D.H3.OriginalCorner

section Read
variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 4) S]
  {M : IntersectionAmbient S} {f : C(Sphere2, S)} {q : S}

def admittedRead (F : ImmersedSurface M f) (p : Sphere2)
    (χ : NativeChart) (x : ℂ) (hx : χ.e.symm x = p) (hp : f p = q)
    (D : LocalAdmission SphereModel (F.source.chart p) p)
    (V : OpenLevelRoom M q) (A : LocalAdmission (𝓡∂ 4) V.pullback q)
    (e : LevelChart (S := S)) (he : q ∈ e.source) :
    ReadChange (ambientTransition V A e) (sheetCoordinates M F.source f p q)
      (e ∘ f ∘ χ.e.symm) (orientedReadDomain F p q) (F.source.chart p p) x := by
  let L := sourceTransition χ D
  let N := f ∘ χ.e.symm
  let K := ambientTransition V A e
  let O := L.source ∩ N ⁻¹' (A.room ∩ e.source)
  have hn : Continuous N := f.continuous.comp χ.inverse_smooth.continuous
  have ho : IsOpen O := L.open_source.inter ((A.open_room.inter e.open_source).preimage hn)
  have hxN : N x = q := by exact (congrArg f hx).trans hp
  have hxL : x ∈ L.source := by
    rw [show L = sourceTransition χ D from rfl, sourceTransition_source, χ.target_eq]
    exact ⟨mem_univ _, hx.symm ▸ D.mem⟩
  have hxO : x ∈ O := ⟨hxL, hxN.symm ▸ A.mem, hxN.symm ▸ he⟩
  have hDom (z : ℂ) (hz : z ∈ O) : χ.e.symm z ∈ (F.source.chart p).source := by
    have h : z ∈ (sourceTransition χ D).source := hz.1
    rw [sourceTransition_source] at h
    exact D.sub h.2
  have hOld (z : ℂ) (hz : z ∈ O) :
      sheetCoordinates M F.source f p q (L z) = V.pullback (N z) := by
    change M.charts.chart (M.into q) (M.into
      (f ((F.source.chart p).symm (F.source.chart p (χ.e.symm z))))) =
      M.charts.chart (M.into q) (M.into (f (χ.e.symm z)))
    rw [(F.source.chart p).left_inv (hDom z hz)]
  have hPull (z : ℂ) (hz : z ∈ O) : N z ∈ V.pullback.source := A.sub hz.2.1
  refine ⟨L, O, ho, hxO, inter_subset_left, ?_, ?_, ?_, ?_⟩
  · change F.source.chart p (χ.e.symm x) = _
    rw [hx]
  · intro z hz
    have h := hPull z hz
    rw [V.pullback_source] at h
    refine ⟨(F.source.chart p).map_source (hDom z hz), ?_⟩
    change M.into (f ((F.source.chart p).symm (F.source.chart p (χ.e.symm z)))) ∈
      (M.charts.chart (M.into q)).source
    rw [(F.source.chart p).left_inv (hDom z hz)]
    exact V.in_chart h
  · intro z hz
    change sheetCoordinates M F.source f p q (L z) ∈ K.source
    rw [hOld z hz, show K = ambientTransition V A e from rfl, ambientTransition_source]
    refine ⟨mem_image_of_mem _ hz.2.1, ?_⟩
    change V.pullback.symm (V.pullback (N z)) ∈ e.source
    rw [V.pullback.left_inv (hPull z hz)]
    exact hz.2.2
  · intro z hz
    change e (N z) = e (V.pullback.symm (sheetCoordinates M F.source f p q (L z)))
    rw [hOld z hz, V.pullback.left_inv (hPull z hz)]

theorem admittedRead_room (F : ImmersedSurface M f) (p : Sphere2)
    (χ : NativeChart) (x : ℂ) (hx : χ.e.symm x = p) (hp : f p = q)
    (D : LocalAdmission SphereModel (F.source.chart p) p)
    (V : OpenLevelRoom M q) (A : LocalAdmission (𝓡∂ 4) V.pullback q)
    (e : LevelChart (S := S)) (he : q ∈ e.source) :
    (admittedRead F p χ x hx hp D V A e he).room =
      (sourceTransition χ D).source ∩ (f ∘ χ.e.symm) ⁻¹' (A.room ∩ e.source) := rfl

theorem admittedRead_source (F : ImmersedSurface M f) (p : Sphere2)
    (χ : NativeChart) (x : ℂ) (hx : χ.e.symm x = p) (hp : f p = q)
    (D : LocalAdmission SphereModel (F.source.chart p) p)
    (V : OpenLevelRoom M q) (A : LocalAdmission (𝓡∂ 4) V.pullback q)
    (e : LevelChart (S := S)) (he : q ∈ e.source) :
    (admittedRead F p χ x hx hp D V A e he).source = sourceTransition χ D := rfl

end Read

theorem nativeEndpoint {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    (A : ChartArc χ p q u v) (r : Bool) :
    χ.e.symm (A.curve (outward r 0)) = if r then q else p := by
  cases r
  · exact (A.param 0).symm.trans A.start
  · simpa [outward] using (A.param 1).symm.trans A.finish

section Hit
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
  {S : Set (W U)} [ChartedSpace (EuclideanHalfSpace 4) S] {κ ι : Type}
  {d : κ → C(Sphere2, S)} {a : ι → C(Sphere2, S)} {M : IntersectionAmbient S}
  {O : OrientedSheets M d a} {k : κ} {j : ι}

/-- The admission consists of the two R2 source charts at this exact hit,
and one old ambient chart on the same level, admitted in its native atlas. -/
structure HitAdmission (O : OrientedSheets M d a) (p : SheetHit d a k j)
    (e : LevelChart (S := S)) where
  desc : LocalAdmission SphereModel ((O.D k).source.chart p.x) p.x
  asc : LocalAdmission SphereModel ((O.A j).source.chart p.y) p.y
  level : OpenLevelRoom M (d k p.x)
  smoothLevel : LocalAdmission (𝓡∂ 4) level.pullback (d k p.x)
  center : d k p.x ∈ e.source
  interior : (𝓡∂ 4).IsInteriorPoint (d k p.x)

variable {p : SheetHit d a k j} {e : LevelChart (S := S)}
  {χd χa : NativeChart} {x y : ℂ}

def HitAdmission.descRead (H : HitAdmission O p e) (hx : χd.e.symm x = p.x) :
    ReadChange (ambientTransition H.level H.smoothLevel e)
      (sheetCoordinates M (O.D k).source (d k) p.x (d k p.x))
      (e ∘ d k ∘ χd.e.symm) (orientedReadDomain (O.D k) p.x (d k p.x))
      ((O.D k).source.chart p.x p.x) x :=
  admittedRead (O.D k) p.x χd x hx rfl H.desc H.level H.smoothLevel e H.center

def HitAdmission.ascRead (H : HitAdmission O p e) (hy : χa.e.symm y = p.y) :
    ReadChange (ambientTransition H.level H.smoothLevel e)
      (sheetCoordinates M (O.A j).source (a j) p.y (d k p.x))
      (e ∘ a j ∘ χa.e.symm) (orientedReadDomain (O.A j) p.y (d k p.x))
      ((O.A j).source.chart p.y p.y) y :=
  admittedRead (O.A j) p.y χa y hy p.equal.symm H.asc H.level H.smoothLevel e H.center

theorem HitAdmission.nativeGerms (H : HitAdmission O p e)
    (hx : χd.e.symm x = p.x) (hy : χa.e.symm y = p.y) :
    ∃ G : SheetGerms (d k ∘ χd.e.symm) (a j ∘ χa.e.symm) x y (d k p.x), G.chart = e :=
  nativeGerms_of_orientedSheets O p χd χa x y e H.center H.interior
    (ambientTransition H.level H.smoothLevel e) (H.descRead hx) (H.ascRead hy)

end Hit
end Poincare4D.H3.OriginalCorner
