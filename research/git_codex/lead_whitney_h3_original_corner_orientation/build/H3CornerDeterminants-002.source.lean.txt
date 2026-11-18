import H3LiteralReadChanges

noncomputable section
open Set Function Filter Topology
open scoped Manifold ContDiff
open Poincare4D.Section10Skeleton (W Sphere2)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient sheetCoordinates intersectionDerivative intersectionSign)
open Poincare4D.H3.OriginalSheetPair (NativeChart ChartArc)

namespace Poincare4D.H3.OriginalCorner

abbrev realDet {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : V →L[ℝ] V) : ℝ := LinearMap.det L.toLinearMap

def detSign (v : ℝ) : ℤ := if 0 < v then 1 else -1

def readJacobian (d a : ℂ → Four) (x y : ℂ) : Four →L[ℝ] Four :=
  (fderiv ℝ d x).coprod (fderiv ℝ a y)

theorem ReadChange.chain {K : EuclideanChange Four} {f g : ℂ → Four} {V : Set ℂ}
    {x y : ℂ} (D : ReadChange K f g V x y) (hf : ContDiffAt ℝ ∞ f x) :
    fderiv ℝ g y = (fderiv ℝ K (f x)).comp ((fderiv ℝ f x).comp (fderiv ℝ D.source y)) := by
  have hd := (D.source.contMDiffOn.contMDiffAt
    (D.source.open_source.mem_nhds (D.in_source D.center))).contDiffAt
  have hy : f x ∈ K.source := by
    have h := D.in_ambient D.center
    change f (D.source y) ∈ K.source at h
    rwa [D.center_eq] at h
  have hk := (K.contMDiffOn.contMDiffAt (K.open_source.mem_nhds hy)).contDiffAt
  have hf' : HasFDerivAt f (fderiv ℝ f x) (D.source y) := by
    rw [D.center_eq]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hk' : HasFDerivAt K (fderiv ℝ K (f x)) ((f ∘ D.source) y) := by
    change HasFDerivAt K (fderiv ℝ K (f x)) (f (D.source y))
    rw [D.center_eq]
    exact (hk.differentiableAt (by simp)).hasFDerivAt
  have h := hk'.comp y (hf'.comp y (hd.differentiableAt (by simp)).hasFDerivAt)
  exact (h.congr_of_eventuallyEq
    (D.formula.eventuallyEq_of_mem (D.room_open.mem_nhds D.center))).fderiv

theorem coprod_chain (K : Four →L[ℝ] Four) (D A : ℂ →L[ℝ] Four) (u v : ℂ →L[ℝ] ℂ) :
    (K.comp (D.comp u)).coprod (K.comp (A.comp v)) =
      K.comp ((D.coprod A).comp (u.prodMap v)) := by
  apply ContinuousLinearMap.ext
  intro z
  change K (D (u z.1)) + K (A (v z.2)) = K (D (u z.1) + A (v z.2))
  rw [map_add]

theorem det_chain_product (K J : Four →L[ℝ] Four) (u v : ℂ →L[ℝ] ℂ) :
    realDet (K.comp (J.comp (u.prodMap v))) =
      realDet J * realDet K * realDet u * realDet v := by
  change LinearMap.det (K.toLinearMap.comp (J.toLinearMap.comp
    (u.toLinearMap.prodMap v.toLinearMap))) = _
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_prodMap]
  ring

theorem detSign_mul_pos {x t : ℝ} (ht : 0 < t) : detSign (x * t) = detSign x := by
  unfold detSign
  simp only [mul_pos_iff_of_pos_right ht]

section Hit
variable {P : Type} [TopologicalSpace P] {U : TopologicalSpace.Opens P}
  {S : Set (W U)} [ChartedSpace (EuclideanHalfSpace 4) S] {κ ι : Type}
  {d : κ → C(Sphere2, S)} {a : ι → C(Sphere2, S)} {M : IntersectionAmbient S}
  {O : OrientedSheets M d a} {k : κ} {j : ι} {p : SheetHit d a k j}
  {e : LevelChart (S := S)} {χd χa : NativeChart} {x y : ℂ}

def HitAdmission.ambientJacobian (H : HitAdmission O p e) : Four →L[ℝ] Four :=
  fderiv ℝ (ambientTransition H.level H.smoothLevel e)
    (M.charts.chart (M.into (d k p.x)) (M.into (d k p.x)))

def HitAdmission.descJacobian (H : HitAdmission O p e) (χ : NativeChart) (u : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (sourceTransition χ H.desc) u

def HitAdmission.ascJacobian (H : HitAdmission O p e) (χ : NativeChart) (u : ℂ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (sourceTransition χ H.asc) u

theorem HitAdmission.jacobian (H : HitAdmission O p e)
    (hx : χd.e.symm x = p.x) (hy : χa.e.symm y = p.y) :
    readJacobian (e ∘ d k ∘ χd.e.symm) (e ∘ a j ∘ χa.e.symm) x y =
      H.ambientJacobian.comp ((intersectionDerivative (O.D k) (O.A j) p.x p.y).comp
        ((H.descJacobian χd x).prodMap (H.ascJacobian χa y))) := by
  let D := H.descRead hx
  let A := H.ascRead hy
  let f := sheetCoordinates M (O.D k).source (d k) p.x (d k p.x)
  let g := sheetCoordinates M (O.A j).source (a j) p.y (d k p.x)
  let u := (O.D k).source.chart p.x p.x
  let v := (O.A j).source.chart p.y p.y
  let w := M.charts.chart (M.into (d k p.x)) (M.into (d k p.x))
  have hu : u ∈ orientedReadDomain (O.D k) p.x (d k p.x) := by
    have h := D.in_old D.center
    change D.source x ∈ orientedReadDomain (O.D k) p.x (d k p.x) at h
    rw [D.center_eq] at h
    exact h
  have hv : v ∈ orientedReadDomain (O.A j) p.y (d k p.x) := by
    have h := A.in_old A.center
    change A.source y ∈ orientedReadDomain (O.A j) p.y (d k p.x) at h
    rw [A.center_eq] at h
    exact h
  have hf : ContDiffAt ℝ ∞ f u :=
    (orientedRead_smooth (O.D k) p.x _).contDiffAt
      ((orientedReadDomain_open (O.D k) p.x _).mem_nhds hu)
  have hg : ContDiffAt ℝ ∞ g v :=
    (orientedRead_smooth (O.A j) p.y _).contDiffAt
      ((orientedReadDomain_open (O.A j) p.y _).mem_nhds hv)
  have hfw : f u = w := by
    change M.charts.chart (M.into (d k p.x))
      (M.into (d k (((O.D k).source.chart p.x).symm u))) = _
    rw [show ((O.D k).source.chart p.x).symm u = p.x from
      ((O.D k).source.chart p.x).left_inv ((O.D k).source.mem_source p.x (O.D_regular k p.x))]
  have hgw : g v = w := by
    change M.charts.chart (M.into (d k p.x))
      (M.into (a j (((O.A j).source.chart p.y).symm v))) = _
    rw [show ((O.A j).source.chart p.y).symm v = p.y from
      ((O.A j).source.chart p.y).left_inv ((O.A j).source.mem_source p.y (O.A_regular j p.y)),
      ← p.equal]
  have hd := D.chain hf
  have ha := A.chain hg
  change fderiv ℝ (e ∘ d k ∘ χd.e.symm) x = _ at hd
  change fderiv ℝ (e ∘ a j ∘ χa.e.symm) y = _ at ha
  change _ = (fderiv ℝ (ambientTransition H.level H.smoothLevel e) (f u)).comp _ at hd
  change _ = (fderiv ℝ (ambientTransition H.level H.smoothLevel e) (g v)).comp _ at ha
  rw [hfw] at hd
  rw [hgw] at ha
  unfold readJacobian
  rw [hd, ha]
  exact coprod_chain H.ambientJacobian (fderiv ℝ f u) (fderiv ℝ g v)
    (H.descJacobian χd x) (H.ascJacobian χa y)

theorem HitAdmission.determinant (H : HitAdmission O p e)
    (hx : χd.e.symm x = p.x) (hy : χa.e.symm y = p.y) :
    realDet (readJacobian (e ∘ d k ∘ χd.e.symm) (e ∘ a j ∘ χa.e.symm) x y) =
      realDet (intersectionDerivative (O.D k) (O.A j) p.x p.y) * realDet H.ambientJacobian *
        realDet (H.descJacobian χd x) * realDet (H.ascJacobian χa y) := by
  rw [H.jacobian hx hy, det_chain_product]

theorem HitAdmission.sign (H : HitAdmission O p e)
    (hx : χd.e.symm x = p.x) (hy : χa.e.symm y = p.y)
    (hK : 0 < realDet H.ambientJacobian)
    (hD : 0 < realDet (H.descJacobian χd x)) (hA : 0 < realDet (H.ascJacobian χa y)) :
    detSign (realDet (readJacobian (e ∘ d k ∘ χd.e.symm) (e ∘ a j ∘ χa.e.symm) x y)) =
      O.sign k j p := by
  rw [H.determinant hx hy, detSign_mul_pos hA, detSign_mul_pos hD, detSign_mul_pos hK]
  rfl

end Hit

theorem sourceGerm_det {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    {A : ChartArc χ p q u v} {r : Bool} (D : SourceGerm A r) :
    realDet D.derivative.toContinuousLinearMap = Complex.normSq (velocity A.curve r) := by
  let w := velocity A.curve r
  let L := D.derivative.toContinuousLinearMap.toLinearMap
  have hM : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L =
      !![w.re, -w.im; w.im, w.re] := by
    ext i j
    have h (z : ℂ) : L z = z * w := D.derivative_formula z
    simp only [LinearMap.toMatrix_apply, h, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im]
  change LinearMap.det L = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hM, Matrix.det_fin_two]
  simp [Complex.normSq_apply, w]

theorem sourceGerm_det_pos {χ : NativeChart} {p q : Sphere2} {u v : ℂ}
    {A : ChartArc χ p q u v} {r : Bool} (D : SourceGerm A r) :
    0 < realDet D.derivative.toContinuousLinearMap := by
  rw [sourceGerm_det D]
  exact Complex.normSq_pos.mpr D.velocity_ne

end Poincare4D.H3.OriginalCorner
