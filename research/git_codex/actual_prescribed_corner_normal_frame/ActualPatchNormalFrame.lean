import ActualTwoTubeCornerImmersion
import MixedCornerFrame

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
open DifferentialGeometry.Topology
open Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality
open Poincare4D.TransverseSphereIntersections
open Poincare4D.ActualTransverseSphereCornerChart
open Poincare4D.PrescribedLocalCornerPatch
open Poincare4D.PrescribedCornerImmersion

namespace Poincare4D.PrescribedCornerNormalFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Continuous ambient lifts of a genuine normal-quotient basis on an actual
open patch domain. No prescribed boundary framing is part of this structure. -/
structure ContinuousNormalFrameOn (H : (ℝ×ℝ)→X) (W : Set (ℝ×ℝ)) where
  injective_derivative : ∀z∈W, Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z)
  vector : ∀z : {z : ℝ×ℝ // z∈W}, Fin 2→TangentSpace (𝓡∂ 4) (H z.val)
  continuous_vector : ∀i : Fin 2, Continuous (fun z : {z : ℝ×ℝ // z∈W}=>
    (⟨H z.val,vector z i⟩ : TangentBundle (𝓡∂ 4) X))
  basis : ∀z : {z : ℝ×ℝ // z∈W}, Module.Basis (Fin 2) ℝ
    (TangentSpace (𝓡∂ 4) (H z.val) ⧸
      (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z.val).range)
  basis_eq : ∀(z : {z : ℝ×ℝ // z∈W}) (i : Fin 2),
    basis z i=Submodule.Quotient.mk (vector z i)

variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X)
  (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

def firstCoordinateVelocity {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ→X) (t : ℝ) : E2 :=
  fderiv ℝ (fun u : ℝ=>(C.chart (A u)).2) t (1:ℝ)

def secondCoordinateVelocity {p : X}
    (C : ActualCornerChart O T Q S a b p) (B : ℝ→X) (t : ℝ) : E2 :=
  fderiv ℝ (fun u : ℝ=>(C.chart (B u)).1) t (1:ℝ)

/-- The actual surviving coordinate derivative varies continuously on every
true open curve-source interval. -/
theorem firstCoordinateVelocity_continuousOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (A : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    {J : Set ℝ} (hJ : IsOpen J) (hsrc : ∀t∈J,A t∈C.chart.source) :
    ContinuousOn (firstCoordinateVelocity O T Q S a b C A) J := by
  have hα : ContDiffOn ℝ ∞ (fun t : ℝ=>(C.chart (A t)).2) J := by
    intro t ht
    have hc := (C.smooth (A t) (hsrc t ht)).contMDiffAt
      (C.chart.open_source.mem_nhds (hsrc t ht))
    have hs : ContMDiffAt 𝓘(ℝ,E2×E2) 𝓘(ℝ,E2) ∞
        (fun x : E2×E2=>x.2) (C.chart (A t)) :=
      (ContinuousLinearMap.contMDiff (ContinuousLinearMap.snd ℝ E2 E2)).contMDiffAt
    exact ((hs.comp t (hc.comp t (hA t))).contDiffAt).contDiffWithinAt
  have hd := hα.continuousOn_fderiv_of_isOpen hJ (by simp)
  have heval : Continuous (fun L : ℝ→L[ℝ] E2=>L (1:ℝ)) := by fun_prop
  exact heval.comp_continuousOn hd

/-- The other actual surviving coordinate derivative is continuous on the
same true interval, using the original ambient smooth curve. -/
theorem secondCoordinateVelocity_continuousOn {p : X}
    (C : ActualCornerChart O T Q S a b p) (B : ℝ→X)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {J : Set ℝ} (hJ : IsOpen J) (hsrc : ∀t∈J,B t∈C.chart.source) :
    ContinuousOn (secondCoordinateVelocity O T Q S a b C B) J := by
  have hβ : ContDiffOn ℝ ∞ (fun t : ℝ=>(C.chart (B t)).1) J := by
    intro t ht
    have hc := (C.smooth (B t) (hsrc t ht)).contMDiffAt
      (C.chart.open_source.mem_nhds (hsrc t ht))
    have hs : ContMDiffAt 𝓘(ℝ,E2×E2) 𝓘(ℝ,E2) ∞
        (fun x : E2×E2=>x.1) (C.chart (B t)) :=
      (ContinuousLinearMap.contMDiff (ContinuousLinearMap.fst ℝ E2 E2)).contMDiffAt
    exact ((hs.comp t (hc.comp t (hB t))).contDiffAt).contDiffWithinAt
  have hd := hβ.continuousOn_fderiv_of_isOpen hJ (by simp)
  have heval : Continuous (fun L : ℝ→L[ℝ] E2=>L (1:ℝ)) := by fun_prop
  exact heval.comp_continuousOn hd

/-- Normed coordinate representation of the derivative of the actual chart. -/
def chartNormedDerivative {p : X}
    (C : ActualCornerChart O T Q S a b p) (x : X) (hx : x∈C.chart.source) :
    TangentSpace (𝓡∂ 4) x ≃L[ℝ] (E2×E2) :=
  ((actual_chart_mdifferentiable O T Q S a b C).mfderiv hx).trans
    (NormedSpace.fromTangentSpace (C.chart x))

/-- A coordinate normal vector transported through the actual inverse chart. -/
def inverseChartVector {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (v : E2×E2) :
    TangentSpace (𝓡∂ 4) (H z.val) :=
  (chartNormedDerivative O T Q S a b C (H z.val)
    (hH.image_source z.val z.property)).symm v

/-- Every continuous coordinate vector field on the SAME square has a
continuous ambient tangent-bundle lift through the genuine inverse chart. -/
theorem inverseChartVector_continuous {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (V : {z : ℝ×ℝ // z∈openSquare ε}→E2×E2) (hV : Continuous V) :
    Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
      (⟨H z.val,inverseChartVector O T Q S a b C A B H hH z (V z)⟩ :
        TangentBundle (𝓡∂ 4) X)) := by
  have hbaseOn : ContinuousOn (fun z : ℝ×ℝ=>C.chart (H z)) (openSquare ε) :=
    C.chart.continuousOn.comp hH.smooth_open.continuousOn hH.image_source
  have hbase : Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>C.chart (H z.val)) :=
    hbaseOn.comp_continuous continuous_subtype_val (fun z=>z.property)
  let sec := fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
    (⟨C.chart (H z.val),(NormedSpace.fromTangentSpace (C.chart (H z.val))).symm (V z)⟩ :
      TangentBundle 𝓘(ℝ,E2×E2) (E2×E2))
  have hsec : Continuous sec := by
    exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E2×E2)).symm.continuous.comp
      (hbase.prodMk hV)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hsrc := hH.image_source z.val z.property
  have htgt := C.chart.map_source hsrc
  have hs := (C.inverse_smooth (C.chart (H z.val)) htgt).contMDiffAt
    (C.chart.open_target.mem_nhds htgt)
  have ht : ContinuousAt (tangentMap 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm) (sec z) :=
    hs.continuousAt_tangentMap (by simp)
  have hh := ht.comp (f:=sec) hsec.continuousAt
  have heq : (fun w : {z : ℝ×ℝ // z∈openSquare ε}=>
      (⟨H w.val,inverseChartVector O T Q S a b C A B H hH w (V w)⟩ :
        TangentBundle (𝓡∂ 4) X)) =
      tangentMap 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm ∘ sec := by
    funext w
    change (⟨H w.val,
      (mfderiv 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm (C.chart (H w.val)))
        ((NormedSpace.fromTangentSpace (C.chart (H w.val))).symm (V w))⟩ :
          TangentBundle (𝓡∂ 4) X) =
      ⟨C.chart.symm (C.chart (H w.val)),
        (mfderiv 𝓘(ℝ,E2×E2) (𝓡∂ 4) C.chart.symm (C.chart (H w.val)))
          ((NormedSpace.fromTangentSpace (C.chart (H w.val))).symm (V w))⟩
    rw [C.chart.left_inv (hH.image_source w.val w.property)]
  rw [heq]
  exact hh

/-- A full tangent-plus-normal linear equivalence yields the genuine normal
quotient basis, with its two columns represented by the original normal lifts. -/
theorem exists_normal_quotient_basis
    {E N V : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℝ V]
    (D : E→ₗ[ℝ] V) (L : (E×N)≃ₗ[ℝ] V)
    (hL : ∀x : E,L (x,0)=D x) (bn : Module.Basis (Fin 2) ℝ N) :
    ∃bq : Module.Basis (Fin 2) ℝ (V⧸D.range),
      ∀i : Fin 2,bq i=Submodule.Quotient.mk (L (0,bn i)) := by
  let P : V→ₗ[ℝ] N := (LinearMap.snd ℝ E N).comp L.symm.toLinearMap
  have hker : D.range=P.ker := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      change P (D x)=0
      rw [←hL x]
      simp [P]
    · intro hv
      have hs : (L.symm v).2=0 := hv
      refine ⟨(L.symm v).1,?_⟩
      rw [←hL]
      have hp : ((L.symm v).1,(0:N))=L.symm v := Prod.ext rfl hs.symm
      rw [hp,L.apply_symm_apply]
  have hP : Surjective P := by
    intro n
    refine ⟨L (0,n),?_⟩
    simp [P]
  rw [hker]
  let eQ := P.quotKerEquivOfSurjective hP
  refine ⟨bn.map eQ.symm,?_⟩
  intro i
  change eQ.symm (bn i)=Submodule.Quotient.mk (L (0,bn i))
  apply eQ.injective
  simp [eQ,P]

def realPairBasis : Module.Basis (Fin 2) ℝ (ℝ×ℝ) :=
  (Pi.basisFun ℝ (Fin 2)).map (LinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem realPairBasis_zero : realPairBasis 0=(1,0) := by
  simp [realPairBasis]

@[simp] theorem realPairBasis_one : realPairBasis 1=(0,1) := by
  simp [realPairBasis]

/-- The two actual complementary coordinate columns. -/
def coordinateNormalVector {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (z : ℝ×ℝ) (i : Fin 2) : E2×E2 :=
  if i=0 then
    (Poincare4D.MixedCornerFrame.quarterTurn
      (secondCoordinateVelocity O T Q S a b C B z.2),0)
  else
    (0,Poincare4D.MixedCornerFrame.quarterTurn
      (firstCoordinateVelocity O T Q S a b C A z.1))

/-- The explicit two normal lifts have continuous coordinate coefficients on
the WHOLE original square. -/
theorem coordinateNormalVector_continuous {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) (i : Fin 2) :
    Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
      coordinateNormalVector O T Q S a b C A B z.val i) := by
  have ha := (firstCoordinateVelocity_continuousOn O T Q S a b C A hA
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).1)).comp_continuous
    (continuous_fst.comp continuous_subtype_val)
    (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>z.property.1)
  have hb := (secondCoordinateVelocity_continuousOn O T Q S a b C B hB
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).2)).comp_continuous
    (continuous_snd.comp continuous_subtype_val)
    (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>z.property.2)
  by_cases hi : i=0
  · have h0 : Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
        (Poincare4D.MixedCornerFrame.quarterTurn
          (secondCoordinateVelocity O T Q S a b C B z.val.2),(0:E2))) :=
      (Poincare4D.MixedCornerFrame.quarterTurn.continuous.comp hb).prodMk continuous_const
    simpa [coordinateNormalVector,hi] using h0
  · have h1 : Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
        ((0:E2),Poincare4D.MixedCornerFrame.quarterTurn
          (firstCoordinateVelocity O T Q S a b C A z.val.1))) :=
      continuous_const.prodMk (Poincare4D.MixedCornerFrame.quarterTurn.continuous.comp ha)
    simpa [coordinateNormalVector,hi] using h1

def actualNormalVector {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2) :
    TangentSpace (𝓡∂ 4) (H z.val) :=
  inverseChartVector O T Q S a b C A B H hH z
    (coordinateNormalVector O T Q S a b C A B z.val i)

/-- The lifted normal has exactly the specified quarter-turn coordinates in
the actual chart differential. -/
theorem actualNormalVector_chart_coordinates {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2) :
    chartNormedDerivative O T Q S a b C (H z.val) (hH.image_source z.val z.property)
      (actualNormalVector O T Q S a b C A B H hH z i) =
      coordinateNormalVector O T Q S a b C A B z.val i :=
  (chartNormedDerivative O T Q S a b C (H z.val) (hH.image_source z.val z.property)).apply_symm_apply _

theorem actualNormalVector_continuous {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) (i : Fin 2) :
    Continuous (fun z : {z : ℝ×ℝ // z∈openSquare ε}=>
      (⟨H z.val,actualNormalVector O T Q S a b C A B H hH z i⟩ :
        TangentBundle (𝓡∂ 4) X)) :=
  inverseChartVector_continuous O T Q S a b C A B H hH _
    (coordinateNormalVector_continuous O T Q S a b C A B hA hB H hH i)

/-- Actual derivative of the original mixed coordinates, with no assumed
coordinate derivative formula. -/
theorem mixedCornerCoordinates_fderiv_apply {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    {z : ℝ×ℝ} (hz : z∈openSquare ε) (v : ℝ×ℝ) :
    fderiv ℝ (mixedCornerCoordinates O T Q S a b C A B) z v =
      (v.2 • secondCoordinateVelocity O T Q S a b C B z.2,
        v.1 • firstCoordinateVelocity O T Q S a b C A z.1) := by
  let α := fun t : ℝ=>(C.chart (A t)).2
  let β := fun t : ℝ=>(C.chart (B t)).1
  have ha : DifferentiableAt ℝ α z.1 :=
    (chart_curve_differentiableAt O T Q S a b C A hA z.1
      (hH.curves_source z.1 hz.1).1).snd
  have hb : DifferentiableAt ℝ β z.2 :=
    (chart_curve_differentiableAt O T Q S a b C B hB z.2
      (hH.curves_source z.2 hz.2).2).fst
  have ha' : HasFDerivAt (fun w : ℝ×ℝ=>α w.1)
      ((fderiv ℝ α z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    ha.hasFDerivAt.comp z hasFDerivAt_fst
  have hb' : HasFDerivAt (fun w : ℝ×ℝ=>β w.2)
      ((fderiv ℝ β z.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hb.hasFDerivAt.comp z hasFDerivAt_snd
  have hd := hb'.prodMk ha'
  change fderiv ℝ (fun w : ℝ×ℝ=>(β w.2,α w.1)) z v = _
  rw [hd.fderiv]
  have hα : fderiv ℝ α z.1 v.1=v.1 • fderiv ℝ α z.1 (1:ℝ) := by
    simpa using (fderiv ℝ α z.1).map_smul v.1 (1:ℝ)
  have hβ : fderiv ℝ β z.2 v.2=v.2 • fderiv ℝ β z.2 (1:ℝ) := by
    simpa using (fderiv ℝ β z.2).map_smul v.2 (1:ℝ)
  change (fderiv ℝ β z.2 v.2,fderiv ℝ α z.1 v.1) = _
  exact Prod.ext hβ hα

/-- The genuine derivative of H, written in its actual chart, equals the
mixed coordinate derivative on the SAME entire open square. -/
theorem chartNormedDerivative_mfderiv_patch {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    {z : ℝ×ℝ} (hz : z∈openSquare ε)
    (v : TangentSpace 𝓘(ℝ,ℝ×ℝ) z) :
    chartNormedDerivative O T Q S a b C (H z) (hH.image_source z hz)
        (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z v) =
      ((NormedSpace.fromTangentSpace z v).2 •
          secondCoordinateVelocity O T Q S a b C B z.2,
        (NormedSpace.fromTangentSpace z v).1 •
          firstCoordinateVelocity O T Q S a b C A z.1) := by
  have hW : IsOpen (openSquare ε) := isOpen_Ioo.prod isOpen_Ioo
  have heq : (C.chart∘H) =ᶠ[𝓝 z] mixedCornerCoordinates O T Q S a b C A B := by
    filter_upwards [hW.mem_nhds hz] with w hw
    change C.chart (H w)=mixedCornerCoordinates O T Q S a b C A B w
    rw [hH.formula w]
    exact C.chart.right_inv (hH.coordinates_target w hw)
  have hsrc := hH.image_source z hz
  have hc := ((C.smooth (H z) hsrc).contMDiffAt
    (C.chart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
  have hh := ((hH.smooth_open z hz).contMDiffAt
    (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  have hd := mfderiv_comp z hc hh
  have hv := congrArg (fun D=>NormedSpace.fromTangentSpace (C.chart (H z)) (D v)) hd
  rw [mfderiv_eq_fderiv] at hv
  change NormedSpace.fromTangentSpace (C.chart (H z))
      ((NormedSpace.fromTangentSpace (C.chart (H z))).symm
        (fderiv ℝ (C.chart∘H) z (NormedSpace.fromTangentSpace z v))) =
    chartNormedDerivative O T Q S a b C (H z) (hH.image_source z hz)
      (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z v) at hv
  have hv' := hv.symm
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hv'
  rw [hv',heq.fderiv_eq]
  exact mixedCornerCoordinates_fderiv_apply O T Q S a b C A B hA hB H hH hz
    (NormedSpace.fromTangentSpace z v)

/-- At each actual patch point the two explicit inverse-chart lifts form a
basis of the true ambient tangent quotient by the true derivative range. -/
theorem exists_actual_normal_quotient_basis {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε : ℝ} (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) :
    ∃bq : Module.Basis (Fin 2) ℝ
        (TangentSpace (𝓡∂ 4) (H z.val) ⧸
          (mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z.val).range),
      ∀i : Fin 2,bq i=Submodule.Quotient.mk
        (actualNormalVector O T Q S a b C A B H hH z i) := by
  let av := firstCoordinateVelocity O T Q S a b C A z.val.1
  let bv := secondCoordinateVelocity O T Q S a b C B z.val.2
  have hav : av≠0 := first_curve_coordinate_velocity_ne_zero O T Q S a b C A hA hAfirst
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).1) z.property.1 (hAvel z.val.1)
  have hbv : bv≠0 := second_curve_coordinate_velocity_ne_zero O T Q S a b C B hB hBsecond
    isOpen_Ioo (fun t ht=>(hH.curves_source t ht).2) z.property.2 (hBvel z.val.2)
  let L := Poincare4D.MixedCornerFrame.mixedFrameEquiv av bv hav hbv
  let D := mfderiv 𝓘(ℝ,ℝ×ℝ) (𝓡∂ 4) H z.val
  let EC := chartNormedDerivative O T Q S a b C (H z.val)
    (hH.image_source z.val z.property)
  let EZ := ((NormedSpace.fromTangentSpace z.val).prodCongr
    (ContinuousLinearEquiv.refl ℝ (ℝ×ℝ))).trans (L.trans EC.symm)
  have hEZ : ∀v : TangentSpace 𝓘(ℝ,ℝ×ℝ) z.val,EZ (v,0)=D v := by
    intro v
    apply EC.injective
    change EC (EC.symm (L (NormedSpace.fromTangentSpace z.val v,0)))=EC (D v)
    rw [EC.apply_symm_apply]
    rw [chartNormedDerivative_mfderiv_patch O T Q S a b C A B hA hB H hH z.property]
    change ((NormedSpace.fromTangentSpace z.val v).2 • bv + 0 •
        Poincare4D.MixedCornerFrame.quarterTurn bv,
      (NormedSpace.fromTangentSpace z.val v).1 • av + 0 •
        Poincare4D.MixedCornerFrame.quarterTurn av) = _
    simp only [zero_smul,add_zero]
    rfl
  obtain ⟨bq,hbq⟩ := exists_normal_quotient_basis D.toLinearMap EZ.toLinearEquiv hEZ realPairBasis
  refine ⟨bq,?_⟩
  intro i
  rw [hbq i]
  apply congrArg Submodule.Quotient.mk
  change EC.symm (L (0,realPairBasis i)) =
    EC.symm (coordinateNormalVector O T Q S a b C A B z.val i)
  apply congrArg EC.symm
  fin_cases i
  · change L (0,realPairBasis (0:Fin 2)) =
      coordinateNormalVector O T Q S a b C A B z.val (0:Fin 2)
    rw [realPairBasis_zero]
    change ((0:ℝ) • bv + 1 • Poincare4D.MixedCornerFrame.quarterTurn bv,
      (0:ℝ) • av + 0 • Poincare4D.MixedCornerFrame.quarterTurn av) =
      (Poincare4D.MixedCornerFrame.quarterTurn bv,0)
    simp
  · change L (0,realPairBasis (1:Fin 2)) =
      coordinateNormalVector O T Q S a b C A B z.val (1:Fin 2)
    rw [realPairBasis_one]
    change ((0:ℝ) • bv + 0 • Poincare4D.MixedCornerFrame.quarterTurn bv,
      (0:ℝ) • av + 1 • Poincare4D.MixedCornerFrame.quarterTurn av) =
      (0,Poincare4D.MixedCornerFrame.quarterTurn av)
    simp

/-- A genuine continuous normal-quotient frame over the entire SAME immersed
prescribed patch. Its explicit lifts are the transported quarter-turn columns. -/
def actualPrescribedCornerNormalFrame {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε : ℝ} (hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H) :
    ContinuousNormalFrameOn H (openSquare ε) where
  injective_derivative := prescribed_patch_mfderiv_injective O T Q S a b C A B hA hB
    hAfirst hBsecond hAvel hBvel hε H hH
  vector := actualNormalVector O T Q S a b C A B H hH
  continuous_vector := actualNormalVector_continuous O T Q S a b C A B hA hB H hH
  basis := fun z=>Classical.choose
    (exists_actual_normal_quotient_basis O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel H hH z)
  basis_eq := fun z=>Classical.choose_spec
    (exists_actual_normal_quotient_basis O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel H hH z)

/-- The produced frame uses exactly the explicit actual inverse-chart normals. -/
theorem actualPrescribedCornerNormalFrame_vector {p : X}
    (C : ActualCornerChart O T Q S a b p) (A B : ℝ→X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAfirst : ∀t : ℝ,A t∈range (normalSlice O T a))
    (hBsecond : ∀t : ℝ,B t∈range (normalSlice Q S b))
    (hAvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1:ℝ)≠0)
    (hBvel : ∀t : ℝ,mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1:ℝ)≠0)
    {ε : ℝ} (hε : 0<ε) (H : (ℝ×ℝ)→X)
    (hH : PrescribedPatchData O T Q S a b C A B ε H)
    (z : {z : ℝ×ℝ // z∈openSquare ε}) (i : Fin 2) :
    (actualPrescribedCornerNormalFrame O T Q S a b C A B hA hB hAfirst hBsecond
      hAvel hBvel hε H hH).vector z i =
      actualNormalVector O T Q S a b C A B H hH z i := rfl

end Poincare4D.PrescribedCornerNormalFrame
