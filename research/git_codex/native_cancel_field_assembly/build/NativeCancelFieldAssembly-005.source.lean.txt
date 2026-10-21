import NativeCancelPush
import NativeMiddleField

/-! Same actual native field: original V, the two literal canonical chart
pushes, and the actual localized middle perturbation. All parameters below
are raw data. The middle levels/widths remain independent of the canonical
p/q buffers; no successful field or pullback certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Only the raw middle data, original smoothness and numerical p/q data. -/
structure Parameters {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) where
  middle : NativeMiddleField.Parameters D F hq
  ε : ℝ
  τ : ℝ
  e₁ : Fin 5→ℝ
  hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g
  hkp : (D.chart p hp).k=0
  hε : 0<ε
  hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2
  hgap : g p+2*ε<g q
  h4δ : 4*middle.δ^2<ε
  hτ : 0<τ
  hτ2 : τ^2≤1/4
  he₁ : morseNorm 5 e₁=1

variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}

namespace Parameters
variable (k : Parameters D F hp hq)

def rp (_k : Parameters D F hp hq) : ℝ := (D.chart p hp).r₀
def rq (_k : Parameters D F hp hq) : ℝ := (D.chart q hq).r₀
def ε₁ : ℝ := (k.rp^2/2+k.ε)/2
def ε₂ : ℝ := (k.rq^2/2+k.ε)/2
def η : ℝ := min (k.ε₁-k.rp^2/2) (k.ε₂-k.rq^2/2)/2
def mprime : ℝ := 3/k.rp+3/k.rq+1
def ρA : ℝ := Real.sqrt (2*k.ε₁-k.η/2)
def ρB : ℝ := Real.sqrt (2*k.ε₁+k.η/2)
def uA : ℝ := Real.sqrt (2*k.ε₂-k.η/2)
def uB : ℝ := Real.sqrt (2*k.ε₂+k.η/2)
def pModel : (Fin 5→ℝ)→Fin 5→ℝ :=
  CancelModel.pPerturbationField k.mprime k.middle.δ k.τ k.ρA k.ρB k.e₁
def qModel : (Fin 5→ℝ)→Fin 5→ℝ :=
  CancelModel.qPerturbationField (D.chart q hq).hk k.middle.hkq
    k.middle.δ k.τ k.middle.σ k.mprime k.uA k.uB
def pPush (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x := (D.chart p hp).push k.pModel x
def qPush (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x := (D.chart q hq).push k.qModel x
def baseField (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x := D.V x+k.pPush x+k.qPush x
def field (x : CappedCylinder (U:Set P)) : TangentSpace fiveModel x := k.baseField x+k.middle.localizedMiddle x
def pK : Set (Fin 5→ℝ) := NativeCancelSupportTargets.pSupportRegion k.middle.δ k.τ k.e₁ k.ρB
def qK : Set (Fin 5→ℝ) := NativeCancelSupportTargets.qSupportRegion (D.chart q hq).hk k.middle.hkq
  k.middle.δ k.τ k.middle.σ k.uB
def pushCarrier : Set (CappedCylinder (U:Set P)) := (D.chart p hp).χ '' k.pK ∪ (D.chart q hq).χ '' k.qK
def carrier : Set (CappedCylinder (U:Set P)) := k.pushCarrier ∪ k.middle.carrier

def pChartZ (y : Fin 5→ℝ) : Fin 5→ℝ :=
  mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
    (nativeTransverseField F hq k.middle.c₂ k.middle.ν ((D.chart p hp).χ y))
def qChartZ (y : Fin 5→ℝ) : Fin 5→ℝ :=
  mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)
    (nativeTransverseField F hq k.middle.c₂ k.middle.ν ((D.chart q hq).χ y))

private theorem push_properties :
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,k.pPush x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,k.qPush x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,k.baseField x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
    IsCompact (tsupport k.baseField) ∧ IsCompact k.pushCarrier ∧
    (∀ x∈k.pushCarrier, nativeModel.IsInteriorPoint x) ∧
    (∀ x∉k.pushCarrier, k.pPush x=0 ∧ k.qPush x=0 ∧ k.baseField x=D.V x) ∧
    (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), k.pPush x=0 ∧ k.qPush x=0) := by
  obtain ⟨hP,hQ,hV,_,_,hVc,_,_,hKc,hKi,hout,hend,_,_⟩ :=
    NativeCancelPushTargets.nativeCancelPushTarget_proof D F k.hg hp hq k.hkp k.middle.hkq
      k.hε k.hchart k.hgap k.middle.δ k.τ k.middle.σ k.e₁
      k.middle.hδ k.h4δ k.hτ k.hτ2 k.he₁ k.middle.hσ
  exact ⟨hP,hQ,hV,hVc,hKc,hKi,hout,hend⟩

theorem contMDiff_field :
    ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
      (fun x => (⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
  k.push_properties.2.2.1.add_section (k.middle.contMDiff_localizedMiddle k.hg)

theorem field_eq_old_of_notMem {x : CappedCylinder (U:Set P)} (hx : x∉k.carrier) :
    k.field x=D.V x := by
  have hxP : x∉k.pushCarrier := fun h => hx (Or.inl h)
  have hxM : x∉k.middle.carrier := fun h => hx (Or.inr h)
  have hbase := k.push_properties.2.2.2.2.2.2.1 x hxP
  change k.baseField x+k.middle.localizedMiddle x=D.V x
  rw [hbase.2.2,k.middle.localizedMiddle_eq_zero_of_notMem_carrier k.hg hxM,add_zero]

theorem field_eq_old_on_ends {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) : k.field x=D.V x := by
  obtain ⟨hP,hQ⟩ := k.push_properties.2.2.2.2.2.2.2 x hx
  change D.V x+k.pPush x+k.qPush x+k.middle.localizedMiddle x=D.V x
  rw [hP,hQ,k.middle.localizedMiddle_eq_zero_on_ends k.hg hx,add_zero,add_zero,add_zero]

theorem carrier_interior {x : CappedCylinder (U:Set P)} (hx : x∈k.carrier) :
    nativeModel.IsInteriorPoint x := by
  rcases hx with hx | hx
  · exact k.push_properties.2.2.2.2.2.1 x hx
  · exact k.middle.carrier_interior hx

theorem isClosed_carrier : IsClosed k.carrier :=
  k.push_properties.2.2.2.2.1.isClosed.union (k.middle.isClosed_carrier k.hg)

theorem support_modification_subset : Function.support (fun x => k.field x-D.V x) ⊆ k.carrier := by
  intro x hx
  by_contra hn
  exact hx (by change k.field x-D.V x=0; rw [k.field_eq_old_of_notMem hn,sub_self])

theorem tsupport_modification_subset : tsupport (fun x => k.field x-D.V x) ⊆ k.carrier :=
  closure_minimal k.support_modification_subset k.isClosed_carrier

theorem support_field_subset : Function.support k.field ⊆ tsupport D.V ∪ k.carrier := by
  intro x hx
  by_cases hc : x∈k.carrier
  · exact Or.inr hc
  · left
    by_contra hv
    exact hx ((k.field_eq_old_of_notMem hc).trans (image_eq_zero_of_notMem_tsupport hv))

theorem isCompact_carrier
    (hslab : IsCompact (g ⁻¹' Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2))) :
    IsCompact k.carrier :=
  k.push_properties.2.2.2.2.1.union (k.middle.isCompact_carrier k.hg hslab)

theorem isCompact_tsupport_field
    (hslab : IsCompact (g ⁻¹' Icc (k.middle.c₁-k.middle.η/2) (k.middle.c₂+k.middle.η/2))) :
    IsCompact (tsupport k.field) :=
  (D.compact.union (k.isCompact_carrier hslab)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal k.support_field_subset (D.compact.isClosed.union k.isClosed_carrier))

omit [T2Space P] in
theorem p_ne_q (k : Parameters D F hp hq) : p≠q := by
  intro heq
  subst heq
  have hi : D.chart p hp=D.chart p hq := by rw [Subsingleton.elim hp hq]
  have hk := k.hkp
  rw [hi,k.middle.hkq] at hk
  exact Nat.zero_ne_one hk.symm

/-- Actual same-field p pullback. The middle term is fully expanded on its
actual oriented tube, with the literal derivative of the actual Z. -/
theorem pullback_field_p {y : Fin 5→ℝ} (hy : morseNorm 5 y<D.rm p hp) :
    (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
      (k.field ((D.chart p hp).χ y)) : Fin 5→ℝ) =
    ModelField.modelField 0 k.rp y+k.pModel y+
      (if (D.chart p hp).χ y∈k.middle.orientedTube then
        (2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y))) •
          (-ModelField.modelField 0 k.rp y) +
        (2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))) •
          k.pChartZ y
      else 0) := by
  have hyb : y∈Metric.ball 0 (D.chart p hp).R' := mem_ball_of_morseNorm_lt (hy.trans (D.rm_lt_R' p hp))
  let L : TangentSpace fiveModel ((D.chart p hp).χ y)→L[ℝ](Fin 5→ℝ) :=
    mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
  have hmodel : L (D.V ((D.chart p hp).χ y))=ModelField.modelField 0 k.rp y := by
    have h := D.model p hp y hy
    change L (D.V ((D.chart p hp).χ y))=ModelField.modelField (D.chart p hp).k k.rp y at h
    simpa only [k.hkp] using h
  have hpush : L (k.pPush ((D.chart p hp).χ y))=k.pModel y :=
    (D.chart p hp).pullback_push k.pModel hyb
  have hq0 : k.qPush ((D.chart p hp).χ y)=0 :=
    (D.chart q hq).push_apply_of_notMem _ fun h =>
      (D.disjoint p hp q hq k.p_ne_q).notMem_of_mem_left (mem_image_of_mem _ hyb) h
  change L (D.V ((D.chart p hp).χ y)+k.pPush ((D.chart p hp).χ y)+k.qPush ((D.chart p hp).χ y)+
      k.middle.localizedMiddle ((D.chart p hp).χ y)) = _
  rw [map_add,map_add,map_add,hq0,map_zero,add_zero,hmodel,hpush]
  congr 1
  split_ifs with hT
  · rw [k.middle.localizedMiddle_of_mem hT]
    unfold NativeMiddleField.Parameters.middle
    rw [map_add,map_smul,map_smul,map_neg,hmodel]
    rfl
  · rw [k.middle.localizedMiddle_of_notMem hT,map_zero]

/-- Actual same-field q pullback; the model retains the actual chart k. -/
theorem pullback_field_q {y : Fin 5→ℝ} (hy : morseNorm 5 y<D.rm q hq) :
    (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)
      (k.field ((D.chart q hq).χ y)) : Fin 5→ℝ) =
    ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
      (if (D.chart q hq).χ y∈k.middle.orientedTube then
        (2*(k.middle.β ((D.chart q hq).χ y)*k.middle.ψ ((D.chart q hq).χ y))) •
          (-ModelField.modelField (D.chart q hq).k k.rq y) +
        (2*(k.middle.lam*(k.middle.β' ((D.chart q hq).χ y)*k.middle.ψ' ((D.chart q hq).χ y)))) •
          k.qChartZ y
      else 0) := by
  have hyb : y∈Metric.ball 0 (D.chart q hq).R' := mem_ball_of_morseNorm_lt (hy.trans (D.rm_lt_R' q hq))
  let L : TangentSpace fiveModel ((D.chart q hq).χ y)→L[ℝ](Fin 5→ℝ) :=
    mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)
  have hmodel : L (D.V ((D.chart q hq).χ y))=ModelField.modelField (D.chart q hq).k k.rq y :=
    D.model q hq y hy
  have hpush : L (k.qPush ((D.chart q hq).χ y))=k.qModel y :=
    (D.chart q hq).pullback_push k.qModel hyb
  have hp0 : k.pPush ((D.chart q hq).χ y)=0 :=
    (D.chart p hp).push_apply_of_notMem _ fun h =>
      (D.disjoint q hq p hp k.p_ne_q.symm).notMem_of_mem_left (mem_image_of_mem _ hyb) h
  change L (D.V ((D.chart q hq).χ y)+k.pPush ((D.chart q hq).χ y)+k.qPush ((D.chart q hq).χ y)+
      k.middle.localizedMiddle ((D.chart q hq).χ y)) = _
  rw [map_add,map_add,map_add,hp0,map_zero,add_zero,hmodel,hpush]
  congr 1
  split_ifs with hT
  · rw [k.middle.localizedMiddle_of_mem hT]
    unfold NativeMiddleField.Parameters.middle
    rw [map_add,map_smul,map_smul,map_neg,hmodel]
    rfl
  · rw [k.middle.localizedMiddle_of_notMem hT,map_zero]

omit [T2Space P] in
theorem norm_lt_rm_of_sq_lt_three_ε {r : CappedCylinder (U:Set P)} (hr : r∈({p,q}:Finset _))
    {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*k.ε) : morseNorm 5 y<D.rm r hr := by
  apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos r hr).le
  nlinarith [(k.hchart r hr).2,k.hε]

/-- Reference-sized actual consumer domain, derived from the original radii. -/
theorem pullback_field_p_of_sq_lt {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*k.ε) :
    (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart p hp).χ.symm ((D.chart p hp).χ y)
      (k.field ((D.chart p hp).χ y)) : Fin 5→ℝ) =
    ModelField.modelField 0 k.rp y+k.pModel y+
      (if (D.chart p hp).χ y∈k.middle.orientedTube then
        (2*(k.middle.β ((D.chart p hp).χ y)*k.middle.ψ ((D.chart p hp).χ y))) •
          (-ModelField.modelField 0 k.rp y) +
        (2*(k.middle.lam*(k.middle.β' ((D.chart p hp).χ y)*k.middle.ψ' ((D.chart p hp).χ y)))) •
          k.pChartZ y
      else 0) :=
  k.pullback_field_p (k.norm_lt_rm_of_sq_lt_three_ε hp hy)

theorem pullback_field_q_of_sq_lt {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*k.ε) :
    (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm ((D.chart q hq).χ y)
      (k.field ((D.chart q hq).χ y)) : Fin 5→ℝ) =
    ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
      (if (D.chart q hq).χ y∈k.middle.orientedTube then
        (2*(k.middle.β ((D.chart q hq).χ y)*k.middle.ψ ((D.chart q hq).χ y))) •
          (-ModelField.modelField (D.chart q hq).k k.rq y) +
        (2*(k.middle.lam*(k.middle.β' ((D.chart q hq).χ y)*k.middle.ψ' ((D.chart q hq).χ y)))) •
          k.qChartZ y
      else 0) :=
  k.pullback_field_q (k.norm_lt_rm_of_sq_lt_three_ε hq hy)

end Parameters
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelFieldAssembly
