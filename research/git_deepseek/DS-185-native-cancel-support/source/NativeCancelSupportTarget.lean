import NativeNormalChartInterior
import NativeCancellationBuffers

/-! Specification only: the second, genuinely different cancellation-field
support buffers and the actual closed conical support geometry. DS184 owns
the first third-radius buffers, regular domain and eta0 margin; Claude owns Z.
No proof or chosen successful support certificate is supplied here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def supportAxial (e₁ y : Fin 5→ℝ) : ℝ :=
  ⟪(EuclideanSpace.equiv (Fin 5) ℝ).symm y,(EuclideanSpace.equiv (Fin 5) ℝ).symm e₁⟫

def supportPerpSq (e₁ y : Fin 5→ℝ) : ℝ := morseNorm 5 y^2-supportAxial e₁ y^2

def pSupportRegion (δ τ : ℝ) (e₁ : Fin 5→ℝ) (ρB : ℝ) : Set (Fin 5→ℝ) :=
  {y | morseNorm 5 y≤ρB ∧ supportPerpSq e₁ y≤τ^2*supportAxial e₁ y^2+2*δ^2 ∧
    -δ ≤ supportAxial e₁ y}

def supportUq {k : ℕ} (hk : k≤5) (hk1 : k=1) (y : Fin 5→ℝ) : ℝ :=
  negPart hk y ⟨0,by omega⟩

def qSupportRegion {k : ℕ} (hk : k≤5) (hk1 : k=1)
    (δ τ σ uB : ℝ) : Set (Fin 5→ℝ) :=
  {y | supportUq hk hk1 y^2≤uB^2 ∧
    ‖posPart hk y‖^2≤τ^2*supportUq hk hk1 y^2+2*δ^2 ∧ -δ≤σ*supportUq hk hk1 y}

/-- Exact independent successor: annular scales that straddle the level
epsilon1/epsilon2, global theta control, and compact actual p/q supports.
The bump widths delta/tau are arbitrary explicit numbers satisfying the raw
inequalities; their later choice, cone estimates and Z are not inputs. -/
def nativeCancelSupportTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q})
    (_F : RelativeGradientFlow D), ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (_hkp : (D.chart p hp).k=0) (hkq : (D.chart q hq).k=1) {ε : ℝ},
    0<ε → (∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) → g p+2*ε<g q →
    let rp := (D.chart p hp).r₀
    let rq := (D.chart q hq).r₀
    let ε₁ := (rp^2/2+ε)/2
    let ε₂ := (rq^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ε₂
    let η := min (ε₁-rp^2/2) (ε₂-rq^2/2)/2
    let m' := 3/rp+3/rq+1
    let lo₁ := c₁-η/4
    let lo₂ := c₁+η/4
    let hi₁ := c₂-η/4
    let hi₂ := c₂+η/4
    let ρA := Real.sqrt (2*ε₁-η/2)
    let ρB := Real.sqrt (2*ε₁+η/2)
    let uA := Real.sqrt (2*ε₂-η/2)
    let uB := Real.sqrt (2*ε₂+η/2)
    3/rp<m' ∧ 3/rq<m' ∧ 0<m' ∧
    (∀ y : Fin 5→ℝ, ModelField.theta rp y*morseNorm 5 y<m') ∧
    (∀ y : Fin 5→ℝ, ModelField.theta rq y*morseNorm 5 y<m') ∧
    lo₁<lo₂ ∧ lo₂<hi₁ ∧ hi₁<hi₂ ∧
    (0<ρA ∧ rp<ρA ∧ ρA<ρB ∧ ρB^2<2*ε ∧ ρB<D.rm p hp ∧ ρB≤(D.chart p hp).R) ∧
    (0<uA ∧ rq<uA ∧ uA<uB ∧ uB^2<2*ε ∧ uB<D.rm q hq ∧ uB≤(D.chart q hq).R) ∧
    ρA^2=2*(lo₁-g p) ∧ ρB^2=2*(lo₂-g p) ∧
    uA^2=2*(g q-hi₂) ∧ uB^2=2*(g q-hi₁) ∧
    (∀ y : Fin 5→ℝ, ρA≤morseNorm 5 y → morseNorm 5 y≤ρB →
      g ((D.chart p hp).χ y)∈Icc lo₁ lo₂) ∧
    (∀ y : Fin 5→ℝ, posPart (D.chart q hq).hk y=0 →
      uA≤|supportUq (D.chart q hq).hk hkq y| →
      |supportUq (D.chart q hq).hk hkq y|≤uB → g ((D.chart q hq).χ y)∈Icc hi₁ hi₂) ∧
    (∀ (δ τ σ : ℝ) (e₁ : Fin 5→ℝ), 0<δ → 4*δ^2<ε → 0<τ → τ^2≤1/4 →
      morseNorm 5 e₁=1 → (σ=1 ∨ σ=-1) →
      let Kp := pSupportRegion δ τ e₁ ρB
      let Kq := qSupportRegion (D.chart q hq).hk hkq δ τ σ uB
      IsCompact Kp ∧ IsCompact Kq ∧
      (∀ y∈Kp, morseNorm 5 y^2<3*ε ∧ morseNorm 5 y<D.rm p hp ∧ morseNorm 5 y≤(D.chart p hp).R) ∧
      (∀ y∈Kq, morseNorm 5 y^2≤uB^2+τ^2*uB^2+2*δ^2 ∧
        morseNorm 5 y^2<3*ε ∧ morseNorm 5 y<D.rm q hq ∧ morseNorm 5 y≤(D.chart q hq).R) ∧
      Kp⊆Metric.ball 0 (D.chart p hp).R' ∧ Kq⊆Metric.ball 0 (D.chart q hq).R' ∧
      Kp⊆(D.chart p hp).χ.source ∧ Kq⊆(D.chart q hq).χ.source ∧
      IsCompact ((D.chart p hp).χ '' Kp) ∧ IsCompact ((D.chart q hq).χ '' Kq) ∧
      (∀ x∈(D.chart p hp).χ '' Kp, nativeModel.IsInteriorPoint x) ∧
      (∀ x∈(D.chart q hq).χ '' Kq, nativeModel.IsInteriorPoint x) ∧
      Disjoint ((D.chart p hp).χ '' Kp) ((D.chart q hq).χ '' Kq))

#check @nativeCancelSupportTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelSupportTargets
