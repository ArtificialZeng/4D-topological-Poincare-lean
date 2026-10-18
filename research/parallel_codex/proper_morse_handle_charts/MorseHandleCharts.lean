import DifferentialGeometry.Topology.Morse.SmoothMorseChart
import DifferentialGeometry.Topology.Morse.ModelTransport
import CappedBoundary
import Poincare4D.BasicTopology
import DifferentialGeometry.Topology.Morse.RelativeApproximation

/-! Interior Morse charts with actual finite disjoint neighborhoods.
The ambient capped cobordism retains its native boundary atlas. -/
noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ProperMorseHandleCharts
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment

section Local
variable {n : ℕ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel n) H) [IsManifold I ∞ X]

/-- The reference normal form shrunk into any prescribed actual open
neighborhood. The returned native `MorseChart` is handle-attachment data. -/
theorem exists_morse_chart_in {f : X → ℝ} (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (p : X) (hp : I.IsInteriorPoint p) (k : ℕ) (hk : k≤n)
    (hnd : IsNondegenerateCriticalPointAt I f p)
    (hi : sigNeg (chartHessianAt (fun y=>f ((extChartAt I p).symm y))
      (extChartAt I p p))=k) (O : Set X) (hO : IsOpen O) (hpO : p∈O) :
    ∃ data : MorseChart n k hk (f p) I f,
      data.p=p ∧ 0∈data.χ.source ∧ p∈data.χ.target ∧
      data.χ.target⊆O ∧
      (∀x∈data.χ.target,I.IsInteriorPoint x) ∧
      (∀y∈data.χ.source,f (data.χ y)=morseNormalForm hk (f p) y) := by
  obtain ⟨χ,h0,hpχ,hn,hint⟩ := exists_interior_morse_normal_form I f hf p hp k hk hnd hi
  let e := (χ.toOpenPartialHomeomorph.symm.restrOpen O hO).symm
  have he0 : (0:MorseModel n)∈e.source := by
    change 0∈χ.source ∧ χ 0∈O
    exact ⟨h0,hpχ.symm ▸ hpO⟩
  obtain ⟨r,hr,hrball⟩ := Metric.isOpen_iff.mp e.open_source 0 he0
  let R := r/2
  have hR : 0<R := half_pos hr
  have hRr : R<r := by dsimp [R]; linarith
  have hclosed (y:MorseModel n) (hy:morseNorm n y≤R) : y∈e.source := by
    apply hrball
    rw [Metric.mem_ball,dist_zero_right]
    exact ((supNorm_le_morseNorm y).trans hy).trans_lt hRr
  have hb : Metric.ball (0:MorseModel n) R⊆e.source :=
    (Metric.ball_subset_ball hRr.le).trans hrball
  let data : MorseChart n k hk (f p) I f := {
    p := p
    R := R
    smoothRadius := R
    ε := R^2/4
    χ := e
    map_zero := hpχ
    radius_pos := hR
    smoothRadius_pos := hR
    epsilon_pos := by positivity
    sqrt_two_epsilon_le_radius := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨hR.le,by nlinarith [sq_nonneg R]⟩
    normalForm_on := fun y hy=>hn y (hclosed y hy).1
    closedBall_subset_source := hclosed
    contMDiffOn := χ.contMDiffOn.mono (fun y hy=>(hb hy).1)
    symm_contMDiffOn := χ.symm.contMDiffOn.mono (by
      rintro x ⟨y,hy,rfl⟩
      exact χ.map_source (hb hy).1) }
  refine ⟨data,rfl,he0,?_,?_,?_,?_⟩
  · exact hpχ ▸ e.map_source he0
  · intro x hx
    exact hx.2
  · intro x hx
    exact hint x hx.1
  · intro y hy
    exact hn y hy.1

private theorem index_le (Q : QuadraticForm ℝ (MorseModel n)) : sigNeg Q≤n := by
  have hdim : Module.finrank ℝ (MorseModel n)=n := by simp [MorseModel]
  simpa only [sigNeg,hdim] using sigPos_le_finrank (-Q)

/-- Simultaneously shrink the actual reference handle charts at a finite
set into mutually disjoint neighborhoods, inside any prescribed open set. -/
theorem exists_finite_disjoint_handle_charts [T2Space X] {f : X → ℝ}
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (A : Set X) (hA : A.Finite)
    (hinterior : ∀p∈A,I.IsInteriorPoint p)
    (hnd : ∀p∈A,IsNondegenerateCriticalPointAt I f p)
    (O : Set X) (hO : IsOpen O) (hAO : A⊆O) :
    ∃ (k : A → ℕ) (hk : ∀p,k p≤n)
      (D : (p:A) → MorseChart n (k p) (hk p) (f p.val) I f),
      (∀p,(D p).p=p.val ∧ 0∈(D p).χ.source ∧ p.val∈(D p).χ.target ∧
        (D p).χ.target⊆O ∧ (∀x∈(D p).χ.target,I.IsInteriorPoint x) ∧
        (∀y∈(D p).χ.source,f ((D p).χ y)=morseNormalForm (hk p) (f p.val) y)) ∧
      Pairwise (fun p q:A => Disjoint (D p).χ.target (D q).χ.target) := by
  classical
  obtain ⟨V,hV,hdisj⟩ := hA.t2_separation
  let Q (p:A) := chartHessianAt (fun y=>f ((extChartAt I p.val).symm y))
    (extChartAt I p.val p.val)
  let k (p:A) := sigNeg (Q p)
  have hk (p:A) : k p≤n := index_le (Q p)
  have hd (p:A) := exists_morse_chart_in I hf p.val (hinterior _ p.property)
    (k p) (hk p) (hnd _ p.property) rfl (V p.val ∩ O) ((hV _).2.inter hO)
    ⟨(hV _).1,hAO p.property⟩
  choose D hD using hd
  refine ⟨k,hk,D,?_,?_⟩
  · intro p
    exact ⟨(hD p).1,(hD p).2.1,(hD p).2.2.1,
      (hD p).2.2.2.1.trans inter_subset_right,(hD p).2.2.2.2.1,(hD p).2.2.2.2.2⟩
  · intro p q hpq
    exact (hdisj p.property q.property (fun h=>hpq (Subtype.ext h))).mono
      ((hD p).2.2.2.1.trans inter_subset_left)
      ((hD q).2.2.2.1.trans inter_subset_left)
end Local

/-- The concrete five-dimensional vector model of the capped cobordism,
reindexed only by a continuous linear equivalence. -/
def fiveCoordinates : (Euclidean4 × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] MorseModel 5 :=
  (LinearEquiv.ofFinrankEq _ _ (by simp [Euclidean4,MorseModel])).toContinuousLinearEquiv

def fiveModel : ModelWithCorners ℝ (MorseModel 5)
    (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
  ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).transContinuousLinearEquiv fiveCoordinates

section Capped
variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P] [T2Space P] (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

/-- On every compact region, all ACTUAL native critical points are finite
and carry actual pairwise disjoint five-dimensional handle charts. -/
def HasSeparatedHandleCharts (f : ProperCobordism.CappedCylinder (U:Set P) → ℝ) : Prop :=
  ∀K : Set (ProperCobordism.CappedCylinder (U:Set P)), IsCompact K →
    let A := {p | p∈K ∧ IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p}
    A.Finite ∧ ∃(k : A → ℕ) (hk : ∀p,k p≤5)
      (D : (p:A) → MorseChart 5 (k p) (hk p) (f p.val) fiveModel f),
      (∀p,(D p).p=p.val ∧ 0∈(D p).χ.source ∧ p.val∈(D p).χ.target ∧
        (∀x∈(D p).χ.target,((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint x) ∧
        (∀y∈(D p).χ.source,f ((D p).χ y)=morseNormalForm (hk p) (f p.val) y)) ∧
      Pairwise (fun p q:A => Disjoint (D p).χ.target (D q).χ.target)

/-- The same actual capped function supplies the handle-chart collection;
no chart certificate or boundaryless cobordism premise is used. -/
theorem hasSeparatedHandleCharts_of_morse {f : ProperCobordism.CappedCylinder (U:Set P) → ℝ}
    (hf : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f)
    (hnd : ∀p,IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p →
      IsNondegenerateCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p)
    (N : Set (ProperCobordism.CappedCylinder (U:Set P))) (hN : IsOpen N)
    (hbN : ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary _⊆N)
    (hNC : ∀p∈N,¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) f p) :
    HasSeparatedHandleCharts U f := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  let X := ProperCobordism.CappedCylinder (U:Set P)
  let : IsManifold I ∞ X := CappedBoundary.isManifold_capped U
  let : IsManifold fiveModel ∞ X := by
    change IsManifold (I.transContinuousLinearEquiv fiveCoordinates) ∞ X
    infer_instance
  let d : X ≃ₘ^∞⟮I,fiveModel⟯ X :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv I X fiveCoordinates
  have hInt (p:X) : I.IsInteriorPoint p ↔ fiveModel.IsInteriorPoint p :=
    (d.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)
  have hcritInt (p:X) (hp:IsCriticalPointAt I f p) : I.IsInteriorPoint p := by
    by_contra hn
    exact hNC p (hbN ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn)) hp
  have hf5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left (I:=I) fiveCoordinates).mpr hf
  intro K hK
  let A : Set X := {p | p∈K ∧ IsCriticalPointAt I f p}
  have hKI : ∀p∈K\N,I.IsInteriorPoint p := by
    intro p hp
    by_contra hn
    exact hp.2 (hbN ((I.isBoundaryPoint_iff_not_isInteriorPoint p).mpr hn))
  have hfin : A.Finite := by
    apply (finite_criticalPoints_inter_of_isCompact hf
      (hK.inter_right hN.isClosed_compl) hKI (fun p _=>hnd p)).subset
    intro p hp
    exact ⟨⟨hp.1,fun hn=>hNC p hn hp.2⟩,hp.2⟩
  obtain ⟨k,hk,D,hD,hdisj⟩ := exists_finite_disjoint_handle_charts fiveModel hf5 A hfin
    (fun p hp=>(hInt p).mp (hcritInt p hp.2))
    (fun p hp=>(isNondegenerateCriticalPointAt_transContinuousLinearEquiv_iff
      I fiveCoordinates hf (hcritInt p hp.2)).mpr (hnd p hp.2))
    Set.univ isOpen_univ (subset_univ _)
  refine ⟨hfin,k,hk,D,?_,hdisj⟩
  intro p
  exact ⟨(hD p).1,(hD p).2.1,(hD p).2.2.1,
    fun x hx=>(hInt x).mpr ((hD p).2.2.2.2.1 x hx),(hD p).2.2.2.2.2⟩
end Capped
end Poincare4D.ProperMorseHandleCharts
