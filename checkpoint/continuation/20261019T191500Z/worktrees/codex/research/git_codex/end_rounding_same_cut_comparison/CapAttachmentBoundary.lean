import ActualConeCapComparison

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped NNReal
namespace Poincare4D.EndRoundingSameCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open CommonEndCutProducer

variable {n k : ℕ} (hk : k≤n) (c ε : ℝ) (hε : 0<ε)

theorem lowerDepth_value (z : MorseModel n × ℝ) :
    morseNormalForm hk c z.1+z.2=c-ε-lowerDepth hk ε z/2 := by
  rw [morseNormalForm_split]
  dsimp [lowerDepth]
  ring

include hε in
theorem capFrom_lower_iff (q : CapCoordinates n k) :
    capFromFormula hk ε q∈lowerCone hk c ε ↔ ‖q.1.1‖=1 := by
  have hA:=capRadius_pos ε hε q.2
  have hs : (capRadius ε q.2)^2=2*ε+‖q.2.1‖^2+2*(q.2.2:ℝ) :=
    Real.sq_sqrt (by positivity)
  have hf : morseNormalForm hk c (capFromFormula hk ε q).1+(capFromFormula hk ε q).2=
      c-ε+(capRadius ε q.2)^2*(1-‖q.1.1‖^2)/2 := by
    rw [morseNormalForm_split]
    change c+(1/2:ℝ)*(‖posPart hk (recombine hk _ _)‖^2-
      ‖negPart hk (recombine hk _ _)‖^2)+(q.2.2:ℝ)=_
    rw [posPart_recombine,negPart_recombine,norm_smul,Real.norm_eq_abs,abs_of_pos hA,mul_pow]
    nlinarith only [hs]
  change ((0≤(q.2.2:ℝ)) ∧ _) ↔ _
  rw [hf]
  have hn:=q.1.2
  have hn0:=norm_nonneg q.1.1
  have hpos : 0<(capRadius ε q.2)^2 := sq_pos_of_pos hA
  constructor
  · intro hz
    have hnorm : 1≤‖q.1.1‖^2 := by nlinarith only [hz.2,hpos]
    nlinarith
  · intro hu
    exact ⟨q.2.2.property,by simp [hu]⟩

theorem capTransport_lower_iff
    (j : PositiveCoordinates (n-k) ≃ₜ PositiveCoordinates (n-k)) (z : filledCap hk ε) :
    (capTransport hk ε hε j z).1∈lowerCone hk c ε ↔ z.1∈lowerCone hk c ε := by
  let q:=capToCoordinates hk ε hε z
  have hz : (capFromCoordinates hk ε hε q).1=z.1 :=
    congrArg Subtype.val (capFrom_to hk ε hε z)
  change capFromFormula hk ε (q.1,j q.2)∈lowerCone hk c ε ↔ _
  rw [capFrom_lower_iff hk c ε hε]
  rw [←hz]
  exact (capFrom_lower_iff hk c ε hε q).symm

theorem boundary_representation (z : filledCap hk ε) (hz : z.1∈lowerCone hk c ε) :
    ∃u : NegativeUnit k, ∃w : PositiveCoordinates (n-k),
      (boundaryLower hk c ε hε u w).1=z.1 ∧ boundaryCap hk ε hε u w=z := by
  let q:=capToCoordinates hk ε hε z
  have hq : ‖q.1.1‖=1 := by
    apply (capFrom_lower_iff hk c ε hε q).mp
    have hv : capFromFormula hk ε q=z.1 := congrArg Subtype.val (capFrom_to hk ε hε z)
    simpa only [hv] using hz
  let u : NegativeUnit k:=⟨q.1.1,hq⟩
  have hcap : boundaryCap hk ε hε u q.2=z := by
    have heq : (⟨u.1,u.2.le⟩:NegativeDisk k)=q.1 := Subtype.ext rfl
    change capFromCoordinates hk ε hε (⟨u.1,u.2.le⟩,q.2)=z
    rw [heq]
    exact capFrom_to hk ε hε z
  refine ⟨u,q.2,?_,hcap⟩
  exact (boundary_lower_cap hk c ε hε u q.2).trans (congrArg Subtype.val hcap)

theorem continuous_boxCapMap (R h : ℝ) : Continuous (boxCapMap hk ε R h) := by
  have hv : Continuous (fun q : Cell k (n-k) => R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))) :=
    by fun_prop
  have ht : Continuous (fun q : Cell k (n-k) => h*(q.2:ℝ)) := by fun_prop
  have hu : Continuous (fun q : Cell k (n-k) => (q.1.1:EuclideanSpace ℝ (Fin k))) := by fun_prop
  have hs : Continuous (fun q : Cell k (n-k) =>
      Real.sqrt (2*ε+‖R • (q.1.2:EuclideanSpace ℝ (Fin (n-k)))‖^2+2*h*(q.2:ℝ))) :=
    by fun_prop
  exact ((continuous_recombine hk).comp ((hs.smul hu).prodMk hv)).prodMk ht

include hε in
theorem isCompact_rectangularCap (R h : ℝ) (hR : 0<R) (hh : 0<h) :
    IsCompact (rectangularCap hk ε R h) := by
  rw [←range_boxCapMap hk ε R h hε hR hh]
  exact isCompact_range (continuous_boxCapMap hk ε R h)

theorem isClosed_lowerCone : IsClosed (lowerCone hk c ε) :=
  (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le (((contDiff_morseNormalForm (m:=(⊤:ℕ∞)) hk c).continuous.comp continuous_fst).add
      continuous_snd) continuous_const)

end Poincare4D.EndRoundingSameCut
