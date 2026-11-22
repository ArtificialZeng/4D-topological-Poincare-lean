import B2CStatementsR3
import B2CDualR2
import B2CCancellationBandR3
noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

variable {D : BoundaryData Z}

private theorem reversed_reference_rate (x : W U) :
    dfV fiveModel (reversedBoundaryData D).base (reversedBoundaryData D).Vref x =
      dfV fiveModel D.base D.Vref x := by
  have hbase : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ D.base :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr D.smooth
  have hlin :
      (mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => 1 - D.base y) x : TangentSpace fiveModel x →L[ℝ] ℝ) =
        -mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x := by
    change mfderiv fiveModel 𝓘(ℝ,ℝ) ((fun _ => 1) - D.base) x = _
    rw [mfderiv_sub (mdifferentiableAt_const (c := (1 : ℝ)))
      (hbase.mdifferentiableAt (by simp)), mfderiv_const]
    exact zero_sub (mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x : TangentSpace fiveModel x →L[ℝ] ℝ)
  change (mfderiv fiveModel 𝓘(ℝ,ℝ) (fun y => 1 - D.base y) x) (-D.Vref x) =
    (mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x) (D.Vref x)
  rw [hlin]
  let A : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) D.base x
  change (-A) (-D.Vref x) = A (D.Vref x)
  rw [neg_apply, map_neg, neg_neg]

private theorem reverse_integral_curve_interval {L : ℝ → W U}
    {s t : Set ℝ} (hm : MapsTo (fun x : ℝ => -x) t s)
    (hL : IsMIntegralCurveOn (I := fiveModel) L D.Vref s) :
    IsMIntegralCurveOn (I := fiveModel) (fun r => L (-r)) (reversedBoundaryData D).Vref t := by
  intro r hr
  have hneg : HasMFDerivAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun r : ℝ => -r) r
      (-(1 : ℝ →L[ℝ] ℝ)) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((hasFDerivAt_id r).neg)
  have h := (hL (-r) (hm hr)).comp r hneg.hasMFDerivWithinAt hm
  apply h.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro u
  change ℝ at u
  change (-u) • D.Vref (L (-r)) = u • (-D.Vref (L (-r)))
  rw [neg_smul,smul_neg]

/-- The same closed collar data and the same band survive literal reversal
of the actual marked height and its field. -/
def reversedAdmissibleInputR3 (A : AdmissibleInputR3 D) :
    AdmissibleInputR3 (reversedBoundaryData D) where
  toAdmissibleInput := admissible_reversedR2 A.toAdmissibleInput
  frontier_in := A.frontier_in
  δ := A.δ
  δ_pos := A.δ_pos
  δ_lt_half := A.δ_lt_half
  low := A.high
  high := A.low
  side := A.side
  partition := A.partition.trans (congrArg (fun K => K ∪ A.side) (union_comm A.low A.high))
  low_height := by
    intro x hx
    change 1 - D.base x ≤ A.δ
    linarith [A.high_height x hx]
  high_height := by
    intro x hx
    change 1 - A.δ ≤ 1 - D.base x
    linarith [A.low_height x hx]
  low_fiber := by
    intro x hx
    obtain ⟨T,hT,L,h₀,hend,htrace,hV⟩ := A.high_fiber x hx
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc 0 (-T)) (Icc T 0) := by
      intro r hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    exact ⟨-T,neg_nonneg.mpr hT,fun t => L (-t),by simpa using h₀,by change L (-(-T)) ∈ Z.upper; simpa only [neg_neg] using hend,
      htrace.comp hmaps,reverse_integral_curve_interval hmaps hV⟩
  high_fiber := by
    intro x hx
    obtain ⟨T,hT,L,h₀,hend,htrace,hV⟩ := A.low_fiber x hx
    have hmaps : MapsTo (fun r : ℝ => -r) (Icc (-T) 0) (Icc 0 T) := by
      intro r hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    exact ⟨-T,neg_nonpos.mpr hT,fun t => L (-t),by simpa using h₀,by change L (-(-T)) ∈ Z.lower; simpa only [neg_neg] using hend,
      htrace.comp hmaps,reverse_integral_curve_interval hmaps hV⟩
  side_fiber := by
    intro x hx
    obtain ⟨L,h₀,htrace,hV,hheight⟩ := A.side_fiber x hx
    let J := Icc ((reversedBoundaryData D).base x - 1) ((reversedBoundaryData D).base x)
    have hmaps : MapsTo (fun r : ℝ => -r) J (Icc (D.base x - 1) (D.base x)) := by
      intro r hr
      change 1 - D.base x - 1 ≤ r ∧ r ≤ 1 - D.base x at hr
      exact ⟨by linarith [hr.2],by linarith [hr.1]⟩
    refine ⟨fun t => L (-t),by simpa using h₀,htrace.comp hmaps,
      reverse_integral_curve_interval hmaps hV,?_⟩
    intro r hr
    change 1 - D.base (L (-r)) = 1 - D.base x - r
    rw [hheight _ (hmaps hr)]
    ring
  side_unit := by
    intro x hx
    rw [reversed_reference_rate]
    exact A.side_unit x hx

variable [T2Space P]

def reversedAdmissibleStateR3 {A : AdmissibleInputR3 D} (S : AdmissibleState A) :
    AdmissibleState (reversedAdmissibleInputR3 A) := by
  refine ⟨reversedMorseState S.val,?_⟩
  intro x hx
  have hs := S.property x (crit_reversedMorseState S.val ▸ hx)
  change 1 - S.val.f x ∈ Ioo A.δ (1 - A.δ)
  exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

def unreversedAdmissibleStateR3 {A : AdmissibleInputR3 D}
    (S : AdmissibleState (reversedAdmissibleInputR3 A)) : AdmissibleState A := by
  refine ⟨unreversedMorseState S.val,?_⟩
  intro x hx
  have hs := S.property x (crit_unreversedMorseState S.val ▸ hx)
  change S.val.f x ∈ Ioo A.δ (1 - A.δ) at hs
  change 1 - S.val.f x ∈ Ioo A.δ (1 - A.δ)
  exact ⟨by linarith [hs.2],by linarith [hs.1]⟩

private theorem band_state_index_le_five (S : MorseState D) {x : W U} (hx : x ∈ Crit S) :
    Index S x ≤ 5 := by
  have hi := ActualMorseIndexReversal.morseIndex_neg_add_finrank (S.nondegenerate x hx.1 hx.2)
  have he : morseIndex nativeModel (fun y => -S.f y) x + Index S x = 5 := by
    simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi
  omega

/-- High elimination uses the actual reversed collar without losing the
band. The reversed low producers retain their exact count guarantees. -/
theorem b2s8R3_of_reversed_leaves (A : AdmissibleInputR3 D)
    (h2 : B2S2R3 (reversedAdmissibleInputR3 A))
    (h3 : B2S3R3 (reversedAdmissibleInputR3 A))
    (h6 : B2S6R3 (reversedAdmissibleInputR3 A)) : B2S8R3 A := by
  refine ⟨⟨reversedTriad Z,reversedBoundaryData D,reversedAdmissibleInputR3 A,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro _ _ h4 h5 _ _ hπ S hS
  let R := reversedAdmissibleStateR3 S
  have hπ' := pi1Data_reversedTriad hπ
  have cancel := b2s7R3_holds (reversedAdmissibleInputR3 A)
  have hRhi : Allowed R.val {k | k ≤ 3} := allowed_reversedMorseState_le_three S.val hS
  obtain ⟨B,hRB,hBord,hBcrit,hBidx⟩ := h2 R
  obtain ⟨C,hBC,hClo,hCc⟩ := h3 cancel hπ' B hBord
  obtain ⟨E,hCE,hEord,hEcrit,hEidx⟩ := h2 C
  have hElo := allowed_of_reorder hEcrit hEidx hClo
  obtain ⟨T,hET,hTlo,_,hTc⟩ := h6 h4 h5 cancel hπ' E hEord hElo
  have hz (k : ℕ) (hk : k = 4 ∨ k = 5) : countIndex T.val k = 0 := by
    calc
      countIndex T.val k = countIndex E.val k := hTc k (by omega) (by omega) (by omega)
      _ = countIndex C.val k := b2c_countIndex_reordered hEcrit hEidx k
      _ = countIndex B.val k := hCc k (by omega)
      _ = countIndex R.val k := b2c_countIndex_reordered hBcrit hBidx k
      _ = 0 := (b2c_countIndex_zero_iff R.val k).mpr (fun x hx he => by
        have hle : Index R.val x ≤ 3 := hRhi x hx
        omega)
  have hRT : Changes R.val T.val :=
    b2c_changes_trans hRB (b2c_changes_trans hBC (b2c_changes_trans hCE hET))
  refine ⟨unreversedAdmissibleStateR3 T, (changes_unreversedMorseState_iff S.val T.val).mp hRT, ?_⟩
  intro x hx
  have hx' : x ∈ Crit T.val := crit_unreversedMorseState T.val ▸ hx
  have hlo : 2 ≤ Index T.val x := hTlo x hx'
  have hhi := band_state_index_le_five T.val hx'
  have hn4 := (b2c_countIndex_zero_iff T.val 4).mp (hz 4 (Or.inl rfl)) x hx'
  have hn5 := (b2c_countIndex_zero_iff T.val 5).mp (hz 5 (Or.inr rfl)) x hx'
  change Index (unreversedMorseState T.val) x ∈ ({2,3} : Set ℕ)
  simp only [mem_insert_iff,mem_singleton_iff]
  rw [index_unreversedMorseState T.val x hx']
  omega

end Poincare4D.B2S
