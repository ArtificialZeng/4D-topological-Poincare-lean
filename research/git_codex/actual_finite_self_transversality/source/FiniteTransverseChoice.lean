import OriginalMasterBall
import ResidualTransversality
import RankTransverseStep

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualRelativePairCover ActualLocalPairTransversality ActualRankTransverseStep
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The actual jointly smooth master family has globally smooth slices. -/
theorem master_slice_smooth {n : ℕ}
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (η : ℝ)
    (hj : ContMDiffOn (JointModel n) JFour ∞
      (uncurry (masterFamily e ρ d)) (ball 0 η ×ˢ univ))
    (v : Parameters n) (hv : ‖v‖<η) :
    ContMDiff IPlane JFour ∞ (masterFamily e ρ d v) := by
  intro z
  have h : ContMDiffAt (JointModel n) JFour ∞ (uncurry (masterFamily e ρ d)) (v,z) := hj.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
    ⟨by simpa only [mem_ball,dist_zero_right] using hv,mem_univ z⟩)
  have hc : ContDiff ℝ ∞ (fun z : ℂ => (v,z)) := contDiff_const.prodMk contDiff_id
  exact h.comp z hc.contMDiff.contMDiffAt

/-- Actual finite Sard selection. Every stage uses the original fixed chart
and bump, updates just one master parameter coordinate, and stays in the
same master ball. The actual old compact residual and prior cores are kept
transverse by the proved fixed-bump step, not a genericity assumption. -/
theorem exists_finite_transverse_master_parameter {n : ℕ}
    (d : ℂ → X) (S U : Set ℂ) (hS : IsCompact S)
    (center : Fin n → ℂ × ℂ) (data : ∀ i, PairCoverData d U (center i))
    (η : ℝ) (hη : 0<η)
    (R : Set (ℂ × ℂ)) (hR : IsCompact R)
    (hinit : NativePairSurjectiveOn d R)
    (hsmooth : ∀ v : Parameters n, ‖v‖<η →
      ContMDiff IPlane JFour ∞ (masterFamily
        (fun i=>nativeInteriorChart (d (center i).1)) (fun i=>(data i).bump) d v))
    (hrank : ∀ v : Parameters n, ‖v‖<η → ∀ z∈S,
      Injective (mfderiv IPlane JFour (masterFamily
        (fun i=>nativeInteriorChart (d (center i).1)) (fun i=>(data i).bump) d v) z))
    (hchart : ∀ v : Parameters n, ‖v‖<η → ∀ j,
      MapsTo (masterFamily (fun i=>nativeInteriorChart (d (center i).1))
        (fun i=>(data i).bump) d v) (data j).sourceBuffer
        (nativeInteriorChart (d (center j).1)).source) :
    ∃ v : Parameters n, ‖v‖<η ∧
      NativePairSurjectiveOn (masterFamily
        (fun i=>nativeInteriorChart (d (center i).1)) (fun i=>(data i).bump) d v)
        (processedPairRegion R (fun i=>(data i).pairCore) n) := by
  classical
  let e := fun i => nativeInteriorChart (d (center i).1)
  let ρ := fun i => (data i).bump
  let A := fun i => (data i).pairCore
  let B := fun i => (data i).sourceBuffer
  let f := masterFamily e ρ d
  have hzero : f 0=d := ordered_zero e ρ d (List.finRange n)
  have H : ∀ k : ℕ, k≤n → ∃ v : Parameters n, ‖v‖<η ∧
      (∀ j, k≤j.val → v j=0) ∧
      NativePairSurjectiveOn (f v) (processedPairRegion R A k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0,by simpa only [norm_zero] using hη,fun _ _=>rfl,?_⟩
      rw [hzero,processedPairRegion_zero]
      exact hinit
    | succ k ih =>
      intro hk
      obtain ⟨v,hv,htail,htrans⟩ := ih (by omega)
      let i : Fin n := ⟨k,by omega⟩
      have hik : i.val=k := rfl
      have hcur : f v=prefixFamily e ρ d i.val v :=
        master_eq_prefix_of_tail_zero e ρ d i.val v htail
      have hcurB : ∀ j, MapsTo (f v) (B j) (e j).source := hchart v hv
      have hsupp : tsupport (ρ i)⊆(f v) ⁻¹' (e i).source :=
        fun z hz => hcurB i ((data i).support_subset_source hz)
      have hbound (z : ℂ) : ‖ρ i z‖≤1 := by
        rw [Real.norm_of_nonneg ((data i).bump_bounds z).1]
        exact ((data i).bump_bounds z).2
      have hpairs : ∀ q∈(data i).pairBuffer,
          f v q.1∈(e i).source ∧ f v q.2∈(e i).source := by
        intro q hq
        exact ⟨hcurB i ((data i).fst_buffer (subset_closure hq)),
          hcurB i ((data i).snd_buffer (subset_closure hq))⟩
      let G : Set Ambient := {w | Function.update v i w∈ball 0 η}
      have hu : Continuous (fun w : Ambient => Function.update v i w) := by
        apply continuous_pi
        intro j
        by_cases hji : j=i
        · subst j
          have he : (fun w : Ambient => Function.update v i w i)=(fun w : Ambient=>w) := by
            funext w
            exact Function.update_self i w v
          rw [he]
          exact continuous_id
        · simpa only [Function.update_of_ne hji] using (continuous_const : Continuous (fun _ : Ambient=>v j))
      have hGo : IsOpen G := isOpen_ball.preimage hu
      have h0G : (0 : Ambient)∈G := by
        have hu0 : Function.update v i 0=v := Function.update_eq_self_iff.mpr (htail i (by rfl)).symm
        change Function.update v i 0∈ball 0 η
        rw [hu0]
        simpa only [mem_ball,dist_zero_right] using hv
      obtain ⟨w,β,_hw,hwG,hdef,_hβ,_hβrank,_hβchart,hβtrans,_hβfixed,_hβrel,_hβcoords⟩ :=
        rankTransverseStepTarget_holds X (Fin n) (e i) (f v) (hsmooth v hv)
          (ρ i) (data i).smooth_bump (data i).compact_support hsupp hbound
          U (data i).support_permitted S hS (hrank v hv)
          (processedPairRegion R A k) (data i).pairBuffer
          (processedPairRegion_compact R hR A (fun j=>(data j).compact_pairCore) k)
          htrans (data i).open_pairBuffer hpairs (data i).swapped
          (fun q hq=>(data i).left_one q (subset_closure hq))
          (fun q hq=>(data i).right_zero q (subset_closure hq))
          B (fun j=>(e j).source) (fun j=>(data j).compact_sourceBuffer)
          (fun j=>(e j).open_source) hcurB G hGo h0G 1 (by norm_num)
      have hnew : f (Function.update v i w)=β := by
        change masterFamily e ρ d (Function.update v i w)=β
        rw [master_after_coordinate_update e ρ d i v w (fun j hj=>htail j (by omega)),←hcur]
        exact hdef.symm
      refine ⟨Function.update v i w,?_,?_,?_⟩
      · simpa only [G,mem_ofPred_eq,mem_ball,dist_zero_right] using hwG
      · intro j hj
        have hji : j≠i := by intro h; subst j; change k+1≤k at hj; omega
        rw [Function.update_of_ne hji]
        exact htail j (by omega)
      · rw [hnew]
        exact pair_surjective_mono β hβtrans
          (processedPairRegion_next_subset R A i (data i).pairBuffer (data i).core_subset_buffer)
  obtain ⟨v,hv,_htail,htrans⟩ := H n le_rfl
  exact ⟨v,hv,htrans⟩
end Poincare4D.ActualFiniteSelfTransversality
