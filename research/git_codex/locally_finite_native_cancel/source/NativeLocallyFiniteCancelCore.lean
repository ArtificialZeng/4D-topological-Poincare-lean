import NativeLocallyFiniteCancelTarget
import NativeCancelPairSubstrip

/-! Genuinely countable supported modification on the same W. The single-window
outputs are explicit hypotheses of this Core; the Final constructs them from
the original RawCancelPair family. No finite-family assembly theorem is used. -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace BigOperators
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFiniteDisjointCancelTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {a b : ℕ→ℝ} {f : ℕ→CappedCylinder (U:Set P)→ℝ}

/-- Countable locally finite correction sum to the ORIGINAL function. -/
def assemble (g : CappedCylinder (U:Set P)→ℝ)
    (f : ℕ→CappedCylinder (U:Set P)→ℝ) (x : CappedCylinder (U:Set P)) : ℝ :=
  g x+∑ᶠ i, (f i x-g x)

/-- Every correction is supported inside its original numerical window. -/
theorem correction_support_subset
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i)) (i : ℕ) :
    Function.support (fun x => f i x-g x) ⊆ g ⁻¹' Icc (a i) (b i) := by
  intro x hx
  by_contra hnot
  have hoff : g x∉Ioo (a i) (b i) := fun h => hnot (Ioo_subset_Icc_self h)
  change f i x-g x≠0 at hx
  exact hx (by rw [(hm i).eqOn hoff]; exact sub_self _)

/-- Local finiteness is pulled back along continuous ORIGINAL g. -/
theorem locallyFinite_corrections (hg : Continuous g)
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i)) :
    LocallyFinite (fun i => Function.support (fun x => f i x-g x)) :=
  (hlf.preimage_continuous hg).subset (correction_support_subset hm)

theorem assemble_eq_single
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ℕ) (x : CappedCylinder (U:Set P))
    (hoff : ∀ j, j≠i → g x∉Ioo (a j) (b j)) : assemble g f x=f i x := by
  have hsum : ∑ᶠ j, (f j x-g x)=f i x-g x := by
    apply finsum_eq_single (fun j => f j x-g x) i
    intro j hji
    rw [(hm j).eqOn (hoff j hji)]
    exact sub_self _
  dsimp only [assemble]
  rw [hsum]
  ring

theorem assemble_eq_off
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (x : CappedCylinder (U:Set P)) (hoff : ∀ i, g x∉Ioo (a i) (b i)) :
    assemble g f x=g x := by
  have hsum : ∑ᶠ i, (f i x-g x)=0 :=
    finsum_eq_zero_of_forall_eq_zero fun i => by
      rw [(hm i).eqOn (hoff i)]
      exact sub_self _
  simp only [assemble,hsum,add_zero]

theorem assemble_eq_on_closed
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ℕ) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
    assemble g f x=f i x := by
  apply assemble_eq_single hm i x
  intro j hji hxj
  exact Set.disjoint_left.mp (hd hji.symm) hx (Ioo_subset_Icc_self hxj)

/-- A locally finite closed family gives a common neighbourhood avoiding ALL
other windows. This includes endpoint levels, where open-strip reasoning fails. -/
theorem assemble_eventually_eq_on_closed (hg : Continuous g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ℕ) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
    assemble g f =ᶠ[𝓝 x] f i := by
  have hn := (hlf.preimage_continuous hg).iInter_compl_mem_nhds
    (fun j => isClosed_Icc.preimage hg) x
  filter_upwards [hn] with y hy
  apply assemble_eq_single hm i y
  intro j hji hyj
  have hxj : g x∉Icc (a j) (b j) :=
    fun hj => Set.disjoint_left.mp (hd hji.symm) hx hj
  exact (mem_iInter₂.mp hy j hxj) (Ioo_subset_Icc_self hyj)

theorem assemble_closed_mem_iff
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ℕ) (x : CappedCylinder (U:Set P)) :
    assemble g f x∈Icc (a i) (b i) ↔ g x∈Icc (a i) (b i) := by
  have hfi : f i x∈Icc (a i) (b i) ↔ g x∈Icc (a i) (b i) := by
    change x∈f i ⁻¹' Icc (a i) (b i) ↔ x∈g ⁻¹' Icc (a i) (b i)
    rw [(hm i).preimage_Icc]
  constructor
  · intro hx
    by_contra hnot
    by_cases hsome : ∃ j, g x∈Ioo (a j) (b j)
    · obtain ⟨j,hj⟩ := hsome
      have hji : j≠i := by
        intro heq
        subst j
        exact hnot (Ioo_subset_Icc_self hj)
      have hnewj : assemble g f x∈Icc (a j) (b j) := by
        rw [assemble_eq_on_closed hd hm j x (Ioo_subset_Icc_self hj)]
        exact Ioo_subset_Icc_self ((hm j).mapsTo hj)
      exact Set.disjoint_left.mp (hd hji.symm) hx hnewj
    · have hoff : ∀ j, g x∉Ioo (a j) (b j) := fun j hj => hsome ⟨j,hj⟩
      rw [assemble_eq_off hm x hoff] at hx
      exact hnot hx
  · intro hx
    rw [assemble_eq_on_closed hd hm i x hx]
    exact hfi.mpr hx

theorem assemble_preimages
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i)) (i : ℕ) :
    assemble g f ⁻¹' Ioo (a i) (b i)=g ⁻¹' Ioo (a i) (b i) ∧
      assemble g f ⁻¹' Icc (a i) (b i)=g ⁻¹' Icc (a i) (b i) := by
  constructor
  · ext x
    change assemble g f x∈Ioo (a i) (b i) ↔ g x∈Ioo (a i) (b i)
    constructor
    · intro hx
      have hxc := (assemble_closed_mem_iff hd hm i x).mp (Ioo_subset_Icc_self hx)
      rw [assemble_eq_on_closed hd hm i x hxc] at hx
      change x∈g ⁻¹' Ioo (a i) (b i)
      rw [← (hm i).preimage_Ioo]
      exact hx
    · intro hx
      rw [assemble_eq_on_closed hd hm i x (Ioo_subset_Icc_self hx)]
      exact (hm i).mapsTo hx
  · ext x
    exact assemble_closed_mem_iff hd hm i x

/-- The sum is smooth because its supports are locally finite, not because
there are finitely many chosen pairs. -/
theorem assemble_smooth
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (hs : ∀ i, ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (f i)) :
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (assemble g f) :=
  hg.add (contMDiff_finsum (fun i => (hs i).sub hg)
    (locallyFinite_corrections hg.continuous hlf hm))

/-- Optional relative conclusion, only if the actual local modifications
fix the specified set. No physical-end fixing is asserted automatically. -/
theorem assemble_fixed (S : Set (CappedCylinder (U:Set P)))
    (hfix : ∀ i, EqOn (f i) g S) : EqOn (assemble g f) g S := by
  intro x hx
  have hz : ∑ᶠ i, (f i x-g x)=0 :=
    finsum_eq_zero_of_forall_eq_zero fun i => by rw [hfix i hx]; exact sub_self _
  simp only [assemble,hz,add_zero]

/-- Full countable batch conclusion; the Final supplies these local outputs
using the unconditional original-data single-pair theorem. -/
theorem assemble_conclusion
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hlf : LocallyFinite (fun i => Icc (a i) (b i)))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (hs : ∀ i, MorseStrip fiveModel (f i) (a i) (b i))
    (hno : ∀ i x, f i x∈Ioo (a i) (b i) → ¬ IsCriticalPointAt fiveModel (f i) x) :
    BatchConclusion (g:=g) a b (assemble g f) := by
  have hsm := assemble_smooth hg hlf hm (fun i => (hs i).smooth)
  have hn : ∀ x, assemble g f x∈(⋃ i, Ioo (a i) (b i)) →
      ¬ IsCriticalPointAt fiveModel (assemble g f) x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have horig : g x∈Ioo (a i) (b i) := by
      change x∈g ⁻¹' Ioo (a i) (b i)
      rw [← (assemble_preimages hd hm i).1]
      exact hi
    have hev := assemble_eventually_eq_on_closed hg.continuous hd hlf hm i x
      (Ioo_subset_Icc_self horig)
    exact fun hc => hno i x ((hm i).mapsTo horig)
      ((MonotoneShift.isCriticalPointAt_congr_nhds hev).mp hc)
  refine ⟨hsm,?_,assemble_preimages hd hm,?_,hn⟩
  · intro x hx
    apply assemble_eq_off hm x
    intro i hi
    exact hx (mem_iUnion.mpr ⟨i,hi⟩)
  · intro i
    refine ⟨hsm,(hs i).lt,?_,?_,?_⟩
    · rw [(assemble_preimages hd hm i).2]
      simpa only [(hm i).preimage_Icc] using (hs i).compact
    · intro x hx
      have hv : assemble g f x∈Icc (a i) (b i) := by
        rcases hx with hx | hx
        · rw [hx]; exact ⟨le_rfl,(hs i).lt.le⟩
        · rw [hx]; exact ⟨(hs i).lt.le,le_rfl⟩
      have horig := (assemble_closed_mem_iff hd hm i x).mp hv
      have hev := assemble_eventually_eq_on_closed hg.continuous hd hlf hm i x horig
      rw [hev.eq_of_nhds] at hx
      exact fun hc => (hs i).regular x hx
        ((MonotoneShift.isCriticalPointAt_congr_nhds hev).mp hc)
    · intro x hx hc
      exact (hn x (mem_iUnion.mpr ⟨i,hx⟩) hc).elim

end Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeLocallyFiniteCancelCore.assemble_conclusion
