import NativeFiniteDisjointCancelTarget
import NativeCancelPairSubstrip

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace BigOperators
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelCore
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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι→ℝ}
  {f : ι→CappedCylinder (U:Set P)→ℝ}

/-- Finite corrections to the original function, on the literal same W. -/
def assemble (g : CappedCylinder (U:Set P)→ℝ) (f : ι→CappedCylinder (U:Set P)→ℝ)
    (x : CappedCylinder (U:Set P)) : ℝ := g x+∑ i, (f i x-g x)

theorem assemble_eq_single
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ι) (x : CappedCylinder (U:Set P))
    (hoff : ∀ j, j≠i → g x∉Ioo (a j) (b j)) : assemble g f x=f i x := by
  have hsum : ∑ j, (f j x-g x)=f i x-g x := by
    apply Finset.sum_eq_single i
    · intro j _ hji
      rw [(hm j).eqOn (hoff j hji)]
      exact sub_self _
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  dsimp only [assemble]
  rw [hsum]
  ring

theorem assemble_eq_off
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (x : CappedCylinder (U:Set P)) (hoff : ∀ i, g x∉Ioo (a i) (b i)) :
    assemble g f x=g x := by
  have hsum : ∑ i, (f i x-g x)=0 :=
    Finset.sum_eq_zero fun i _ => by rw [(hm i).eqOn (hoff i)]; exact sub_self _
  simp only [assemble,hsum,add_zero]

theorem assemble_eq_on_closed
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ι) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
    assemble g f x=f i x := by
  apply assemble_eq_single hm i x
  intro j hji hxj
  exact Set.disjoint_left.mp (hd hji.symm) hx (Ioo_subset_Icc_self hxj)

/-- Disjoint CLOSED windows, continuity of the ORIGINAL g and finiteness
give genuine neighborhood equality, including the endpoint levels. -/
theorem assemble_eventually_eq_on_closed
    (hg : Continuous g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ι) (x : CappedCylinder (U:Set P)) (hx : g x∈Icc (a i) (b i)) :
    assemble g f =ᶠ[𝓝 x] f i := by
  have hothers : ∀ᶠ y in 𝓝 x, ∀ j, j≠i → g y∉Ioo (a j) (b j) := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hji : j=i
    · subst j
      exact Eventually.of_forall fun _ h => (h rfl).elim
    · have hxj : g x∉Icc (a j) (b j) :=
        fun hj => Set.disjoint_left.mp (hd (Ne.symm hji)) hx hj
      have hopen : IsOpen ((g ⁻¹' Icc (a j) (b j))ᶜ) :=
        (isClosed_Icc.preimage hg).isOpen_compl
      filter_upwards [hopen.mem_nhds hxj] with y hy _
      exact fun hy' => hy (Ioo_subset_Icc_self hy')
  filter_upwards [hothers] with y hy
  exact assemble_eq_single hm i y hy

theorem assemble_closed_mem_iff
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (i : ι) (x : CappedCylinder (U:Set P)) :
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
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i)) (i : ι) :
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

/-- Generic finite assembly of actual single-window outputs. Its Final
constructs those outputs from raw original D/F data, rather than assuming them. -/
theorem assemble_conclusion
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hd : Pairwise (fun i j => Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))))
    (hm : ∀ i, ModifiedWithin g (a i) (b i) (f i))
    (hs : ∀ i, MorseStrip fiveModel (f i) (a i) (b i))
    (hno : ∀ i x, f i x∈Ioo (a i) (b i) → ¬ IsCriticalPointAt fiveModel (f i) x) :
    BatchConclusion (g:=g) a b (assemble g f) := by
  have hsm : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (assemble g f) :=
    hg.add (contMDiff_finsetSum (fun i _ => (hs i).smooth.sub hg))
  have hn : ∀ x, assemble g f x∈(⋃ i, Ioo (a i) (b i)) →
      ¬ IsCriticalPointAt fiveModel (assemble g f) x := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have horig : g x∈Ioo (a i) (b i) := by
      change x∈g ⁻¹' Ioo (a i) (b i)
      rw [← (assemble_preimages hd hm i).1]
      exact hi
    have hev := assemble_eventually_eq_on_closed hg.continuous hd hm i x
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
      have hev := assemble_eventually_eq_on_closed hg.continuous hd hm i x horig
      rw [hev.eq_of_nhds] at hx
      exact fun hc => (hs i).regular x hx
        ((MonotoneShift.isCriticalPointAt_congr_nhds hev).mp hc)
    · intro x hx hc
      exact (hn x (mem_iUnion.mpr ⟨i,hx⟩) hc).elim

end Poincare4D.NativeRelativeCriticalSwap.NativeFiniteDisjointCancelCore
