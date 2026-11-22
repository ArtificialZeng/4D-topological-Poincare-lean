import A3RCutDepth
import A3RPhysicalDepth

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

abbrev rawRidge (O : AnchoredOutput seed) (n m : ℕ) : Set (W U) :=
  (frontier (O.ends.raw.tail n) ∪ frontier (O.ends.raw.tail m)) ∩ cylinderBoundary U

def rawChamfer (O : AnchoredOutput seed) (n m : ℕ) (ε : ℝ) (x : W U) : ℝ :=
  chamfer ε (a3ShellDepth O n m x,physicalDepth x)

abbrev rawChamferCarrier (O : AnchoredOutput seed) (n m : ℕ) (ε : ℝ) :=
  chamferCarrier ε (a3ShellDepth O n m) (physicalDepth (U := U))

theorem rawRidge_compact (O : AnchoredOutput seed) (n m : ℕ) : IsCompact (rawRidge O n m) := by
  have hclosed : IsClosed (cylinderBoundary U) := by
    have h : cylinderBoundary U = {x | physicalDepth x = 0} :=
      Set.ext fun x => (physicalDepth_zero_iff x).symm
    rw [h]
    exact isClosed_eq physicalDepth_smooth.continuous continuous_const
  exact ((O.ends.raw.frontier_compact n).union (O.ends.raw.frontier_compact m)).inter_right hclosed

theorem rawRidge_subset_shell (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    rawRidge O n m ⊆ O.ends.raw.tail n \ interior (O.ends.raw.tail m) := by
  intro x hx
  exact (a3ShellDepth_mem O hnm x).2 ((a3ShellDepth_zero_iff O n m x).2 hx.1).ge

theorem positive_raw_depths (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m) :
    ∃ p : W U, 0 < a3ShellDepth O n m p ∧ 0 < physicalDepth p := by
  obtain ⟨x,hx,_⟩ := positive_frontier_meets_side O .bottom (Nat.zero_lt_of_lt hnm)
  have hxm := (O.ends.raw.closed m).frontier_subset hx
  have hxn := e1a_nested_interior O hnm hxm
  have hxc : x ∈ closure (O.ends.raw.tail m)ᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨y,hyI,hyT⟩ := mem_closure_iff.mp hxc _ isOpen_interior hxn
  let K := interior (O.ends.raw.tail n) ∩ (O.ends.raw.tail m)ᶜ
  have hK : IsOpen K := isOpen_interior.inter (O.ends.raw.closed m).isOpen_compl
  obtain ⟨p,hp,hpd⟩ := positive_physicalDepth_meets K hK ⟨y,hyI,hyT⟩
  refine ⟨p, ?_,hpd⟩
  apply mul_pos (((a3TailDepth O n).interior_iff p).1 hp.1)
  have hb : ¬ 0 ≤ (a3TailDepth O m).value p := fun h => hp.2 (((a3TailDepth O m).tail_iff p).2 h)
  exact neg_pos.2 (lt_of_not_ge hb)

theorem raw_chamfer_regular_frontier (O : AnchoredOutput seed) (n m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    frontier (rawChamferCarrier O n m ε) ⊆ {x | rawChamfer O n m ε x = 0} := by
  let g := rawChamfer O n m ε
  have hs : Continuous g := (chamfer_smooth hε).continuous.comp
    ((a3ShellDepth_smooth O n m).continuous.prodMk (physicalDepth_smooth (U := U)).continuous)
  have hc : IsClosed (rawChamferCarrier O n m ε) := isClosed_le continuous_const hs
  intro x hx
  have hle : 0 ≤ g x := hc.frontier_subset hx
  apply le_antisymm _ hle
  by_contra! h
  apply hx.2
  apply mem_interior_iff_mem_nhds.mpr
  have hn : {y | 0 < g y} ∈ 𝓝 x := (isOpen_lt continuous_const hs).mem_nhds h
  exact mem_of_superset hn fun _ hy => (show 0 < g _ from hy).le

/-- Simultaneous rounding of both entire compact ridge loci on the same
actual A1 shell. Any open set containing the ridges can be prescribed,
and its exterior, a seed resident, and the native ambient level germ
are all controlled in a single global choice. -/
theorem round_raw_shell (O : AnchoredOutput seed) {n m : ℕ} (hnm : n < m)
    (G : Set (W U)) (hG : IsOpen G) (hsubset : rawRidge O n m ⊆ G) :
    ∃ ε > (0 : ℝ),
      IsCompact (rawChamferCarrier O n m ε) ∧
      (interior (rawChamferCarrier O n m ε)).Nonempty ∧
      rawChamferCarrier O n m ε ⊆ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ∧
      (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) \ G ⊆ rawChamferCarrier O n m ε ∧
      Disjoint (rawRidge O n m) (rawChamferCarrier O n m ε) ∧
      ContMDiff nativeModel 𝓘(ℝ) ∞ (rawChamfer O n m ε) ∧
      (∀ x, rawChamfer O n m ε x = 0 → ¬ Morse.IsCriticalPointAt nativeModel (rawChamfer O n m ε) x) ∧
      frontier (rawChamferCarrier O n m ε) ⊆ {x | rawChamfer O n m ε x = 0} := by
  let f := a3ShellDepth O n m
  have hf := a3ShellDepth_smooth O n m
  let S := O.ends.raw.tail n \ interior (O.ends.raw.tail m)
  have hS : ∀ x, x ∈ S ↔ 0 ≤ f x ∧ 0 ≤ physicalDepth x := fun x =>
    (a3ShellDepth_mem O hnm x).trans (and_iff_left (physicalDepth_nonneg x)).symm
  have hc : ∀ x ∈ S, f x = 0 → physicalDepth x = 0 → x ∈ G := by
    exact fun x _ hf0 hg0 => hsubset
      ⟨(a3ShellDepth_zero_iff O n m x).1 hf0,(physicalDepth_zero_iff x).1 hg0⟩
  have hpair : ∀ x ∈ S, f x = 0 → physicalDepth x = 0 →
      Surjective (mfderiv nativeModel 𝓘(ℝ,ℝ × ℝ) (fun y => (f y,physicalDepth y)) x) := by
    intro x _ hf0 hg0
    apply physical_depth_pair_rank f hf x hg0
    · exact fun p hp => a3ShellDepth_bottom_regular O hnm p (by rwa [hp])
    · exact fun p hp => a3ShellDepth_top_regular O hnm p (by rwa [hp])
  obtain ⟨p,hpf,hpg⟩ := positive_raw_depths O hnm
  obtain ⟨ε,hε,hC,hp,hCS,hout,hs,hr,hremove⟩ :=
    chamfer_patch hf physicalDepth_smooth (tail_shell_compact O n m) hG hS hc
      (fun x _ h => a3ShellDepth_regular O hnm x h) (fun x _ h => physicalDepth_regular x h)
      hpair p hpf hpg
  refine ⟨ε,hε,hC,⟨p,hp⟩,hCS,hout,?_,hs,hr,raw_chamfer_regular_frontier O n m hε⟩
  exact disjoint_left.mpr fun x hx =>
    hremove x (rawRidge_subset_shell O hnm hx) ((a3ShellDepth_zero_iff O n m x).2 hx.1)
      ((physicalDepth_zero_iff x).2 hx.2)

end Poincare4D.H2F
