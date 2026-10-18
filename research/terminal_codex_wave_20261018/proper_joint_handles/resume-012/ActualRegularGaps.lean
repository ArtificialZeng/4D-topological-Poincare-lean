import OrderedCriticalValues

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse
open NativeFiniteCluster NativeFiniteClusterFlow NativeCriticalAttachment NativeRegularSlabProduct
open ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

namespace ClusterSequence
variable (D : ClusterSequence U F)

abbrev gapIndex (_D : ClusterSequence U F) := Fin ((ActualValues.criticalValues F).card+1)

def gapStart (k : D.gapIndex) : ℝ :=
  if h : k.val=0 then u else D.upperCut ⟨k.val-1,by have hk:=k.isLt; omega⟩

def gapEnd (k : D.gapIndex) : ℝ :=
  if h : k.val<(ActualValues.criticalValues F).card then D.lowerCut ⟨k.val,h⟩ else v

@[simp] theorem gapStart_zero : D.gapStart 0=u := by simp [gapStart]
@[simp] theorem gapStart_succ (i : ActualValues.valueIndex F) : D.gapStart i.succ=D.upperCut i := by
  simp [gapStart]
@[simp] theorem gapEnd_castSucc (i : ActualValues.valueIndex F) : D.gapEnd i.castSucc=D.lowerCut i := by
  simp [gapEnd,i.isLt]
@[simp] theorem gapEnd_last : D.gapEnd (Fin.last (ActualValues.criticalValues F).card)=v := by
  simp [gapEnd]

theorem gap_positive (huv : u<v) (k : D.gapIndex) : D.gapStart k<D.gapEnd k := by
  by_cases hz : k.val=0
  · rw [gapStart,dite_eq_left hz]
    by_cases hn : k.val<(ActualValues.criticalValues F).card
    · rw [gapEnd,dite_eq_left hn]
      exact (D.cuts_inside _).1
    · rw [gapEnd,dite_eq_right hn]
      exact huv
  · rw [gapStart,dite_eq_right hz]
    by_cases hn : k.val<(ActualValues.criticalValues F).card
    · rw [gapEnd,dite_eq_left hn]
      exact D.cuts_ordered (by change k.val-1<k.val; omega)
    · rw [gapEnd,dite_eq_right hn]
      exact (D.cuts_inside _).2

theorem gap_subset (k : D.gapIndex) : Icc (D.gapStart k) (D.gapEnd k)⊆Icc u v := by
  have hstart : u≤D.gapStart k := by
    unfold gapStart
    split
    · exact le_rfl
    · exact ((D.cuts_inside _).1.trans (lt_trans (D.cut_value _).1 (D.cut_value _).2)).le
  have hend : D.gapEnd k≤v := by
    unfold gapEnd
    split
    · exact ((lt_trans (D.cut_value _).1 (D.cut_value _).2).trans (D.cuts_inside _).2).le
    · exact le_rfl
  exact fun _ hx=>⟨hstart.trans hx.1,hx.2.trans hend⟩

/-- Every ORIGINAL interior critical point is excluded from every closed gap,
including both gap endpoints. This also covers the zero-values case. -/
theorem gap_regular (k : D.gapIndex) (x : CappedCylinder (U:Set P))
    (hx : g x∈Icc (D.gapStart k) (D.gapEnd k)) :
    ¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x := by
  intro hc
  obtain ⟨i,hi⟩ := ActualValues.all_critical_values F x (D.gap_subset k hx) hc
  by_cases hik : i.val<k.val
  · have hk : k.val≠0 := by omega
    have hj : k.val-1<(ActualValues.criticalValues F).card := by have h:=k.isLt; omega
    have hv : ActualValues.criticalValue F i≤ActualValues.criticalValue F ⟨k.val-1,hj⟩ :=
      (ActualValues.value_strictMono F).monotone (by change i.val≤k.val-1; omega)
    have hcut := (D.cut_value ⟨k.val-1,hj⟩).2
    rw [gapStart,dite_eq_right hk] at hx
    rw [hi] at hx
    exact (not_lt_of_ge hx.1) (hv.trans_lt hcut)
  · have hk : k.val<(ActualValues.criticalValues F).card := by have h:=i.isLt; omega
    have hv : ActualValues.criticalValue F ⟨k.val,hk⟩≤ActualValues.criticalValue F i :=
      (ActualValues.value_strictMono F).monotone (by change k.val ≤ i.val; omega)
    have hcut := (D.cut_value ⟨k.val,hk⟩).1
    rw [gapEnd,dite_eq_left hk] at hx
    rw [hi] at hx
    exact (not_lt_of_ge hx.2) (hcut.trans_le hv)

end ClusterSequence

/-- Actual ordered original clusters together with the actual same-g regular
sublevel transports. This is constructed below from existing suppliers. -/
structure OrderedSlabData (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (f₀ : P→ℝ) (f₁ : U→ℝ) (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) where
  sequence : ClusterSequence U F
  gap : ∀k : sequence.gapIndex,RegularTransport U g (sequence.gapStart k) (sequence.gapEnd k)

/-- Derive the ENTIRE ordered crossing/gap collection on arbitrary original
regular endpoint levels, from the actual smooth data and accepted producers.
No prearranged sequence, field, flow or homeomorphism is a caller premise. -/
theorem exists_ordered_slab_data [T2Space P] (U : Opens P)
    (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (hf₀ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₀)
    (hf₁ : ContMDiff (𝓘(ℝ,Euclidean4)) 𝓘(ℝ,ℝ) ∞ f₁)
    (exhaustion : CompactExhaustion (CappedCylinder (U:Set P)))
    (hpg : IsProperMap g) (hg₀ : g∘bottom (U:Set P)=f₀) (hg₁ : g∘top (U:Set P)=f₁)
    (hforms : ∃NB NT : Set (CappedCylinder (U:Set P)), IsOpen NB ∧ IsOpen NT ∧
      range (bottom (U:Set P))⊆NB ∧ range (top (U:Set P))⊆NT ∧
      EqOn g (BoundaryCompatibleSeed.bottomForm U f₀) NB ∧ (∀z∈NT,z.val.1∈U) ∧
      EqOn g (BoundaryCompatibleSeed.topForm U f₁) NT)
    (hproducts : HasAllNativeRegularSlabProducts U g f₀ f₁)
    {u v : ℝ} {N : Set (CappedCylinder (U:Set P))} (F : JointFamily U g f₀ f₁ u v N)
    (huv : u<v)
    (hreg : (∀x,g x=u→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) ∧
      (∀x,g x=v→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x))
    (hend₀ : ∀x,f₀ x∈Icc u v→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₀ x)
    (hend₁ : ∀x,f₁ x∈Icc u v→¬IsCriticalPointAt (𝓘(ℝ,Euclidean4)) f₁ x) :
    Nonempty (OrderedSlabData U g f₀ f₁ u v N F) := by
  have hc (i : ActualValues.valueIndex F) : Nonempty (CrossingAt U F (ActualValues.criticalValue F i)) := by
    have hi := ActualValues.value_interior F hreg.1 hreg.2 i
    obtain ⟨T⟩ := exists_actual_cluster_scales U F (ActualValues.criticalValue F i) hi.1 hi.2
      (ActualValues.originalCenter F i)
      (fun x hx=>hend₀ x (hx.symm ▸ ⟨hi.1.le,hi.2.le⟩))
      (fun x hx=>hend₁ x (hx.symm ▸ ⟨hi.1.le,hi.2.le⟩))
    obtain ⟨C⟩ := exists_native_cluster_suspension U g f₀ f₁ hg hf₀ hf₁ exhaustion T
      (ActualValues.originalCenter F i) hpg hg₀ hg₁ hforms
    obtain ⟨G⟩ := exists_cluster_dynamics U C
    exact ⟨⟨T,C,G⟩⟩
  let D : ClusterSequence U F := ⟨fun i=>Classical.choice (hc i)⟩
  have hgap (k : D.gapIndex) : Nonempty (RegularTransport U g (D.gapStart k) (D.gapEnd k)) := by
    apply exists_regular_transport U g _ _ hg (D.gap_positive huv k)
    exact hproducts _ _ (D.gap_positive huv k) (D.gap_regular k)
      (fun x hx=>hend₀ x (D.gap_subset k hx)) (fun x hx=>hend₁ x (D.gap_subset k hx))
  exact ⟨⟨D,fun k=>Classical.choice (hgap k)⟩⟩

end Poincare4D.OrderedInteriorSlabs
