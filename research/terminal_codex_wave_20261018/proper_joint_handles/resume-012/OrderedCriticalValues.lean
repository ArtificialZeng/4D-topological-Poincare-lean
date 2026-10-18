import RegularSublevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Manifold Topology TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Poincare4D.OrderedInteriorSlabs
open DifferentialGeometry.Topology.Morse
open NativeFiniteCluster NativeFiniteClusterFlow NativeCriticalAttachment
open ProperCobordism ProperJointHandles ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
namespace ActualValues
variable (F : ProperJointHandles.JointFamily U g f₀ f₁ u v N)

/-- Exactly the DISTINCT values of all original interior critical points in the slab. -/
def criticalValues : Finset ℝ := (F.interior.finite.image g).toFinset
abbrev valueIndex := Fin (criticalValues F).card
def criticalValue : (valueIndex F) → ℝ := (criticalValues F).orderEmbOfFin rfl

theorem value_strictMono : StrictMono (criticalValue F) := ((criticalValues F).orderEmbOfFin rfl).strictMono

theorem value_witness (i : (valueIndex F)) : ∃p : CriticalIndex U g u v,g p.val=(criticalValue F) i := by
  have hmem := (criticalValues F).orderEmbOfFin_mem rfl i
  have h : (criticalValue F) i∈g '' {x | g x∈Icc u v ∧ IsCriticalPointAt
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x} := by
    exact (Set.Finite.mem_toFinset _).mp hmem
  obtain ⟨x,hx,he⟩ := h
  exact ⟨⟨x,hx⟩,he⟩

def originalCenter (i : (valueIndex F)) : LevelCluster U g u v ((criticalValue F) i) :=
  ⟨((value_witness F) i).choose,((value_witness F) i).choose_spec⟩

theorem all_critical_values (x : CappedCylinder (U:Set P))
    (hx : g x∈Icc u v) (hc : IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x) :
    ∃i : (valueIndex F),g x=(criticalValue F) i := by
  have hm : g x∈(criticalValues F) := (Set.Finite.mem_toFinset _).mpr ⟨x,⟨hx,hc⟩,rfl⟩
  obtain ⟨i,hi⟩ := (show g x∈range ((criticalValues F).orderEmbOfFin rfl) by
    rw [Finset.range_orderEmbOfFin]; exact hm)
  exact ⟨i,hi.symm⟩

theorem value_interior
    (hu : ∀x,g x=u→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x)
    (hv : ∀x,g x=v→¬IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x)
    (i : (valueIndex F)) : (criticalValue F) i∈Ioo u v := by
  let p := (originalCenter F) i
  have hb : g p.val.val∈Icc u v := p.val.property.1
  have hc := p.val.property.2
  have he : g p.val.val=(criticalValue F) i := p.property
  exact ⟨lt_of_le_of_ne (he ▸ hb.1) (fun h=>hu p.val.val (he.trans h.symm) hc),
    lt_of_le_of_ne (he ▸ hb.2) (fun h=>hv p.val.val (he.trans h) hc)⟩

end ActualValues

variable [IsManifold (𝓘(ℝ,Euclidean4)) ∞ P]
variable (U) (F : ProperJointHandles.JointFamily U g f₀ f₁ u v N)

/-- These are the ACTUAL previously produced cluster scales and native dynamics,
not an assumed crossing or gluing homeomorphism. -/
structure CrossingAt (c : ℝ) where
  scales : ClusterScales U F c
  suspension : ClusterSuspension U scales
  dynamics : ClusterDynamics U suspension

structure ClusterSequence where
  crossing : ∀i : ActualValues.valueIndex F,CrossingAt U F (ActualValues.criticalValue F i)

namespace ClusterSequence
variable {U F} (D : ClusterSequence U F)

abbrev lowerCut (i : ActualValues.valueIndex F) : ℝ :=
  ActualValues.criticalValue F i-(D.crossing i).scales.b/4
abbrev upperCut (i : ActualValues.valueIndex F) : ℝ :=
  ActualValues.criticalValue F i+(D.crossing i).scales.b/4

theorem cut_value (i : ActualValues.valueIndex F) :
    D.lowerCut i<ActualValues.criticalValue F i ∧ ActualValues.criticalValue F i<D.upperCut i := by
  have hb := (D.crossing i).scales.b_pos
  constructor <;> dsimp [lowerCut,upperCut] <;> linarith

theorem cuts_inside (i : ActualValues.valueIndex F) : u<D.lowerCut i ∧ D.upperCut i<v := by
  let T := (D.crossing i).scales
  have ha := T.a_pos
  have hlo := (T.band (show ActualValues.criticalValue F i-T.a∈Icc
    (ActualValues.criticalValue F i-T.a) (ActualValues.criticalValue F i+T.a) from ⟨le_rfl,by linarith⟩)).1
  have hhi := (T.band (show ActualValues.criticalValue F i+T.a∈Icc
    (ActualValues.criticalValue F i-T.a) (ActualValues.criticalValue F i+T.a) from ⟨by linarith,le_rfl⟩)).2
  have hb := T.b_pos
  have hba := T.b_le
  constructor <;> dsimp [lowerCut,upperCut] <;> linarith

theorem band_excludes_other {i j : ActualValues.valueIndex F} (hij : i≠j) :
    ActualValues.criticalValue F j∉Icc
      (ActualValues.criticalValue F i-(D.crossing i).scales.a)
      (ActualValues.criticalValue F i+(D.crossing i).scales.a) := by
  intro h
  let p := ActualValues.originalCenter F j
  have hp : g p.val.val=ActualValues.criticalValue F j := p.property
  obtain ⟨q,hq⟩ := (D.crossing i).scales.cover p.val.val (hp.symm ▸ h) p.val.property.2
  have he : ActualValues.criticalValue F j=ActualValues.criticalValue F i := by
    calc
      ActualValues.criticalValue F j=g p.val.val := hp.symm
      _=g (clusterChart U F (ActualValues.criticalValue F i) q).p := congrArg g hq
      _=g q.val.val := congrArg g (clusterChart_center U F _ q)
      _=ActualValues.criticalValue F i := q.property
  exact hij ((ActualValues.value_strictMono F).injective he).symm

/-- The already constructed quarter-width crossings are automatically disjoint.
No prearranged separated band collection is assumed. -/
theorem cuts_ordered {i j : ActualValues.valueIndex F} (hij : i<j) : D.upperCut i<D.lowerCut j := by
  have hv := ActualValues.value_strictMono F hij
  have hi := D.band_excludes_other (ne_of_lt hij)
  have hj := D.band_excludes_other (Ne.symm (ne_of_lt hij))
  have hai := (D.crossing i).scales.a_pos
  have haj := (D.crossing j).scales.a_pos
  have h₁ : ActualValues.criticalValue F i+(D.crossing i).scales.a<ActualValues.criticalValue F j := by
    by_contra h
    exact hi ⟨by linarith,le_of_not_gt h⟩
  have h₂ : ActualValues.criticalValue F i<ActualValues.criticalValue F j-(D.crossing j).scales.a := by
    by_contra h
    exact hj ⟨le_of_not_gt h,by linarith⟩
  have hb₁ := (D.crossing i).scales.b_le
  have hb₂ := (D.crossing j).scales.b_le
  dsimp [lowerCut,upperCut]
  linarith

end ClusterSequence
end Poincare4D.OrderedInteriorSlabs
