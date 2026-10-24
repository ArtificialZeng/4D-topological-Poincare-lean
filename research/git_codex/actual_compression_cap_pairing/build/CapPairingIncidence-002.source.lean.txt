import CapPairingCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionCapPairing
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Incidences retain BOTH original source parameters; no quotient identifies
different sheets merely because they have the same ambient image. -/
def capIncidences {X Y : Type} (A : Set (CellBoundary 3))
    (S : CellBoundary 3 → X) (f : Y → X) : Set (CellBoundary 3 × Y) :=
  {p | p.1∈A ∧ S p.1=f p.2}

/-- Literal source reflection gives a homeomorphism of entire incidence spaces.
It fixes the opposing surface parameter and the common ambient point. -/
def capIncidenceHomeomorph {X Y : Type} [TopologicalSpace Y]
    {ε : ℝ} (S : CellBoundary 3 → X) (f : Y → X)
    (hS : ∀ p, p∈lowerCore ε ∪ upperCore ε → S (capReflect p)=S p) :
    ↥(capIncidences (lowerCore ε) S f) ≃ₜ ↥(capIncidences (upperCore ε) S f) where
  toFun p := ⟨(capReflect p.val.1,p.val.2),
    (reflect_lower_iff ε p.val.1).mp p.property.1,
    (hS p.val.1 (Or.inl p.property.1)).trans p.property.2⟩
  invFun p := ⟨(capReflect p.val.1,p.val.2),
    (reflect_lower_iff ε (capReflect p.val.1)).mpr (by
      rw [reflect_involutive p.val.1]; exact p.property.1),
    (hS p.val.1 (Or.inr p.property.1)).trans p.property.2⟩
  left_inv p := Subtype.ext (Prod.ext (reflect_involutive p.val.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (reflect_involutive p.val.1) rfl)
  continuous_toFun :=
    (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _

theorem capIncidenceHomeomorph_parameters {X Y : Type} [TopologicalSpace Y]
    {ε : ℝ} (S : CellBoundary 3 → X) (f : Y → X)
    (hS : ∀ p, p∈lowerCore ε ∪ upperCore ε → S (capReflect p)=S p)
    (p : capIncidences (lowerCore ε) S f) :
    (capIncidenceHomeomorph S f hS p).val=(capReflect p.val.1,p.val.2) ∧
    S (capIncidenceHomeomorph S f hS p).val.1=S p.val.1 :=
  ⟨rfl,hS p.val.1 (Or.inl p.property.1)⟩

/-- Original-data consumer. These particular immersed spheres have duplicate
deep cap sheets, so they are NOT embeddings. This diagnoses the next necessary
perturbation/intersection-sign step; it is not a counterexample to Freedman. -/
theorem original_cap_incidence_pairing :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        ¬Injective (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        ∀ (Y : Type) [TopologicalSpace Y] (f : Y → ieSet T v),
          Nonempty (↥(capIncidences (lowerCore ε)
            (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) f) ≃ₜ
            ↥(capIncidences (upperCore ε)
            (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) f)) := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,_hd,_hrank,_hcol,ha,hab,hbh,hs,hsi,hlne,
    _hune,_hiff,hpair⟩ := actualCapPairingTarget_holds.2.2 T hT v j β δ hδ hδπ
  let S := roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
  have heq : ∀ p, p∈lowerCore ε ∪ upperCore ε → S (capReflect p)=S p := by
    intro p hp
    exact (hpair p hp).2.2.2.trans (hpair p hp).2.2.1.symm
  have hnot : ¬Injective S := by
    intro hi
    obtain ⟨p,hp⟩ := hlne
    exact (hpair p (Or.inl hp)).1 (hi (heq p (Or.inl hp)))
  exact ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hs,hsi,hnot,
    fun Y _ f => ⟨capIncidenceHomeomorph S f heq⟩⟩

end Poincare4D.ActualCompressionCapPairing
#print axioms Poincare4D.ActualCompressionCapPairing.original_cap_incidence_pairing
