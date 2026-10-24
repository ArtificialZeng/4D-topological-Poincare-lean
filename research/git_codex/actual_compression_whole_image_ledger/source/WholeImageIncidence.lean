import WholeImageMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Full outside-chart incidence space, retaining BOTH original source points.
It is not a set of common image values that could forget coincident sheets. -/
def outsideIncidences {X Y : Type} (S : CellBoundary 3→X) (f : Y→X) (U : Set X) :
    Set (CellBoundary 3 × Y) := {p | S p.1=f p.2 ∧ S p.1∉U}

/-- Literal source reflection, restricted to all outside-chart incidences. -/
def outsideIncidenceHomeomorph {X Y : Type} [TopologicalSpace Y]
    (S : CellBoundary 3→X) (f : Y→X) (U : Set X)
    (hS : ∀ p,S p∉U → S (capReflect p)=S p) :
    ↥(outsideIncidences S f U) ≃ₜ ↥(outsideIncidences S f U) where
  toFun p := ⟨(capReflect p.val.1,p.val.2),
    (hS _ p.property.2).trans p.property.1,by rw [hS _ p.property.2];exact p.property.2⟩
  invFun p := ⟨(capReflect p.val.1,p.val.2),
    (hS _ p.property.2).trans p.property.1,by rw [hS _ p.property.2];exact p.property.2⟩
  left_inv p := Subtype.ext (Prod.ext (reflect_involutive p.val.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (reflect_involutive p.val.1) rfl)
  continuous_toFun :=
    (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val).subtype_mk _

/-- The exact original sphere has a fixed-point-free involution on EVERY
outside-chart intersection with ANY opposing map, preserving the opposing
source parameter. No finite, transverse or embedded conclusion is inferred. -/
theorem original_outside_incidence_involution :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ p,p∈lowerCore ε → SignedPair
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        ∀ (Y : Type) [TopologicalSpace Y] (f : Y→ieSet T v),
          let S:=roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
          let A:=outsideIncidences S f (ieMarkedChart T v hT j).target
          ∃ e : ↥A ≃ₜ ↥A, Function.Involutive e ∧
            ∀ x : A,(e x).val=(capReflect x.val.1,x.val.2) ∧ e x≠x := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,ha,hab,hbh,_hd,hs,hsi,_hlne,_hune,_hledger,hpair,hout⟩:=
    actualWholeImageTarget_holds T hT v j β δ hδ hδπ
  let S:=roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
  let U:=(ieMarkedChart T v hT j).target
  have hactual:∀ p,S p∉U → S (capReflect p)=S p ∧ capReflect p≠p := by
    intro p hp
    obtain ⟨q,_hq,hpq,hneq,u,w,u',w',_ho,_ho',he,_hx,_hy,_sign⟩:=hout p hp
    rcases hpq with rfl|rfl
    · exact ⟨he,hneq⟩
    · refine ⟨?_,?_⟩
      · rw [reflect_involutive];exact he.symm
      · rw [reflect_involutive];exact Ne.symm hneq
  refine ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hs,hsi,hpair,?_⟩
  intro Y _ f
  let e:=outsideIncidenceHomeomorph S f U (fun p hp=>(hactual p hp).1)
  refine ⟨e,?_,?_⟩
  · intro x
    exact Subtype.ext (Prod.ext (reflect_involutive x.val.1) rfl)
  · intro x
    refine ⟨rfl,?_⟩
    intro he
    exact (hactual x.val.1 x.property.2).2 (congrArg (fun p=>p.val.1) he)

end Poincare4D.ActualCompressionWholeImage
#print axioms Poincare4D.ActualCompressionWholeImage.original_outside_incidence_involution
