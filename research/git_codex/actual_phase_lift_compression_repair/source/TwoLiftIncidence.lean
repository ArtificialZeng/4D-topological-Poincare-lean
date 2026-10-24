import TwoLiftAmbientMain
import WholeImageIncidence

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- For an ACTUAL compact opposing piece disjoint from the original torus,
ALL incidences (both source parameters retained) have signed cap pairs and a
fixed-point-free involution. The piece need not be embedded or transverse;
neither property, finiteness, nor group-label cancellation is inferred. -/
theorem two_lift_compact_opposing_piece_incidence_pairing :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
    ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y] (f : Y→ieSet T v), Continuous f →
      (∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 → ∀ y : Y,
        (ieMarkedChart T v hT j).toPartialEquiv z≠f y) →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         let A : Set (CellBoundary 3 × Y):={x | S x.1=f x.2}
         (∀ p y, S p=f y → ∃ q, q∈lowerCore ε ∧
           (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧ SignedPair S q) ∧
         ∃ e : ↥A ≃ₜ ↥A, Function.Involutive e ∧
           ∀ x : A, (e x).val=(capReflect x.val.1,x.val.2) ∧ e x≠x) := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ hδ hδπ Y _ _ f hf hdisj
  let U : Set (ieSet T v):=(range f)ᶜ
  have hU : IsOpen U := (isCompact_range hf).isClosed.isOpen_compl
  have hTU : ∀ z : ℂ × ℂ, ‖z.1‖=1 → ‖z.2‖=1 →
      (ieMarkedChart T v hT j).toPartialEquiv z∈U := by
    intro z hz1 hz2 hz
    obtain ⟨y,hy⟩:=hz
    exact hdisj z hz1 hz2 y hy.symm
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,ha,hab,hbh,hd,hs,hsi,hln,hun,_hledger,_hpair,hout⟩:=
    twoLiftAmbientImageTarget_holds T hT v j β δ hδ hδπ U hU hTU
  let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
  let A : Set (CellBoundary 3 × Y):={x | S x.1=f x.2}
  have hactual:∀ p,S p∉U → S (capReflect p)=S p ∧ capReflect p≠p := by
    intro p hp
    obtain ⟨q,_hq,hpq,hneq,u,w,u',w',_ho,_ho',he,_hx,_hy,_sign⟩:=hout p hp
    rcases hpq with rfl|rfl
    · exact ⟨he,hneq⟩
    · refine ⟨?_,?_⟩
      · rw [reflect_involutive];exact he.symm
      · rw [reflect_involutive];exact Ne.symm hneq
  have hOutside : ∀ p y, S p=f y → S p∉U := by
    intro p y he hp
    exact hp ⟨y,he.symm⟩
  have hA : outsideIncidences S f U=A := by
    ext x
    exact ⟨fun h=>h.1,fun h=>⟨h,hOutside x.1 x.2 h⟩⟩
  let k : ↥(outsideIncidences S f U) ≃ₜ ↥A:=Homeomorph.setCongr hA
  let e : ↥A ≃ₜ ↥A:=k.symm.trans
    ((outsideIncidenceHomeomorph S f U (fun p hp=>(hactual p hp).1)).trans k)
  refine ⟨d,ε,a,b,θ,ell,hε,ha,hab,hbh,hd,hs,hsi,hln,hun,?_,e,?_,?_⟩
  · intro p y he
    exact hout p (hOutside p y he)
  · intro x
    exact Subtype.ext (Prod.ext (reflect_involutive x.val.1) rfl)
  · intro x
    refine ⟨rfl,?_⟩
    intro he
    exact (hactual x.val.1 (hOutside x.val.1 x.val.2 x.property)).2
      (congrArg (fun p=>p.val.1) he)

end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.two_lift_compact_opposing_piece_incidence_pairing
