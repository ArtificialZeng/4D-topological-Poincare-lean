import TwoLiftOpposingLedgerMain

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

/-- All residual incidences, excluding the actual distinguished source point.
BOTH original source parameters remain in this subtype. -/
def residualIncidences {X Y : Type} (S : CellBoundary 3→X) (f : Y→X)
    (p : CellBoundary 3) : Set (CellBoundary 3 × Y) :=
  {x | S x.1=f x.2 ∧ x.1≠p}

/-- Native signed caps already contain the actual image equality. -/
theorem signed_caps_reflect {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (S : CellBoundary 3→X) {ε : ℝ}
    (hpair : ∀ q,q∈lowerCore ε → SignedPair S q)
    {q : CellBoundary 3} (hq : q∈lowerCore ε ∪ upperCore ε) : S (capReflect q)=S q := by
  rcases hq with hq|hq
  · obtain ⟨u,w,u',w',_hu,_hu',he,_⟩:=hpair q hq
    exact he
  · have hl : capReflect q∈lowerCore ε :=
      (reflect_lower_iff ε (capReflect q)).mpr (by rwa [reflect_involutive])
    obtain ⟨u,w,u',w',_hu,_hu',he,_⟩:=hpair (capReflect q) hl
    rw [reflect_involutive] at he
    exact he.symm

/-- The ENTIRE residual incidence space is paired, not just points outside a
chosen ambient chart. The actual opposing parameter and ambient image are fixed. -/
theorem residual_from_complete_incidence
    {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [TopologicalSpace Y] (S : CellBoundary 3→X) (f : Y→X)
    {ε : ℝ} (p : CellBoundary 3) (y0 : Y)
    (hpn : p∉lowerCore ε ∪ upperCore ε)
    (hpair : ∀ q,q∈lowerCore ε → SignedPair S q)
    (hledger : ∀ q y,(S q=f y ∧ q∉lowerCore ε ∪ upperCore ε ↔ q=p ∧ y=y0)) :
    (∀ q y,S q=f y → (q=p ∧ y=y0) ∨
      ∃ r,r∈lowerCore ε ∧ (q=r ∨ q=capReflect r) ∧ SignedPair S r) ∧
    ∃ e : ↥(residualIncidences S f p) ≃ₜ ↥(residualIncidences S f p),
      Function.Involutive e ∧ ∀ x,
        (e x).val=(capReflect x.val.1,x.val.2) ∧ e x≠x ∧ S (e x).val.1=S x.val.1 := by
  have hcap : ∀ q y,S q=f y → q≠p → q∈lowerCore ε ∪ upperCore ε := by
    intro q y he hn
    by_contra hc
    exact hn ((hledger q y).mp ⟨he,hc⟩).1
  have hstable : ∀ x : residualIncidences S f p,
      (capReflect x.val.1,x.val.2)∈residualIncidences S f p := by
    intro x
    have hc:=hcap x.val.1 x.val.2 x.property.1 x.property.2
    refine ⟨(signed_caps_reflect S hpair hc).trans x.property.1,?_⟩
    intro he
    exact hpn (he ▸ reflect_mem_union hc)
  let e : ↥(residualIncidences S f p) ≃ₜ ↥(residualIncidences S f p) :=
    { toFun := fun x=>⟨(capReflect x.val.1,x.val.2),hstable x⟩
      invFun := fun x=>⟨(capReflect x.val.1,x.val.2),hstable x⟩
      left_inv := fun x=>Subtype.ext (Prod.ext (reflect_involutive x.val.1) rfl)
      right_inv := fun x=>Subtype.ext (Prod.ext (reflect_involutive x.val.1) rfl)
      continuous_toFun := (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := (((continuous_reflect.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtype_val).subtype_mk _ }
  refine ⟨?_,e,?_,?_⟩
  · intro q y he
    by_cases hc : q∈lowerCore ε ∪ upperCore ε
    · apply Or.inr
      rcases hc with hl|hu
      · exact ⟨q,hl,Or.inl rfl,hpair q hl⟩
      · have hl : capReflect q∈lowerCore ε :=
          (reflect_lower_iff ε (capReflect q)).mpr (by rwa [reflect_involutive])
        exact ⟨capReflect q,hl,Or.inr (reflect_involutive q).symm,hpair _ hl⟩
    · exact Or.inl ((hledger q y).mp ⟨he,hc⟩)
  · intro x
    exact Subtype.ext (Prod.ext (reflect_involutive x.val.1) rfl)
  · intro x
    have hc:=hcap x.val.1 x.val.2 x.property.1 x.property.2
    refine ⟨rfl,?_,signed_caps_reflect S hpair hc⟩
    intro he
    exact (reflect_ne_of_mem hc) (congrArg (fun x=>x.val.1) he)

/-- Original-data consumer of the complete ledger. The residual involution is
constructed internally and cannot hide a successful incidence-pairing input. -/
theorem original_opposing_residual_involution :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (u β : Circle) (δ ρ : ℝ),
      0<δ → δ<Real.pi/4 → 0<ρ →
      ∀ (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
        (f : Y→ieSet T v) (y0 : Y), Continuous f →
        OriginalSingleTorusIncidence (ieMarkedChart T v hT j) u β f y0 →
      ∃ (d : ℂ→ieSet T v) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<ρ ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        (let S:=twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell
         ContMDiff 𝓘(ℝ,E2) JFour ∞ S ∧ (∀ q,Injective (mfderiv 𝓘(ℝ,E2) JFour S q)) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=f y0 ∧
           NativeNormalTransverse S (originalRadialDisk (ieMarkedChart T v hT j) u β) p ∧
           (∀ q y,S q=f y → (q=p ∧ y=y0) ∨
             ∃ r,r∈lowerCore ε ∧ (q=r ∨ q=capReflect r) ∧ SignedPair S r) ∧
           ∃ e : ↥(residualIncidences S f p) ≃ₜ ↥(residualIncidences S f p),
             Function.Involutive e ∧ ∀ x,
               (e x).val=(capReflect x.val.1,x.val.2) ∧ e x≠x ∧ S (e x).val.1=S x.val.1) := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j u β δ ρ hδ0 hδ hρ Y _ _ f y0 hf hi
  obtain ⟨d,ε,a,b,θ,ell,hε,_hεR,hερ,ha,hab,hbh,_hd,hs,hsi,_hln,_hun,hpair,p,hpn,hpy,ht,hl⟩:=
    twoLiftOpposingLedgerTarget_holds T hT v j u β δ ρ hδ0 hδ hρ Y f y0 hf hi
  obtain ⟨hclass,e,he,hpar⟩:=residual_from_complete_incidence _ f p y0 hpn hpair hl
  exact ⟨d,ε,a,b,θ,ell,hε,hερ,ha,hab,hbh,hs,hsi,p,hpn,hpy,ht,hclass,e,he,hpar⟩
end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.original_opposing_residual_involution
