import SBA5R4RawReduction
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead

theorem parent_compat_of_canonical_and_boundary {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarLead.ParentCollarR2 sign k N) (τ : ℝ) (e : SBase.Chart sign)
    (he : SBase.GoodChart sign e)
    (hcanon : ∀ b, Compat (rawParentChart P τ) ((SBase.blockPatch sign b).half))
    (hboundary : ∀ x ∈ (rawParentChart P τ).source, x ∈ e.source →
      x ∈ FiniteKinkBoundary.boundarySet sign →
      ∃ c : SBase.Chart sign, x ∈ c.source ∧ Compat (rawParentChart P τ) c ∧ Compat c e) :
    Compat (rawParentChart P τ) e := by
  apply compat_of_local
  intro y hy
  rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source] at hy
  have hx := (rawParentChart P τ).map_target hy.1
  by_cases hb : (rawParentChart P τ).symm y ∈ FiniteKinkBoundary.boundarySet sign
  · exact hboundary _ hx hy.2 hb
  · obtain ⟨b,q,hq⟩ := (ThreeStageSmoothAtlas.blockFamily sign).cover ⟨(rawParentChart P τ).symm y,hb⟩
    refine ⟨(SBase.blockPatch sign b).half,?_,hcanon b,(he.2 b).symm⟩
    rw [AmbientPatch.half_source]
    exact ⟨q,congrArg Subtype.val hq⟩

theorem shape_good {n : ℕ} {sign : Fin n → Bool} {e : SBase.Chart sign}
    (he : R2.A1Shape sign e) : SBase.GoodChart sign e := by
  rcases he with ⟨c,α,η,hη,hs,hN⟩ | ⟨l,σ,α,β,η,hη,hL⟩ |
    ⟨α,η,hη,hs,hO⟩ | ⟨α,β,η,hη,hs,hR⟩ | ⟨a,c,α,η,hη,hs,hPort⟩
  · exact hN.2.2
  · exact hL.2.2
  · exact hO.2.2
  · exact hR.2.2
  · exact hPort.2.2
end Poincare4D.SBA5.R4
