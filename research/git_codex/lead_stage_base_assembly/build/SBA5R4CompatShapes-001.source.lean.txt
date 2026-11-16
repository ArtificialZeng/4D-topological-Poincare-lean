import SBA5R4CompatPort
import SBA5R4CompatRim
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem outside_formula_inverse_represented (e : SBase.Chart sign) (V : Set H4) (F : H4 → Ambient)
    (he : SBase.Formula sign V F (SBase.OutsideRep sign) e) :
    ∀ u ∈ e.target, ∃ o : FiniteKinkPorts.Outside n, e.symm u = FiniteKinkPlumbing.outsideInclusion sign o := by
  intro u hu
  obtain ⟨o,_,hx⟩ := he.2.1 u (he.1 ▸ hu)
  exact ⟨o,hx⟩

theorem port_compat_shape (a : FiniteKinkPorts.Label n) (c : ℂ) (θ ε : ℝ)
    (hc : dist c (FiniteKinkPorts.center a) = portRadius) (hp : 0 < ε) (hs : ε < normalRadius)
    (e : SBase.Chart sign) (he : R2.A1Shape sign e) : Compat (SBase.portChart sign a c θ ε hc hp hs) e := by
  rcases he with ⟨d,φ,η,hη,hηs,hN⟩ | ⟨k,σ,α,β,η,hη,hP⟩ |
    ⟨α,η,hη,hηs,hO⟩ | ⟨α,β,η,hη,hηs,hR⟩ | ⟨b,d,φ,η,hη,hηs,hPort⟩
  · exact SBase.portChart_normal_compat sign a c θ ε hc hp hs d φ η hηs e hN
  · exact model_compat_plumbing_formula (.port a c θ ε hc hp hs) e k σ α β η hη hP
  · exact model_compat_outer_formula (.port a c θ ε hc hp hs) e α η hη hηs hO
  · exact port_model_compat_rim_formula a c θ ε hc hp hs η α β hηs e hR
  · exact port_model_compat_port_formula a b c θ ε hc hp hs d φ η hηs e hPort

theorem outside_compat_shape (c : ℂ) (θ ε : ℝ) (hc : c ∈ FiniteKinkAtlas.freeBase n)
    (hp : 0 < ε) (hs : ε < normalRadius) (e : SBase.Chart sign) (he : R2.A1Shape sign e) :
    Compat (SBase.normalChart sign c θ ε hc hp hs) e := by
  let f := SBase.normalChart sign c θ ε hc hp hs
  have hf := SBase.normalChart_topology sign c θ ε hc hp hs
  let A := SBase.normalOutsideCoordinates sign c θ ε hs f hf.1 hf.2
  rcases he with ⟨d,φ,η,hη,hηs,hN⟩ | ⟨k,σ,α,β,η,hη,hP⟩ |
    ⟨α,η,hη,hηs,hO⟩ | ⟨α,β,η,hη,hηs,hR⟩ | ⟨b,d,φ,η,hη,hηs,hPort⟩
  · exact SBase.outside_coordinates_compat sign A (SBase.normalOutsideCoordinates sign d φ η hηs e hN.1 hN.2.1)
  · exact model_compat_plumbing_formula (.normal c θ ε hc hp hs) e k σ α β η hη hP
  · exact model_compat_outer_formula (.normal c θ ε hc hp hs) e α η hη hηs hO
  · exact normal_model_compat_rim_formula c θ ε hc hp hs η α β hηs e hR
  · exact (SBase.port_outside_compat sign b (literalPortCoordinates b d φ η hηs e hPort) A).symm

theorem plumbing_compat_shape (k : Fin n) (σ ε α β : ℝ)
    (hσ : |σ| < portRadius-normalRadius) (hp : 0 < ε) (e : SBase.Chart sign) (he : R2.A1Shape sign e) :
    Compat (SBase.plumbingChart sign k σ ε α β hσ hp) e := by
  rcases he with ⟨c,θ,η,hη,hηs,hN⟩ | ⟨l,σ',γ,δ,η,hη,hP⟩ |
    ⟨γ,η,hη,hηs,hO⟩ | ⟨γ,δ,η,hη,hηs,hR⟩ | ⟨a,c,θ,η,hη,hηs,hPort⟩
  · exact SBase.plumbingChart_outside_compat sign k σ ε α β hσ hp e (outside_formula_inverse_represented e _ _ hN)
  · exact model_compat_plumbing_formula (.plumbing k σ ε α β hσ hp) e l σ' γ δ η hη hP
  · exact SBase.plumbingChart_outside_compat sign k σ ε α β hσ hp e (outside_formula_inverse_represented e _ _ hO)
  · exact SBase.plumbingChart_outside_compat sign k σ ε α β hσ hp e (outside_formula_inverse_represented e _ _ hR)
  · exact plumbing_model_compat_port_formula k σ ε α β hσ hp a c θ η hηs e hPort
end Poincare4D.SBA5.R4
