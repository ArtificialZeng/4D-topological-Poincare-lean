import HoleCoreParam
import HoleBoundaryFibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

def shuffle : ((Real.Angle × ℂ) × ℝ) ≃ₜ Ambient where
  toFun x := (x.1.1, x.2, x.1.2)
  invFun x := ((x.1, x.2.2), x.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_fst).prodMk
    (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  continuous_invFun := continuous_splitAmbient

theorem open_tubeDomain : IsOpen {x : Real.Angle × ℂ | ‖x.2‖ < 3} :=
  isOpen_lt continuous_snd.norm continuous_const

theorem open_tubeSpatial : Topology.IsOpenEmbedding (fun x : TubeDomain => tubeChart x) := by
  have hs : {x : Real.Angle × ℂ | ‖x.2‖ < 3} ⊆ tubeChart.source :=
    fun x hx => mem_tubeChart_source (by change ‖x.2‖ < 3 at hx; simpa only [wtR] using hx)
  exact tubeChart.isOpenEmbedding_restrict.comp
    (Topology.IsOpenEmbedding.inclusion hs (open_tubeDomain.preimage continuous_subtype_val))

theorem open_tubeAmbient :
    Topology.IsOpenEmbedding (fun p : TubeDomain × ℝ => ((tubeChart p.1).1, p.2, (tubeChart p.1).2)) :=
  shuffle.isOpenEmbedding.comp (open_tubeSpatial.prodMap Topology.IsOpenEmbedding.id)

/-- The lifted full tube is itself open in the unrolled strip. -/
theorem open_tubeStrip {H : ℝ × ℝ → ℝ} (hH : Continuous H) :
    Topology.IsOpenEmbedding (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2) := by
  apply (local_stripMap hH).isOpenEmbedding_of_comp
  · have he : (stripMap H ∘ (fun p : TubeDomain × ℝ => tubeStrip H p.1 p.2)) =
        (fun p : TubeDomain × ℝ => ((tubeChart p.1).1, p.2, (tubeChart p.1).2)) := by
      funext p
      exact stripMap_tubeStrip H p.1 p.2
    rw [he]
    exact open_tubeAmbient
  · exact continuous_tubeStrip hH

end Poincare4D.IdealDesign.HoleParam
