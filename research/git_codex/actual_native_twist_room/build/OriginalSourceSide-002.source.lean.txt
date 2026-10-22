import OriginalMiddleBaseline
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open WholeWhitneyCollar ActualMatchedWhitneyCollar

def strictLens : Set Plane := {z | 0<z.1 ∧ z.1<1 ∧ 0<z.2 ∧ z.2<z.1*(1-z.1)}

theorem strictLens_open : IsOpen strictLens := by
  unfold strictLens
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd (continuous_fst.mul (continuous_const.sub continuous_fst)))))

theorem strictLens_interior : strictLens ⊆ interior lens := by
  apply interior_maximal _ strictLens_open
  intro z hz
  exact ⟨⟨hz.1.le,hz.2.1.le⟩,⟨hz.2.2.1.le,hz.2.2.2.le⟩⟩

/-- The same source homeomorphism has the actual closed/open physical side. -/
theorem actual_original_source_side : ∃ d : ℝ, 0<d ∧
    (∀ t σ, |t-1/2|<d → 0≤σ → σ<d → lowerRibbonSource (σ,t)∈lens) ∧
    (∀ t σ, |t-1/2|<d → 0<σ → σ<d → lowerRibbonSource (σ,t)∈interior lens) := by
  let U : Set Plane := {z | 0<z.2 ∧ z.2<1 ∧ edgeScale z.2*z.1<z.2*(1-z.2)}
  have hU : IsOpen U := by
    apply (isOpen_lt continuous_const continuous_snd).inter
    apply (isOpen_lt continuous_snd continuous_const).inter
    exact isOpen_lt ((edge_scale_smooth.continuous.comp continuous_snd).mul continuous_fst)
      (continuous_snd.mul (continuous_const.sub continuous_snd))
  have hp : ((0:ℝ),1/2)∈U := by dsimp [U]; norm_num
  obtain ⟨d,hd,hbox⟩ := open_center_box hU hp
  refine ⟨d,hd,?_,?_⟩
  · intro t σ ht hs hs1
    have hσ : |σ|<d := by rwa [abs_of_nonneg hs]
    have hh := hbox t σ ht hσ
    change 0<t ∧ t<1 ∧ edgeScale t*σ<t*(1-t) at hh
    exact ⟨⟨hh.1.le,hh.2.1.le⟩,⟨mul_nonneg (edge_scale_pos t).le hs,hh.2.2.le⟩⟩
  · intro t σ ht hs hs1
    have hσ : |σ|<d := by rwa [abs_of_pos hs]
    have hh := hbox t σ ht hσ
    change 0<t ∧ t<1 ∧ edgeScale t*σ<t*(1-t) at hh
    apply strictLens_interior
    exact ⟨hh.1,hh.2.1,mul_pos (edge_scale_pos t) hs,hh.2.2⟩
end Poincare4D.ActualNativeTwistRoom
