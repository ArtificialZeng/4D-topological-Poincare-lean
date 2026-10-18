import PiecewiseCleanDiskExitArc
import SourceDiskHalfPlaneChart

/-! The actual whole-disk half-plane source chart is restricted to the open
germ on which the globally smooth auxiliary parametrization agrees with the
original piecewise-smooth disk. No global parametrization equality is used. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Poincare4D.ManifoldArcRealization
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open CleanDiskExitArc
open scoped ContDiff Manifold
variable {A:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [NormedSpace ℝ A] in
theorem exists_piecewise_disk_halfplane_chart
    (δ:ℂ→A) (hδcont:ContinuousOn δ (closedBall (0:ℂ) 1))
    (σ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞)
    (hσ:ContDiff ℝ ∞ (σ:ℂ→ℂ))
    (haxis:∀t∈Icc (0:ℝ) 1,(t:ℂ)∈σ.source)
    (hinside:∀t∈Ico (0:ℝ) 1,‖σ (t:ℂ)‖<1)
    (hb:∀u:ℝ,‖σ (1+(u:ℂ)*Complex.I)‖=1)
    (htrans:0<deriv (fun t:ℝ => Complex.normSq (σ (t:ℂ))) 1)
    (β:ℂ→A)
    (hgerm:β=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] (δ ∘ σ))
    (hfibers:∀w,‖w‖≤1 → ∀t∈Icc (0:ℝ) 1,δ w=β (t:ℂ) → w=σ (t:ℂ)) :
    ∃ d:OpenPartialHomeomorph UnitSourceDisk SourceHalfPlane,
      (∀p∈d.source,piecewiseDiskMap δ hδcont p=β (d p).val) ∧
      (∀p t,t∈Icc (0:ℝ) 1 → piecewiseDiskMap δ hδcont p=β (t:ℂ) →
        p∈d.source ∧ (d p).val=(t:ℂ)) ∧
      (∀t∈Icc (0:ℝ) 1,∃p:UnitSourceDisk,
        p.val=σ (t:ℂ) ∧ p∈d.source ∧ (d p).val=(t:ℂ)) := by
  obtain ⟨d₀,hd₀,hparam⟩ := exists_normalized_disk_halfplane_chart σ hσ
    (fun t:ℝ => σ (t:ℂ)) (hσ.comp Complex.ofRealCLM.contDiff) (fun _ => rfl)
    haxis hinside hb (ne_of_gt htrans)
  let V:Set ℂ := interior {z:ℂ | β z=δ (σ z)}
  have hTV:Complex.ofReal '' Icc (0:ℝ) 1⊆V :=
    subset_interior_iff_mem_nhdsSet.mpr hgerm
  let O:Set SourceHalfPlane := Subtype.val ⁻¹' V
  have hO:IsOpen O := isOpen_interior.preimage continuous_subtype_val
  let d := d₀.trans (OpenPartialHomeomorph.ofSet O hO)
  have hpar (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      ∃p:UnitSourceDisk,p.val=σ (t:ℂ) ∧ p∈d.source ∧ (d p).val=(t:ℂ) := by
    obtain ⟨p,hp,hpd,hpt⟩ := hparam t ht
    refine ⟨p,hp,⟨hpd,?_⟩,hpt⟩
    change (d₀ p).val∈V
    rw [hpt]
    exact hTV ⟨t,ht,rfl⟩
  refine ⟨d,?_,?_,hpar⟩
  · intro p hp
    have hval:(d₀ p).val∈V := hp.2
    have heq:(d₀ p).val∈{z:ℂ | β z=δ (σ z)} := interior_subset hval
    change δ p.val=β (d₀ p).val
    rw [heq,hd₀ p hp.1]
  · intro p t ht he
    have hp:p.val=σ (t:ℂ) := hfibers p.val (mem_closedBall_zero_iff.mp p.property) t ht he
    obtain ⟨v,hv,hvd,hvt⟩ := hpar t ht
    have hpv:p=v := Subtype.ext (hp.trans hv.symm)
    exact hpv ▸ And.intro hvd hvt

end Poincare4D.ManifoldArcRealization
