import SameGMarkedCoordinateGaugeTarget
import RadialShellMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGMarkedRadialGauge
open Set Function Metric Topology
open ActualParametricRadialShell

variable {k : (ℝ × ℂ) → Circle → ℝ} {r0 Rout : ℝ}

/-- A real base-preserving global coordinate family, assembled from the actual
jointly continuous plane family and its actual inverse. -/
def productGauge (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout) (t : ℝ) :
    (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toEquiv := Equiv.prodCongrRight (fun z => (D.plane (t,z)).toEquiv)
  continuous_toFun := by
    change Continuous (fun p : ℂ × ℂ => (p.1,D.plane (t,p.1) p.2))
    have harg : Continuous (fun p : ℂ × ℂ => ((t,p.1),p.2)) := by fun_prop
    exact continuous_fst.prodMk (D.joint_forward.comp harg)
  continuous_invFun := by
    change Continuous (fun p : ℂ × ℂ => (p.1,(D.plane (t,p.1)).symm p.2))
    have harg : Continuous (fun p : ℂ × ℂ => ((t,p.1),p.2)) := by fun_prop
    exact continuous_fst.prodMk (D.joint_inverse.comp harg)

theorem productGauge_apply (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout)
    (t : ℝ) (p : ℂ × ℂ) : productGauge D t p=(p.1,D.plane (t,p.1) p.2) := rfl

theorem productGauge_inverse_apply (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout)
    (t : ℝ) (p : ℂ × ℂ) :
    (productGauge D t).symm p=(p.1,(D.plane (t,p.1)).symm p.2) := rfl

theorem productGauge_joint (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout) :
    Continuous (fun q : ℝ × (ℂ × ℂ) => productGauge D q.1 q.2) := by
  change Continuous (fun q : ℝ × (ℂ × ℂ) => (q.2.1,D.plane (q.1,q.2.1) q.2.2))
  have harg : Continuous (fun q : ℝ × (ℂ × ℂ) => ((q.1,q.2.1),q.2.2)) := by fun_prop
  exact (continuous_fst.comp continuous_snd).prodMk
    (D.joint_forward.comp harg)

theorem productGauge_inverse_joint (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout) :
    Continuous (fun q : ℝ × (ℂ × ℂ) => (productGauge D q.1).symm q.2) := by
  change Continuous (fun q : ℝ × (ℂ × ℂ) => (q.2.1,(D.plane (q.1,q.2.1)).symm q.2.2))
  have harg : Continuous (fun q : ℝ × (ℂ × ℂ) => ((q.1,q.2.1),q.2.2)) := by fun_prop
  exact (continuous_fst.comp continuous_snd).prodMk
    (D.joint_inverse.comp harg)

theorem productGauge_initial (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout)
    (hzero : ∀ z u,k (0,z) u=1) : productGauge D 0=Homeomorph.refl (ℂ × ℂ) := by
  apply Homeomorph.ext
  intro p
  rw [productGauge_apply,D.diagonal (0,p.1) (hzero p.1)]
  rfl

theorem productGauge_zero (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout)
    (t : ℝ) (z : ℂ) : productGauge D t (z,0)=(z,0) := by
  rw [productGauge_apply,D.zero]

theorem productGauge_outside (D : ParametricRadialShellData (ℝ × ℂ) k r0 Rout)
    (Kbase : Set ℂ) (hbase : ∀ (t : ℝ) (z : ℂ),z∉Kbase → ∀ u,k (t,z) u=1)
    (t : ℝ) (p : ℂ × ℂ) (hp : p∉Kbase ×ˢ closedBall (0:ℂ) Rout) :
    productGauge D t p=p := by
  rw [productGauge_apply]
  by_cases hz : p.1∈Kbase
  · have hnorm : Rout<‖p.2‖ := lt_of_not_ge (fun hn =>
      hp ⟨hz,mem_closedBall_zero_iff.mpr hn⟩)
    rw [D.fixed_outside (t,p.1) p.2 hnorm.le]
  · rw [D.diagonal (t,p.1) (hbase t p.1 hz)]
    rfl

end Poincare4D.ActualSameGMarkedRadialGauge
