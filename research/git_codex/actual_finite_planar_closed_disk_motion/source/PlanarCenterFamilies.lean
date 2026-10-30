import PlanarDisjointCenters
import Mathlib.Topology.Separation.Connected
import Mathlib.Data.Fintype.EquivFin

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Filter Topology

/-- Actual finite parking centers, disjoint from BOTH finite configurations. -/
theorem parking_centers {ι : Type} [Fintype ι] (c t : ι → ℂ) (R : ℝ) (hR : 0<R) :
    ∃ p : ι → ℂ, Injective p ∧ ∀ i, p i∈ball (0:ℂ) R \ (range c∪range t) := by
  classical
  have hzNorm : ‖((R/2:ℝ):ℂ)‖=R/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hR)]
  have hzBall : ((R/2:ℝ):ℂ)∈ball (0:ℂ) R := by
    rw [mem_ball_zero_iff,hzNorm]
    exact half_lt_self hR
  have hnt : (ball (0:ℂ) R).Nontrivial := by
    refine ⟨0,mem_ball_self hR,((R/2:ℝ):ℂ),hzBall,?_⟩
    intro h
    have hzero : (0:ℝ)=R/2 := Complex.ofReal_injective h
    linarith
  have hInf : (ball (0:ℂ) R).Infinite :=
    (isPathConnected_ball hR).isConnected.isPreconnected.infinite_of_nontrivial hnt
  let A := ball (0:ℂ) R \ (range c∪range t)
  have hAI : A.Infinite := hInf.sdiff ((finite_range c).union (finite_range t))
  let _ : Infinite A := infinite_coe_iff.mpr hAI
  let e := Infinite.natEmbedding A
  let j : ι → ℕ := fun i => (Fintype.equivFin ι i).val
  have hj : Injective j := by
    intro i k h
    apply (Fintype.equivFin ι).injective
    exact Fin.ext h
  let p : ι → ℂ := fun i => (e (j i)).val
  refine ⟨p,?_,fun i => (e (j i)).property⟩
  intro i k h
  apply hj
  apply e.injective
  exact Subtype.ext h

/-- Two genuinely disjoint stages resolve arbitrary finite permutation/collision
patterns, while retaining exact translation germs at EVERY original center. -/
theorem finite_centers_translation_germs {ι : Type} [Fintype ι]
    (c t : ι → ℂ) (R : ℝ) (hR : 0<R)
    (hcU : ∀ i, c i∈ball (0:ℂ) R) (htU : ∀ i, t i∈ball (0:ℂ) R)
    (hcInj : Injective c) (htInj : Injective t) :
    ∃ (F : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K⊆ball (0:ℂ) R ∧
      (∀ z∉K, F z=z ∧ F.symm z=z) ∧
      ∀ i, F =ᶠ[𝓝 (c i)] (fun z => z+(t i-c i)) := by
  obtain ⟨p,hpInj,hp⟩ := parking_centers c t R hR
  have hcp : ∀ i j, c i≠p j := by
    intro i j h
    exact (hp j).2 (Or.inl ⟨i,h⟩)
  have hpt : ∀ i j, p i≠t j := by
    intro i j h
    exact (hp i).2 (Or.inr ⟨j,h.symm⟩)
  obtain ⟨F,K,hK,hKU,hfix,hf⟩ :=
    disjoint_centers_translation_germs c p R hR hcU (fun i => (hp i).1) hcInj hpInj hcp
  obtain ⟨G,L,hL,hLU,hgfix,hg⟩ :=
    disjoint_centers_translation_germs p t R hR (fun i => (hp i).1) htU hpInj htInj hpt
  refine ⟨F.trans G,K∪L,hK.union hL,union_subset hKU hLU,?_,?_⟩
  · intro z hz
    have hzK : z∉K := fun h => hz (Or.inl h)
    have hzL : z∉L := fun h => hz (Or.inr h)
    constructor
    · change G (F z)=z
      rw [(hfix z hzK).1,(hgfix z hzL).1]
    · change F.symm (G.symm z)=z
      rw [(hgfix z hzL).2,(hfix z hzK).2]
  · intro i
    have hFp : F (c i)=p i := (hf i).eq_of_nhds.trans (by abel)
    have ht : Tendsto F (𝓝 (c i)) (𝓝 (p i)) := by
      simpa only [hFp] using (show ContinuousAt F (c i) from F.continuous.continuousAt).tendsto
    have hpull := (hg i).comp_tendsto ht
    filter_upwards [hf i,hpull] with z hfz hgz
    change G (F z)=z+(t i-c i)
    change G (F z)=F z+(t i-p i) at hgz
    rw [hgz,hfz]
    abel

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.finite_centers_translation_germs
