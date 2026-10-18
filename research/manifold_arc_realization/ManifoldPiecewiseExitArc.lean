import PiecewiseDiskHalfPlane

/-! In a manifold target no global vector-valued extension is needed: the
actual composition δ∘σ is smooth on an open neighborhood of the compact arc,
which is exactly the already-proved manifold matched-germ hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.ManifoldArcRealization
open Set Filter Metric Topology
open Poincare4D.CleanArcRealization
open Poincare4D.CoreReembedding
open CleanDiskExitArc
open scoped ContDiff Manifold
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H M:Type*} [TopologicalSpace H] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
variable {J:ModelWithCorners ℝ E H}

def manifoldPiecewiseDiskMap (δ:ℂ→M) (hδ:ContinuousOn δ (closedBall (0:ℂ) 1)) :
    C(UnitSourceDisk,M) where
  toFun z := δ z.val
  continuous_toFun := hδ.comp_continuous continuous_subtype_val (fun z => z.property)

/-- Genuine source selection, whole auxiliary-disk fibers, and the actual
half-plane chart for a continuous manifold-valued disk with finite corners.
Smoothness is required only away from the finite exceptional parameters. -/
theorem exists_manifold_piecewise_clean_disk_exit
    (δ:ℂ→M) (hδcont:ContinuousOn δ (closedBall (0:ℂ) 1))
    (F:Set ℂ) (hF:F.Finite) (hδ:ContMDiffOn 𝓘(ℝ,ℂ) J ∞ δ Fᶜ)
    (hδimm:∀z,‖z‖≤1 → z∉F → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J δ z))
    (hunique:∀z,‖z‖≤1 → z∉F → ∀w,‖w‖≤1 → δ w=δ z → w=z)
    (S:Set M) (hhits:{z:ℂ | ‖z‖<1 ∧ δ z∈S}.Finite)
    (B:Set ℂ) (hB:B.Finite)
    (p q:ℂ) (hp:‖p‖<1) (hq:‖q‖=1) (hpF:p∉F) (hqF:q∉F) :
    ∃ c:ℝ,c≠0 ∧
    ∃ σ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞,
    ∃ ε:ℝ,0<ε ∧ ContDiff ℝ ∞ (σ:ℂ→ℂ) ∧
      σ 0=p ∧ σ 1=q ∧
      (∀u:ℝ,σ (1+(u:ℂ)*Complex.I)=boundaryCurve q (c*u)) ∧
      (∀t∈Icc (0:ℝ) 1,∀u:ℝ,|u|≤ε → (⟨t,u⟩:ℂ)∈σ.source) ∧
    ∃ β:ℂ→M,∃ U:Set ℂ,IsOpen U ∧ Complex.ofReal '' Icc (0:ℝ) 1⊆U ∧
      (∀z,β z=δ (σ z)) ∧ ContMDiffOn 𝓘(ℝ,ℂ) J ∞ β U ∧
      β 0=δ p ∧ β 1=δ q ∧
      (∀u:ℝ,β (1+(u:ℂ)*Complex.I)=δ (boundaryCurve q (c*u))) ∧
      InjOn (fun t:ℝ => β (t:ℂ)) (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℂ) J β (t:ℂ))) ∧
      (∀t∈Icc (0:ℝ) 1,mfderiv 𝓘(ℝ,ℂ) J β (t:ℂ)=
        (mfderiv 𝓘(ℝ,ℂ) J δ (σ (t:ℂ))).comp
          (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (σ:ℂ→ℂ) (t:ℂ))) ∧
      (∀t∈Ioo (0:ℝ) 1,β (t:ℂ)∉S ∧ σ (t:ℂ)∉B) ∧
      (∀t∈Icc (0:ℝ) 1,‖σ (t:ℂ)‖≤1 ∧ σ (t:ℂ)∉F) ∧
      IsClosedMap (manifoldPiecewiseDiskMap δ hδcont) ∧
    ∃ d:OpenPartialHomeomorph UnitSourceDisk SourceHalfPlane,
      (∀z∈d.source,manifoldPiecewiseDiskMap δ hδcont z=β (d z).val) ∧
      (∀z t,t∈Icc (0:ℝ) 1 → manifoldPiecewiseDiskMap δ hδcont z=β (t:ℂ) →
        z∈d.source ∧ (d z).val=(t:ℂ)) := by
  let obstacles:Set ℂ := {z:ℂ | ‖z‖<1 ∧ δ z∈S} ∪ (F∪B)
  obtain ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,havoid⟩ :=
    exists_finite_avoiding_source_strip p q hp hq obstacles (hhits.union (hF.union hB))
  have haxis (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : (t:ℂ)∈σ.source :=
    hbox t ht 0 (by simpa using hε.le)
  have hδaxis (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ‖σ (t:ℂ)‖≤1 ∧ σ (t:ℂ)∉F := by
    by_cases ht0:t=0
    · subst t
      simpa only [Complex.ofReal_zero,hσ0] using And.intro hp.le hpF
    by_cases ht1:t=1
    · subst t
      simpa only [Complex.ofReal_one,hσ1] using And.intro hq.le hqF
    have hi:t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    exact ⟨(havoid t hi).1.le,fun he => (havoid t hi).2 (Or.inr (Or.inl he))⟩
  let β:ℂ→M := δ ∘ σ
  let U:Set ℂ := σ ⁻¹' Fᶜ
  have hU:IsOpen U := hF.isClosed.isOpen_compl.preimage hσ.continuous
  have hTU:Complex.ofReal '' Icc (0:ℝ) 1⊆U := by
    rintro z ⟨t,ht,rfl⟩
    exact (hδaxis t ht).2
  have hβ:ContMDiffOn 𝓘(ℝ,ℂ) J ∞ β U :=
    hδ.comp hσ.contMDiff.contMDiffOn (fun _ hz => hz)
  have hd (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : MDifferentiableAt 𝓘(ℝ,ℂ) J δ (σ (t:ℂ)) :=
    (hδ.contMDiffAt (hF.isClosed.isOpen_compl.mem_nhds (hδaxis t ht).2)).mdifferentiableAt (by simp)
  have hderiv (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : mfderiv 𝓘(ℝ,ℂ) J β (t:ℂ)=
      (mfderiv 𝓘(ℝ,ℂ) J δ (σ (t:ℂ))).comp
        (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (σ:ℂ→ℂ) (t:ℂ)) :=
    mfderiv_comp (t:ℂ) (hd t ht) (hσ.contMDiff.mdifferentiable (by simp) _)
  have hreg (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : Function.Injective (mfderiv 𝓘(ℝ,ℂ) J β (t:ℂ)) := by
    rw [hderiv t ht]
    have hi:Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (σ:ℂ→ℂ) (t:ℂ)) :=
      ((σ.isLocalDiffeomorphAt _ _ _ (haxis t ht)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact (hδimm _ (hδaxis t ht).1 (hδaxis t ht).2).comp hi
  have hfiber (w:ℂ) (hw:‖w‖≤1) (t:ℝ) (ht:t∈Icc (0:ℝ) 1)
      (he:δ w=β (t:ℂ)) : w=σ (t:ℂ) :=
    hunique _ (hδaxis t ht).1 (hδaxis t ht).2 w hw he
  obtain ⟨d,hdparam,hparam⟩ := exists_normalized_disk_halfplane_chart σ hσ
    (fun t:ℝ => σ (t:ℂ)) (hσ.comp Complex.ofRealCLM.contDiff) (fun _ => rfl)
    haxis hinside (fun u => by rw [hboundary];exact norm_boundaryCurve hq (c*u)) (ne_of_gt hnorm)
  refine ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hbox,β,U,hU,hTU,(fun _ => rfl),hβ,
    ?_,?_,?_,?_,hreg,hderiv,?_,hδaxis,?_,d,?_,?_⟩
  · exact congrArg δ hσ0
  · exact congrArg δ hσ1
  · intro u
    change δ (σ (1+(u:ℂ)*Complex.I))=δ (boundaryCurve q (c*u))
    rw [hboundary]
  · intro s hs t ht he
    have hh := hfiber (σ (s:ℂ)) (hδaxis s hs).1 t ht he
    exact Complex.ofReal_injective (σ.injOn (haxis s hs) (haxis t ht) hh)
  · intro t ht
    refine ⟨?_,?_⟩
    · intro he
      exact (havoid t ht).2 (Or.inl ⟨(havoid t ht).1,he⟩)
    · intro he
      exact (havoid t ht).2 (Or.inr (Or.inr he))
  · exact (manifoldPiecewiseDiskMap δ hδcont).continuous.isClosedMap
  · intro z hz
    change δ z.val=δ (σ (d z).val)
    rw [hdparam z hz]
  · intro z t ht he
    have hz:z.val=σ (t:ℂ) := hfiber z.val (mem_closedBall_zero_iff.mp z.property) t ht he
    obtain ⟨v,hv,hvd,hvt⟩ := hparam t ht
    have hzv:z=v := Subtype.ext (hz.trans hv.symm)
    exact hzv ▸ And.intro hvd hvt

end Poincare4D.ManifoldArcRealization
