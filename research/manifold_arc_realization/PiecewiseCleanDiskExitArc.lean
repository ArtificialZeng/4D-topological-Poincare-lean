import CleanDiskExitArc
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact

/-! Actual clean exit arcs for a continuous closed disk with finitely many
nonsmooth or exceptional parameters. The complete compact arc avoids these
parameters; only its genuine smooth germ is extended to a globally smooth
Euclidean auxiliary parametrization. -/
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
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The original whole closed disk, including its possibly nonsmooth corners. -/
def piecewiseDiskMap (δ:ℂ→A) (hδ:ContinuousOn δ (closedBall (0:ℂ) 1)) :
    C(closedBall (0:ℂ) 1,A) where
  toFun z := δ z.val
  continuous_toFun := hδ.comp_continuous continuous_subtype_val (fun z => z.property)

/-- Finite exceptional and additional obstacle parameters are avoided by an
actual source diffeomorphism. The globally smooth `β` is proved to equal the
original parametrized disk on a neighborhood of the entire compact arc. -/
theorem exists_piecewise_clean_disk_source_strip
    (δ:ℂ→A) (hδcont:ContinuousOn δ (closedBall (0:ℂ) 1))
    (E:Set ℂ) (hE:E.Finite) (hδ:ContDiffOn ℝ ∞ δ Eᶜ)
    (hδimm:∀z,‖z‖≤1 → z∉E → Function.Injective (fderiv ℝ δ z))
    (hunique:∀z,‖z‖≤1 → z∉E → ∀w,‖w‖≤1 → δ w=δ z → w=z)
    (S:Set A) (hhits:{z:ℂ | ‖z‖<1 ∧ δ z∈S}.Finite)
    (B:Set ℂ) (hB:B.Finite)
    (p q:ℂ) (hp:‖p‖<1) (hq:‖q‖=1) (hpE:p∉E) (hqE:q∉E) :
    ∃ c:ℝ,c≠0 ∧
    ∃ σ:PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ℂ ℂ ∞,
    ∃ ε:ℝ,0<ε ∧ ContDiff ℝ ∞ (σ:ℂ→ℂ) ∧
      σ 0=p ∧ σ 1=q ∧
      (∀u:ℝ,σ (1+(u:ℂ)*Complex.I)=boundaryCurve q (c*u)) ∧
      0<deriv (fun t:ℝ => Complex.normSq (σ (t:ℂ))) 1 ∧
      (∀t∈Ico (0:ℝ) 1,‖σ (t:ℂ)‖<1) ∧
      (∀t∈Icc (0:ℝ) 1,∀u:ℝ,|u|≤ε → (⟨t,u⟩:ℂ)∈σ.source) ∧
    ∃ β:ℂ→A,ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      β=ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0:ℝ) 1)] (δ ∘ σ) ∧
      (∀t∈Icc (0:ℝ) 1,β (t:ℂ)=δ (σ (t:ℂ))) ∧
      β 0=δ p ∧ β 1=δ q ∧
      (∀ᶠu:ℝ in 𝓝 0,β (1+(u:ℂ)*Complex.I)=δ (boundaryCurve q (c*u))) ∧
      InjOn (fun t:ℝ => β (t:ℂ)) (Icc (0:ℝ) 1) ∧
      (∀t∈Icc (0:ℝ) 1,Function.Injective (fderiv ℝ β (t:ℂ))) ∧
      (∀t∈Icc (0:ℝ) 1,fderiv ℝ β (t:ℂ)=
        (fderiv ℝ δ (σ (t:ℂ))).comp (fderiv ℝ (σ:ℂ→ℂ) (t:ℂ))) ∧
      (∀t∈Ioo (0:ℝ) 1,β (t:ℂ)∉S ∧ σ (t:ℂ)∉B) ∧
      (∀t∈Icc (0:ℝ) 1,‖σ (t:ℂ)‖≤1 ∧ σ (t:ℂ)∉E) ∧
      (∀w,‖w‖≤1 → ∀t∈Icc (0:ℝ) 1,δ w=β (t:ℂ) → w=σ (t:ℂ)) ∧
      IsClosedMap (piecewiseDiskMap δ hδcont) := by
  let obstacles : Set ℂ := {z:ℂ | ‖z‖<1 ∧ δ z∈S} ∪ (E∪B)
  obtain ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,havoid⟩ :=
    exists_finite_avoiding_source_strip p q hp hq obstacles (hhits.union (hE.union hB))
  have haxis (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : (t:ℂ)∈σ.source :=
    hbox t ht 0 (by simpa using hε.le)
  have hδaxis (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : ‖σ (t:ℂ)‖≤1 ∧ σ (t:ℂ)∉E := by
    by_cases ht0:t=0
    · subst t
      simpa only [Complex.ofReal_zero,hσ0] using And.intro hp.le hpE
    by_cases ht1:t=1
    · subst t
      simpa only [Complex.ofReal_one,hσ1] using And.intro hq.le hqE
    have hi:t∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),lt_of_le_of_ne ht.2 ht1⟩
    exact ⟨(havoid t hi).1.le,fun he => (havoid t hi).2 (Or.inr (Or.inl he))⟩
  let T : Set ℂ := Complex.ofReal '' Icc (0:ℝ) 1
  let U : Set ℂ := σ ⁻¹' Eᶜ
  have hT:IsCompact T := isCompact_Icc.image Complex.continuous_ofReal
  have hU:IsOpen U := hE.isClosed.isOpen_compl.preimage hσ.continuous
  have hTU:T⊆U := by
    rintro z ⟨t,ht,rfl⟩
    exact (hδaxis t ht).2
  have hlocal:ContDiffOn ℝ ∞ (δ ∘ σ) U :=
    hδ.comp hσ.contDiffOn (fun _ hz => hz)
  obtain ⟨β,hβ,hβc,hβgerm⟩ :=
    DifferentialGeometry.Analysis.exists_contDiff_compactSupport_extension_on_isCompact hT hU hTU hlocal
  have hβpoint (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : β (t:ℂ)=δ (σ (t:ℂ)) :=
    hβgerm.self_of_nhdsSet ⟨t,ht,rfl⟩
  have hδdiff (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : DifferentiableAt ℝ δ (σ (t:ℂ)) :=
    (hδ.contDiffAt (hE.isClosed.isOpen_compl.mem_nhds (hδaxis t ht).2)).differentiableAt (by simp)
  have hderiv (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : fderiv ℝ β (t:ℂ)=
      (fderiv ℝ δ (σ (t:ℂ))).comp (fderiv ℝ (σ:ℂ→ℂ) (t:ℂ)) := by
    rw [(hβgerm.filter_mono (nhds_le_nhdsSet ⟨t,ht,rfl⟩)).fderiv_eq]
    exact fderiv_comp (t:ℂ) (hδdiff t ht) (hσ.differentiable (by simp) _)
  have hfiber (w:ℂ) (hw:‖w‖≤1) (t:ℝ) (ht:t∈Icc (0:ℝ) 1)
      (he:δ w=β (t:ℂ)) : w=σ (t:ℂ) :=
    hunique _ (hδaxis t ht).1 (hδaxis t ht).2 w hw (he.trans (hβpoint t ht))
  refine ⟨c,hc,σ,ε,hε,hσ,hσ0,hσ1,hboundary,hnorm,hinside,hbox,
    β,hβ,hβc,hβgerm,hβpoint,?_,?_,?_,?_,?_,hderiv,?_,hδaxis,hfiber,?_⟩
  · simpa only [Complex.ofReal_zero,hσ0] using hβpoint 0 (by norm_num)
  · simpa only [Complex.ofReal_one,hσ1] using hβpoint 1 (by norm_num)
  · have ht:Tendsto (fun u:ℝ => 1+(u:ℂ)*Complex.I) (𝓝 0) (𝓝 (1:ℂ)) := by
      convert (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt.tendsto (x:=(0:ℝ)) using 1; simp
    have he : β=ᶠ[𝓝 (1:ℂ)] (δ ∘ σ) :=
      hβgerm.filter_mono (nhds_le_nhdsSet ⟨1,by norm_num,by simp⟩)
    filter_upwards [he.comp_tendsto ht] with u hu
    change β (1+(u:ℂ)*Complex.I)=δ (σ (1+(u:ℂ)*Complex.I)) at hu
    rw [hu,hboundary]
  · intro s hs t ht he
    have hh := hfiber (σ (s:ℂ)) (hδaxis s hs).1 t ht ((hβpoint s hs).symm.trans he)
    have hst := σ.injOn (haxis s hs) (haxis t ht) hh
    exact Complex.ofReal_injective hst
  · intro t ht
    rw [hderiv t ht]
    exact (hδimm _ (hδaxis t ht).1 (hδaxis t ht).2).comp (source_fderiv_injective σ (haxis t ht))
  · intro t ht
    constructor
    · rw [hβpoint t ⟨ht.1.le,ht.2.le⟩]
      intro he
      exact (havoid t ht).2 (Or.inl ⟨(havoid t ht).1,he⟩)
    · intro he
      exact (havoid t ht).2 (Or.inr (Or.inr he))
  · exact (piecewiseDiskMap δ hδcont).continuous.isClosedMap

end Poincare4D.ManifoldArcRealization
