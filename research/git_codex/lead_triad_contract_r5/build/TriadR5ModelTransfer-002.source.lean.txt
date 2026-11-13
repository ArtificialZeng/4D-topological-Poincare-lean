import TriadContractR5Target
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR5

variable {E H G M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace M]
  [ChartedSpace H M]

def changeModelCharts (h : H ≃ₜ G) : ChartedSpace G M where
  atlas := (fun e : OpenPartialHomeomorph M H => e.trans h.toOpenPartialHomeomorph) '' atlas H M
  chartAt p := (chartAt H p).trans h.toOpenPartialHomeomorph
  mem_chart_source p := by simp only [OpenPartialHomeomorph.trans_source]; simp
  chart_mem_atlas p := ⟨chartAt H p,chart_mem_atlas H p,rfl⟩

theorem changeModel_isManifold (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E G) (h : H ≃ₜ G)
    (forward : ∀ x, J (h x) = I x)
    (inverse : ∀ x, h (I.symm x) = J.symm x)
    [IsManifold I ∞ M] :
    letI := changeModelCharts (M := M) h; IsManifold J ∞ M := by
  letI := changeModelCharts (M := M) h
  have hr : range I = range J := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨h y,forward y⟩
    · rintro ⟨y,rfl⟩; exact ⟨h.symm y,by rw [← forward,h.apply_symm_apply]⟩
  apply isManifold_of_contDiffOn J ∞ M
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have old := ((contDiffGroupoid ∞ I).compatible ha hb).1
  have hinv (x : E) : h.symm (J.symm x) = I.symm x := by
    rw [← inverse,h.symm_apply_apply]
  have hf : (J ∘ ((a.trans h.toOpenPartialHomeomorph).symm ≫ₕ
      (b.trans h.toOpenPartialHomeomorph)) ∘ J.symm) =
      (I ∘ (a.symm ≫ₕ b) ∘ I.symm) := by
    funext x
    change J (h (b (a.symm (h.symm (J.symm x))))) = I (b (a.symm (I.symm x)))
    rw [hinv,forward]
  rw [hf]
  apply old.mono
  intro x hx
  change (J.symm x ∈ (a.trans h.toOpenPartialHomeomorph).symm.source ∧
    (a.trans h.toOpenPartialHomeomorph).symm (J.symm x) ∈
      (b.trans h.toOpenPartialHomeomorph).source) ∧ x ∈ range J at hx
  change (I.symm x ∈ a.symm.source ∧ a.symm (I.symm x) ∈ b.source) ∧ x ∈ range I
  simpa [OpenPartialHomeomorph.trans_source,hinv,hr] using hx

/-- Matching extended coordinates give smooth identity maps in both directions. -/
theorem changeModel_id_smooth (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E G) (h : H ≃ₜ G)
    (forward : ∀ x, J (h x) = I x)
    (inverse : ∀ x, h (I.symm x) = J.symm x) :
    letI := changeModelCharts (M := M) h
    ContMDiff I J ∞ (id : M → M) ∧ ContMDiff J I ∞ (id : M → M) := by
  letI := changeModelCharts (M := M) h
  have he (x : M) : (extChartAt J x : M → E) = extChartAt I x := by
    funext y
    change J (h (chartAt H x y)) = I (chartAt H x y)
    exact forward _
  have hi (x : M) : ((extChartAt J x).symm : E → M) = (extChartAt I x).symm := by
    funext y
    change (chartAt H x).symm (h.symm (J.symm y)) = (chartAt H x).symm (I.symm y)
    rw [← inverse,h.symm_apply_apply]
  have hr : range I = range J := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩; exact ⟨h y,forward y⟩
    · rintro ⟨y,rfl⟩; exact ⟨h.symm y,by rw [← forward,h.apply_symm_apply]⟩
  constructor
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨continuousAt_id,?_⟩
    have old := (contMDiffAt_iff.mp (contMDiff_id (I := I) (M := M) (n := ∞) x)).2
    simpa only [he] using old
  · intro x
    apply contMDiffAt_iff.mpr
    refine ⟨continuousAt_id,?_⟩
    have old := (contMDiffAt_iff.mp (contMDiff_id (I := I) (M := M) (n := ∞) x)).2
    simpa only [he,hi,← hr] using old

section Carrier
variable {N : Type} [TopologicalSpace N]

@[instance_reducible]
def carrierCharts (e : M ≃ₜ N) : ChartedSpace H N where
  atlas := (fun a : OpenPartialHomeomorph M H => e.symm.toOpenPartialHomeomorph.trans a) '' atlas H M
  chartAt p := e.symm.toOpenPartialHomeomorph.trans (chartAt H (e.symm p))
  mem_chart_source p := by simp
  chart_mem_atlas p := ⟨chartAt H (e.symm p),chart_mem_atlas H (e.symm p),rfl⟩

theorem carrier_manifold (I : ModelWithCorners ℝ E H) (e : M ≃ₜ N)
    [IsManifold I ∞ M] : letI := carrierCharts (H := H) e; IsManifold I ∞ N := by
  letI := carrierCharts (H := H) e
  apply isManifold_of_contDiffOn I ∞ N
  rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have old := ((contDiffGroupoid ∞ I).compatible ha hb).1
  have hf : (I ∘ ((e.symm.toOpenPartialHomeomorph.trans a).symm ≫ₕ
      (e.symm.toOpenPartialHomeomorph.trans b)) ∘ I.symm) =
      (I ∘ (a.symm ≫ₕ b) ∘ I.symm) := by
    funext x
    change I (b (e.symm (e (a.symm (I.symm x))))) = I (b (a.symm (I.symm x)))
    rw [e.symm_apply_apply]
  rw [hf]
  apply old.mono
  intro x hx
  simpa [OpenPartialHomeomorph.trans_source] using hx

def carrierDiffeomorph (I : ModelWithCorners ℝ E H) (e : M ≃ₜ N) :
    letI := carrierCharts (H := H) e; M ≃ₘ^∞⟮I,I⟯ N := by
  letI := carrierCharts (H := H) e
  have he (x : N) : (extChartAt I x : N → E) = (extChartAt I (e.symm x)) ∘ e.symm := rfl
  have hi (x : N) : ((extChartAt I x).symm : E → N) = e ∘ (extChartAt I (e.symm x)).symm := rfl
  refine { toEquiv := e.toEquiv, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · change ContMDiff I I ∞ e
    intro x
    apply contMDiffAt_iff.mpr
    refine ⟨e.continuous.continuousAt,?_⟩
    have old := (contMDiffAt_iff.mp (contMDiff_id (I := I) (M := M) (n := ∞) x)).2
    simpa only [he,Function.comp_def,e.symm_apply_apply,id_eq] using old
  · change ContMDiff I I ∞ e.symm
    intro x
    apply contMDiffAt_iff.mpr
    refine ⟨e.symm.continuous.continuousAt,?_⟩
    have old := (contMDiffAt_iff.mp (contMDiff_id (I := I) (M := M) (n := ∞) (e.symm x))).2
    simpa only [he,hi,Function.comp_def,e.symm_apply_apply,id_eq] using old
end Carrier

end Poincare4D.TriadContractR5
