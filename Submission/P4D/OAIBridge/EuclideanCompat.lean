import Submission.P4D.Port436
import Submission.P4D.OAI.DifferentialTopology.Handles.SurgeryPieces
import Submission.P4D.OAI.DifferentialTopology.Handles.DiskSystems
import Submission.P4D.OAI.DifferentialTopology.Diffeomorphisms
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

noncomputable section

/-! Coordinate normalization and the open-set local diffeomorphism criterion. -/

open Set Function Filter Topology
open scoped ContDiff Manifold
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open OAI.GeometricTopology.SmoothEmbedding

noncomputable section
namespace OAIBridge

abbrev Euc4 := EuclideanSpace ℝ (Fin 4)

/-- OAI's Euclidean model is definitionally the same type. -/
def euclideanIso : Euc4 ≃ₗᵢ[ℝ] euclidean 4 := LinearIsometryEquiv.refl ℝ _

/-- The true Euclidean isometry uses the L2 norm on the complex product. -/
def complexL2Iso : Euc4 ≃ₗᵢ[ℝ] WithLp 2 complexTwoSpace := by
  have hr : Module.finrank ℝ (WithLp 2 complexTwoSpace) = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ complexTwoSpace).finrank_eq, Module.finrank_prod,
      Complex.finrank_real_complex]
  let b := stdOrthonormalBasis ℝ (WithLp 2 complexTwoSpace)
  exact (b.reindex (finCongr hr)).repr.symm

/-- The OAI product has its usual product (maximum) norm, so forget the L2 norm by a
continuous linear equivalence, not by an isometry. -/
def complexIso : Euc4 ≃L[ℝ] complexTwoSpace :=
  complexL2Iso.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ)

theorem complexIso_contDiff : ContDiff ℝ ∞ (complexIso : Euc4 → complexTwoSpace) :=
  complexIso.contDiff

theorem complexIso_symm_contDiff : ContDiff ℝ ∞ (complexIso.symm : complexTwoSpace → Euc4) :=
  complexIso.symm.contDiff

theorem complexIso_isDiffeomorphism : IsDiffeomorphism (complexIso : Euc4 → complexTwoSpace) :=
  ⟨fun x => LocalDiffeoAt.lin complexIso x, complexIso.bijective⟩

theorem complexIso_symm_isDiffeomorphism :
    IsDiffeomorphism (complexIso.symm : complexTwoSpace → Euc4) :=
  ⟨fun x => LocalDiffeoAt.lin complexIso.symm x, complexIso.symm.bijective⟩

/-- No linear isometry can exist for the actual max-norm complex product. -/
theorem no_maxNorm_linear_isometry_equiv : IsEmpty (Euc4 ≃ₗᵢ[ℝ] complexTwoSpace) := by
  constructor
  intro e
  let a : complexTwoSpace := (1,0)
  let b : complexTwoSpace := (0,1)
  have h := parallelogram_law_with_norm ℝ (e.symm a) (e.symm b)
  rw [← map_add, ← map_sub, e.symm.norm_map, e.symm.norm_map, e.symm.norm_map, e.symm.norm_map] at h
  norm_num [a,b,Prod.norm_def] at h

section Flat

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem diffeoOn_iff_contDiffOn {f : E → F} {U : Set E} (ho : IsOpen U) :
    DiffeoOn f U ↔ ContDiffOn ℝ ∞ f U ∧ InjOn f U ∧
      ∀ x ∈ U, Bijective (fderiv ℝ f x) := by
  rw [DiffeoOn.flat]
  constructor
  · intro h
    refine ⟨SmoothNear.contDiffOn (fun x hx => (h.regularAt x hx).smoothNear), h.inj, ?_⟩
    intro x hx
    obtain ⟨A,hA⟩ := (h.regularAt x hx).invertible_derivative
    rw [hA.fderiv]
    exact A.bijective
  · rintro ⟨hs,hi,hb⟩
    refine ⟨?_,hi⟩
    intro x hx
    refine ⟨SmoothNear.on_open hs (ho.mem_nhds hx), ?_⟩
    let A : E ≃L[ℝ] F :=
      (LinearEquiv.ofBijective (fderiv ℝ f x).toLinearMap (hb x hx)).toContinuousLinearEquiv
    exact ⟨A, (hs.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp) |>.hasFDerivAt⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem mfderiv_bijective_iff_fderiv {f : E → F} {x : E} :
    Bijective (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) f x) ↔ Bijective (fderiv ℝ f x) := by
  rw [mfderiv_eq_fderiv]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
  rw [Function.Bijective.of_comp_iff' (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f x)).symm.bijective,
    Function.Bijective.of_comp_iff _ (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).bijective]

theorem diffeoOn_iff_contMDiffOn {f : E → F} {U : Set E} (ho : IsOpen U) :
    DiffeoOn f U ↔ ContMDiffOn (𝓘(ℝ,E)) (𝓘(ℝ,F)) ∞ f U ∧ InjOn f U ∧
      ∀ x ∈ U, Bijective (mfderiv (𝓘(ℝ,E)) (𝓘(ℝ,F)) f x) := by
  rw [diffeoOn_iff_contDiffOn ho, contMDiffOn_iff_contDiffOn]
  simp only [mfderiv_bijective_iff_fderiv]

end Flat

/-- A Mathlib charted manifold and an OAI retract may have different smooth structures.
The necessary compatibility is precisely local OAI diffeomorphicity of the Mathlib
coordinate charts; no global chart is assumed. -/
def RetractChartCompatible (M : Type) [TopologicalSpace M] [ChartedSpace Euc4 M]
    [SmoothRetract M] : Prop :=
  ∀ x : M, LocalDiffeoAt (chartAt Euc4 x : M → Euc4) x

section Manifold
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] [SmoothRetract M]

theorem diffeoOn_iff_contMDiffOn_manifold
    (hcompat : RetractChartCompatible M) {f : M → complexTwoSpace}
    {U : Set M} (ho : IsOpen U) :
    DiffeoOn f U ↔ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,complexTwoSpace)) ∞ f U ∧
      InjOn f U ∧ ∀ x ∈ U, Bijective (mfderiv (𝓘(ℝ,Euc4)) (𝓘(ℝ,complexTwoSpace)) f x) := by
  let I := 𝓘(ℝ,Euc4)
  let J := 𝓘(ℝ,complexTwoSpace)
  have chart_data (x : M) :
      let c := chartAt Euc4 x
      let y := c x
      let g : Euc4 → complexTwoSpace := f ∘ c.symm
      (LocalDiffeoAt f x ↔ LocalDiffeoAt g y) ∧
      ContMDiffAt I I ∞ c x ∧
      ContMDiffAt I I ∞ c.symm y ∧
      Bijective (mfderiv I I c x) ∧
      Bijective (mfderiv I I c.symm y) ∧
      (g ∘ c) =ᶠ[𝓝 x] f := by
    dsimp only
    let c := chartAt Euc4 x
    let y := c x
    let g : Euc4 → complexTwoSpace := f ∘ c.symm
    have hx : x ∈ c.source := mem_chart_source Euc4 x
    have hy : y ∈ c.target := c.map_source hx
    have hinv : c.symm y = x := c.left_inv hx
    have hce : LocalDiffeoAt (c : M → Euc4) x := hcompat x
    have hcs : LocalDiffeoAt (c.symm : Euc4 → M) y :=
      (hce.inverseGerms_symm hx).flip.localDiffeoAt
    have heq : (g ∘ c) =ᶠ[𝓝 x] f := by
      filter_upwards [c.open_source.mem_nhds hx] with z hz
      exact congrArg f (c.left_inv hz)
    have hm : c.MDifferentiable I I := mdifferentiable_chart (I := I) x
    refine ⟨?_, contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hx,
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hy,
      hm.mfderiv_bijective hx, hm.symm.mfderiv_bijective hy, heq⟩
    constructor
    · intro h
      exact hcs.join (by rwa [hinv])
    · intro h
      exact (hce.join h).congrNear heq.symm
  constructor
  · intro h
    refine ⟨?_,h.injOn,?_⟩
    · intro x hx
      obtain ⟨he,hc,hcs,hb,hbs,heg⟩ := chart_data x
      have hg := (he.mp (h.localDiffeoAt x hx)).flat.smoothNear.contDiffAt.contMDiffAt
      exact ((hg.comp x hc).congr_of_eventuallyEq heg.symm).contMDiffWithinAt
    · intro x hx
      obtain ⟨he,hc,hcs,hb,hbs,heg⟩ := chart_data x
      have hg := (he.mp (h.localDiffeoAt x hx)).flat
      obtain ⟨A,hA⟩ := hg.invertible_derivative
      have hgb := (mfderiv_bijective_iff_fderiv).mpr (by rw [hA.fderiv]; exact A.bijective)
      have hc' := hc.mdifferentiableAt (by simp)
      have hg' := hg.smoothNear.contDiffAt.contMDiffAt.mdifferentiableAt (by simp)
      have hh := hgb.comp hb
      rw [← ContinuousLinearMap.coe_comp, ← mfderiv_comp x hg' hc'] at hh
      rw [heg.mfderiv_eq, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
        Function.Bijective.of_comp_iff' (tangentSpaceCast J _ _).bijective] at hh
      exact hh
  · rintro ⟨hf,hi,hb⟩
    refine ⟨?_,hi⟩
    intro x hx
    obtain ⟨he,hc,hcs,hbc,hbcs,heg⟩ := chart_data x
    let c := chartAt Euc4 x
    let y := c x
    let g : Euc4 → complexTwoSpace := f ∘ c.symm
    have hxs : x ∈ c.source := mem_chart_source Euc4 x
    have hyt : y ∈ c.target := c.map_source hxs
    have hinv : c.symm y = x := c.left_inv hxs
    have hnear : SmoothNear g y := by
      have hcU : ∀ᶠ z in 𝓝 y, c.symm z ∈ U :=
        (hcs.continuousAt.eventually (ho.mem_nhds (hinv.symm ▸ hx)))
      filter_upwards [hcU, c.open_target.mem_nhds hyt] with z hz hzt
      exact ((hf.contMDiffAt (ho.mem_nhds hz)).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hzt)).contDiffAt
    have hgm : Bijective (mfderiv I J g y) := by
      have hf' := (hf.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
      have hcs' := hcs.mdifferentiableAt (by simp)
      rw [show g = f ∘ c.symm from rfl, mfderiv_comp_of_eq hf' hcs' hinv]
      change Bijective (mfderiv I J f (c.symm y) ∘L mfderiv I I c.symm y)
      rw [hinv]
      exact (hb x hx).comp hbcs
    have hgb := mfderiv_bijective_iff_fderiv.mp hgm
    let A : Euc4 ≃L[ℝ] complexTwoSpace :=
      (LinearEquiv.ofBijective (fderiv ℝ g y).toLinearMap hgb).toContinuousLinearEquiv
    exact he.mpr (LocalDiffeoAt.of_local_inverse ⟨hnear,A,
      (hnear.contDiffAt.differentiableAt (by simp)).hasFDerivAt⟩)

end Manifold
end OAIBridge

#print axioms OAIBridge.euclideanIso
#print axioms OAIBridge.complexL2Iso
#print axioms OAIBridge.complexIso
#print axioms OAIBridge.complexIso_isDiffeomorphism
#print axioms OAIBridge.complexIso_symm_isDiffeomorphism
#print axioms OAIBridge.complexIso_contDiff
#print axioms OAIBridge.complexIso_symm_contDiff
#print axioms OAIBridge.no_maxNorm_linear_isometry_equiv
#print axioms OAIBridge.diffeoOn_iff_contDiffOn
#print axioms OAIBridge.mfderiv_bijective_iff_fderiv
#print axioms OAIBridge.diffeoOn_iff_contMDiffOn

#print axioms OAIBridge.RetractChartCompatible
#print axioms OAIBridge.diffeoOn_iff_contMDiffOn_manifold
