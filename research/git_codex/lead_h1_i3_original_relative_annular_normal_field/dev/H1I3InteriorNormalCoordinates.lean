import H1I3SignedTipNormalJets
import H1I3RelativeIntervalSections
import H1I3NormalProjection
import DifferentialGeometry.Topology.Manifold.InteriorCoordinates

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3RelativeNormal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The smoothness of a lift of a section of the normal quotient, in the
actual tangent bundle along the unchanged parametrized curve. -/
def SmoothTransverseOn (c : ℝ → M) (v : ℝ → E) (A : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ) I.tangent ∞
    (fun t => (⟨c t,v t⟩ : TangentBundle I M)) A ∧
  ∀ t ∈ A, v t ∉ LinearMap.range (mfderiv 𝓘(ℝ) I c t).toLinearMap

def GoodNormalGerm (c : ℝ → M) (v : ℝ → E) (t : ℝ) : Prop :=
  ∃ A : Set ℝ, IsOpen A ∧ t ∈ A ∧ SmoothTransverseOn (I := I) c v A

theorem goodNormalGerm_open (c : ℝ → M) (v : ℝ → E) :
    IsOpen {t | GoodNormalGerm (I := I) c v t} :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨A,hA,ht,hg⟩ =>
    Filter.mem_of_superset (hA.mem_nhds ht) fun _ hx => ⟨A,hA,hx,hg⟩

theorem goodNormalGerm_locality (c : ℝ → M) {v w : ℝ → E} {t : ℝ}
    (h : v =ᶠ[𝓝 t] w) (hv : GoodNormalGerm (I := I) c v t) :
    GoodNormalGerm (I := I) c w t := by
  obtain ⟨A,hA,ht,hs,hn⟩ := hv
  obtain ⟨B,hB,hBo,hBt⟩ := mem_nhds_iff.mp h
  have e : EqOn w v (A ∩ B) := fun x hx => (hB hx.2).symm
  exact ⟨A ∩ B,hA.inter hBo,⟨ht,hBt⟩,
    (hs.mono inter_subset_left).congr (fun x hx => by rw [e hx]),
    fun x hx => e hx ▸ hn x hx.1⟩

theorem smoothTransverseOn_of_germs (c : ℝ → M) (v : ℝ → E) (A : Set ℝ)
    (h : ∀ t ∈ A, GoodNormalGerm (I := I) c v t) :
    SmoothTransverseOn (I := I) c v A := by
  constructor
  · intro t ht
    obtain ⟨B,hBo,hB,hs,_⟩ := h t ht
    exact (hs.contMDiffAt (hBo.mem_nhds hB)).contMDiffWithinAt
  · intro t ht
    obtain ⟨B,_,hB,_,hn⟩ := h t ht
    exact hn t hB

private theorem smooth_bundled_euclidean {x v : ℝ → E} {A : Set ℝ}
    (hx : ContDiffOn ℝ ∞ x A) (hv : ContDiffOn ℝ ∞ v A) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)).tangent ∞ (fun t => (⟨x t,v t⟩ :
      TangentBundle 𝓘(ℝ,E) E)) A := by
  intro t ht
  apply Bundle.contMDiffWithinAt_totalSpace.mpr
  refine ⟨(hx t ht).contMDiffWithinAt,?_⟩
  simpa only [trivializationAt_model_space_apply] using (hv t ht).contMDiffWithinAt

private theorem tangentMap_partial_smooth
    {F H' M' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    {I' : ModelWithCorners ℝ F H'} [IsManifold I' ∞ M']
    (e : PartialDiffeomorph I I' M M' ∞) :
    ContMDiffOn I.tangent I'.tangent ∞ (tangentMap I I' e)
      {z : TangentBundle I M | z.1 ∈ e.source} := by
  apply (e.contMDiffOn_toFun.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    e.open_source.uniqueMDiffOn).congr
  intro z hz
  change (⟨e z.1,mfderiv I I' e z.1 z.2⟩ : TangentBundle I' M') =
    ⟨e z.1,mfderivWithin I I' e e.source z.1 z.2⟩
  rw [mfderivWithin_of_mem_nhds (e.open_source.mem_nhds hz)]

theorem partial_chart_normal_coordinates
    (e : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {A : Set ℝ} (hA : IsOpen A)
    (hmap : MapsTo c A e.source) :
    let coordinate (t : ℝ) (w : E) : E := mfderiv I 𝓘(ℝ,E) e (c t) w
    let lift (t : ℝ) (w : E) : E := mfderiv 𝓘(ℝ,E) I e.symm (e (c t)) w
    let tangent (t : ℝ) : E := deriv (e ∘ c) t
    ContDiffOn ℝ ∞ tangent A ∧
    (∀ t ∈ A, LeftInverse (lift t) (coordinate t) ∧ RightInverse (lift t) (coordinate t)) ∧
    (∀ v : ℝ → E, SmoothTransverseOn (I := I) c v A →
      ContDiffOn ℝ ∞ (fun t => coordinate t (v t)) A ∧
      ∀ t ∈ A, coordinate t (v t) ∉ ℝ ∙ tangent t) ∧
    (∀ v : ℝ → E, ContDiffOn ℝ ∞ v A → (∀ t ∈ A, v t ∉ ℝ ∙ tangent t) →
      SmoothTransverseOn (I := I) c (fun t => lift t (v t)) A) ∧
    (∀ t ∈ A, Injective (mfderiv 𝓘(ℝ) I c t) → tangent t ≠ 0) := by
  dsimp only
  let coordinate (t : ℝ) (w : E) : E := mfderiv I 𝓘(ℝ,E) e (c t) w
  let lift (t : ℝ) (w : E) : E := mfderiv 𝓘(ℝ,E) I e.symm (e (c t)) w
  let tangent (t : ℝ) : E := deriv (e ∘ c) t
  have hce : ContDiffOn ℝ ∞ (e ∘ c) A :=
    contMDiffOn_iff_contDiffOn.mp (e.contMDiffOn_toFun.comp hc.contMDiffOn hmap)
  have hForward := tangentMap_partial_smooth e
  have hBack := tangentMap_partial_smooth e.symm
  have hEq (t : ℝ) (ht : t ∈ A) :
      LeftInverse (lift t) (coordinate t) ∧ RightInverse (lift t) (coordinate t) := by
    let d := e.toOpenPartialHomeomorph
    have hd : d.MDifferentiable I 𝓘(ℝ,E) :=
      ⟨e.contMDiffOn_toFun.mdifferentiableOn (by simp),
        e.symm.contMDiffOn_toFun.mdifferentiableOn (by simp)⟩
    exact ⟨(hd.mfderiv (hmap ht)).left_inv,(hd.mfderiv (hmap ht)).right_inv⟩
  have hTan (t : ℝ) (ht : t ∈ A) :
      tangent t = coordinate t (mfderiv 𝓘(ℝ) I c t 1) := by
    have hd := ((hce t ht).contDiffAt (hA.mem_nhds ht)).differentiableAt (by simp)
    have he : mfderiv 𝓘(ℝ) 𝓘(ℝ,E) (e ∘ c) t 1 = tangent t := by
      have he' := congrArg (fun L : ℝ →L[ℝ] E => L (1:ℝ))
        hd.hasDerivAt.hasFDerivAt.hasMFDerivAt.mfderiv
      exact he'.trans (one_smul ℝ _)
    rw [mfderiv_comp t
      ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds (hmap ht))).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))] at he
    exact he.symm
  have hLine (t : ℝ) (ht : t ∈ A) (v : E) :
      coordinate t v ∈ ℝ ∙ tangent t ↔ v ∈ LinearMap.range (mfderiv 𝓘(ℝ) I c t).toLinearMap := by
    rw [Submodule.mem_span_singleton]
    have h (a : ℝ) : a • tangent t = coordinate t (mfderiv 𝓘(ℝ) I c t a) := by
      rw [hTan t ht]
      let L : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I c t
      let B : E →L[ℝ] E := mfderiv I 𝓘(ℝ,E) e (c t)
      change a • B (L 1) = B (L a)
      calc
        a • B (L 1) = B (L (a • (1:ℝ))) := by rw [map_smul,map_smul]
        _ = B (L a) := by simp

    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(hEq t ht).1.injective ((h a).symm.trans ha)⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,h a⟩
  refine ⟨hce.deriv_of_isOpen hA (by simp),hEq,?_,?_,?_⟩
  · intro v hv
    have hh := hForward.comp hv.1 (fun t ht => hmap ht)
    refine ⟨contMDiffOn_iff_contDiffOn.mp
      ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ,E)).comp_contMDiffOn hh),?_⟩
    exact fun t ht hh' => hv.2 t ht ((hLine t ht (v t)).mp hh')
  · intro v hv hn
    have hh := hBack.comp (smooth_bundled_euclidean hce hv)
      (fun t ht => e.toPartialEquiv.map_source (hmap ht))
    have he (t : ℝ) (ht : t ∈ A) : e.symm (e (c t)) = c t := e.toPartialEquiv.left_inv (hmap ht)
    refine ⟨hh.congr (fun t ht => ?_),?_⟩
    · change (⟨c t,lift t (v t)⟩ : TangentBundle I M) =
        ⟨e.symm (e (c t)), lift t (v t)⟩
      exact Bundle.TotalSpace.ext (he t ht).symm HEq.rfl
    · intro t ht
      intro hn'
      apply hn t ht
      have h := (hLine t ht _).mpr hn'
      exact (hEq t ht).2 (v t) ▸ h
  · intro t ht hInj he
    have h0 : mfderiv 𝓘(ℝ) I c t 1 = 0 :=
      (hEq t ht).1.injective ((hTan t ht).symm.trans (he.trans (map_zero _).symm))
    exact (one_ne_zero : (1:ℝ) ≠ 0) (hInj (h0.trans (map_zero _).symm))

end Poincare4D.H1.Handle.I3RelativeNormal
