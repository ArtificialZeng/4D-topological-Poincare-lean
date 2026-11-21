import I3CRelativeArcBuffer
import H1I3UpperSideAux

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C

variable {n : ℕ}
def arcProductEquiv : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n+1) → ℝ) :=
  (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ).trans
    (Fin.consEquivL ℝ (fun _ : Fin (n+1) => ℝ))

variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ (Fin n → ℝ) H)

/-- A Euclidean coordinate model for the product, retaining its natural chart space. -/
def arcProductModel : ModelWithCorners ℝ (Fin (n+1) → ℝ) (ModelProd H ℝ) :=
  (I.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv arcProductEquiv

instance arcProductModel_boundaryless [I.Boundaryless] : (arcProductModel I).Boundaryless := by
  constructor
  change Set.range ((I.prod 𝓘(ℝ, ℝ)).transContinuousLinearEquiv arcProductEquiv) = univ
  rw [ModelWithCorners.transContinuousLinearEquiv_range,
    ModelWithCorners.range_eq_univ, Set.image_univ, arcProductEquiv.surjective.range_eq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

instance arcProductModel_isManifold [IsManifold I ∞ M] :
    IsManifold (arcProductModel I) ∞ (M × ℝ) := by
  dsimp [arcProductModel]
  infer_instance

/-- Projection back to the original manifold is smooth. -/
theorem arcProduct_fst : ContMDiff (arcProductModel I) I ∞ (@Prod.fst M ℝ) := by
  simpa only [arcProductModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using
    (_root_.contMDiff_fst : ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞ (@Prod.fst M ℝ))

/-- The new coordinate is a smooth real-valued function. -/
theorem arcProduct_snd : ContMDiff (arcProductModel I) 𝓘(ℝ, ℝ) ∞ (@Prod.snd M ℝ) := by
  simpa only [arcProductModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left] using
    (_root_.contMDiff_snd : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (@Prod.snd M ℝ))

variable {F K Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [TopologicalSpace Y] [ChartedSpace K Y]
  {IY : ModelWithCorners ℝ F K}

/-- Zero-coordinate lifting preserves smoothness, including for parameter families. -/
theorem arcProduct_lift {γ : Y → M} (hγ : ContMDiff IY I ∞ γ) :
    ContMDiff IY (arcProductModel I) ∞ (fun y => (γ y, (0 : ℝ))) := by
  simpa only [arcProductModel,
    ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right] using
    (hγ.prodMk (contMDiff_const : ContMDiff IY 𝓘(ℝ, ℝ) ∞ (fun _ : Y => (0 : ℝ))))

/-- Smoothness descends along the first projection. -/
theorem arcProduct_fst_comp {γ : Y → M × ℝ}
    (hγ : ContMDiff IY (arcProductModel I) ∞ γ) :
    ContMDiff IY I ∞ (fun y => (γ y).1) :=
  (arcProduct_fst I).comp hγ

/-- The added coordinate has no critical points in the actual transported model. -/
theorem arcProduct_snd_regular (x : M × ℝ) :
    ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt
      (arcProductModel I) (@Prod.snd M ℝ) x := by
  let J := I.prod 𝓘(ℝ, ℝ)
  let d : (M × ℝ) ≃ₘ⟮J, arcProductModel I⟯ (M × ℝ) :=
    ContinuousLinearEquiv.toTransContinuousLinearEquiv J (M × ℝ) arcProductEquiv
  have hold : mfderiv J 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x ≠ 0 := by
    rw [mfderiv_snd]
    let v : TangentSpace 𝓘(ℝ, ℝ) x.2 :=
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2).symm 1
    have hv : v ≠ 0 := by
      intro h
      have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.2) h
      simp [v] at hh
    intro hz
    have hh := congrArg (fun L :
      TangentSpace J x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x.2 => L (0, v)) hz
    change v = 0 at hh
    exact hv hh
  intro hz
  change mfderiv (arcProductModel I) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x = 0 at hz
  have hc := mfderiv_comp x
    ((arcProduct_snd I).mdifferentiable (by simp) (d x))
    (d.mdifferentiable (by simp) x)
  apply hold
  change mfderiv J 𝓘(ℝ, ℝ) ((@Prod.snd M ℝ) ∘ d) x = 0
  have hz' : mfderiv (arcProductModel I) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) (d x) = 0 := by
    change mfderiv (arcProductModel I) 𝓘(ℝ, ℝ) (@Prod.snd M ℝ) x = 0
    exact hz
  rw [hc, hz']
  ext v
  rfl


section Avoidance

variable {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n → ℝ) H} [IsManifold I ∞ M]
  [I.Boundaryless]

/-- Apply the relative level induction to the zero section of the actual
manifold times a line. This removes the level hypothesis in the native
four- and five-dimensional strata. -/
theorem avoid_compact_native_arc_rel_tips (hn : 2 < n)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (hp : Periodic γ 1)
    {S A : Set ℝ} (hS : IsCompact S) (hA : IsOpen A)
    (hAp : ∀ t, t ∈ A ↔ t + 1 ∈ A)
    {k : ℕ} (others : Fin k → ℝ → M) (T : Fin k → Set ℝ)
    (hT : ∀ j, IsCompact (T j))
    (hOthers : ∀ j, ContMDiffOn 𝓘(ℝ) I ∞ (others j) (T j))
    (hFixed : ∀ t ∈ S, t ∉ A → ∀ j, γ t ∉ others j '' T j)
    {O : Set (M × M)} (hO : IsOpen O) (hDiag : ∀ x, (x,x) ∈ O) :
    ∃ g : ℝ → M, ContMDiff 𝓘(ℝ) I ∞ g ∧ Periodic g 1 ∧
      (∀ t, (γ t,g t) ∈ O) ∧
      EqOn g γ Aᶜ ∧ ∀ j, Disjoint (g '' S) (others j '' T j) := by
  let lift (g : ℝ → M) (t : ℝ) : M × ℝ := (g t,0)
  have hLiftC (j : Fin k) : ContMDiffOn 𝓘(ℝ) (arcProductModel I) ∞ (lift (others j)) (T j) := by
    intro t ht
    simpa only [arcProductModel,
      ContinuousLinearEquiv.contMDiffWithinAt_transContinuousLinearEquiv_right] using
      ((hOthers j t ht).prodMk (contMDiffWithinAt_const (c := (0 : ℝ))))
  let O' : Set ((M × ℝ) × (M × ℝ)) := (Prod.map Prod.fst Prod.fst) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (continuous_fst.prodMap continuous_fst)
  have hLiftFix (t : ℝ) (ht : t ∈ S) (htn : t ∉ A) (j : Fin k) :
      lift γ t ∉ lift (others j) '' T j := by
    rintro ⟨u,hu,hEq⟩
    exact hFixed t ht htn j ⟨u,hu,congrArg Prod.fst hEq⟩
  obtain ⟨g,hg,hp',hnear,hfix,havoid⟩ :=
    avoid_compact_periodic_arc_rel_tips hn (arcProduct_snd I)
      (fun x _ => arcProduct_snd_regular I x) (arcProduct_lift I hγ)
      (fun t => Prod.ext (hp t) rfl) (fun _ => rfl) hS hA hAp (fun j => lift (others j)) T
      hT hLiftC hLiftFix hO' (fun x => hDiag x.1)
  · refine ⟨Prod.fst ∘ g,arcProduct_fst_comp I hg,fun t => congrArg Prod.fst (hp' t),
      fun t => (hnear t).2,fun t ht => congrArg Prod.fst (hfix ht),?_⟩
    intro j
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,hEq⟩
    apply disjoint_left.mp (havoid j) ⟨t,ht,rfl⟩
    exact ⟨u,hu,Prod.ext hEq (show (0 : ℝ) = (g t).2 from (hnear t).1.symm)⟩

end Avoidance
end Poincare4D.H1.Handle.I3C
