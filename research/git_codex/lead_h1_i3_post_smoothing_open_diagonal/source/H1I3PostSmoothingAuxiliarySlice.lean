import H1I3AuxiliaryModel
import H1I3PostSmoothingOpenDiagonal

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open I3Middle I3AuxiliaryModel

variable {N : Type} [TopologicalSpace N] [T2Space N] {L : C(I,N)} {G : Set N} {J : Set I}
variable {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] {I5 : ModelWithCorners ℝ E5 H}
  [IsManifold I5 ∞ M] [I5.Boundaryless]

/-- On a supplied boundaryless five-manifold, the auxiliary level is the
literal added zero coordinate. Preserve the protected periodic reads and
descend the embedded slice into the same open graph neighborhood. -/
theorem embedded_five_dimensional_loop_read_in_open_middle_window
    (hJ : IsClosed J) (D : MiddleWindows L G J) (j : M → N) (hj : Continuous j)
    (τ : I → ℝ) (hτ : Continuous τ) {g : ℝ → M} (hg : ContMDiff 𝓘(ℝ) I5 ∞ g) (hp : Periodic g 1)
    {V P : Set ℝ} (hV : IsOpen V) (hVper : ∀ θ, θ ∈ V ↔ θ+1 ∈ V)
    (hP : IsClosed P) (hPper : ∀ θ, θ ∈ P ↔ θ+1 ∈ P) (hPV : P ⊆ V)
    (himm : ∀ θ ∈ V, mfderiv 𝓘(ℝ) I5 g θ (1:ℝ) ≠ 0)
    (hinj : ∀ θ θ', θ ∈ V → θ' ∈ V → g θ = g θ' → ∃ k : ℤ, θ' = θ+k)
    (hread : ∀ t ∈ J, (t,j (g (τ t))) ∈ D.control.domain) :
    ∃ g' : ℝ → M, ContMDiff 𝓘(ℝ) I5 ∞ g' ∧ Periodic g' 1 ∧
      (∀ θ ∈ P, g' θ = g θ) ∧
      (∀ θ, mfderiv 𝓘(ℝ) I5 g' θ (1:ℝ) ≠ 0) ∧
      (∀ θ θ', g' θ = g' θ' → ∃ k : ℤ, θ' = θ+k) ∧
      ∀ t ∈ J, (t,j (g' (τ t))) ∈ D.control.domain := by
  let V' : Set (ℝ × ℝ) := V ×ˢ univ
  let P' : Set (ℝ × ℝ) := P ×ˢ univ
  let h : ℝ → ℝ → M × ℝ := fun θ _ => (g θ,0)
  have hSmooth : ContMDiff 𝓘(ℝ,ℝ × ℝ) (productModel I5) ∞ (uncurry h) :=
    contMDiff_lift I5 (hg.comp contDiff_fst.contMDiff)
  have hPer (θ s : ℝ) : h (θ+1) s = h θ s := Prod.ext (hp θ) rfl
  have hl (θ s : ℝ) : (h θ s).2 = 0 := rfl
  have hV' : IsOpen V' := hV.prod isOpen_univ
  have hP' : IsClosed P' := hP.prod isClosed_univ
  have hVper' (θ s : ℝ) : (θ,s) ∈ V' ↔ (θ+1,s) ∈ V' :=
    ⟨fun h => ⟨(hVper θ).mp h.1,h.2⟩,fun h => ⟨(hVper θ).mpr h.1,h.2⟩⟩
  have hPper' (θ s : ℝ) : (θ,s) ∈ P' ↔ (θ+1,s) ∈ P' :=
    ⟨fun h => ⟨(hPper θ).mp h.1,h.2⟩,fun h => ⟨(hPper θ).mpr h.1,h.2⟩⟩
  have himm' (z : ℝ × ℝ) (hz : z ∈ V') :
      mfderiv 𝓘(ℝ) (productModel I5) (fun θ => h θ z.2) z.1 (1:ℝ) ≠ 0 :=
    lift_immersion I5 hg z.1 (himm z.1 hz.1)
  have hinj' (θ θ' s : ℝ) (hθ : (θ,s) ∈ V') (hθ' : (θ',s) ∈ V')
      (he : h θ s = h θ' s) : ∃ k : ℤ, θ' = θ+k :=
    hinj θ θ' hθ.1 hθ'.1 (congrArg Prod.fst he)
  obtain ⟨h',hs,hp',hz,he,hEmb,hclose⟩ :=
    embedded_slice_read_in_open_middle_window hJ D (j ∘ Prod.fst)
      (hj.comp continuous_fst) τ hτ 0 ⟨le_rfl,zero_le_one⟩ (by decide : 5 ≤ 6)
      (contMDiff_snd I5) (fun x _ => snd_not_isCriticalPointAt I5 x)
      hSmooth hPer hl hV' hVper' hP' hPper' (fun _ h => ⟨hPV h.1,h.2⟩)
      himm' hinj' hread
  let c : ℝ → M × ℝ := fun θ => h' θ 0
  have hc : ContMDiff 𝓘(ℝ) (productModel I5) ∞ c :=
    hs.comp ((contDiff_id.prodMk contDiff_const).contMDiff)
  refine ⟨Prod.fst ∘ c,contMDiff_fst_comp I5 hc,
    fun θ => congrArg Prod.fst (hp' θ 0),?_,?_,?_,hclose⟩
  · intro θ hθ
    exact congrArg Prod.fst (he θ 0 ⟨hθ,mem_univ _⟩)
  · intro θ
    exact descent_immersion I5 hc (fun t => hz t 0) θ (hEmb.1 θ)
  · intro θ θ' heq
    exact hEmb.2 θ θ' (Prod.ext heq ((hz θ 0).trans (hz θ' 0).symm))

end Poincare4D.H1.Handle.I3SmoothMiddle
