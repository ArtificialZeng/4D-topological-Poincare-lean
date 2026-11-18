import H1I3ControlledMiddlePaths
import ReferenceSmoothLoopApproximation
import Mathlib.Topology.Maps.Proper.Basic

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open I3Middle
open DifferentialGeometry.Topology.IndexOnePartner

/-- An open diagonal relation that implies every parameter-dependent
graph test of the accepted compact-open neighborhood. -/
theorem open_diagonal_for_middle_window {M : Type} [TopologicalSpace M] [T2Space M]
    {L : C(I,M)} {G : Set M} {J : Set I} (hJ : IsClosed J)
    (D : MiddleWindows L G J) :
    ∃ O : Set (M × M), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
      ∀ t ∈ J, ∀ y, (L t,y) ∈ O → (t,y) ∈ D.control.domain := by
  let Bad : Set (I × (M × M)) :=
    {z | z.1 ∈ J ∧ L z.1 = z.2.1 ∧ (z.1,z.2.2) ∉ D.control.domain}
  have hBad : IsClosed Bad :=
    (hJ.preimage continuous_fst).inter (
      (isClosed_eq (L.continuous.comp continuous_fst) continuous_snd.fst).inter
        ((D.control.open_domain.preimage (continuous_fst.prodMk continuous_snd.snd)).isClosed_compl))
  let O := (Prod.snd '' Bad)ᶜ
  have hO : IsOpen O := (isClosedMap_snd_of_compactSpace _ hBad).isOpen_compl
  refine ⟨O,hO,?_,?_⟩
  · intro x h
    obtain ⟨⟨t,xy⟩,ht,hxy⟩ := h
    change xy = (x,x) at hxy
    subst xy
    have hx : L t = x := ht.2.1
    exact ht.2.2 (hx ▸ D.control.graph_mem t)
  · intro t ht y hO'
    by_contra h
    exact hO' ⟨(t,L t,y),⟨ht,rfl,h⟩,rfl⟩

section Reference
variable {N : Type} [TopologicalSpace N] [T2Space N] {L : C(I,N)} {G : Set N} {J : Set I}
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {IM : ModelWithCorners ℝ (Fin n → ℝ) H}
  [IsManifold IM ∞ M] [IM.Boundaryless]

/-- Exact relative smoothing supplier with graph control for any supplied
periodic auxiliary read and its protected closed parameter set. -/
theorem smooth_loop_read_in_middle_window (hJ : IsClosed J) (D : MiddleWindows L G J)
    (j : M → N) (hj : Continuous j) (τ : I → ℝ)
    {g : ℝ → M} (hg : Continuous g) (hper : Periodic g 1)
    {V P : Set ℝ} (hV : IsOpen V) (hVper : ∀ t, t ∈ V ↔ t+1 ∈ V)
    (hsm : ContMDiffOn 𝓘(ℝ) IM ∞ g V) (hP : IsClosed P)
    (hPper : ∀ t, t ∈ P ↔ t+1 ∈ P) (hPV : P ⊆ V)
    (hread : ∀ t ∈ J, j (g (τ t)) = L t) :
    ∃ g' : ℝ → M, ContMDiff 𝓘(ℝ) IM ∞ g' ∧ Periodic g' 1 ∧
      (∀ t ∈ P, g' t = g t) ∧ ∀ t ∈ J, (t,j (g' (τ t))) ∈ D.control.domain := by
  obtain ⟨O,hO,hdiag,hctrl⟩ := open_diagonal_for_middle_window hJ D
  let O' := (Prod.map j j) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (hj.prodMap hj)
  obtain ⟨g',hs,hp,he,hclose⟩ :=
    exists_smooth_loop_approx hg hper hV hVper hsm hP hPper hPV hO'
      (fun x => hdiag (j x))
  refine ⟨g',hs,hp,he,?_⟩
  intro t ht
  apply hctrl t ht
  rw [← hread t ht]
  exact hclose (τ t)

/-- Exact embedded-slice supplier with the same graph control. The
regular scalar level and protected periodic slice are explicit inputs. -/
theorem embedded_slice_read_in_middle_window [T2Space M] (hJ : IsClosed J)
    (D : MiddleWindows L G J) (j : M → N) (hj : Continuous j) (τ : I → ℝ)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Icc 0 1) (hn : 5 ≤ n)
    {f : M → ℝ} (hf : ContMDiff IM 𝓘(ℝ) ∞ f) {c : ℝ}
    (hreg : ∀ x, f x = c → ¬ DifferentialGeometry.Topology.Morse.IsCriticalPointAt IM f x)
    {h : ℝ → ℝ → M} (hsm : ContMDiff 𝓘(ℝ,ℝ × ℝ) IM ∞ (uncurry h))
    (hper : ∀ θ s, h (θ+1) s = h θ s) (hlev : ∀ θ s, f (h θ s) = c)
    {V P : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVper : ∀ θ s, (θ,s) ∈ V ↔ (θ+1,s) ∈ V) (hP : IsClosed P)
    (hPper : ∀ θ s, (θ,s) ∈ P ↔ (θ+1,s) ∈ P) (hPV : P ⊆ V)
    (himm : ∀ z ∈ V, mfderiv 𝓘(ℝ) IM (fun θ => h θ z.2) z.1 (1:ℝ) ≠ 0)
    (hinj : ∀ θ θ' s, (θ,s) ∈ V → (θ',s) ∈ V → h θ s = h θ' s →
      ∃ k : ℤ, θ' = θ+k)
    (hread : ∀ t ∈ J, j (h (τ t) s₀) = L t) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) IM ∞ (uncurry h') ∧
      (∀ θ s, h' (θ+1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ θ s, (θ,s) ∈ P → h' θ s = h θ s) ∧ isEmbeddedSlice IM h' s₀ ∧
      ∀ t ∈ J, (t,j (h' (τ t) s₀)) ∈ D.control.domain := by
  obtain ⟨O,hO,hdiag,hctrl⟩ := open_diagonal_for_middle_window hJ D
  let O' := (Prod.map j j) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (hj.prodMap hj)
  obtain ⟨h',hs,hp,hz,he,hclose,hemb⟩ :=
    exists_embedded_slices hn hf hreg hsm hper hlev hV hVper hP hPper hPV himm hinj
      hO' (fun x => hdiag (j x))
  refine ⟨h',hs,hp,hz,he,hemb s₀ hs₀,?_⟩
  intro t ht
  apply hctrl t ht
  rw [← hread t ht]
  exact hclose (τ t) s₀

end Reference
end Poincare4D.H1.Handle.I3SmoothMiddle
