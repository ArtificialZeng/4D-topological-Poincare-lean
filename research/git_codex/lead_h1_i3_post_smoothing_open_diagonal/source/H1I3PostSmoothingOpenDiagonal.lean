import H1I3ApproximationWindow

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3SmoothMiddle

open I3Middle DifferentialGeometry.Topology.IndexOnePartner

/-- A continuous read already in the level's open control window on the closed
parameter set has a single open diagonal relation preserving every such read. -/
theorem open_diagonal_for_read {N : Type} [TopologicalSpace N] [T2Space N]
    {L : C(I,N)} {G : Set N} {J : Set I} (hJ : IsClosed J)
    (D : MiddleWindows L G J) (read : C(I,N))
    (hread : ∀ t ∈ J, (t,read t) ∈ D.control.domain) :
    ∃ O : Set (N × N), IsOpen O ∧ (∀ x, (x,x) ∈ O) ∧
      ∀ t ∈ J, ∀ y, (read t,y) ∈ O → (t,y) ∈ D.control.domain := by
  let bad : Set (I × (N × N)) :=
    {z | z.1 ∈ J ∧ read z.1 = z.2.1 ∧ (z.1,z.2.2) ∉ D.control.domain}
  have hbad : IsClosed bad :=
    (hJ.preimage continuous_fst).inter
      ((isClosed_eq (read.continuous.comp continuous_fst) continuous_snd.fst).inter
        ((D.control.open_domain.preimage (continuous_fst.prodMk continuous_snd.snd)).isClosed_compl))
  refine ⟨(Prod.snd '' bad)ᶜ, (isClosedMap_snd_of_compactSpace _ hbad).isOpen_compl, ?_, ?_⟩
  · rintro x ⟨⟨t,xy⟩,ht,he⟩
    change xy = (x,x) at he
    subst xy
    have hx : read t = x := ht.2.1
    exact ht.2.2 (hx ▸ hread t ht.1)
  · intro t ht y hy
    by_contra h
    exact hy ⟨(t,read t,y),⟨ht,rfl,h⟩,rfl⟩

section

variable {N : Type} [TopologicalSpace N] [T2Space N] {L : C(I,N)} {G : Set N} {J : Set I}
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {IM : ModelWithCorners ℝ (Fin n → ℝ) H}
  [IsManifold IM ∞ M] [IM.Boundaryless]

/-- Embed the specified smooth slice while retaining the original graph control
from its current read and fixing the exact protected parameter set. -/
theorem embedded_slice_read_in_open_middle_window [T2Space M] (hJ : IsClosed J)
    (D : MiddleWindows L G J) (j : M → N) (hj : Continuous j) (τ : I → ℝ)
    (hτ : Continuous τ)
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
    (hread : ∀ t ∈ J, (t,j (h (τ t) s₀)) ∈ D.control.domain) :
    ∃ h' : ℝ → ℝ → M, ContMDiff 𝓘(ℝ,ℝ × ℝ) IM ∞ (uncurry h') ∧
      (∀ θ s, h' (θ+1) s = h' θ s) ∧ (∀ θ s, f (h' θ s) = c) ∧
      (∀ θ s, (θ,s) ∈ P → h' θ s = h θ s) ∧ isEmbeddedSlice IM h' s₀ ∧
      ∀ t ∈ J, (t,j (h' (τ t) s₀)) ∈ D.control.domain := by
  let read : C(I,N) :=
    ⟨fun t => j (h (τ t) s₀), hj.comp
      (hsm.continuous.comp (hτ.prodMk continuous_const))⟩
  obtain ⟨O,hO,hdiag,hctrl⟩ := open_diagonal_for_read hJ D read hread
  let O' := (Prod.map j j) ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (hj.prodMap hj)
  obtain ⟨h',hs,hp,hz,he,hclose,hemb⟩ :=
    exists_embedded_slices hn hf hreg hsm hper hlev hV hVper hP hPper hPV himm hinj
      hO' (fun x => hdiag (j x))
  refine ⟨h',hs,hp,hz,he,hemb s₀ hs₀,?_⟩
  intro t ht
  exact hctrl t ht _ (hclose (τ t) s₀)

end
end Poincare4D.H1.Handle.I3SmoothMiddle
