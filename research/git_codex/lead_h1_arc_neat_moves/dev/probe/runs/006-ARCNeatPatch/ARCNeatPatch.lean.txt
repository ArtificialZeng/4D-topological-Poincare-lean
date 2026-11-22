import ARCSeedTarget
import ARCTransportMoves
import ARCMoves

noncomputable section
open Set Function Filter Topology
namespace ARC

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace E]

/-- A homeomorphism fixed off K preserves every set containing K. -/
theorem mapsTo_of_fixed_outside (g : E ≃ₜ E) {K T : Set E} (hKT : K ⊆ T)
    (hg : ∀ x, x ∉ K → g x = x) : MapsTo g T T := by
  intro x hx
  by_contra hy
  have h := g.injective (hg (g x) fun hK => hy (hKT hK))
  exact hy (h.symm ▸ hx)

theorem symm_fixed_outside (g : E ≃ₜ E) {K : Set E} (hg : ∀ x, x ∉ K → g x = x) :
    ∀ x, x ∉ K → g.symm x = x := by
  intro x hx
  apply g.injective
  rw [g.apply_symm_apply,hg x hx]

/-- Compactly supported conjugation using one chart. Both coordinate formulas
hold on the full chart and both maps are the identity off its compact support. -/
theorem extend_supported_conjugation (e : OpenPartialHomeomorph M E) (g : E ≃ₜ E)
    {K : Set E} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hg : ∀ x, x ∉ K → g x = x) :
    ∃ H : M ≃ₜ M,
      IsCompact (e.symm '' K) ∧ e.symm '' K ⊆ e.source ∧
      (∀ x ∈ e.source, H x = e.symm (g (e x))) ∧
      (∀ x ∈ e.source, H.symm x = e.symm (g.symm (e x))) ∧
      (∀ x, x ∉ e.symm '' K → H x = x) ∧
      (∀ x, x ∉ e.symm '' K → H.symm x = x) := by
  classical
  let L := e.symm '' K
  have hL : IsCompact L := hK.image_of_continuousOn (e.symm.continuousOn.mono hKt)
  have hLs : L ⊆ e.source := by
    rintro _ ⟨u,hu,rfl⟩
    exact e.map_target (hKt hu)
  have hgi := symm_fixed_outside g hg
  have htarget (v : E ≃ₜ E) (hv : ∀ x, x ∉ K → v x = x) :
      MapsTo v e.target e.target := mapsTo_of_fixed_outside v hKt hv
  let F (v : E ≃ₜ E) (x : M) := if x ∈ e.source then e.symm (v (e x)) else x
  have hconj (v : E ≃ₜ E) (x : M) (hx : x ∈ e.source) :
      F v x = e.symm (v (e x)) := ite_eq_left hx
  have hsrc (v : E ≃ₜ E) (hv : ∀ x, x ∉ K → v x = x) :
      MapsTo (F v) e.source e.source := by
    intro x hx
    rw [hconj v x hx]
    exact e.map_target (htarget v hv (e.map_source hx))
  have hfix (v : E ≃ₜ E) (hv : ∀ x, x ∉ K → v x = x)
      (x : M) (hx : x ∉ L) : F v x = x := by
    by_cases hs : x ∈ e.source
    · have hnot : e x ∉ K := by
        intro hKx
        exact hx ⟨e x,hKx,e.left_inv hs⟩
      rw [hconj v x hs,hv _ hnot,e.left_inv hs]
    · exact ite_eq_right hs
  have hinv (v : E ≃ₜ E) (hv : ∀ x, x ∉ K → v x = x) :
      LeftInverse (F v.symm) (F v) := by
    intro x
    by_cases hx : x ∈ e.source
    · rw [hconj _ _ (hsrc v hv hx),hconj _ _ hx,e.right_inv (htarget v hv (e.map_source hx)),
        v.symm_apply_apply,e.left_inv hx]
    · simp [F,hx]
  have hcont (v : E ≃ₜ E) (hv : ∀ x, x ∉ K → v x = x) : Continuous (F v) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ e.source
    · have hv' : ContinuousAt (v : E → E) (e x) := v.continuous.continuousAt
      have hve : ContinuousAt ((v : E → E) ∘ e) x := hv'.comp (e.continuousAt hx)
      have h : ContinuousAt (fun z => e.symm (v (e z))) x :=
        ContinuousAt.comp (f := (v : E → E) ∘ (e : M → E))
          (e.symm.continuousAt (htarget v hv (e.map_source hx))) hve
      apply h.congr
      filter_upwards [e.open_source.mem_nhds hx] with z hz
      exact (hconj v z hz).symm
    · have hxL : x ∉ L := fun h => hx (hLs h)
      apply continuousAt_id.congr
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with z hz
      exact (hfix v hv z hz).symm
  let H : M ≃ₜ M := {
    toFun := F g
    invFun := F g.symm
    left_inv := hinv g hg
    right_inv := hinv g.symm hgi
    continuous_toFun := hcont g hg
    continuous_invFun := hcont g.symm hgi }
  exact ⟨H,hL,hLs,hconj g,hconj g.symm,hfix g hg,hfix g.symm hgi⟩
end ARC
