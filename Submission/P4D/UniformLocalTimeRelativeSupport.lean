import Submission.P4D.Port436
import Submission.P4D.LocalAmbientExtensionInOpen
import Submission.P4D.ParameterFibers

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Relative support for uniform local time extension

The complete proof template is the frozen resume-016 UniformLocalTimeExtension
(source SHA c64d5232d5514c265687182d9035c007d54a691c3129a39a8282f0c450484a0a).
The original file is read-only. This new producer retains its original inputs
and conclusions and exposes its actual near-inclusion compact T inside N₀.
It proves R(q,x)=B(q.1,x) off T from the constructed correction A, rather than
claiming a field that the older exported theorem does not contain.
-/

noncomputable section

open Set Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle

namespace LashofUniformLocalTime

variable {P E : Type*} [TopologicalSpace P] [CompactSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E]

/-- A genuine local time extension, uniform over all of compact `P`, from an
actual ambient extension of the original whole time slice. The optional
normalized-parameter conclusion is identity on the whole time neighborhood,
not only at a vertex. No local extension certificate is an input. -/
theorem exists_uniform_local_time_extension_relative_support
    (h4 : Module.finrank ℝ E = 4)
    (Ω U N₀ : TopologicalSpace.Opens E) (hUΩ : U ≤ Ω) (hN₀U : N₀ ≤ U)
    (f : C((P × unitInterval) × U, E))
    (hinj : ∀ q, Injective (fun x : U => f (q, x)))
    (hland : ∀ q (x : U), f (q, x) ∈ Ω)
    (C : Set E) (hC : IsCompact C) (hCN₀ : C ⊆ N₀) (s : unitInterval)
    (B : P → Ω ≃ₜ Ω)
    (hB : Continuous (fun z : P × Ω => B z.1 z.2))
    (hBi : Continuous (fun z : P × Ω => (B z.1).symm z.2))
    (Kbase : Set Ω) (hKbase : IsCompact Kbase)
    (hBfix : ∀ p (x : Ω), x ∉ Kbase → B p x = x)
    (hBs : ∀ p (x : U), x.val ∈ N₀ →
      (B p ⟨x.val, hUΩ x.property⟩).val = f ((p, s), x)) :
    ∃ V : TopologicalSpace.Opens unitInterval, ∃ hs : s ∈ V,
      ∃ S : Set Ω, IsCompact S ∧
        ∃ T : Set E, IsCompact T ∧ T ⊆ N₀ ∧
        ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧ (N : Set E) ⊆ N₀ ∧
          ∃ R : P × V → Ω ≃ₜ Ω,
            Continuous (fun z : (P × V) × Ω => R z.1 z.2) ∧
            Continuous (fun z : (P × V) × Ω => (R z.1).symm z.2) ∧
            (∀ q (x : Ω), x.val ∉ T → R q x = B q.1 x) ∧
            (∀ p, R (p, ⟨s, hs⟩) = B p) ∧
            (∀ q (x : Ω), x ∉ S → R q x = x ∧ (R q).symm x = x) ∧
            (∀ q (x : U), x.val ∈ N →
              (R q ⟨x.val, hUΩ x.property⟩).val = f ((q.1, q.2.val), x)) ∧
            (∀ p₀, B p₀ = Homeomorph.refl Ω →
              (∀ t (x : U), x.val ∈ N₀ → f ((p₀, t), x) = x.val) →
              ∀ t : V, R (p₀, t) = Homeomorph.refl Ω) := by
  let j : C(N₀, U) :=
    ⟨fun x => ⟨x.val, hN₀U x.property⟩, continuous_subtype_val.subtype_mk _⟩
  let F : C((P × unitInterval) × N₀, Ω) :=
    ⟨fun z => ⟨f (z.1, j z.2), hland z.1 (j z.2)⟩,
      (f.continuous.comp (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _⟩
  let gΩ : C((P × unitInterval) × N₀, Ω) :=
    ⟨fun z => (B z.1.1).symm (F z),
      hBi.comp (continuous_fst.fst.prodMk F.continuous)⟩
  let g : C((P × unitInterval) × N₀, E) :=
    ⟨fun z => (gΩ z).val, continuous_subtype_val.comp gΩ.continuous⟩
  have hgi (q : P × unitInterval) : Injective (fun x : N₀ => g (q, x)) := by
    intro x y he
    have heΩ : gΩ (q, x) = gΩ (q, y) := Subtype.ext he
    have heF : F (q, x) = F (q, y) := (B q.1).symm.injective heΩ
    exact Subtype.ext (congrArg (fun z : U => z.val) (hinj q (congrArg Subtype.val heF)))
  have hgs (p : P) (x : N₀) : g ((p, s), x) = x.val := by
    have he : B p ⟨x.val, hUΩ (hN₀U x.property)⟩ = F ((p, s), x) :=
      Subtype.ext (hBs p (j x) x.property)
    change ((B p).symm (F ((p, s), x))).val = x.val
    rw [← he, (B p).symm_apply_apply]
  let _ : LocallyCompactSpace N₀ := N₀.isOpen.locallyCompactSpace
  let a : C(P × unitInterval, OriginalEmbeddings N₀ (⊥ : TopologicalSpace.Opens E)) :=
    ⟨fun q => ⟨g.curry q, hgi q, fun _ hx => False.elim hx⟩,
      g.curry.continuous.subtype_mk _⟩
  have has (p : P) : a (p, s) = originalInclusion N₀ (⊥ : TopologicalSpace.Opens E) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact hgs p
  obtain ⟨T, hT, hTN₀, hTΩ, Q, hi, G, hGfst, hGbase, hGfix, N, hCN, hNN₀, hagree⟩ :=
    EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension_in_open
      h4 Ω N₀ ⊥ (hN₀U.trans hUΩ) C ∅ hC hCN₀ isClosed_empty (empty_subset _)
  have hstart : (univ : Set P) ×ˢ ({s} : Set unitInterval) ⊆ a ⁻¹' (Q : Set _) := by
    rintro ⟨p, t⟩ ⟨_, ht⟩
    have ht' : t = s := ht
    subst t
    change a (p, s) ∈ Q
    rw [has p]
    exact hi
  obtain ⟨W, Vset, _, hV, hPW, hsV, hprod⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set P)) isCompact_singleton
      (Q.isOpen.preimage a.continuous) hstart
  let V : TopologicalSpace.Opens unitInterval := ⟨Vset, hV⟩
  have hs : s ∈ V := hsV (mem_singleton s)
  have hqa (p : P) (t : V) : a (p, t.val) ∈ Q :=
    hprod ⟨hPW (mem_univ p), t.property⟩
  let b : C(P × V, Q) :=
    ⟨fun q => ⟨a (q.1, q.2.val), hqa q.1 q.2⟩,
      (a.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  let A : P × V → Ω ≃ₜ Ω := fun q => ParameterHomeomorph.fiber G hGfst (b q)
  have hA : Continuous (fun z : (P × V) × Ω => A z.1 z.2) :=
    (ParameterHomeomorph.continuous_fiber G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hAi : Continuous (fun z : (P × V) × Ω => (A z.1).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hAinc (q : P × V)
      (hq : a (q.1, q.2.val) = originalInclusion N₀ (⊥ : TopologicalSpace.Opens E)) :
      A q = Homeomorph.refl Ω := by
    apply ParameterHomeomorph.fiber_eq_refl
    intro x
    have hb : b q = ⟨originalInclusion N₀ (⊥ : TopologicalSpace.Opens E), hi⟩ :=
      Subtype.ext hq
    change (G (b q, x)).2 = x
    rw [hb]
    exact hGbase x
  let R : P × V → Ω ≃ₜ Ω := fun q => (A q).trans (B q.1)
  have hR : Continuous (fun z : (P × V) × Ω => R z.1 z.2) :=
    hB.comp (continuous_fst.fst.prodMk hA)
  have hRi : Continuous (fun z : (P × V) × Ω => (R z.1).symm z.2) :=
    hAi.comp (continuous_fst.prodMk
      (hBi.comp (continuous_fst.fst.prodMk continuous_snd)))
  let S : Set Ω := Kbase ∪ (Subtype.val ⁻¹' T)
  refine ⟨V, hs, S, hKbase.union hTΩ, T, hT, hTN₀,
    N, hCN, hNN₀, R, hR, hRi, ?_, ?_, ?_, ?_, ?_⟩
  · intro q x hx
    have hAx : A q x = x := (hGfix (b q) x (Or.inr hx)).1
    change B q.1 (A q x) = B q.1 x
    rw [hAx]
  · intro p
    apply Homeomorph.ext
    intro x
    change B p (A (p, ⟨s, hs⟩) x) = B p x
    rw [hAinc (p, ⟨s, hs⟩) (has p)]
    rfl
  · intro q x hx
    have hxB : x ∉ Kbase := fun he => hx (Or.inl he)
    have hxT : x.val ∉ T := fun he => hx (Or.inr he)
    have hAx : A q x = x := (hGfix (b q) x (Or.inr hxT)).1
    have hRx : R q x = x := by
      change B q.1 (A q x) = x
      rw [hAx]
      exact hBfix q.1 x hxB
    refine ⟨hRx, ?_⟩
    apply (R q).injective
    rw [(R q).apply_symm_apply, hRx]
  · intro q x hx
    have hAx : A q ⟨x.val, hUΩ x.property⟩ =
        (B q.1).symm ⟨f ((q.1, q.2.val), x), hland _ x⟩ := by
      apply Subtype.ext
      exact hagree (b q) ⟨x.val, hx⟩
    change (B q.1 (A q ⟨x.val, hUΩ x.property⟩)).val = _
    rw [hAx, (B q.1).apply_symm_apply]
  · intro p₀ hBp₀ hfp₀ t
    have hpa : a (p₀, t.val) = originalInclusion N₀ (⊥ : TopologicalSpace.Opens E) := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      change ((B p₀).symm (F ((p₀, t.val), x))).val = x.val
      rw [hBp₀]
      exact hfp₀ t.val (j x) x.property
    apply Homeomorph.ext
    intro x
    change B p₀ (A (p₀, t) x) = x
    rw [hAinc (p₀, t) hpa, hBp₀]
    rfl

end LashofUniformLocalTime
