import Submission.P4D.Port436
import Submission.P4D.RegularFamilyFibers
import Submission.P4D.NearbyRegularImmersion
import Submission.P4D.LocalAmbientExtensionInOpen
import Submission.P4D.ParameterFibers
import Submission.P4D.LashofHandleContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Local source-ambient factorization of an actual regular family

Target-generic adaptation of the accepted source-preserving proof in
`parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean`
(source SHA256 9f5b30025bb371866e84b8ab4d029fb692ede6584cd96e609f97e4e4a54b12d1).
The same nearby inverse branch and ambient extension act in the original source;
the target is any Hausdorff space. The original immersion is not assumed globally injective. The actual nearby
regular factorization gives an injective branch near the original compact
source, and a genuine near-inclusion section extends that branch inside the
same original open source. This is a local parameter result, not Theorem B.
-/

noncomputable section
set_option autoImplicit false

open Set Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle

namespace LashofGenericRegularAmbient

variable {P E Q : Type*} [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace Q] [T2Space Q]

/-- An actual regular family has a compactly supported source-ambient
factorization locally near any original parameter and original compact
source. Neither the original immersion nor its base fiber is assumed to be
globally injective. The common source neighborhood is an actual E-open set.
-/
theorem exists_local_regular_ambient_factorization
    (h4 : Module.finrank ℝ E = 4) (U : TopologicalSpace.Opens E)
    (g : LashofHandleContract.RegularFamily P U Q) (p₀ : P)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ V : TopologicalSpace.Opens P, ∃ hp₀ : p₀ ∈ V,
      ∃ S : Set U, IsCompact S ∧
        ∃ R : V → U ≃ₜ U,
          Continuous (fun z : V × U => R z.1 z.2) ∧
          Continuous (fun z : V × U => (R z.1).symm z.2) ∧
          R ⟨p₀, hp₀⟩ = Homeomorph.refl U ∧
          (∀ p (x : U), x ∉ S → R p x = x ∧ (R p).symm x = x) ∧
          ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
            ∃ hNU : (N : Set E) ⊆ U,
              ∀ (p : V) (x : N),
                g.eval (p₀, R p ⟨x.val, hNU x.property⟩) =
                  g.eval (p.val, ⟨x.val, hNU x.property⟩) := by
  let Cs : Set U := Subtype.val ⁻¹' C
  have hCs : IsCompact Cs :=
    U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hC
      (fun x hx => ⟨⟨x, hCU hx⟩, rfl⟩)
  obtain ⟨V₀, hp₀V₀, L, hCsL, h, h₀, hfactor, hopen⟩ :=
    NearbyImmersionFactorization.exists_nearby_regular_factorization
      (IsLocalHomeomorph.fiber_of_prod g.regular p₀) p₀ hCs g.eval
      g.eval.continuous (fun _ => rfl) g.regular
  let Lphys : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (L : Set U), U.isOpenEmbedding'.isOpenMap _ L.isOpen⟩
  let e : L ≃ₜ Lphys := U.isOpenEmbedding'.isEmbedding.homeomorphImage (L : Set U)
  have hei (y : Lphys) : (e.symm y).val.val = y.val :=
    congrArg (fun z : Lphys => z.val) (e.apply_symm_apply y)
  have hLphysU : (Lphys : Set E) ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  have hCLphys : C ⊆ Lphys := by
    intro x hx
    exact ⟨⟨x, hCU hx⟩, hCsL hx, rfl⟩
  let F : C(V₀ × Lphys, E) :=
    ⟨fun q => (h (q.1, e.symm q.2)).val,
      continuous_subtype_val.comp (h.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hFi (p : V₀) : Injective (fun y : Lphys => F (p, y)) := by
    intro x y hxy
    have hh : h (p, e.symm x) = h (p, e.symm y) := Subtype.ext hxy
    have hp : (p.val, h (p, e.symm x)) = (p.val, h (p, e.symm y)) := Prod.ext rfl hh
    have hpair : (p, e.symm x) = (p, e.symm y) := hopen.injective hp
    exact e.symm.injective (congrArg (fun q : V₀ × L => q.2) hpair)
  have hF₀ (y : Lphys) : F (⟨p₀, hp₀V₀⟩, y) = y.val := by
    change (h (⟨p₀, hp₀V₀⟩, e.symm y)).val = y.val
    rw [h₀]
    exact hei y
  let _ : LocallyCompactSpace Lphys := Lphys.isOpen.locallyCompactSpace
  let a : C(V₀, OriginalEmbeddings Lphys (⊥ : TopologicalSpace.Opens E)) :=
    ⟨fun p => ⟨F.curry p, hFi p, fun _ hx => False.elim hx⟩,
      F.curry.continuous.subtype_mk _⟩
  have ha₀ : a ⟨p₀, hp₀V₀⟩ = originalInclusion Lphys (⊥ : TopologicalSpace.Opens E) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    exact hF₀
  obtain ⟨T, _, _, hSU, Q, hi, G, hGfst, hGbase, hGfix, N, hCN, hNLphys, hagree⟩ :=
    EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension_in_open
      h4 U Lphys ⊥ hLphysU C ∅ hC hCLphys isClosed_empty (empty_subset _)
  let W : TopologicalSpace.Opens V₀ := ⟨a ⁻¹' Q, Q.isOpen.preimage a.continuous⟩
  have hpW : (⟨p₀, hp₀V₀⟩ : V₀) ∈ W := by
    change a ⟨p₀, hp₀V₀⟩ ∈ Q
    rw [ha₀]
    exact hi
  let V : TopologicalSpace.Opens P :=
    ⟨Subtype.val '' (W : Set V₀), V₀.isOpenEmbedding'.isOpenMap _ W.isOpen⟩
  have hp₀ : p₀ ∈ V := ⟨⟨p₀, hp₀V₀⟩, hpW, rfl⟩
  have hVV₀ : (V : Set P) ⊆ V₀ := by
    rintro p ⟨q, _, rfl⟩
    exact q.property
  let c : C(V, V₀) :=
    ⟨fun p => ⟨p.val, hVV₀ p.property⟩, continuous_subtype_val.subtype_mk _⟩
  have hcW (p : V) : c p ∈ W := by
    obtain ⟨q, hq, heq⟩ := p.property
    have heq' : c p = q := Subtype.ext heq.symm
    exact heq' ▸ hq
  let b : C(V, Q) :=
    ⟨fun p => ⟨a (c p), hcW p⟩, (a.continuous.comp c.continuous).subtype_mk _⟩
  let R : V → U ≃ₜ U := fun p => ParameterHomeomorph.fiber G hGfst (b p)
  have hR : Continuous (fun z : V × U => R z.1 z.2) :=
    (ParameterHomeomorph.continuous_fiber G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  have hRi : Continuous (fun z : V × U => (R z.1).symm z.2) :=
    (ParameterHomeomorph.continuous_fiber_symm G hGfst).comp
      ((b.continuous.comp continuous_fst).prodMk continuous_snd)
  let S : Set U := Subtype.val ⁻¹' T
  have hNU : (N : Set E) ⊆ U := hNLphys.trans hLphysU
  refine ⟨V, hp₀, S, hSU, R, hR, hRi, ?_, ?_, N, hCN, hNU, ?_⟩
  · apply ParameterHomeomorph.fiber_eq_refl
    intro x
    have hb₀ : b ⟨p₀, hp₀⟩ =
        ⟨originalInclusion Lphys (⊥ : TopologicalSpace.Opens E), hi⟩ := Subtype.ext ha₀
    change (G (b ⟨p₀, hp₀⟩, x)).2 = x
    rw [hb₀]
    exact hGbase x
  · intro p x hx
    exact hGfix (b p) x (Or.inr hx)
  · intro p x
    let z : U := ⟨x.val, hNU x.property⟩
    let y : Lphys := ⟨x.val, hNLphys x.property⟩
    have hRx : R p z = h (c p, e.symm y) :=
      Subtype.ext (hagree (b p) x)
    have hey : (e.symm y).val = z := Subtype.ext (hei y)
    calc
      g.eval (p₀, R p z) = g.eval (p₀, h (c p, e.symm y)) :=
        congrArg (fun u : U => g.eval (p₀, u)) hRx
      _ = g.eval (p.val, (e.symm y).val) := hfactor (c p, e.symm y)
      _ = g.eval (p.val, z) := congrArg (fun u : U => g.eval (p.val, u)) hey

end LashofGenericRegularAmbient
