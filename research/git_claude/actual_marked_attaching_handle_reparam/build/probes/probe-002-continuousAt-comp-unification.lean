import HandleReparamRawTarget
import Annular
import DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy

/-!
# CL-ACTUAL-MARKED-ATTACHING-HANDLE-REPARAM: proofs

1. **Gluing** (`exists_homeomorph_glue`). A homeomorphism of a model space `G`, fixed off a compact subset of the
   target of a local chart, extends by the identity to a homeomorphism of the whole Hausdorff space. Its support is the
   chart preimage of that compact set.
2. **Cone** (`coneMap`, `exists_cone_extension`). A fibre-preserving homeomorphism `f` of `S² × E2` is extended
   radially over `ClosedCell 3`, jointly in the disk parameter `w`:
   - the centre goes to the centre;
   - `x ≠ 0` goes to `‖x‖ • (f (x/‖x‖, κ • w)).1`;
   - the inverse is the same cone of `f⁻¹`;
   - continuity at the centre comes from `‖cone(x, w)‖ = ‖x‖`. No smoothness at the centre is claimed.
3. **The local flow** (`reparamFlow`). `φ(t, N, z) = (t, (H⁻¹(N, t • z)).1, z)` with inverse
   `φ⁻¹(t, n, z) = (t, (H(n, t • z)).1, z)`. It is a genuine `PartialDiffeomorph` of `ℝ × (E2 × E2)` on an open
   source in the η-box, with NO division by time. `φ(0, ·)` is the identity there because `H⁻¹(N, 0) = (N, 0)`.
4. **The leaf** (`attachingHandleReparamTarget_holds`). DG `exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map`
   is applied with `L = snd`, `A = univ ×ˢ {0}`, `K = B̄(e₂) × B̄(e₃)`, time `[0, 1]` and `O = R.target ×ˢ univ`. This
   gives a global Euclidean `Φ`. `Φ 1` is conjugated by the positive normal scaling `z ↦ (e₃/κ₃) z` and glued through
   the chart `(m, z) ↦ (R m, z)` into `F`; `E` is the cone of `F` at `κ = κ₃`.
5. **The adapter** (`actualCorrectionHandleReparamTarget_holds`). Every local hypothesis is derived from the SAME
   `germLaws`/`correctionLaws`. The zero-fibre identity `H⁻¹(N, 0) = (N, 0)` comes from the genuine core law
   `Γ(n, 0) = (n, 0)` at `‖n‖ ≤ ρ < a₁` and the exact `H` inverse laws.
6. **The SAME-witness original consumer** (`handleReparamRawTarget_holds`). The annular raw proof is run once and the
   adapter is applied to its OWN `R, H, e₂, e₃`. Then:
   - `F`'s injectivity and its old-radius law give the product incidence;
   - `E`'s attaching-region law and the ORIGINAL `Θ₃` inverse coordinates identify it on the WHOLE handle.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff Classical NNReal

namespace Poincare4D.ActualMarkedAttachingHandleReparam
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ActualSmoothMorseNormalProducts (NormalSphereProduct NormalProductModel NormalBall E2 E3)
open Poincare4D.ActualAttachingHandleReparam

/-! ## Gluing a compactly supported model homeomorphism through a local chart -/

section Glue
variable {M G : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace G]

/-- **Extension by the identity** through an explicit local chart `χ : U → W`, `ι = χ⁻¹`. -/
theorem exists_homeomorph_glue {U : Set M} (hU : IsOpen U) {W : Set G} (hW : IsOpen W) (χ : M → G) (ι : G → M)
    (hχ : ContinuousOn χ U) (hι : ContinuousOn ι W) (hχU : MapsTo χ U W) (hιW : MapsTo ι W U)
    (hιχ : ∀ x ∈ U, ι (χ x) = x) (hχι : ∀ y ∈ W, χ (ι y) = y)
    (g : G ≃ₜ G) {K : Set G} (hK : IsCompact K) (hKW : K ⊆ W) (hg : ∀ y ∉ K, g y = y) :
    ∃ F : M ≃ₜ M, (∀ x ∈ U, F x = ι (g (χ x))) ∧ (∀ x ∈ U, F.symm x = ι (g.symm (χ x))) ∧
      IsCompact (ι '' K) ∧ ι '' K ⊆ U ∧ (∀ x, x ∉ ι '' K → F x = x ∧ F.symm x = x) := by
  have hgs : ∀ y ∉ K, g.symm y = y := by
    intro y hy
    have h := g.symm_apply_apply y
    rw [hg y hy] at h
    exact h
  have hgK : ∀ y ∈ K, g y ∈ K := by
    intro y hy
    by_contra h
    have h1 := hg (g y) h
    have h2 : g y = y := g.injective h1
    exact h (by rw [h2]; exact hy)
  have hgsK : ∀ y ∈ K, g.symm y ∈ K := by
    intro y hy
    by_contra h
    have h1 := hgs (g.symm y) h
    have h2 : g.symm y = y := g.symm.injective h1
    exact h (by rw [h2]; exact hy)
  have hgW : ∀ y ∈ W, g y ∈ W := by
    intro y hy
    by_cases h : y ∈ K
    · exact hKW (hgK y h)
    · rw [hg y h]; exact hy
  have hgsW : ∀ y ∈ W, g.symm y ∈ W := by
    intro y hy
    by_cases h : y ∈ K
    · exact hKW (hgsK y h)
    · rw [hgs y h]; exact hy
  have hCc : IsCompact (ι '' K) := hK.image_of_continuousOn (hι.mono hKW)
  have hCU : ι '' K ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact hιW (hKW hy)
  have hCcl : IsClosed (ι '' K) := hCc.isClosed
  -- the two glued maps
  let f : M → M := fun x => if x ∈ U then ι (g (χ x)) else x
  let f' : M → M := fun x => if x ∈ U then ι (g.symm (χ x)) else x
  have hfU : ∀ x ∈ U, f x = ι (g (χ x)) := fun x hx => ite_eq_left hx
  have hf'U : ∀ x ∈ U, f' x = ι (g.symm (χ x)) := fun x hx => ite_eq_left hx
  have hout : ∀ (h : G ≃ₜ G), (∀ y ∉ K, h y = y) →
      ∀ x ∉ ι '' K, (if x ∈ U then ι (h (χ x)) else x) = x := by
    intro h hh x hx
    by_cases hxU : x ∈ U
    · have hxK : χ x ∉ K := fun hk => hx ⟨χ x, hk, hιχ x hxU⟩
      rw [ite_eq_left hxU, hh _ hxK, hιχ x hxU]
    · rw [ite_eq_right hxU]
  have hinv : ∀ (h₁ h₂ : G ≃ₜ G), (∀ y ∈ W, h₁ y ∈ W) → (∀ y, h₂ (h₁ y) = y) → ∀ x,
      (if (if x ∈ U then ι (h₁ (χ x)) else x) ∈ U then
        ι (h₂ (χ (if x ∈ U then ι (h₁ (χ x)) else x))) else (if x ∈ U then ι (h₁ (χ x)) else x)) = x := by
    intro h₁ h₂ hW₁ h21 x
    by_cases hxU : x ∈ U
    · have hy : h₁ (χ x) ∈ W := hW₁ _ (hχU hxU)
      have hyU : ι (h₁ (χ x)) ∈ U := hιW hy
      rw [ite_eq_left hxU, ite_eq_left hyU, hχι _ hy, h21, hιχ x hxU]
    · rw [ite_eq_right hxU, ite_eq_right hxU]
  have hcont : ∀ (h : G ≃ₜ G), (∀ y ∈ W, h y ∈ W) → (∀ y ∉ K, h y = y) →
      Continuous (fun x => if x ∈ U then ι (h (χ x)) else x) := by
    intro h hW' hh
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hxU : x ∈ U
    · have heq : (fun x => ι (h (χ x))) =ᶠ[𝓝 x] (fun x => if x ∈ U then ι (h (χ x)) else x) := by
        filter_upwards [hU.mem_nhds hxU] with y hy
        rw [ite_eq_left hy]
      refine ContinuousAt.congr ?_ heq
      have h1 : ContinuousAt χ x := hχ.continuousAt (hU.mem_nhds hxU)
      have h2 : ContinuousAt ι (h (χ x)) := hι.continuousAt (hW.mem_nhds (hW' _ (hχU hxU)))
      have h3 : ContinuousAt (fun y => h y) (χ x) := h.continuous.continuousAt
      exact h2.comp (h3.comp h1)
    · have hxC : x ∉ ι '' K := fun hc => hxU (hCU hc)
      have heq : (fun x : M => x) =ᶠ[𝓝 x] (fun x => if x ∈ U then ι (h (χ x)) else x) := by
        filter_upwards [hCcl.isOpen_compl.mem_nhds hxC] with y hy
        exact (hout h hh y hy).symm
      exact continuousAt_id.congr heq
  let F : M ≃ₜ M :=
    { toFun := f
      invFun := f'
      left_inv := hinv g g.symm hgW g.symm_apply_apply
      right_inv := hinv g.symm g hgsW g.apply_symm_apply
      continuous_toFun := hcont g hgW hg
      continuous_invFun := hcont g.symm hgsW hgs }
  exact ⟨F, hfU, hf'U, hCc, hCU, fun x hx => ⟨hout g hg x hx, hout g.symm hgs x hx⟩⟩
end Glue

/-! ## The radial cone over the closed 3-cell -/

/-- The sphere point `x / ‖x‖` of a nonzero `x`. -/
def sphereOf (x : EuclideanSpace ℝ (Fin 3)) (hx : x ≠ 0) : CellBoundary 3 :=
  ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx⟩

/-- **The radial cone** of a sphere map at the physical normal parameter `κ • w`. -/
def coneMap (f : CellBoundary 3 × E2 → CellBoundary 3 × E2) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : (p.1 : EuclideanSpace ℝ (Fin 3)) = 0 then 0 else
    ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ • ((f (sphereOf _ h, κ • (p.2 : E2))).1 : EuclideanSpace ℝ (Fin 3))

theorem coneMap_of_eq (f : CellBoundary 3 × E2 → CellBoundary 3 × E2) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2)
    (h : (p.1 : EuclideanSpace ℝ (Fin 3)) = 0) : coneMap f κ p = 0 := dite_eq_left h

theorem coneMap_of_ne (f : CellBoundary 3 × E2 → CellBoundary 3 × E2) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2)
    (h : (p.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    coneMap f κ p = ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ •
      ((f (sphereOf _ h, κ • (p.2 : E2))).1 : EuclideanSpace ℝ (Fin 3)) := dite_eq_right h

theorem coneMap_norm (f : CellBoundary 3 × E2 → CellBoundary 3 × E2) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2) :
    ‖coneMap f κ p‖ = ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ := by
  by_cases h : (p.1 : EuclideanSpace ℝ (Fin 3)) = 0
  · rw [coneMap_of_eq f κ p h, h, norm_zero]
  · rw [coneMap_of_ne f κ p h, norm_smul, norm_norm, (f _).1.2, mul_one]

theorem coneMap_mem (f : CellBoundary 3 × E2 → CellBoundary 3 × E2) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2) :
    ‖coneMap f κ p‖ ≤ 1 := by
  rw [coneMap_norm]; exact p.1.2

theorem continuous_coneMap {f : CellBoundary 3 × E2 → CellBoundary 3 × E2} (hf : Continuous f) (κ : ℝ) :
    Continuous (coneMap f κ) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc1 : Continuous (fun q : ClosedCell 3 × ClosedCell 2 => (q.1 : EuclideanSpace ℝ (Fin 3))) :=
    continuous_subtype_val.comp continuous_fst
  by_cases hp : (p.1 : EuclideanSpace ℝ (Fin 3)) = 0
  · -- at the centre: `‖cone‖ = ‖x‖ → 0`
    rw [ContinuousAt, coneMap_of_eq f κ p hp]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have he : (fun q => ‖coneMap f κ q‖) = fun q : ClosedCell 3 × ClosedCell 2 =>
        ‖(q.1 : EuclideanSpace ℝ (Fin 3))‖ := funext (coneMap_norm f κ)
    rw [he]
    have h := (hc1.norm).tendsto p
    rwa [hp, norm_zero] at h
  · -- away from the centre: the explicit formula
    let Ω : Set (ClosedCell 3 × ClosedCell 2) := {q | (q.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0}
    have hΩ : IsOpen Ω := isOpen_ne_fun hc1 continuous_const
    have hpΩ : p ∈ Ω := hp
    let g' : Ω → EuclideanSpace ℝ (Fin 3) := fun q =>
      ‖(q.val.1 : EuclideanSpace ℝ (Fin 3))‖ • ((f (sphereOf _ q.2, κ • (q.val.2 : E2))).1 : EuclideanSpace ℝ (Fin 3))
    have hn : Continuous (fun q : Ω => ‖(q.val.1 : EuclideanSpace ℝ (Fin 3))‖) :=
      (hc1.comp continuous_subtype_val).norm
    have hs : Continuous (fun q : Ω => sphereOf _ q.2) := by
      apply Continuous.subtype_mk
      exact (hn.inv₀ (fun q => norm_ne_zero_iff.mpr q.2)).smul (hc1.comp continuous_subtype_val)
    have hw : Continuous (fun q : Ω => κ • (q.val.2 : E2)) :=
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).const_smul κ
    have hg' : Continuous g' :=
      hn.smul (continuous_subtype_val.comp (continuous_fst.comp (hf.comp (hs.prodMk hw))))
    have hres : Ω.domRestrict (coneMap f κ) = g' := funext fun q => coneMap_of_ne f κ q.val q.2
    have hon : ContinuousOn (coneMap f κ) Ω := continuousOn_iff_continuous_domRestrict.mpr (by rw [hres]; exact hg')
    exact hon.continuousAt (hΩ.mem_nhds hpΩ)

/-- The cone of `g` undoes the cone of `f` whenever `g ∘ f = id` and `f` preserves the normal parameter. -/
theorem coneMap_left_inv (f g : CellBoundary 3 × E2 → CellBoundary 3 × E2) (hf2 : ∀ q, (f q).2 = q.2)
    (hgf : ∀ q, g (f q) = q) (κ : ℝ) (p : ClosedCell 3 × ClosedCell 2) :
    coneMap g κ (⟨coneMap f κ p, coneMap_mem f κ p⟩, p.2) = (p.1 : EuclideanSpace ℝ (Fin 3)) := by
  by_cases h : (p.1 : EuclideanSpace ℝ (Fin 3)) = 0
  · have h0 : coneMap f κ p = 0 := coneMap_of_eq f κ p h
    rw [coneMap_of_eq g κ _ (by exact h0), h]
  · have hne : coneMap f κ p ≠ 0 := by
      rw [← norm_ne_zero_iff, coneMap_norm]; exact norm_ne_zero_iff.mpr h
    rw [coneMap_of_ne g κ _ hne]
    -- the sphere point of the cone is the image sphere point
    have hsph : sphereOf (coneMap f κ p) hne = (f (sphereOf _ h, κ • (p.2 : E2))).1 := by
      apply Subtype.ext
      show ‖coneMap f κ p‖⁻¹ • coneMap f κ p = _
      rw [coneMap_norm, coneMap_of_ne f κ p h, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]
    have hfp : f (sphereOf _ h, κ • (p.2 : E2)) = ((f (sphereOf _ h, κ • (p.2 : E2))).1, κ • (p.2 : E2)) :=
      Prod.ext rfl (hf2 _)
    show ‖coneMap f κ p‖ • ((g (sphereOf (coneMap f κ p) hne, κ • (p.2 : E2))).1 : EuclideanSpace ℝ (Fin 3)) = _
    rw [hsph, ← hfp, hgf, coneMap_norm]
    show ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ • (‖(p.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
      (p.1 : EuclideanSpace ℝ (Fin 3))) = _
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

/-- **The cone extension** of a fibre-preserving homeomorphism of `S² × E2` over the WHOLE standard 3-handle. -/
theorem exists_cone_extension (f : (CellBoundary 3 × E2) ≃ₜ (CellBoundary 3 × E2)) (hf2 : ∀ q, (f q).2 = q.2)
    (κ : ℝ) :
    ∃ E : StandardHandle 3 2 ≃ₜ StandardHandle 3 2,
      (∀ q, (E q).2 = q.2) ∧ (∀ p, ((E p).1 : EuclideanSpace ℝ (Fin 3)) = coneMap f κ p) := by
  have hf2' : ∀ q, (f.symm q).2 = q.2 := by
    intro q
    have h := hf2 (f.symm q)
    rw [f.apply_symm_apply] at h
    exact h.symm
  let E : StandardHandle 3 2 ≃ₜ StandardHandle 3 2 :=
    { toFun := fun p => (⟨coneMap f κ p, coneMap_mem f κ p⟩, p.2)
      invFun := fun p => (⟨coneMap f.symm κ p, coneMap_mem f.symm κ p⟩, p.2)
      left_inv := fun p => Prod.ext (Subtype.ext (coneMap_left_inv f f.symm hf2 f.symm_apply_apply κ p)) rfl
      right_inv := fun p => Prod.ext (Subtype.ext (coneMap_left_inv f.symm f hf2' f.apply_symm_apply κ p)) rfl
      continuous_toFun := ((continuous_coneMap f.continuous κ).subtype_mk _).prodMk continuous_snd
      continuous_invFun := ((continuous_coneMap f.symm.continuous κ).subtype_mk _).prodMk continuous_snd }
  exact ⟨E, fun q => rfl, fun p => rfl⟩

end Poincare4D.ActualMarkedAttachingHandleReparam
