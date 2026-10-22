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
open Poincare4D.ActualMarkedTubeGerm (contDiffOn_pd contDiffOn_pd_symm pd_symm_apply_apply germLaws normalBlock)
open Poincare4D.ActualRelativeMarkedNormalCorrection (correctionLaws)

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
      have h4 : ContinuousAt (fun y => h (χ y)) x := h3.comp h1
      exact ContinuousAt.comp (f := fun y => h (χ y)) h2 h4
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

/-! ## The time-preserving local flow `φ(t, N, z) = (t, (H⁻¹(N, t • z)).1, z)` -/

section Flow

/-- `(H⁻¹ w).2 = w.2` on the target, from `(H p).2 = p.2` on the source. -/
theorem pd_symm_snd (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞)
    (hH2 : ∀ p ∈ H.source, (H p).2 = p.2) {w : E2 × E2} (hw : w ∈ H.target) : (H.symm w).2 = w.2 := by
  have h := hH2 (H.symm w) (H.map_target hw)
  have hr : H (H.symm w) = w := H.right_inv hw
  rw [hr] at h
  exact h.symm

theorem continuous_flowArg : Continuous (fun q : ℝ × (E2 × E2) => (q.2.1, q.1 • q.2.2)) :=
  (continuous_fst.comp continuous_snd).prodMk (continuous_fst.smul (continuous_snd.comp continuous_snd))

/-- The source of the local flow: the open η-box in the `(N, t • z)` coordinates. -/
def flowSource (η : ℝ) : Set (ℝ × (E2 × E2)) :=
  {q | (q.2.1, q.1 • q.2.2) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η}

/-- The target of the local flow. -/
def flowTarget (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ) :
    Set (ℝ × (E2 × E2)) :=
  {q | (q.2.1, q.1 • q.2.2) ∈ H.source ∧ H (q.2.1, q.1 • q.2.2) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η}

theorem isOpen_flowSource (η : ℝ) : IsOpen (flowSource η) :=
  (isOpen_ball.prod isOpen_ball).preimage continuous_flowArg

theorem isOpen_flowTarget (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ) :
    IsOpen (flowTarget H η) := by
  have h : IsOpen (H.source ∩ H ⁻¹' (ball (0 : E2) η ×ˢ ball (0 : E2) η)) :=
    (contDiffOn_pd H).continuousOn.isOpen_inter_preimage H.open_source (isOpen_ball.prod isOpen_ball)
  exact h.preimage continuous_flowArg

/-- The local flow as a `PartialEquiv`, with its two exact inverse laws. -/
def reparamFlowEquiv (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ)
    (hηH : closedBall (0 : E2) η ×ˢ closedBall (0 : E2) η ⊆ H.target) (hH2 : ∀ p ∈ H.source, (H p).2 = p.2) :
    PartialEquiv (ℝ × (E2 × E2)) (ℝ × (E2 × E2)) where
  toFun q := (q.1, ((H.symm (q.2.1, q.1 • q.2.2)).1, q.2.2))
  invFun q := (q.1, ((H (q.2.1, q.1 • q.2.2)).1, q.2.2))
  source := flowSource η
  target := flowTarget H η
  map_source' := by
    rintro ⟨t, n, z⟩ hq
    obtain ⟨hq1, hq2⟩ : (n, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η := hq
    have hwt : (n, t • z) ∈ H.target := hηH ⟨ball_subset_closedBall hq1, ball_subset_closedBall hq2⟩
    have he : ((H.symm (n, t • z)).1, t • z) = H.symm (n, t • z) := Prod.ext rfl (pd_symm_snd H hH2 hwt).symm
    have hr : H (H.symm (n, t • z)) = (n, t • z) := H.right_inv hwt
    refine ⟨?_, ?_⟩
    · show ((H.symm (n, t • z)).1, t • z) ∈ H.source
      rw [he]; exact H.map_target hwt
    · show H ((H.symm (n, t • z)).1, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η
      rw [he, hr]; exact ⟨hq1, hq2⟩
  map_target' := by
    rintro ⟨t, n, z⟩ ⟨hs, hb⟩
    have he : ((H (n, t • z)).1, t • z) = H (n, t • z) := Prod.ext rfl (hH2 _ hs).symm
    show ((H (n, t • z)).1, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η
    rw [he]; exact hb
  left_inv' := by
    rintro ⟨t, n, z⟩ hq
    obtain ⟨hq1, hq2⟩ : (n, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η := hq
    have hwt : (n, t • z) ∈ H.target := hηH ⟨ball_subset_closedBall hq1, ball_subset_closedBall hq2⟩
    have he : ((H.symm (n, t • z)).1, t • z) = H.symm (n, t • z) := Prod.ext rfl (pd_symm_snd H hH2 hwt).symm
    have hr : H (H.symm (n, t • z)) = (n, t • z) := H.right_inv hwt
    show (t, ((H ((H.symm (n, t • z)).1, t • z)).1, z)) = (t, n, z)
    rw [he, hr]
  right_inv' := by
    rintro ⟨t, n, z⟩ ⟨hs, _⟩
    have he : ((H (n, t • z)).1, t • z) = H (n, t • z) := Prod.ext rfl (hH2 _ hs).symm
    have hl : H.symm (H (n, t • z)) = (n, t • z) := pd_symm_apply_apply H hs
    show (t, ((H.symm ((H (n, t • z)).1, t • z)).1, z)) = (t, n, z)
    rw [he, hl]

theorem contDiffOn_flow_toFun (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ)
    (hηH : closedBall (0 : E2) η ×ˢ closedBall (0 : E2) η ⊆ H.target) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (E2 × E2) => (q.1, ((H.symm (q.2.1, q.1 • q.2.2)).1, q.2.2))) (flowSource η) := by
  have hmaps : MapsTo (fun q : ℝ × (E2 × E2) => (q.2.1, q.1 • q.2.2)) (flowSource η) H.target := by
    intro q hq
    obtain ⟨hq1, hq2⟩ : (q.2.1, q.1 • q.2.2) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η := hq
    exact hηH ⟨ball_subset_closedBall hq1, ball_subset_closedBall hq2⟩
  have hg := (contDiffOn_pd_symm H).comp
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).contDiffOn hmaps
  exact contDiffOn_fst.prodMk ((contDiff_fst.comp_contDiffOn hg).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)

theorem contDiffOn_flow_invFun (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (E2 × E2) => (q.1, ((H (q.2.1, q.1 • q.2.2)).1, q.2.2))) (flowTarget H η) := by
  have hmaps : MapsTo (fun q : ℝ × (E2 × E2) => (q.2.1, q.1 • q.2.2)) (flowTarget H η) H.source :=
    fun q hq => hq.1
  have hg := (contDiffOn_pd H).comp
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).contDiffOn hmaps
  exact contDiffOn_fst.prodMk ((contDiff_fst.comp_contDiffOn hg).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)

/-- **The local flow**, a genuine `PartialDiffeomorph` of `ℝ × (E2 × E2)` on an open source in the η-box. -/
def reparamFlow (H : PartialDiffeomorph 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2 × E2) (E2 × E2) (E2 × E2) ∞) (η : ℝ)
    (hηH : closedBall (0 : E2) η ×ˢ closedBall (0 : E2) η ⊆ H.target) (hH2 : ∀ p ∈ H.source, (H p).2 = p.2) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × (E2 × E2)) 𝓘(ℝ, ℝ × (E2 × E2)) (ℝ × (E2 × E2)) (ℝ × (E2 × E2)) ∞ where
  toPartialEquiv := reparamFlowEquiv H η hηH hH2
  open_source := isOpen_flowSource η
  open_target := isOpen_flowTarget H η
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr (contDiffOn_flow_toFun H η hηH)
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr (contDiffOn_flow_invFun H η)

end Flow

/-! ## The leaf -/

theorem attachingHandleReparamTarget_holds : attachingHandleReparamTarget := by
  intro D R H κ₂ κ₃ η e₂ e₃ hκ₂ hκ₃ hη he₂ he₂η he₃ he₃η hηH hH2 hRt hH0
  -- the local flow and its compact track
  let φ := reparamFlow H η hηH hH2
  have hφ0 : ∀ x : E2 × E2, ‖x.1‖ ≤ η → (φ (0, x)).2 = x := by
    intro x hx
    show ((H.symm (x.1, (0:ℝ) • x.2)).1, x.2) = x
    rw [zero_smul, hH0 x.1 hx]
  have hφ1 : ∀ x : E2 × E2, (φ (1, x)).2 = ((H.symm x).1, x.2) := by
    intro x
    show ((H.symm (x.1, (1:ℝ) • x.2)).1, x.2) = _
    rw [one_smul]
  set K₀ : Set (E2 × E2) := closedBall (0 : E2) e₂ ×ˢ closedBall (0 : E2) e₃ with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have htz : ∀ (t : ℝ) (z : E2), t ∈ Icc (0:ℝ) 1 → ‖t • z‖ ≤ ‖z‖ := by
    intro t z ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hsource : Icc (0:ℝ) 1 ×ˢ K₀ ⊆ φ.source := by
    rintro ⟨t, n, z⟩ ⟨ht, hn, hz⟩
    have hn' := mem_closedBall_zero_iff.mp hn
    have hz' := mem_closedBall_zero_iff.mp hz
    show (n, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith [htz t z ht])⟩
  have himage : φ '' (Icc (0:ℝ) 1 ×ˢ K₀) ⊆ univ ×ˢ (R.target ×ˢ univ) := by
    rintro _ ⟨⟨t, n, z⟩, ⟨ht, hn, hz⟩, rfl⟩
    refine ⟨mem_univ _, ?_, mem_univ _⟩
    show (H.symm (n, t • z)).1 ∈ R.target
    exact hRt n (t • z) (by linarith [mem_closedBall_zero_iff.mp hn])
      (by linarith [htz t z ht, mem_closedBall_zero_iff.mp hz])
  have hfixed : ∀ z ∈ φ.source, z.2 ∈ (univ ×ˢ {(0 : E2)} : Set (E2 × E2)) → (φ z).2 = z.2 := by
    rintro ⟨t, n, z⟩ hq ⟨-, hz0⟩
    have hz0' : z = 0 := hz0
    obtain ⟨hq1, -⟩ : (n, t • z) ∈ ball (0 : E2) η ×ˢ ball (0 : E2) η := hq
    subst hz0'
    show ((H.symm (n, t • (0 : E2))).1, (0 : E2)) = (n, 0)
    rw [smul_zero, hH0 n (le_of_lt (mem_ball_zero_iff.mp hq1))]
  have hreflect : ∀ z ∈ φ.source, (φ z).2 ∈ (univ ×ˢ {(0 : E2)} : Set (E2 × E2)) →
      z.2 ∈ (univ ×ˢ {(0 : E2)} : Set (E2 × E2)) := by
    rintro ⟨t, n, z⟩ _ ⟨-, hz0⟩
    exact ⟨mem_univ _, hz0⟩
  -- the ALREADY COMPILED compact fibre-preserving isotopy theorem
  obtain ⟨V, -, hKV, -, Φ, -, -, -, hΦtrack, hΦA, hΦL, S, hSc, hSO, hSfix⟩ :=
    PartialDiffeomorph.exists_contDiff_compact_isotopy_eqOn_fibers_preserving_linear_map φ
      (fun z _ => rfl) (ContinuousLinearMap.snd ℝ E2 E2) (fun z _ => rfl) hfixed hreflect hK₀c hsource
      (R.open_target.prod isOpen_univ) himage
  have hΦ1 : ∀ x ∈ K₀, Φ 1 x = ((H.symm x).1, x.2) := by
    intro x hx
    have h := hΦtrack 1 ⟨zero_le_one, le_rfl⟩ x (hKV hx)
    rw [hφ0 x (by linarith [mem_closedBall_zero_iff.mp hx.1]), hφ1 x] at h
    exact h
  have hΦ2 : ∀ x, (Φ 1 x).2 = x.2 := fun x => hΦL 1 x
  have hΦz : ∀ n : E2, Φ 1 (n, 0) = (n, 0) := fun n => (hΦA 1).1 ⟨mem_univ _, rfl⟩
  -- the positive normal scaling `z ↦ (e₃/κ₃) z`
  set s := e₃ / κ₃ with hsdef
  have hs0 : 0 < s := div_pos he₃ hκ₃
  let σ : (E2 × E2) ≃ₜ (E2 × E2) :=
    { toFun := fun x => (x.1, s • x.2)
      invFun := fun x => (x.1, s⁻¹ • x.2)
      left_inv := fun x => Prod.ext rfl (inv_smul_smul₀ hs0.ne' x.2)
      right_inv := fun x => Prod.ext rfl (smul_inv_smul₀ hs0.ne' x.2)
      continuous_toFun := continuous_fst.prodMk (continuous_snd.const_smul s)
      continuous_invFun := continuous_fst.prodMk (continuous_snd.const_smul s⁻¹) }
  let ĝ : (E2 × E2) ≃ₜ (E2 × E2) := σ.trans ((Φ 1).toHomeomorph.trans σ.symm)
  have hĝ : ∀ x, ĝ x = ((Φ 1 (x.1, s • x.2)).1, x.2) := by
    intro x
    show ((Φ 1 (x.1, s • x.2)).1, s⁻¹ • (Φ 1 (x.1, s • x.2)).2) = _
    rw [hΦ2, inv_smul_smul₀ hs0.ne']
  have hĝ2 : ∀ x, (ĝ x).2 = x.2 := fun x => by rw [hĝ]
  have hĝs2 : ∀ x, (ĝ.symm x).2 = x.2 := by
    intro x
    have h := hĝ2 (ĝ.symm x)
    rw [ĝ.apply_symm_apply] at h
    exact h.symm
  have hĝz : ∀ n : E2, ĝ (n, 0) = (n, 0) := by
    intro n
    rw [hĝ]
    show ((Φ 1 (n, s • (0 : E2))).1, (0 : E2)) = (n, 0)
    rw [smul_zero, hΦz]
  have hĝbox : ∀ N z : E2, ‖N‖ ≤ e₂ → ‖s • z‖ ≤ e₃ → ĝ (N, z) = ((H.symm (N, s • z)).1, z) := by
    intro N z hN hz
    rw [hĝ]
    show ((Φ 1 (N, s • z)).1, z) = _
    rw [hΦ1 (N, s • z) ⟨mem_closedBall_zero_iff.mpr hN, mem_closedBall_zero_iff.mpr hz⟩]
  set K' := σ.symm '' S with hK'
  have hK'c : IsCompact K' := hSc.image σ.symm.continuous
  have hK'W : K' ⊆ R.target ×ˢ univ := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(hSO hy).1, mem_univ _⟩
  have hĝfix : ∀ x ∉ K', ĝ x = x := by
    intro x hx
    have hσS : σ x ∉ S := fun h => hx ⟨σ x, h, σ.symm_apply_apply x⟩
    show σ.symm (Φ 1 (σ x)) = x
    rw [(hSfix 1).1 hσS]
    exact σ.symm_apply_apply x
  -- the chart `(m, z) ↦ (R m, z)` of `S² × E2`
  have hR0 : (0 : E2) ∈ R.target := by
    have h := hRt 0 0 (by rw [norm_zero]; exact hη.le) (by rw [norm_zero]; exact hη.le)
    rwa [hH0 0 (by rw [norm_zero]; exact hη.le)] at h
  haveI hne : Nonempty D := ⟨R.symm 0⟩
  let incl := D.openPartialHomeomorphSubtypeCoe hne
  have hincl : ∀ x : D, incl.symm (x : CellBoundary 3) = x := fun x => incl.left_inv (mem_univ x)
  have hincl' : ∀ m ∈ incl.symm.source, ((incl.symm m : D) : CellBoundary 3) = m := fun m hm => incl.right_inv hm
  have hinclD : ∀ x : D, (x : CellBoundary 3) ∈ incl.symm.source := by
    intro x
    show (x : CellBoundary 3) ∈ incl.target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]; exact x.2
  have hsrcD : ∀ m ∈ incl.symm.source, m ∈ (D : Set (CellBoundary 3)) := by
    intro m hm
    have h : m ∈ incl.target := hm
    rwa [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target] at h
  set U : Set (CellBoundary 3 × E2) := Prod.fst ⁻¹' (incl.symm.source ∩ incl.symm ⁻¹' R.source) with hUdef
  have hU : IsOpen U :=
    (incl.symm.continuousOn.isOpen_inter_preimage incl.symm.open_source R.open_source).preimage continuous_fst
  let χ : CellBoundary 3 × E2 → E2 × E2 := fun q => (R (incl.symm q.1), q.2)
  let ι : E2 × E2 → CellBoundary 3 × E2 := fun y => (((R.symm y.1 : D) : CellBoundary 3), y.2)
  have hχ : ContinuousOn χ U := by
    have h1 : ContinuousOn (fun q : CellBoundary 3 × E2 => incl.symm q.1) U :=
      incl.symm.continuousOn.comp continuousOn_fst (fun q hq => hq.1)
    have h2 : ContinuousOn (fun q : CellBoundary 3 × E2 => R (incl.symm q.1)) U :=
      R.contMDiffOn_toFun.continuousOn.comp h1 (fun q hq => hq.2)
    exact h2.prodMk continuousOn_snd
  have hι : ContinuousOn ι (R.target ×ˢ univ) := by
    have h1 : ContinuousOn (fun y : E2 × E2 => R.symm y.1) (R.target ×ˢ univ) :=
      R.contMDiffOn_invFun.continuousOn.comp continuousOn_fst (fun y hy => hy.1)
    exact (continuous_subtype_val.comp_continuousOn h1).prodMk continuousOn_snd
  have hχU : MapsTo χ U (R.target ×ˢ univ) := fun q hq => ⟨R.map_source hq.2, mem_univ _⟩
  have hιW : MapsTo ι (R.target ×ˢ univ) U := by
    intro y hy
    refine ⟨hinclD _, ?_⟩
    show incl.symm ((R.symm y.1 : D) : CellBoundary 3) ∈ R.source
    rw [hincl]; exact R.map_target hy.1
  have hιχ : ∀ q ∈ U, ι (χ q) = q := by
    intro q hq
    show (((R.symm (R (incl.symm q.1)) : D) : CellBoundary 3), q.2) = q
    rw [pd_symm_apply_apply R hq.2, hincl' q.1 hq.1.1]
  have hχι : ∀ y ∈ R.target ×ˢ univ, χ (ι y) = y := by
    intro y hy
    show (R (incl.symm ((R.symm y.1 : D) : CellBoundary 3)), y.2) = y
    rw [hincl]
    have hr : R (R.symm y.1) = y.1 := R.right_inv hy.1
    rw [hr]
  obtain ⟨F, hFU, hFsU, hKc, hKU, hFfix⟩ := exists_homeomorph_glue hU (R.open_target.prod isOpen_univ) χ ι
    hχ hι hχU hιW hιχ hχι ĝ hK'c hK'W hĝfix
  -- the laws of `F`
  have hF2 : ∀ q, (F q).2 = q.2 := by
    intro q
    by_cases hq : q ∈ U
    · rw [hFU q hq]; exact hĝ2 (χ q)
    · rw [(hFfix q (fun h => hq (hKU h))).1]
  have hFs2 : ∀ q, (F.symm q).2 = q.2 := by
    intro q
    by_cases hq : q ∈ U
    · rw [hFsU q hq]; exact hĝs2 (χ q)
    · rw [(hFfix q (fun h => hq (hKU h))).2]
  have hF0 : ∀ m, F (m, 0) = (m, 0) := by
    intro m
    by_cases hq : ((m, 0) : CellBoundary 3 × E2) ∈ U
    · rw [hFU _ hq]
      show ι (ĝ (R (incl.symm m), 0)) = (m, 0)
      rw [hĝz]
      exact hιχ (m, 0) hq
    · exact (hFfix _ (fun h => hq (hKU h))).1
  have hFold : ∀ N z : E2, ‖N‖ ≤ κ₂ → ‖z‖ ≤ κ₃ →
      F ((R.symm ((e₂ / κ₂) • N)).val, z) = ((R.symm (H.symm ((e₂ / κ₂) • N, (e₃ / κ₃) • z)).1).val, z) := by
    intro N z hN hz
    have hN' : ‖(e₂ / κ₂) • N‖ ≤ e₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos he₂ hκ₂)]
      calc e₂ / κ₂ * ‖N‖ ≤ e₂ / κ₂ * κ₂ := mul_le_mul_of_nonneg_left hN (div_pos he₂ hκ₂).le
        _ = e₂ := div_mul_cancel₀ _ hκ₂.ne'
    have hz' : ‖s • z‖ ≤ e₃ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hsdef]
      calc e₃ / κ₃ * ‖z‖ ≤ e₃ / κ₃ * κ₃ := mul_le_mul_of_nonneg_left hz (div_pos he₃ hκ₃).le
        _ = e₃ := div_mul_cancel₀ _ hκ₃.ne'
    have hNt : (e₂ / κ₂) • N ∈ R.target := by
      have h := hRt ((e₂ / κ₂) • N) 0 (by linarith) (by rw [norm_zero]; exact hη.le)
      rwa [hH0 _ (by linarith)] at h
    have hW : ((e₂ / κ₂) • N, z) ∈ R.target ×ˢ (univ : Set E2) := ⟨hNt, mem_univ _⟩
    have hq : ι ((e₂ / κ₂) • N, z) ∈ U := hιW hW
    have e1 : F (ι ((e₂ / κ₂) • N, z)) = ι (ĝ (χ (ι ((e₂ / κ₂) • N, z)))) := hFU _ hq
    rw [hχι _ hW, hĝbox _ _ hN' hz'] at e1
    exact e1
  -- the cone extension over the WHOLE standard 3-handle
  obtain ⟨E, hE2, hE1⟩ := exists_cone_extension F hF2 κ₃
  refine ⟨F, E, hF2, hFs2, hF0, ⟨ι '' K', hKc, fun q hq => ?_, fun q hq => hFfix q hq⟩, hFold, hE2, ?_, ?_, ?_⟩
  · obtain ⟨hq1, -⟩ := hKU hq
    exact ⟨hsrcD _ hq1, mem_univ _⟩
  · -- the core is fixed pointwise
    intro x
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [hE1]
    by_cases hx : (x : EuclideanSpace ℝ (Fin 3)) = 0
    · rw [coneMap_of_eq F κ₃ _ hx]; exact hx.symm
    · rw [coneMap_of_ne F κ₃ _ hx]
      have hc : ((closedCellCenter 2 : ClosedCell 2) : E2) = 0 := rfl
      have h0 : F (sphereOf _ hx, κ₃ • ((closedCellCenter 2 : ClosedCell 2) : E2)) = (sphereOf _ hx, 0) := by
        rw [hc, smul_zero, hF0]
      show ‖(x : EuclideanSpace ℝ (Fin 3))‖ • ((F (sphereOf _ hx,
        κ₃ • ((closedCellCenter 2 : ClosedCell 2) : E2))).1 : EuclideanSpace ℝ (Fin 3)) = _
      rw [h0]
      show ‖(x : EuclideanSpace ℝ (Fin 3))‖ • (‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
        (x : EuclideanSpace ℝ (Fin 3))) = _
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  · -- the cocore is fixed pointwise
    intro w
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [hE1, coneMap_of_eq F κ₃ _ rfl]; rfl
  · -- the WHOLE attaching region, including its normal rim
    intro m w
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [hE1]
    have hm : ((cellBoundaryInclusion 3 m : ClosedCell 3) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
      intro h
      have h1 : ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 := m.2
      have h2 : (m : EuclideanSpace ℝ (Fin 3)) = 0 := h
      rw [h2, norm_zero] at h1
      exact zero_ne_one h1
    rw [coneMap_of_ne F κ₃ _ hm]
    have hs : sphereOf _ hm = m := by
      apply Subtype.ext
      show ‖(m : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (m : EuclideanSpace ℝ (Fin 3)) = m
      rw [show ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 from m.2, inv_one, one_smul]
    rw [hs]
    show ‖(m : EuclideanSpace ℝ (Fin 3))‖ • ((F (m, κ₃ • (w : E2))).1 : EuclideanSpace ℝ (Fin 3)) = _
    rw [show ‖(m : EuclideanSpace ℝ (Fin 3))‖ = 1 from m.2, one_smul]
    rfl

/-! ## The mandatory adapter: every local condition from the SAME `germLaws`/`correctionLaws` -/

theorem actualCorrectionHandleReparamTarget_holds : actualCorrectionHandleReparamTarget := by
  intro X _ _ _ _ r₂ r₃ O₂ T₂ Os Ts h0 h03 hσ m₀ κ₂ κ₃ a b R ξ Ψ c Γ a₁ δ ε J P V r₁ ρ η H e₂ e₃ hκ₂ hκ₃
    hgerm hcl he₂ he₂η he₃ he₃η
  obtain ⟨ha₁0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcore, _⟩ := id hgerm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hρ0, hρa, _, hη0, _, _, _, hHlaw, _,
    hηH, hηbd, _, hHinv2⟩ := id hcl
  have hH2 : ∀ p ∈ H.source, (H p).2 = p.2 := by
    intro p hp
    rw [(hHlaw p hp).2.2.2.2]
  have hRt : ∀ N z : E2, ‖N‖ ≤ η → ‖z‖ ≤ η → (H.symm (N, z)).1 ∈ R.target := by
    intro N z hN hz
    have hw : (N, z) ∈ H.target := hηH ⟨mem_closedBall_zero_iff.mpr hN, mem_closedBall_zero_iff.mpr hz⟩
    exact (hHlaw _ (hHinv2 _ hw).1).2.1
  -- the zero-fibre identity from the genuine core law `Γ(n, 0) = (n, 0)`
  have hH0 : ∀ N : E2, ‖N‖ ≤ η → H.symm (N, 0) = (N, 0) := by
    intro N hN
    have hw : (N, (0 : E2)) ∈ H.target :=
      hηH ⟨mem_closedBall_zero_iff.mpr hN, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hη0.le)⟩
    obtain ⟨_, _, hp2, hp1⟩ := hHinv2 _ hw
    obtain ⟨hpρ, _⟩ := hηbd N 0 hN (by rw [norm_zero]; exact hη0.le)
    have hpe : H.symm (N, 0) = ((H.symm (N, 0)).1, 0) := Prod.ext rfl hp2
    have hcore' := hcore (H.symm (N, 0)).1 (hpρ.trans hρa.le)
    rw [hpe, hcore'] at hp1
    rw [hpe, show (H.symm (N, 0)).1 = N from hp1]
  exact attachingHandleReparamTarget_holds _ R H κ₂ κ₃ η e₂ e₃ hκ₂ hκ₃ hη0 he₂ he₂η he₃ he₃η hηH hH2 hRt hH0

end Poincare4D.ActualMarkedAttachingHandleReparam
