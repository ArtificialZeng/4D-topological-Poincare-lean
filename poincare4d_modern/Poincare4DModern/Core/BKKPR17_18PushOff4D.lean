import Poincare4DModern.Core.BKKPR17_18PushOffCore4D

/-!
# BKKPR Chapters 17–18 — Cap Transversality, Arc-Tube Embedding & Symmetric Contraction Push-Off (`BKKPR17_18PushOff4D`)

Completes the BKKPR §15.2.5 / Ch. 17 smooth contraction & push-off engine on top of
`BKKPR17_18SymContractSurface4D`, `BKKPR17_18AmbientTransv4D`, and `BKKPR17_18PushOffCore4D`:
1. **Piecewise Smooth Cap Modification (`SmoothCap4D.replaceOnDisjointBalls`)**:
   Replaces a `SmoothCap4D b` by `Φ i ∘ D` on pairwise disjoint interior balls `ball (c i) (r i) ⊂ OpenD2`
   whenever each `Φ i : SmoothDiffeo4D M` fixes an open collar annulus around `∂(ball (c i) (r i))`,
   avoiding any mutual interference between distinct push-off diffeomorphisms!
2. **Self- & Pairwise-Transverse Normal Bump Perturbation (`exists_transverse_cap_perturbation`)**:
   Perturbs ANY `SmoothCap4D b` inside any open neighborhood of `C.openInt` (fixing an outer collar
   identically!) via `(u, w) ↦ C.disc.extMap (u, w + boxBump2D c r u • v)` and 2D equal-dimension
   Sard's theorem (`volume_image_critical_eq_zero`) so that `C'` has finitely many transverse
   self-double points AND is transverse (with finitely many intersections) to any finite list of
   other `SmoothCap4D`s!
3. **Immersed Cap Arc-Tube Embedding (`exists_cap_arc_tube_emb`)**:
   For ANY `SmoothCap4D b` and smooth embedded arc `γ : [0, 1] → ClosedD2` (`γ([0, 1)) ⊂ OpenD2`,
   `‖γ 1‖ = 1`) on which `C.disc.core` is injective and avoids a closed set `E`, constructs a
   normal thinning `C' := C.thinNormal ρ_thin r_thin` (preserving full 100% scale on the outer
   collar `‖u‖ ≥ (1 + r_thin)/2`!) and a smooth open embedding `(W_tube, C'.disc.extMap, inv_tube)`
   covering `γ([0, 1]) × closedBall 0 1` disjoint from `E`!
4. **Symmetric Contraction with Simultaneous External Cap Push-Off
   (`symmetricContractSurfaceStage_with_pushOff` & `symmetricContractGrope_with_pushOff`)**:
   Contracts any `SmoothModelSurfaceStage4D` / `SmoothModelGrope4D` symmetrically while pushing
   any finite family of external caps `D : Fin m → SmoothCap4D (b_D l)` completely off the
   contracted disc `Set.range C.disc.framing`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Piecewise Local Diffeomorphism Modification on Disjoint Interior Balls -/

section ReplaceOnDisjointBalls

/-- **Piecewise Local Diffeomorphism Modification of a `SmoothCap4D b` (`SmoothCap4D.replaceOnDisjointBalls`)**:
Given `D : SmoothCap4D b`, pairwise disjoint interior balls `ball (c i) (r i) ⊂ OpenD2` (`i : Fin m`),
and global diffeomorphisms `Φ : Fin m → SmoothDiffeo4D M` such that each `Φ i` fixes `D.disc.extMap z`
identically on an outer annulus `r i / 2 < ‖(euc4ToEuc2Prod z).1 - c i‖ < r i + δ` (`‖v‖ < 1 + δ`)
and fixes `K` and `Set.range b.map` away from `D`'s open interior, produces a genuine `SmoothCap4D b`
equal to `Φ i ∘ D` on each `ball (c i) (r i)` and equal to `D` outside `⋃ i, ball (c i) (r i)`! -/
theorem SmoothCap4D.replaceOnDisjointBalls
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b) {m : ℕ}
    (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ i, 0 < r i) (hc_in : ∀ i, ‖c i‖ + r i < 1)
    (hc_disj : Pairwise fun i j => r i + r j < ‖c i - c j‖)
    (Φ : Fin m → SmoothDiffeo4D M)
    {δ : ℝ} (hδ0 : 0 < δ)
    (hΦ_ann : ∀ (i : Fin m) (z : Euc4),
      r i / 2 < ‖(euc4ToEuc2Prod z).1 - c i‖ → ‖(euc4ToEuc2Prod z).1 - c i‖ < r i + δ →
      ‖(euc4ToEuc2Prod z).2‖ < 1 + δ → Φ i (D.disc.extMap z) = D.disc.extMap z)
    (hΦ_K : ∀ (i : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i → Φ i (D.disc.framing p) ∉ K)
    (hΦ_bdy : ∀ (i : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i →
      Φ i (D.disc.framing p) ∉ Set.range b.map) :
    ∃ D' : SmoothCap4D b,
      (∀ (i : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c i‖ < r i →
        D'.disc.framing p = Φ i (D.disc.framing p)) ∧
      (∀ p : StandardHandle, (∀ i : Fin m, r i ≤ ‖(p.1 : Euc2) - c i‖) →
        D'.disc.framing p = D.disc.framing p) ∧
      Set.range D'.disc.framing ⊆
        (D.disc.framing '' {p : StandardHandle | ∀ i : Fin m, r i ≤ ‖(p.1 : Euc2) - c i‖}) ∪
        (⋃ i : Fin m, Φ i '' (D.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2) - c i‖ < r i})) := by
  classical
  let U_ext : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1 + δ}
  have hUext_open : IsOpen U_ext := isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const
  have hUext_sub : handleToEuc4 '' Set.univ ⊆ U_ext := by
    rintro _ ⟨p, -, rfl⟩
    change ‖(p.2 : Euc2)‖ < 1 + δ
    have := mem_closedBall_zero_iff.mp p.2.2; linarith only [this, hδ0]
  have huniq_ball : ∀ (u : Euc2) (i j : Fin m), ‖u - c i‖ < r i → ‖u - c j‖ < r j → i = j := fun u i j hi hj => by
    by_contra hne
    have hsep := hc_disj hne
    have htri : ‖c i - c j‖ ≤ ‖u - c i‖ + ‖u - c j‖ := by
      have h1 : c i - c j = -(u - c i) + (u - c j) := by abel
      rw [h1]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith only [hsep, htri, hi, hj]
  let F_loc : Euc4 → M := fun z =>
    if h : ∃ i : Fin m, ‖(euc4ToEuc2Prod z).1 - c i‖ < r i then Φ h.choose (D.disc.extMap z)
    else D.disc.extMap z
  have hFloc_in : ∀ (i : Fin m) (z : Euc4), ‖(euc4ToEuc2Prod z).1 - c i‖ < r i →
      F_loc z = Φ i (D.disc.extMap z) := fun i z hz => by
    have hex : ∃ j : Fin m, ‖(euc4ToEuc2Prod z).1 - c j‖ < r j := ⟨i, hz⟩
    dsimp only [F_loc]; rw [dif_pos hex]
    have heq := huniq_ball _ hex.choose i hex.choose_spec hz
    rw [heq]
  have hFloc_out : ∀ z : Euc4, (∀ i : Fin m, r i ≤ ‖(euc4ToEuc2Prod z).1 - c i‖) →
      F_loc z = D.disc.extMap z := fun z hz => by
    have hnot : ¬ ∃ i : Fin m, ‖(euc4ToEuc2Prod z).1 - c i‖ < r i := by
      rintro ⟨i, hi⟩; linarith only [hz i, hi]
    dsimp only [F_loc]; rw [dif_neg hnot]
  have hFloc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc U_ext := by
    intro z hzU
    by_cases hex : ∃ i : Fin m, ‖(euc4ToEuc2Prod z).1 - c i‖ < r i
    · rcases hex with ⟨i, hi⟩
      have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - c i‖ < r i} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      have hev : F_loc =ᶠ[𝓝 z] (Φ i ∘ D.disc.extMap) :=
        Filter.eventually_of_mem (hopen.mem_nhds hi) fun w hw => hFloc_in i w hw
      exact ((Φ i).contMDiff_fwd.comp D.disc.contMDiff_extMap).contMDiffAt.congr_of_eventuallyEq hev |>.contMDiffWithinAt
    · push Not at hex
      have hopen : IsOpen (U_ext ∩ {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖}) := by
        refine hUext_open.inter ?_
        have hEq : {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} =
            ⋂ i : Fin m, {w : Euc4 | r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} := by ext w; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hz_mem : z ∈ U_ext ∩ {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} :=
        ⟨hzU, fun i => by linarith only [hex i, hr0 i]⟩
      have hev : F_loc =ᶠ[𝓝 z] D.disc.extMap :=
        Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun w hw => by
          by_cases hwi : ∃ i : Fin m, ‖(euc4ToEuc2Prod w).1 - c i‖ < r i
          · rcases hwi with ⟨i, hi⟩
            rw [hFloc_in i w hi]
            exact hΦ_ann i w (hw.2 i) (by linarith only [hi, hδ0]) hw.1
          · push Not at hwi; exact hFloc_out w hwi
      exact D.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev |>.contMDiffWithinAt
  obtain ⟨F_ext, hFext_cd, hFext_ev, hFext_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hUext_open hUext_sub hFloc_cd
  have hFext_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    have hev1 : F_ext =ᶠ[𝓝 z] F_loc := hFext_ev z ⟨p, trivial, rfl⟩
    by_cases hex : ∃ i : Fin m, ‖(p.1 : Euc2) - c i‖ < r i
    · rcases hex with ⟨i, hi⟩
      have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - c i‖ < r i} :=
        isOpen_lt ((euc4FstCLM.continuous.sub continuous_const).norm) continuous_const
      have hev2 : F_loc =ᶠ[𝓝 z] (Φ i ∘ D.disc.extMap) :=
        Filter.eventually_of_mem (hopen.mem_nhds (by simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi))
          fun w hw => hFloc_in i w hw
      have hev : F_ext =ᶠ[𝓝 z] (Φ i ∘ D.disc.extMap) := hev1.trans hev2
      have hval : F_ext z = Φ i (D.disc.extMap z) := hev.eq_of_nhds
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_ext z) ∘ F_ext) z =
          fderiv ℝ (chartAt Euc4 (Φ i (D.disc.extMap z)) ∘ (Φ i ∘ D.disc.extMap)) z := by
        rw [hval]
        exact (hev.fun_comp (chartAt Euc4 (Φ i (D.disc.extMap z)))).fderiv_eq
      rw [hfd_eq]
      exact (D.mapDiffeo (Φ i)).bij_fderiv p
    · push Not at hex
      have hopen : IsOpen (U_ext ∩ {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖}) := by
        refine hUext_open.inter ?_
        have hEq : {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} =
            ⋂ i : Fin m, {w : Euc4 | r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} := by ext w; simp
        rw [hEq]
        exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)
      have hz_mem : z ∈ U_ext ∩ {w : Euc4 | ∀ i : Fin m, r i / 2 < ‖(euc4ToEuc2Prod w).1 - c i‖} :=
        ⟨hUext_sub ⟨p, trivial, rfl⟩, fun i => by
          have : (euc4ToEuc2Prod z).1 = p.1.1 := by simp [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [this]; linarith only [hex i, hr0 i]⟩
      have hev2 : F_loc =ᶠ[𝓝 z] D.disc.extMap :=
        Filter.eventually_of_mem (hopen.mem_nhds hz_mem) fun w hw => by
          by_cases hwi : ∃ i : Fin m, ‖(euc4ToEuc2Prod w).1 - c i‖ < r i
          · rcases hwi with ⟨i, hi⟩
            rw [hFloc_in i w hi]; exact hΦ_ann i w (hw.2 i) (by linarith only [hi, hδ0]) hw.1
          · push Not at hwi; exact hFloc_out w hwi
      have hev : F_ext =ᶠ[𝓝 z] D.disc.extMap := hev1.trans hev2
      have hval : F_ext z = D.disc.extMap z := hev.eq_of_nhds
      have hfd_eq : fderiv ℝ (chartAt Euc4 (F_ext z) ∘ F_ext) z =
          fderiv ℝ (chartAt Euc4 (D.disc.extMap z) ∘ D.disc.extMap) z := by
        rw [hval]
        exact (hev.fun_comp (chartAt Euc4 (D.disc.extMap z))).fderiv_eq
      rw [hfd_eq]; exact D.bij_fderiv p
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F_ext (handleToEuc4 q)) U := fun p => by
    let z := handleToEuc4 p
    let e := chartAt Euc4 (F_ext z)
    have hcd_e : ContDiffAt ℝ ∞ (e ∘ F_ext) z := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_ext) z :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z hFext_cd.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F_ext) z)
      (LinearMap.ker_eq_bot.mpr (hFext_bij p).1) (LinearMap.range_eq_top.mpr (hFext_bij p).2)
    have hsf : HasStrictFDerivAt (e ∘ F_ext) (L : Euc4 →L[ℝ] Euc4) z := hcd_e.hasStrictFDerivAt (by simp)
    let loc := hsf.toOpenPartialHomeomorph (e ∘ F_ext)
    have hsrc : z ∈ loc.source := hsf.mem_toOpenPartialHomeomorph_source
    refine ⟨handleToEuc4 ⁻¹' loc.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (loc.open_source.mem_nhds hsrc), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    have h1 := congrArg e hEq
    exact isEmbedding_handleToEuc4.injective (loc.injOn hq₁ hq₂ h1)
  have hagrees : ∀ p : attachingRegion, F_ext (handleToEuc4 p.1) = b.map p := fun p => by
    rw [hFext_eq p.1, hFloc_out (handleToEuc4 p.1) fun i => ?_, D.disc.extMap_eq, D.disc.agrees_boundary p]
    have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have htri : ‖(p.1.1 : Euc2)‖ ≤ ‖(p.1.1 : Euc2) - c i‖ + ‖c i‖ := by
      have : (p.1.1 : Euc2) = ((p.1.1 : Euc2) - c i) + c i := by abel
      conv_lhs => rw [this]; exact norm_add_le _ _
    change r i ≤ ‖(p.1.1 : Euc2) - c i‖
    linarith only [h1, htri, hc_in i]
  have hdisjK : Disjoint (Set.range (fun p : StandardHandle => F_ext (handleToEuc4 p))) K := by
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
    rw [hFext_eq p] at hyK
    by_cases hex : ∃ i : Fin m, ‖(p.1 : Euc2) - c i‖ < r i
    · rcases hex with ⟨i, hi⟩
      rw [hFloc_in i (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi),
        D.disc.extMap_eq] at hyK
      exact hΦ_K i p hi hyK
    · push Not at hex
      rw [hFloc_out (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex),
        D.disc.extMap_eq] at hyK
      exact Set.disjoint_left.mp D.disc.disjoint_K ⟨p, rfl⟩ hyK
  have hopen_bdy : Disjoint ((fun p : StandardHandle => F_ext (handleToEuc4 p)) ''
      {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b.map) := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyb
    rw [hFext_eq p] at hyb
    by_cases hex : ∃ i : Fin m, ‖(p.1 : Euc2) - c i‖ < r i
    · rcases hex with ⟨i, hi⟩
      rw [hFloc_in i (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi),
        D.disc.extMap_eq] at hyb
      exact hΦ_bdy i p hi hyb
    · push Not at hex
      rw [hFloc_out (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex),
        D.disc.extMap_eq] at hyb
      exact Set.disjoint_left.mp D.open_disj_bdy ⟨p, hp, rfl⟩ hyb
  let D' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => F_ext (handleToEuc4 p), hFext_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := hagrees
          disjoint_K := hdisjK
          locally_injective := hloc_inj
          extMap := F_ext
          contMDiff_extMap := hFext_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hFext_bij
      open_disj_bdy := hopen_bdy }
  refine ⟨D', fun i p hp => ?_, fun p hp => ?_, ?_⟩
  · change F_ext (handleToEuc4 p) = Φ i (D.disc.framing p)
    rw [hFext_eq p, hFloc_in i (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp),
      D.disc.extMap_eq]
  · change F_ext (handleToEuc4 p) = D.disc.framing p
    rw [hFext_eq p, hFloc_out (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp),
      D.disc.extMap_eq]
  · rintro _ ⟨p, rfl⟩
    change F_ext (handleToEuc4 p) ∈ _
    rw [hFext_eq p]
    by_cases hex : ∃ i : Fin m, ‖(p.1 : Euc2) - c i‖ < r i
    · rcases hex with ⟨i, hi⟩
      right; rw [mem_iUnion]; refine ⟨i, D.disc.framing p, ⟨p, hi, rfl⟩, ?_⟩
      rw [hFloc_in i (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hi),
        D.disc.extMap_eq]
    · push Not at hex
      left; refine ⟨p, hex, ?_⟩
      rw [hFloc_out (handleToEuc4 p) (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hex),
        D.disc.extMap_eq]

end ReplaceOnDisjointBalls

/-! ## Part 2 — Normal-Bump Self- & Pairwise-Transverse Cap Perturbation -/

section CapNormalBumpTransversality

/-- Normal-bundle shear `(u, w) ↦ (u, w + boxBump2D c r u • v)` on `Euc4`. -/
def normalShear4D (c : Euc2) (r : ℝ) (v : Euc2) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2 + boxBump2D c r (euc4ToEuc2Prod z).1 • v)

lemma contDiff_normalShear4D (c : Euc2) (r : ℝ) (v : Euc2) : ContDiff ℝ ∞ (normalShear4D c r v) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
    (euc4SndCLM.contDiff.add (((contDiff_boxBump2D c r).comp euc4FstCLM.contDiff).smul contDiff_const)))

lemma normalShear4D_leftInv (c : Euc2) (r : ℝ) (v : Euc2) (z : Euc4) :
    normalShear4D c r (-v) (normalShear4D c r v z) = z := by
  unfold normalShear4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp [euc2ProdToEuc4_euc4ToEuc2Prod]

lemma normalShear4D_bijective_fderiv (c : Euc2) (r : ℝ) (v : Euc2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (normalShear4D c r v) z) := by
  have hcomp : normalShear4D c r (-v) ∘ normalShear4D c r v = id := funext (normalShear4D_leftInv c r v)
  have hfd : (fderiv ℝ (normalShear4D c r (-v)) (normalShear4D c r v z)).comp
      (fderiv ℝ (normalShear4D c r v) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((contDiff_normalShear4D c r (-v)).differentiable (by simp) _)
      ((contDiff_normalShear4D c r v).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (normalShear4D c r v) z) := fun x y h => by
    have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hfd
    have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
    rw [← hx, h, hy]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Construct a normally-bumped `SmoothCap4D b` from `C` on `ball c r ⊂ OpenD2` for tiny `v : Euc2`,
fixing `C` identically outside `ball c (3 * r / 4)` and staying inside any open neighborhood `V` of
`C.disc.framing '' {p | ‖(p.1 : Euc2) - c‖ ≤ r}`! -/
lemma SmoothCap4D.exists_normalBump_margin
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {c : Euc2} {r : ℝ} (hr0 : 0 < r) (hcr : ‖c‖ + r < 1)
    {V : Set M} (hV_open : IsOpen V)
    (hV_sub : C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2) - c‖ ≤ r} ⊆ V)
    (hV_K : Disjoint V K) (hV_bdy : Disjoint V (Set.range b.map)) :
    ∃ ε_v > 0, ∀ v : Euc2, ‖v‖ < ε_v →
      ∃ C' : SmoothCap4D b,
        (∀ z : Euc4, C'.disc.extMap z = C.disc.extMap (normalShear4D c r v z)) ∧
        (∀ p : StandardHandle, ‖(p.1 : Euc2) - c‖ ≤ r → C'.disc.framing p ∈ V) ∧
        (∀ p : StandardHandle, 3 * r / 4 ≤ ‖(p.1 : Euc2) - c‖ → C'.disc.framing p = C.disc.framing p) := by
  classical
  -- Step 1: Open set `U_bij ⊆ Euc4` containing `handleToEuc4 '' univ` where `fderiv (chartAt ∘ C.extMap)` is bijective!
  have hbij_open : ∃ δ₁ > 0, ∀ (p : StandardHandle) (w : Euc2), ‖w‖ < δ₁ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2.1 + w))) ∘
        C.disc.extMap) (euc2ProdToEuc4 (p.1.1, p.2.1 + w))) := by
    have hopen : ∀ p : StandardHandle, ∃ δ > 0, ∀ z ∈ Metric.ball (handleToEuc4 p) δ,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := fun p => by
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (C.disc.extMap z₀)
      have hU : IsOpen (C.disc.extMap ⁻¹' e.source) := e.open_source.preimage C.disc.contMDiff_extMap.continuous
      have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) (C.disc.extMap ⁻¹' e.source) :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            C.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz)
      have hdet_open : IsOpen ((C.disc.extMap ⁻¹' e.source) ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0}) := by
        have hcont_fd : ContinuousOn (fun z => fderiv ℝ (e ∘ C.disc.extMap) z) (C.disc.extMap ⁻¹' e.source) :=
          hcd.continuousOn_fderiv_of_isOpen hU (by simp)
        have hcont_det : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) (C.disc.extMap ⁻¹' e.source) := by
          have hmat : ContinuousOn (fun z => (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap).det)
              (C.disc.extMap ⁻¹' e.source) := by
            refine ContinuousOn.matrix_det (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_)
            have hev := ((ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ) j)).continuous.comp_continuousOn hcont_fd)
            exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn hev
          refine hmat.congr fun z _ => ?_
          exact (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
        exact hcont_det.isOpen_inter_preimage hU isOpen_ne
      have hz₀_in : z₀ ∈ (C.disc.extMap ⁻¹' e.source) ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0} :=
        ⟨mem_chart_source Euc4 _, (det_ne_zero_iff_bijective _).mpr (C.bij_fderiv p)⟩
      obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hdet_open z₀ hz₀_in
      refine ⟨δ, hδ0, fun z hz => ?_⟩
      have hzin := hδsub hz
      have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z) := (det_ne_zero_iff_bijective _).mp hzin.2
      let ez := chartAt Euc4 (C.disc.extMap z)
      have htrans_cd : ContDiffAt ℝ ∞ (ez ∘ e.symm) (e (C.disc.extMap z)) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ez ∘ e.symm) (e (C.disc.extMap z)) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ez.open_source.mem_nhds (by rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hzin.1)))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ ez.symm) (ez (C.disc.extMap z)) := by
        have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ ez.symm) (ez (C.disc.extMap z)) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [ez.left_inv (mem_chart_source Euc4 _)]; exact hzin.1))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _))))
        exact contMDiffAt_iff_contDiffAt.mp hmd
      have htrans_bij : Function.Bijective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := by
        have hev : (e ∘ ez.symm) ∘ (ez ∘ e.symm) =ᶠ[𝓝 (e (C.disc.extMap z))] id := by
          have hopen' : IsOpen (e.target ∩ e.symm ⁻¹' ez.source) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target ez.open_source
          filter_upwards [hopen'.mem_nhds ⟨e.map_source hzin.1, by
            change e.symm (e (C.disc.extMap z)) ∈ ez.source; rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _⟩] with y hy
          simp only [Function.comp_apply, id_eq]; rw [ez.left_inv hy.2, e.right_inv hy.1]
        have hcomp_id : (fderiv ℝ (e ∘ ez.symm) (ez (C.disc.extMap z))).comp (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) =
            ContinuousLinearMap.id ℝ Euc4 := by
          have h1 : (ez ∘ e.symm) (e (C.disc.extMap z)) = ez (C.disc.extMap z) := by
            simp only [Function.comp_apply, e.left_inv hzin.1]
          have hc := ((htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
            (Filter.EventuallyEq.refl _ _))
          have hfd := (h1 ▸ (htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e (C.disc.extMap z))
            (htrans_cd.differentiableAt (by simp)).hasFDerivAt
          exact (hfd.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
        have hinj : Function.Injective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := fun x y h => by
          have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp_id
          have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp_id
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
          rw [← hx, h, hy]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hev_z : (ez ∘ e.symm) ∘ (e ∘ C.disc.extMap) =ᶠ[𝓝 z] (ez ∘ C.disc.extMap) := by
        filter_upwards [hU.mem_nhds hzin.1] with w hw
        simp only [Function.comp_apply, e.left_inv hw]
      have hfd_z : fderiv ℝ (ez ∘ C.disc.extMap) z =
          (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))).comp (fderiv ℝ (e ∘ C.disc.extMap) z) := by
        have h1 := (htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp z ((hcd.contDiffAt (hU.mem_nhds hzin.1)).differentiableAt (by simp)).hasFDerivAt
        exact (h1.congr_of_eventuallyEq hev_z.symm).fderiv.symm
      rw [hfd_z]; exact htrans_bij.comp hbij_e
    let U_all : Set Euc4 := {z : Euc4 | Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
    have hK_cpt : IsCompact (handleToEuc4 '' (Set.univ : Set StandardHandle)) :=
      isCompact_univ.image isEmbedding_handleToEuc4.continuous
    have hU_sub_int : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ interior U_all := by
      rintro _ ⟨p, -, rfl⟩
      obtain ⟨δ, hδ0, hδsub⟩ := hopen p
      exact mem_interior.mpr ⟨Metric.ball (handleToEuc4 p) δ, hδsub, Metric.isOpen_ball, Metric.mem_ball_self hδ0⟩
    obtain ⟨δ₁, hδ₁0, hδ₁sub⟩ := hK_cpt.exists_thickening_subset_open isOpen_interior hU_sub_int
    refine ⟨δ₁, hδ₁0, fun p w hw => interior_subset (hδ₁sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, ?_⟩))⟩
    rw [dist_eq_norm]
    have hnorm : ‖euc2ProdToEuc4 (p.1.1, p.2.1 + w) - handleToEuc4 p‖ = ‖w‖ := by
      have hsq : ‖euc2ProdToEuc4 (p.1.1, p.2.1 + w) - handleToEuc4 p‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [handleToEuc4, euc2ProdToEuc4]
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (p.1.1, p.2.1 + w) - handleToEuc4 p), norm_nonneg w]
    rwa [hnorm]
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := hbij_open
  -- Step 2: Uniform `δ₂ > 0` keeping `C.disc.extMap (u, w + t • v) ∈ V` for `‖u - c‖ ≤ r, ‖w‖ ≤ 1, ‖v‖ < δ₂`!
  have hK_loc_cpt : IsCompact (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - c‖ ≤ r}) := by
    haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc2) - c‖ ≤ r} :=
      isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const
    exact hcl.isCompact.image isEmbedding_handleToEuc4.continuous
  have hpreV_open : IsOpen (C.disc.extMap ⁻¹' V) := hV_open.preimage C.disc.contMDiff_extMap.continuous
  have hK_sub_preV : handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2) - c‖ ≤ r} ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨p, hp, rfl⟩; change C.disc.extMap (handleToEuc4 p) ∈ V; rw [C.disc.extMap_eq]; exact hV_sub ⟨p, hp, rfl⟩
  obtain ⟨δ₂, hδ₂0, hδ₂sub⟩ := hK_loc_cpt.exists_thickening_subset_open hpreV_open hK_sub_preV
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun v hv => ?_⟩
  have hv1 : ‖v‖ < δ₁ := lt_of_lt_of_le hv (min_le_left _ _)
  have hv2 : ‖v‖ < δ₂ := lt_of_lt_of_le hv (min_le_right _ _)
  let F' : Euc4 → M := C.disc.extMap ∘ normalShear4D c r v
  have hF'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F' :=
    C.disc.contMDiff_extMap.comp (contDiff_normalShear4D c r v).contMDiff
  have hF'_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F' (handleToEuc4 p)) ∘ F') (handleToEuc4 p)) := fun p => by
    let z := handleToEuc4 p
    let z' := normalShear4D c r v z
    have hsh_norm : ‖boxBump2D c r (p.1 : Euc2) • v‖ < δ₁ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds c r _).1]
      exact (mul_le_of_le_one_left (norm_nonneg v) (boxBump2D_bounds c r _).2).trans_lt hv1
    have hz'_eq : z' = euc2ProdToEuc4 (p.1.1, p.2.1 + boxBump2D c r p.1.1 • v) := by
      simp [z', z, normalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hbijC : Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z') ∘ C.disc.extMap) z') := by
      rw [hz'_eq]; exact hδ₁ p _ hsh_norm
    have hC_diff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap z') ∘ C.disc.extMap) z' := by
      let e := chartAt Euc4 (C.disc.extMap z')
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ C.disc.extMap) z' :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z' C.disc.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have hsh_diff : DifferentiableAt ℝ (normalShear4D c r v) z := (contDiff_normalShear4D c r v).differentiable (by simp) z
    have hcomp : (chartAt Euc4 (F' z) ∘ F') = (chartAt Euc4 (C.disc.extMap z') ∘ C.disc.extMap) ∘ normalShear4D c r v := rfl
    rw [hcomp, fderiv_comp z hC_diff hsh_diff]
    exact hbijC.comp (normalShear4D_bijective_fderiv c r v z)
  have hF'_inV : ∀ p : StandardHandle, ‖(p.1 : Euc2) - c‖ ≤ r → F' (handleToEuc4 p) ∈ V := fun p hp => by
    apply hδ₂sub
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖normalShear4D c r v (handleToEuc4 p) - handleToEuc4 p‖ = ‖boxBump2D c r p.1.1 • v‖ := by
      have hsq : ‖normalShear4D c r v (handleToEuc4 p) - handleToEuc4 p‖ ^ 2 = ‖boxBump2D c r p.1.1 • v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [normalShear4D, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      nlinarith only [hsq, norm_nonneg (normalShear4D c r v (handleToEuc4 p) - handleToEuc4 p), norm_nonneg (boxBump2D c r p.1.1 • v)]
    rw [hnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds c r _).1]
    exact (mul_le_of_le_one_left (norm_nonneg v) (boxBump2D_bounds c r _).2).trans_lt hv2
  have hF'_out : ∀ p : StandardHandle, 3 * r / 4 ≤ ‖(p.1 : Euc2) - c‖ → F' (handleToEuc4 p) = C.disc.framing p := fun p hp => by
    have hb0 : boxBump2D c r (p.1 : Euc2) = 0 := boxBump2D_eq_zero_outside hr0 fun hb => by
      have := Metric.mem_ball.mp hb; rw [dist_eq_norm] at this; linarith only [this, hp]
    change C.disc.extMap (normalShear4D c r v (handleToEuc4 p)) = C.disc.framing p
    have hsh_id : normalShear4D c r v (handleToEuc4 p) = handleToEuc4 p := by
      unfold normalShear4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hb0, zero_smul, add_zero]
    rw [hsh_id, C.disc.extMap_eq]
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F' (handleToEuc4 q)) U := fun p => by
    let z := handleToEuc4 p
    let e := chartAt Euc4 (F' z)
    have hcd_e : ContDiffAt ℝ ∞ (e ∘ F') z := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F') z :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z hF'_cd.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp hmd
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F') z)
      (LinearMap.ker_eq_bot.mpr (hF'_bij p).1) (LinearMap.range_eq_top.mpr (hF'_bij p).2)
    have hsf : HasStrictFDerivAt (e ∘ F') (L : Euc4 →L[ℝ] Euc4) z := hcd_e.hasStrictFDerivAt (by simp)
    let loc := hsf.toOpenPartialHomeomorph (e ∘ F')
    refine ⟨handleToEuc4 ⁻¹' loc.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (loc.open_source.mem_nhds hsf.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq =>
        isEmbedding_handleToEuc4.injective (loc.injOn hq₁ hq₂ (congrArg e hEq))⟩
  let C' : SmoothCap4D b :=
    { disc :=
        { framing := ⟨fun p => F' (handleToEuc4 p), hF'_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun p => by
            have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
            have htri : ‖(p.1.1 : Euc2)‖ ≤ ‖(p.1.1 : Euc2) - c‖ + ‖c‖ := by
              have : (p.1.1 : Euc2) = ((p.1.1 : Euc2) - c) + c := by abel
              conv_lhs => rw [this]; exact norm_add_le _ _
            rw [hF'_out p.1 (by linarith only [h1, htri, hcr, hr0]), C.disc.agrees_boundary p]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hyK
            by_cases hp : ‖(p.1 : Euc2) - c‖ ≤ r
            · exact Set.disjoint_left.mp hV_K (hF'_inV p hp) hyK
            · push Not at hp; rw [hF'_out p (by linarith only [hp, hr0])] at hyK
              exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hyK
          locally_injective := hloc_inj
          extMap := F'
          contMDiff_extMap := hF'_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hF'_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hyb
        by_cases hpc : ‖(p.1 : Euc2) - c‖ ≤ r
        · exact Set.disjoint_left.mp hV_bdy (hF'_inV p hpc) hyb
        · push Not at hpc; rw [hF'_out p (by linarith only [hpc, hr0])] at hyb
          exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ hyb }
  exact ⟨C', fun _ => rfl, hF'_inV, hF'_out⟩

/-- **Manifold-Transversality Persistence Under Tiny Normal Shear (`exists_normalShear_preserves_transverse`)**:
If `α : Euc2 → M` and `β : Euc2 → M` are manifold-transverse on compact `KA × KB`, then applying
a tiny normal shear `normalShear4D c r v` to `C.disc.extMap` preserves manifold-transversality on
`KA × KB` (whether `α` and/or `β` is `C.disc.extMap (·, 0)` or an external sheet)! -/
lemma exists_normalShear_preserves_transverse
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (F : Euc4 → M) (hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F)
    (c : Euc2) (r : ℝ)
    {KA UA : Set Euc2} (hKA_cpt : IsCompact KA) (hUA_open : IsOpen UA) (hKA_sub : KA ⊆ UA)
    {KB UB : Set Euc2} (hKB_cpt : IsCompact KB) (hUB_open : IsOpen UB) (hKB_sub : KB ⊆ UB)
    (α β : Euc2 → Euc2 → M)
    (hα_eq : ∀ v u, α v u = F (normalShear4D c r v (euc2ProdToEuc4 (u, 0))))
    (hβ_cases : (∀ v u, β v u = F (normalShear4D c r v (euc2ProdToEuc4 (u, 0)))) ∨
      (∃ β₀ : Euc2 → M, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β₀ UB ∧ ∀ v u, β v u = β₀ u))
    (htr : ∀ x ∈ KA, ∀ y ∈ KB, IsManifoldTransverseAt 4 (α 0) (β 0) x y) :
    ∃ ε > 0, ∀ v : Euc2, ‖v‖ < ε → ∀ x ∈ KA, ∀ y ∈ KB, IsManifoldTransverseAt 4 (α v) (β v) x y := by
  by_contra hno; push Not at hno
  choose v hv x hxK y hyK hnot using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
  have hv_tend : Tendsto v atTop (𝓝 (0 : Euc2)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_zero_right]
    have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have : 1 < ε * (N : ℝ) := (div_lt_iff₀ hε).mp hN
      nlinarith only [this, h1, hε]
    exact lt_trans (hv n) h2
  obtain ⟨⟨a, b⟩, ⟨haK, hbK⟩, φ, hφ_mono, hφ_tend⟩ := (hKA_cpt.prod hKB_cpt).tendsto_subseq fun n => ⟨hxK n, hyK n⟩
  have hx_tend : Tendsto (fun n => x (φ n)) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hφ_tend
  have hy_tend : Tendsto (fun n => y (φ n)) atTop (𝓝 b) := continuous_snd.continuousAt.tendsto.comp hφ_tend
  have hvφ_tend : Tendsto (fun n => v (φ n)) atTop (𝓝 (0 : Euc2)) := hv_tend.comp hφ_mono.tendsto_atTop
  have hα_cont : Continuous (fun p : Euc2 × Euc2 => α p.1 p.2) := by
    have hEq : (fun p : Euc2 × Euc2 => α p.1 p.2) = fun p =>
        F (euc2ProdToEuc4 (p.2, boxBump2D c r p.2 • p.1)) := by
      ext ⟨w, u⟩; rw [hα_eq]; simp [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hEq]
    exact hF_cd.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      (continuous_snd.prodMk (((contDiff_boxBump2D c r).continuous.comp continuous_snd).smul continuous_fst)))
  have hβ_cont : ContinuousOn (fun p : Euc2 × Euc2 => β p.1 p.2) (Set.univ ×ˢ UB) := by
    rcases hβ_cases with hβF | ⟨β₀, hβ₀_cd, hβ₀_eq⟩
    · have hEq : (fun p : Euc2 × Euc2 => β p.1 p.2) = fun p =>
          F (euc2ProdToEuc4 (p.2, boxBump2D c r p.2 • p.1)) := by
        ext ⟨w, u⟩; rw [hβF]; simp [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq]
      exact (hF_cd.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        (continuous_snd.prodMk (((contDiff_boxBump2D c r).continuous.comp continuous_snd).smul continuous_fst)))).continuousOn
    · have hEq : (fun p : Euc2 × Euc2 => β p.1 p.2) = fun p => β₀ p.2 := by ext ⟨w, u⟩; exact hβ₀_eq w u
      rw [hEq]; exact hβ₀_cd.continuousOn.comp continuousOn_snd fun _ hp => hp.2
  have hhit : ∀ n, α (v (φ n)) (x (φ n)) = β (v (φ n)) (y (φ n)) := fun n => by
    have hn := hnot (φ n); unfold IsManifoldTransverseAt at hn; push Not at hn; exact hn.1
  have hab_eq : α 0 a = β 0 b := tendsto_nhds_unique
    (hα_cont.continuousAt.tendsto.comp (hvφ_tend.prodMk_nhds hx_tend))
    ((by simpa [hhit] using (hβ_cont.continuousAt ((isOpen_univ.prod hUB_open).mem_nhds ⟨trivial, hKB_sub hbK⟩)).tendsto.comp
      (hvφ_tend.prodMk_nhds hy_tend)))
  have htr_ab := htr a haK b hbK hab_eq
  let e := chartAt Euc4 (α 0 a)
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α 0 a)
  -- Express `fderiv ℝ (e ∘ α (v (φ n))) (x (φ n))` and `fderiv ℝ (e ∘ β (v (φ n))) (y (φ n))` continuously in `(v, x)`!
  let Φ_α : Euc2 × Euc2 → Euc4 := fun p => e (α p.1 p.2)
  have hΦα_open : IsOpen ((fun p : Euc2 × Euc2 => α p.1 p.2) ⁻¹' e.source) := e.open_source.preimage hα_cont
  have hΦα_cd : ContDiffOn ℝ ∞ Φ_α ((fun p : Euc2 × Euc2 => α p.1 p.2) ⁻¹' e.source) := by
    have hEq : (fun p : Euc2 × Euc2 => α p.1 p.2) = fun p =>
        F (euc2ProdToEuc4 (p.2, boxBump2D c r p.2 • p.1)) := by
      ext ⟨w, u⟩; rw [hα_eq]; simp [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hmd1 : ContMDiff (𝓘(ℝ, Euc2 × Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc2 × Euc2 => α p.1 p.2) := by
      rw [hEq]
      exact hF_cd.comp (euc2ProdToEuc4CLM.contDiff.comp
        (contDiff_snd.prodMk (((contDiff_boxBump2D c r).comp contDiff_snd).smul contDiff_fst))).contMDiff
    exact contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp hmd1.contMDiffOn fun _ hp => hp)
  have hα_fd_tend : Tendsto (fun n => fderiv ℝ (e ∘ α (v (φ n))) (x (φ n))) atTop (𝓝 (fderiv ℝ (e ∘ α 0) a)) := by
    have hcont_fd : ContinuousAt (fun p : Euc2 × Euc2 =>
        (fderiv ℝ Φ_α p).comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)) (0, a) := by
      have h1 := (hΦα_cd.continuousOn_fderiv_of_isOpen hΦα_open (by simp)).continuousAt
        (hΦα_open.mem_nhds (mem_chart_source Euc4 (α 0 a)))
      exact ((ContinuousLinearMap.compL ℝ Euc2 (Euc2 × Euc2) Euc4).flip (ContinuousLinearMap.inr ℝ Euc2 Euc2)).continuous.continuousAt.comp h1
    have htend := hcont_fd.tendsto.comp (hvφ_tend.prodMk_nhds hx_tend)
    have h0_eq : (fderiv ℝ Φ_α (0, a)).comp (ContinuousLinearMap.inr ℝ Euc2 Euc2) = fderiv ℝ (e ∘ α 0) a := by
      have hdiff := (hΦα_cd.contDiffAt (hΦα_open.mem_nhds (mem_chart_source Euc4 (α 0 a)))).differentiableAt (by simp)
      have hinr : HasFDerivAt (fun u : Euc2 => ((0 : Euc2), u)) (ContinuousLinearMap.inr ℝ Euc2 Euc2) a :=
        (hasFDerivAt_const (0 : Euc2) a).prodMk (hasFDerivAt_id a)
      exact (hdiff.hasFDerivAt.comp a hinr).fderiv.symm
    rw [h0_eq] at htend
    refine htend.congr' ?_
    have hev_mem : ∀ᶠ n in atTop, (v (φ n), x (φ n)) ∈ (fun p : Euc2 × Euc2 => α p.1 p.2) ⁻¹' e.source :=
      (hvφ_tend.prodMk_nhds hx_tend).eventually (hΦα_open.mem_nhds (mem_chart_source Euc4 (α 0 a)))
    filter_upwards [hev_mem] with n hn
    have hdiff := (hΦα_cd.contDiffAt (hΦα_open.mem_nhds hn)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun u : Euc2 => (v (φ n), u)) (ContinuousLinearMap.inr ℝ Euc2 Euc2) (x (φ n)) :=
      (hasFDerivAt_const (v (φ n)) (x (φ n))).prodMk (hasFDerivAt_id (x (φ n)))
    exact (hdiff.hasFDerivAt.comp (x (φ n)) hinr).fderiv.symm
  have hβ_fd_tend : Tendsto (fun n => fderiv ℝ (e ∘ β (v (φ n))) (y (φ n))) atTop (𝓝 (fderiv ℝ (e ∘ β 0) b)) := by
    rcases hβ_cases with hβF | ⟨β₀, hβ₀_cd, hβ₀_eq⟩
    · have hβ_eq_α : ∀ w u, β w u = α w u := fun w u => (hβF w u).trans (hα_eq w u).symm
      have hcont_fd : ContinuousAt (fun p : Euc2 × Euc2 =>
          (fderiv ℝ Φ_α p).comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)) (0, b) := by
        have hb_src : α 0 b ∈ e.source := by rw [← hβ_eq_α 0 b, ← hab_eq]; exact mem_chart_source Euc4 (α 0 a)
        have h1 := (hΦα_cd.continuousOn_fderiv_of_isOpen hΦα_open (by simp)).continuousAt (hΦα_open.mem_nhds hb_src)
        exact ((ContinuousLinearMap.compL ℝ Euc2 (Euc2 × Euc2) Euc4).flip (ContinuousLinearMap.inr ℝ Euc2 Euc2)).continuous.continuousAt.comp h1
      have htend := hcont_fd.tendsto.comp (hvφ_tend.prodMk_nhds hy_tend)
      have hb_src : α 0 b ∈ e.source := by rw [← hβ_eq_α 0 b, ← hab_eq]; exact mem_chart_source Euc4 (α 0 a)
      have h0_eq : (fderiv ℝ Φ_α (0, b)).comp (ContinuousLinearMap.inr ℝ Euc2 Euc2) = fderiv ℝ (e ∘ β 0) b := by
        have hdiff := (hΦα_cd.contDiffAt (hΦα_open.mem_nhds hb_src)).differentiableAt (by simp)
        have hinr : HasFDerivAt (fun u : Euc2 => ((0 : Euc2), u)) (ContinuousLinearMap.inr ℝ Euc2 Euc2) b :=
          (hasFDerivAt_const (0 : Euc2) b).prodMk (hasFDerivAt_id b)
        have hfun : Φ_α ∘ (fun u : Euc2 => ((0 : Euc2), u)) = e ∘ β 0 := by ext u; simp [Φ_α, hβ_eq_α]
        have hfd := hdiff.hasFDerivAt.comp b hinr; rw [hfun] at hfd; exact hfd.fderiv.symm
      rw [h0_eq] at htend
      refine htend.congr' ?_
      filter_upwards [(hvφ_tend.prodMk_nhds hy_tend).eventually (hΦα_open.mem_nhds hb_src)] with n hn
      have hdiff := (hΦα_cd.contDiffAt (hΦα_open.mem_nhds hn)).differentiableAt (by simp)
      have hinr : HasFDerivAt (fun u : Euc2 => (v (φ n), u)) (ContinuousLinearMap.inr ℝ Euc2 Euc2) (y (φ n)) :=
        (hasFDerivAt_const (v (φ n)) (y (φ n))).prodMk (hasFDerivAt_id (y (φ n)))
      have hfun : Φ_α ∘ (fun u : Euc2 => (v (φ n), u)) = e ∘ β (v (φ n)) := by ext u; simp [Φ_α, hβ_eq_α]
      have hfd := hdiff.hasFDerivAt.comp (y (φ n)) hinr; rw [hfun] at hfd; exact hfd.fderiv.symm
    · have hU_β : IsOpen (UB ∩ β₀ ⁻¹' e.source) := hβ₀_cd.continuousOn.isOpen_inter_preimage hUB_open e.open_source
      have hb_in : b ∈ UB ∩ β₀ ⁻¹' e.source := ⟨hKB_sub hbK, by
        change β₀ b ∈ e.source; rw [← hβ₀_eq 0 b, ← hab_eq]; exact mem_chart_source Euc4 (α 0 a)⟩
      have hcd : ContDiffOn ℝ ∞ (e ∘ β₀) (UB ∩ β₀ ⁻¹' e.source) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_max).comp
          (hβ₀_cd.mono inter_subset_left) inter_subset_right)
      have hcont := (hcd.continuousOn_fderiv_of_isOpen hU_β (by simp)).continuousAt (hU_β.mem_nhds hb_in)
      have hfun : ∀ w, e ∘ β w = e ∘ β₀ := fun w => by ext u; simp [hβ₀_eq]
      simpa [hfun] using hcont.tendsto.comp hy_tend
  -- Determinant of `[fderiv (e ∘ α), fderiv (e ∘ β)]` is nonzero at `(0, a, b)`, hence nonzero eventually!
  let comb : (Euc2 →L[ℝ] Euc4) × (Euc2 →L[ℝ] Euc4) → (Euc4 →L[ℝ] Euc4) := fun P =>
    P.1.comp euc4FstCLM + P.2.comp euc4SndCLM
  have hcomb_det_ne : LinearMap.det (comb (fderiv ℝ (e ∘ α 0) a, fderiv ℝ (e ∘ β 0) b)).toLinearMap ≠ 0 := by
    rw [det_ne_zero_iff_range_eq_top]
    have hrng : LinearMap.range (comb (fderiv ℝ (e ∘ α 0) a, fderiv ℝ (e ∘ β 0) b)).toLinearMap =
        LinearMap.range (fderiv ℝ (e ∘ α 0) a).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ β 0) b).toLinearMap := by
      ext w; simp only [LinearMap.mem_range, Submodule.mem_sup, ContinuousLinearMap.coe_coe, comb,
        ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
      constructor
      · rintro ⟨z, rfl⟩; exact ⟨_, ⟨euc4FstCLM z, rfl⟩, _, ⟨euc4SndCLM z, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩
        exact ⟨euc2ProdToEuc4 (u₁, u₂), by simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    rw [hrng]; exact htr_ab
  have hcomb_cont : Continuous (fun P : (Euc2 →L[ℝ] Euc4) × (Euc2 →L[ℝ] Euc4) =>
      LinearMap.det (comb P).toLinearMap) := by
    have hmat : Continuous (fun P : (Euc2 →L[ℝ] Euc4) × (Euc2 →L[ℝ] Euc4) =>
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (comb P).toLinearMap).det) := by
      refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
      have h1 : Continuous (fun P : (Euc2 →L[ℝ] Euc4) × (Euc2 →L[ℝ] Euc4) =>
          (P.1 (euc4FstCLM ((EuclideanSpace.basisFun (Fin 4) ℝ) j)) +
           P.2 (euc4SndCLM ((EuclideanSpace.basisFun (Fin 4) ℝ) j))) i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((((ContinuousLinearMap.apply ℝ Euc4 _).continuous.comp continuous_fst).add
            ((ContinuousLinearMap.apply ℝ Euc4 _).continuous.comp continuous_snd)))
      exact h1
    exact hmat.congr fun P => (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
  have hdet_ev : ∀ᶠ n in atTop,
      LinearMap.det (comb (fderiv ℝ (e ∘ α (v (φ n))) (x (φ n)), fderiv ℝ (e ∘ β (v (φ n))) (y (φ n)))).toLinearMap ≠ 0 :=
    (hcomb_cont.continuousAt.tendsto.comp (hα_fd_tend.prodMk_nhds hβ_fd_tend)).eventually (isOpen_ne.mem_nhds hcomb_det_ne)
  have hsrc_ev : ∀ᶠ n in atTop, α (v (φ n)) (x (φ n)) ∈ e.source :=
    (hα_cont.continuousAt.tendsto.comp (hvφ_tend.prodMk_nhds hx_tend)).eventually
      (e.open_source.mem_nhds (mem_chart_source Euc4 (α 0 a)))
  obtain ⟨n, hdet_n, hsrc_n⟩ := (hdet_ev.and hsrc_ev).exists
  apply hnot (φ n)
  -- Convert transversality in chart `e` to `IsManifoldTransverseAt 4` (which uses `chartAt Euc4 (α (v (φ n)) (x (φ n)))`)!
  have hαn_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (α (v (φ n))) UA := by
    have hEq : α (v (φ n)) = fun u => F (normalShear4D c r (v (φ n)) (euc2ProdToEuc4 (u, 0))) := funext (hα_eq _)
    rw [hEq]
    exact (hF_cd.comp ((contDiff_normalShear4D c r (v (φ n))).comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff).contMDiffOn
  have hβn_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (β (v (φ n))) UB := by
    rcases hβ_cases with hβF | ⟨β₀, hβ₀_cd, hβ₀_eq⟩
    · have hEq : β (v (φ n)) = fun u => F (normalShear4D c r (v (φ n)) (euc2ProdToEuc4 (u, 0))) := funext (hβF _)
      rw [hEq]
      exact (hF_cd.comp ((contDiff_normalShear4D c r (v (φ n))).comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff).contMDiffOn
    · have hEq : β (v (φ n)) = β₀ := funext (hβ₀_eq _); rw [hEq]; exact hβ₀_cd
  rw [isManifoldTransverseAt_iff_chart hUA_open (hKA_sub (hxK (φ n))) hαn_cd
    hUB_open (hKB_sub (hyK (φ n))) hβn_cd he_max hsrc_n]
  intro _
  have htop := (det_ne_zero_iff_range_eq_top _).mp hdet_n
  have hrng : LinearMap.range (comb (fderiv ℝ (e ∘ α (v (φ n))) (x (φ n)),
      fderiv ℝ (e ∘ β (v (φ n))) (y (φ n)))).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ α (v (φ n))) (x (φ n))).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ β (v (φ n))) (y (φ n))).toLinearMap := by
    ext w; simp only [LinearMap.mem_range, Submodule.mem_sup, ContinuousLinearMap.coe_coe, comb,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, ⟨euc4FstCLM z, rfl⟩, _, ⟨euc4SndCLM z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, rfl⟩
      exact ⟨euc2ProdToEuc4 (u₁, u₂), by simp [euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
  rwa [← hrng]

/-- **Self- and Pairwise-Transverse Normal-Bump Perturbation of ANY `SmoothCap4D b` (`exists_transverse_cap_perturbation`)**:
Given ANY `C : SmoothCap4D b`, ANY finite family of external smooth 2D sheets `E : Fin L → Euc2 → M`
(smooth on open `UE l ⊇ KE l` compact, disjoint from `Set.range b.map`), and ANY open neighborhood
`V_cap` of `C.openInt` disjoint from `K ∪ Set.range b.map`, perturbs `C` inside `V_cap` (fixing
an outer collar `r_col ≤ ‖u‖ ≤ 1` identically!) into a genuine `C' : SmoothCap4D b` such that:
1. `C'` has only **FINITELY MANY** self-double points (all transverse in `OpenD2`),
2. `C'` is **MANIFOLD-TRANSVERSE** to every `E l` on `ClosedD2 × KE l` (hence finitely many intersections!),
3. `C'.disc.framing p = C.disc.framing p` for all `r_col ≤ ‖(p.1 : Euc2)‖`, and
4. `C'.openInt ⊆ V_cap`! -/
theorem exists_transverse_cap_perturbation
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b)
    {L : ℕ} {E : Fin L → Euc2 → M} {KE UE : Fin L → Set Euc2}
    (hKE_cpt : ∀ l, IsCompact (KE l)) (hUE_open : ∀ l, IsOpen (UE l)) (hKE_sub : ∀ l, KE l ⊆ UE l)
    (hE_cd : ∀ l, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (E l) (UE l))
    (hE_disj_bdy : ∀ l, Disjoint (E l '' KE l) (Set.range b.map))
    (V_cap : Set M) (hV_open : IsOpen V_cap)
    (hV_sub : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_cap)
    (hV_K : Disjoint V_cap K) (hV_bdy : Disjoint V_cap (Set.range b.map)) :
    ∃ (C' : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_cap ∧
      (∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) x y) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      (∀ l : Fin L, ∀ x ∈ ClosedD2, ∀ y ∈ KE l,
        IsManifoldTransverseAt 4 (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) (E l) x y) ∧
      (∀ l : Fin L, {p : ClosedD2 × Euc2 | p.2 ∈ KE l ∧ C'.disc.core p.1 = E l p.2}.Finite) := by
  classical
  -- Step 1: Find an outer collar `{1 - δ_bdy ≤ ‖u‖ ≤ 1}` on which `C.disc.extMap (·, 0)` is injective,
  -- disjoint from `C.disc.core '' closedBall 0 (1 - 2 * δ_bdy)` AND disjoint from all `E l '' KE l`!
  have hKbdy_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    haveI : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} =
        (fun p : BoundaryS1 × ClosedD2 => euc2ProdToEuc4 (p.1.1, p.2.1)) '' Set.univ := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(⟨_, mem_sphere_zero_iff_norm.mpr h1⟩, ⟨_, mem_closedBall_zero_iff.mpr h2⟩), trivial,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨⟨u, v⟩, -, rfl⟩
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_sphere_zero_iff_norm.mp u.2, mem_closedBall_zero_iff.mp v.2⟩
    rw [hEq]
    exact isCompact_univ.image (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
  have hKbdy_inj : Set.InjOn C.disc.extMap {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    rintro z₁ ⟨h1a, h1b⟩ z₂ ⟨h2a, h2b⟩ hEq
    let p₁ : attachingRegion := ⟨(⟨_, mem_closedBall_zero_iff.mpr h1a.le⟩, ⟨_, mem_closedBall_zero_iff.mpr h1b⟩), mem_sphere_zero_iff_norm.mpr h1a⟩
    let p₂ : attachingRegion := ⟨(⟨_, mem_closedBall_zero_iff.mpr h2a.le⟩, ⟨_, mem_closedBall_zero_iff.mpr h2b⟩), mem_sphere_zero_iff_norm.mpr h2a⟩
    have hz1 : handleToEuc4 p₁.1 = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
    have hz2 : handleToEuc4 p₂.1 = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
    rw [← hz1, ← hz2, C.disc.extMap_eq, C.disc.extMap_eq, C.disc.agrees_boundary, C.disc.agrees_boundary] at hEq
    have hp := b.isEmbedding.injective hEq
    rw [← hz1, ← hz2, hp]
  have hUbij : ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 '' Set.univ ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    -- Reuse the open interior of bijective points around `handleToEuc4 '' univ`:
    let U_all : Set Euc4 := {z : Euc4 | Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
    refine ⟨interior U_all, isOpen_interior, ?_, fun _ hz => interior_subset hz⟩
    rintro _ ⟨p, -, rfl⟩
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (C.disc.extMap z₀)
    have hU : IsOpen (C.disc.extMap ⁻¹' e.source) := e.open_source.preimage C.disc.contMDiff_extMap.continuous
    have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) (C.disc.extMap ⁻¹' e.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          C.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz)
    have hdet_open : IsOpen ((C.disc.extMap ⁻¹' e.source) ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0}) := by
      have hcont_fd := hcd.continuousOn_fderiv_of_isOpen hU (by simp)
      have hcont_det : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) (C.disc.extMap ⁻¹' e.source) := by
        refine (ContinuousOn.matrix_det (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
            ((ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ) j)).continuous.comp_continuousOn hcont_fd))).congr
          fun z _ => (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
      exact hcont_det.isOpen_inter_preimage hU isOpen_ne
    refine mem_interior.mpr ⟨_, fun z hzin => ?_, hdet_open, ⟨mem_chart_source Euc4 _, (det_ne_zero_iff_bijective _).mpr (C.bij_fderiv p)⟩⟩
    have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z) := (det_ne_zero_iff_bijective _).mp hzin.2
    let ez := chartAt Euc4 (C.disc.extMap z)
    have htrans_cd : ContDiffAt ℝ ∞ (ez ∘ e.symm) (e (C.disc.extMap z)) :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ez.open_source.mem_nhds (by rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hzin.1))))
    have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ ez.symm) (ez (C.disc.extMap z)) :=
      contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (by rw [ez.left_inv (mem_chart_source Euc4 _)]; exact hzin.1))).comp _
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _)))))
    have htrans_bij : Function.Bijective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := by
      have hev : (e ∘ ez.symm) ∘ (ez ∘ e.symm) =ᶠ[𝓝 (e (C.disc.extMap z))] id := by
        have hopen' := e.continuousOn_symm.isOpen_inter_preimage e.open_target ez.open_source
        filter_upwards [hopen'.mem_nhds ⟨e.map_source hzin.1, by change e.symm (e (C.disc.extMap z)) ∈ ez.source; rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _⟩] with y hy
        simp only [Function.comp_apply, id_eq]; rw [ez.left_inv hy.2, e.right_inv hy.1]
      have h1 : (ez ∘ e.symm) (e (C.disc.extMap z)) = ez (C.disc.extMap z) := by simp only [Function.comp_apply, e.left_inv hzin.1]
      have hcomp_id : (fderiv ℝ (e ∘ ez.symm) (ez (C.disc.extMap z))).comp (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) =
          ContinuousLinearMap.id ℝ Euc4 :=
        (((h1 ▸ (htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e (C.disc.extMap z))
          (htrans_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
      have hinj : Function.Injective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := fun x y h => by
        have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp_id
        have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp_id
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
        rw [← hx, h, hy]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hev_z : (ez ∘ e.symm) ∘ (e ∘ C.disc.extMap) =ᶠ[𝓝 z] (ez ∘ C.disc.extMap) := by
      filter_upwards [hU.mem_nhds hzin.1] with w hw; simp only [Function.comp_apply, e.left_inv hw]
    have hfd_z : fderiv ℝ (ez ∘ C.disc.extMap) z =
        (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))).comp (fderiv ℝ (e ∘ C.disc.extMap) z) :=
      (((htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp z
        ((hcd.contDiffAt (hU.mem_nhds hzin.1)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_z.symm).fderiv.symm
    rw [hfd_z]; exact htrans_bij.comp hbij_e
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := hUbij
  obtain ⟨W_bdy, _, hWbdy_open, hKbdy_W, -, hWbdy_inj, -, -, -, -⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open hKbdy_cpt
      (fun z ⟨h1, h2⟩ => hUbij_sub ⟨(⟨_, mem_closedBall_zero_iff.mpr h1.le⟩, ⟨_, mem_closedBall_zero_iff.mpr h2⟩), trivial,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩)
      C.disc.contMDiff_extMap.contMDiffOn hUbij hKbdy_inj
  -- Also avoid `⋃ l, E l '' KE l` on `S¹`!
  have hE_closed : IsClosed (⋃ l : Fin L, E l '' KE l) :=
    isClosed_iUnion_of_finite fun l => ((hKE_cpt l).image_of_continuousOn ((hE_cd l).continuousOn.mono (hKE_sub l))).isClosed
  have hWbdy_E_open : IsOpen (W_bdy ∩ C.disc.extMap ⁻¹' (⋃ l : Fin L, E l '' KE l)ᶜ) :=
    hWbdy_open.inter (hE_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous)
  have hKbdy_E : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
      W_bdy ∩ C.disc.extMap ⁻¹' (⋃ l : Fin L, E l '' KE l)ᶜ := fun z hz => by
    refine ⟨hKbdy_W hz, ?_⟩
    intro hmem; rcases mem_iUnion.mp hmem with ⟨l, hl⟩
    let p : attachingRegion := ⟨(⟨_, mem_closedBall_zero_iff.mpr hz.1.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hbp : C.disc.extMap z = b.map p := by rw [← hpz, C.disc.extMap_eq, C.disc.agrees_boundary p]
    exact Set.disjoint_left.mp (hE_disj_bdy l) hl (hbp ▸ ⟨p, rfl⟩)
  obtain ⟨δ_bdy0, hδbdy0_pos, hδbdy0_sub⟩ := hKbdy_cpt.exists_thickening_subset_open hWbdy_E_open hKbdy_E
  let δ_bdy : ℝ := min (δ_bdy0 / 4) (1 / 8)
  have hδbdy_pos : 0 < δ_bdy := lt_min (by positivity) (by norm_num)
  have hδbdy_le8 : δ_bdy ≤ 1 / 8 := min_le_right _ _
  -- Outer collar `1 - 2*δ_bdy ≤ ‖u‖ ≤ 1` maps into `W_bdy \ ⋃ E l`:
  have hcol_in_Wbdy : ∀ u : Euc2, 1 - 2 * δ_bdy ≤ ‖u‖ → ‖u‖ ≤ 1 →
      euc2ProdToEuc4 (u, 0) ∈ W_bdy ∩ C.disc.extMap ⁻¹' (⋃ l : Fin L, E l '' KE l)ᶜ := fun u hlo hhi => by
    have hu_pos : 0 < ‖u‖ := by linarith only [hlo, hδbdy_le8]
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1 : ‖u1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    apply hδbdy0_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, 0), by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hu1], ?_⟩
    rw [dist_eq_norm]
    have hnorm : ‖euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (u1, 0)‖ = |‖u‖ - 1| := by
      have hsq : ‖euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4]
      have hsub : u - u1 = (‖u‖ - 1) • u1 := by
        dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hn2 : ‖u - u1‖ = |‖u‖ - 1| := by rw [hsub, norm_smul, Real.norm_eq_abs, hu1, mul_one]
      nlinarith only [hsq, hn2, norm_nonneg (euc2ProdToEuc4 (u, 0) - euc2ProdToEuc4 (u1, 0)), abs_nonneg (‖u‖ - 1)]
    rw [hnorm, abs_of_nonpos (by linarith only [hhi])]
    have : δ_bdy ≤ δ_bdy0 / 4 := min_le_left _ _
    linarith only [hlo, this, hδbdy0_pos]
  -- Also separate `C.disc.core '' closedBall 0 (1 - 2 * δ_bdy)` from `Set.range b.map` by shrinking `δ_col ≤ δ_bdy`:
  have hK_in_closed : IsClosed (C.disc.extMap '' (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) (1 - 2 * δ_bdy) ×ˢ {(0 : Euc2)}))) :=
    (((isCompact_closedBall (0 : Euc2) (1 - 2 * δ_bdy)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous |>.image
      C.disc.contMDiff_extMap.continuous).isClosed
  have hKbdy_disj_in : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
      C.disc.extMap ⁻¹' (C.disc.extMap '' (euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) (1 - 2 * δ_bdy) ×ˢ {(0 : Euc2)})))ᶜ := by
    rintro z ⟨h1, h2⟩ ⟨_, ⟨⟨u, w⟩, ⟨hu, rfl⟩, rfl⟩, hEq⟩
    let p : attachingRegion := ⟨(⟨_, mem_closedBall_zero_iff.mpr h1.le⟩, ⟨_, mem_closedBall_zero_iff.mpr h2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    have hbp : C.disc.extMap z = b.map p := by rw [← hpz, C.disc.extMap_eq, C.disc.agrees_boundary p]
    have hu_open : u ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu, hδbdy_pos])
    let q : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith only [mem_closedBall_zero_iff.mp hu, hδbdy_pos])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    have hq_eq : C.disc.framing q = b.map p := by
      rw [← C.disc.extMap_eq q, ← hbp]; exact hEq
    exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, hu_open, hq_eq⟩ ⟨p, rfl⟩
  obtain ⟨δ_sep0, hδsep0_pos, hδsep0_sub⟩ := hKbdy_cpt.exists_thickening_subset_open
    (hK_in_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKbdy_disj_in
  let δ_col : ℝ := min (δ_bdy / 2) (δ_sep0 / 4)
  have hδcol_pos : 0 < δ_col := lt_min (by positivity) (by positivity)
  have hδcol_le_half_bdy : δ_col ≤ δ_bdy / 2 := min_le_left _ _
  have hδcol_le_bdy : δ_col ≤ δ_bdy := by linarith only [hδcol_le_half_bdy, hδbdy_pos]
  -- Compact separation margin `η_sep > 0` between `closedBall 0 (1 - 2 * δ_bdy)` and `{1 - δ_col ≤ ‖u‖ ≤ 1}`:
  have hη_sep : ∃ η > 0, ∀ u₁ : Euc2, ‖u₁‖ ≤ 1 - 2 * δ_bdy → ∀ u₂ : Euc2, 1 - δ_col ≤ ‖u₂‖ → ‖u₂‖ ≤ 1 →
      ∀ w₁ w₂ : Euc2, ‖w₁‖ < η → ‖w₂‖ < η →
      C.disc.extMap (euc2ProdToEuc4 (u₁, w₁)) ≠ C.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) := by
    let K1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) (1 - 2 * δ_bdy) ×ˢ {(0 : Euc2)})
    let K2 : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | 1 - δ_col ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc2)})
    have hK1_cpt : IsCompact K1 := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hK2_cpt : IsCompact K2 := by
      have hcl : IsClosed {u : Euc2 | 1 - δ_col ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
        (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
      have hcpt : IsCompact {u : Euc2 | 1 - δ_col ≤ ‖u‖ ∧ ‖u‖ ≤ 1} :=
        (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset hcl fun _ hu => mem_closedBall_zero_iff.mpr hu.2
      exact (hcpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    let U_ne : Set (Euc4 × Euc4) := (fun p : Euc4 × Euc4 => (C.disc.extMap p.1, C.disc.extMap p.2)) ⁻¹' (Set.diagonal M)ᶜ
    have hUne_open : IsOpen U_ne := isClosed_diagonal.isOpen_compl.preimage
      ((C.disc.contMDiff_extMap.continuous.comp continuous_fst).prodMk (C.disc.contMDiff_extMap.continuous.comp continuous_snd))
    have hK12_sub : K1 ×ˢ K2 ⊆ U_ne := by
      rintro ⟨_, _⟩ ⟨⟨⟨u₁, _⟩, ⟨hu₁, rfl⟩, rfl⟩, ⟨⟨u₂, _⟩, ⟨hu₂, rfl⟩, rfl⟩⟩ hEq
      have hEq' : C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₂, 0)) := hEq
      have hu₂_pos : 0 < ‖u₂‖ := by linarith only [hu₂.1, hδcol_le_bdy, hδbdy_le8]
      let u₂' : Euc2 := ‖u₂‖⁻¹ • u₂
      have hu₂' : ‖u₂'‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu₂_pos, inv_mul_cancel₀ hu₂_pos.ne']
      have hmem_th : euc2ProdToEuc4 (u₂, 0) ∈ Metric.thickening δ_sep0
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u₂', 0), by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hu₂'], ?_⟩
        rw [dist_eq_norm]
        have hnorm : ‖euc2ProdToEuc4 (u₂, 0) - euc2ProdToEuc4 (u₂', 0)‖ = |‖u₂‖ - 1| := by
          have hsq : ‖euc2ProdToEuc4 (u₂, 0) - euc2ProdToEuc4 (u₂', 0)‖ ^ 2 = ‖u₂ - u₂'‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]; simp [euc2ProdToEuc4]
          have hsub : u₂ - u₂' = (‖u₂‖ - 1) • u₂' := by
            dsimp only [u₂']; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu₂_pos.ne', one_smul]
          have hn2 : ‖u₂ - u₂'‖ = |‖u₂‖ - 1| := by rw [hsub, norm_smul, Real.norm_eq_abs, hu₂', mul_one]
          nlinarith only [hsq, hn2, norm_nonneg (euc2ProdToEuc4 (u₂, 0) - euc2ProdToEuc4 (u₂', 0)), abs_nonneg (‖u₂‖ - 1)]
        rw [hnorm, abs_of_nonpos (by linarith only [hu₂.2])]
        have : δ_col ≤ δ_sep0 / 4 := min_le_right _ _
        linarith only [hu₂.1, this, hδsep0_pos]
      exact hδsep0_sub hmem_th ⟨_, ⟨(u₁, 0), ⟨hu₁, rfl⟩, rfl⟩, hEq'⟩
    obtain ⟨η, hη0, hηsub⟩ := (hK1_cpt.prod hK2_cpt).exists_thickening_subset_open hUne_open hK12_sub
    refine ⟨η, hη0, fun u₁ hu₁ u₂ hu₂lo hu₂hi w₁ w₂ hw₁ hw₂ hEq => ?_⟩
    apply hηsub (Metric.mem_thickening_iff.mpr ⟨(euc2ProdToEuc4 (u₁, 0), euc2ProdToEuc4 (u₂, 0)),
      ⟨⟨(u₁, 0), ⟨mem_closedBall_zero_iff.mpr hu₁, rfl⟩, rfl⟩, ⟨(u₂, 0), ⟨⟨hu₂lo, hu₂hi⟩, rfl⟩, rfl⟩⟩, ?_⟩)
    · exact hEq
    · rw [Prod.dist_eq, max_lt_iff]
      have hnorm : ∀ u w : Euc2, dist (euc2ProdToEuc4 (u, w)) (euc2ProdToEuc4 (u, 0)) = ‖w‖ := fun u w => by
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]; simp [euc2ProdToEuc4]
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0)), norm_nonneg w]
      exact ⟨by rw [hnorm]; exact hw₁, by rw [hnorm]; exact hw₂⟩
  obtain ⟨η_sep, hηsep_pos, hηsep⟩ := hη_sep
  let η_0 : ℝ := min (δ_bdy0 / 4) η_sep
  have hη0_pos : 0 < η_0 := lt_min (by positivity) hηsep_pos
  have hcol_w_in_Wbdy : ∀ u w : Euc2, 1 - 2 * δ_bdy ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖w‖ < η_0 →
      euc2ProdToEuc4 (u, w) ∈ W_bdy ∩ C.disc.extMap ⁻¹' (⋃ l : Fin L, E l '' KE l)ᶜ := fun u w hlo hhi hw => by
    have hu_pos : 0 < ‖u‖ := by linarith only [hlo, hδbdy_le8]
    let u1 : Euc2 := ‖u‖⁻¹ • u
    have hu1 : ‖u1‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    apply hδbdy0_sub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, 0), by simp [euc4ToEuc2Prod_euc2ProdToEuc4, hu1], ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u1, 0)‖ ^ 2 = ‖u - u1‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp [euc2ProdToEuc4]
    have hsub : u - u1 = (‖u‖ - 1) • u1 := by
      dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hn2 : ‖u - u1‖ = 1 - ‖u‖ := by
      rw [hsub, norm_smul, Real.norm_eq_abs, hu1, mul_one, abs_of_nonpos (by linarith only [hhi])]; ring
    have hle : ‖euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u1, 0)‖ ≤ (1 - ‖u‖) + ‖w‖ := by
      nlinarith only [hsq, hn2, norm_nonneg (euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u1, 0)), norm_nonneg w, hhi]
    have hdb : δ_bdy ≤ δ_bdy0 / 4 := min_le_left _ _
    have hηb : η_0 ≤ δ_bdy0 / 4 := min_le_left _ _
    linarith only [hle, hlo, hdb, hw, hηb, hδbdy0_pos]
  -- Step 2: Uniform Lebesgue injectivity radius `r > 0` on `K_inner := closedBall 0 (1 - δ_col)`!
  -- Cover `K_inner` by finitely many balls `closedBall (c a) (r / 6)` (`a : Fin N`) with `‖c a‖ + r < 1 - δ_col / 2`
  -- such that `C.disc.extMap` is injective on `ball (c a) (4 * r) × ball 0 (4 * r)`!
  have hex_loc : ∀ u : ClosedD2, ∃ δ > 0, Set.InjOn C.disc.extMap
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u.1‖ < δ ∧ ‖(euc4ToEuc2Prod z).2‖ < δ} := fun u => by
    let z₀ : Euc4 := euc2ProdToEuc4 (u.1, 0)
    have hz₀_in : z₀ ∈ U_bij := hUbij_sub ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    obtain ⟨W, _, hW_open, hzW, -, hW_inj, -, -, -, -⟩ :=
      exists_open_diffeo_of_compact_injOn hUbij_open isCompact_singleton (singleton_subset_iff.mpr hz₀_in)
        C.disc.contMDiff_extMap.contMDiffOn hUbij (Set.injOn_singleton _ _)
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.isOpen_iff.mp hW_open z₀ (hzW rfl)
    refine ⟨δ / 2, by positivity, hW_inj.mono fun z ⟨h1, h2⟩ => hδsub ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - u.1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
      simp [z₀, euc4ToEuc2Prod, euc2ProdToEuc4]; ring
    nlinarith only [hsq, h1, h2, hδ0, norm_nonneg (z - z₀)]
  choose δ_inj hδinj_pos hδinj using hex_loc
  have hKinn_cpt : IsCompact (Metric.closedBall (0 : Euc2) (1 - δ_col)) := isCompact_closedBall _ _
  have hcov : Metric.closedBall (0 : Euc2) (1 - δ_col) ⊆
      ⋃ u : ClosedD2, Metric.ball (u.1) (δ_inj u / 8) := fun x hx => by
    have hx1 : ‖x‖ ≤ 1 := by linarith only [mem_closedBall_zero_iff.mp hx, hδcol_pos]
    exact mem_iUnion.mpr ⟨⟨x, mem_closedBall_zero_iff.mpr hx1⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s_fin, hs_cov⟩ := hKinn_cpt.elim_finite_subcover (fun u : ClosedD2 => Metric.ball u.1 (δ_inj u / 8))
    (fun _ => Metric.isOpen_ball) hcov
  -- Extract uniform radius `r > 0`:
  have h0_mem : (0 : Euc2) ∈ Metric.closedBall (0 : Euc2) (1 - δ_col) :=
    mem_closedBall_zero_iff.mpr (by rw [norm_zero]; linarith only [hδcol_le_bdy, hδbdy_le8])
  have hs_ne : s_fin.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hs_cov h0_mem; simp [hemp] at this
  let r_raw : ℝ := (s_fin.image fun u => δ_inj u / 8).min' (hs_ne.image _)
  have hrraw_pos : 0 < r_raw := by
    rw [Finset.lt_min'_iff]; intro v hv; rcases Finset.mem_image.mp hv with ⟨u, -, rfl⟩; exact div_pos (hδinj_pos u) (by norm_num)
  let r : ℝ := min (r_raw / 4) (δ_col / 16)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have h4r_inj : ∀ x ∈ Metric.closedBall (0 : Euc2) (1 - δ_col),
      Set.InjOn C.disc.extMap {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - x‖ < 4 * r ∧ ‖(euc4ToEuc2Prod z).2‖ < 4 * r} := fun x hx => by
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨u, hu_s, hxu⟩
    have hr_le : r ≤ δ_inj u / 32 := by
      have h1 : r ≤ r_raw / 4 := min_le_left _ _
      have h2 : r_raw ≤ δ_inj u / 8 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hu_s)
      linarith only [h1, h2]
    refine (hδinj u).mono fun z ⟨h1, h2⟩ => ?_
    have hxu' : ‖x - u.1‖ < δ_inj u / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hxu
    have htri : ‖(euc4ToEuc2Prod z).1 - u.1‖ ≤ ‖(euc4ToEuc2Prod z).1 - x‖ + ‖x - u.1‖ := by
      have : (euc4ToEuc2Prod z).1 - u.1 = ((euc4ToEuc2Prod z).1 - x) + (x - u.1) := by abel
      rw [this]; exact norm_add_le _ _
    exact ⟨by linarith only [htri, h1, hxu', hr_le, hδinj_pos u], by linarith only [h2, hr_le, hδinj_pos u]⟩
  -- Cover `closedBall 0 (1 - δ_col)` by finitely many balls `Metric.ball (c a) (r / 6)` (`a : Fin N`) with `c a ∈ closedBall 0 (1 - δ_col)`!
  have hcov2 : Metric.closedBall (0 : Euc2) (1 - δ_col) ⊆
      ⋃ x : {x : Euc2 // x ∈ Metric.closedBall (0 : Euc2) (1 - δ_col)}, Metric.ball x.1 (r / 6) :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t_fin, ht_cov⟩ := hKinn_cpt.elim_finite_subcover
    (fun x : {x : Euc2 // x ∈ Metric.closedBall (0 : Euc2) (1 - δ_col)} => Metric.ball x.1 (r / 6))
    (fun _ => Metric.isOpen_ball) hcov2
  let N : ℕ := t_fin.card
  let e_fin : Fin N ≃ t_fin := (Fintype.equivFin t_fin).symm
  let c : Fin N → Euc2 := fun a => (e_fin a).1.1
  have hc_in : ∀ a : Fin N, ‖c a‖ ≤ 1 - δ_col := fun a => mem_closedBall_zero_iff.mp (e_fin a).1.2
  have hc_r : ∀ a : Fin N, ‖c a‖ + r < 1 - δ_col / 2 := fun a => by
    have : r ≤ δ_col / 16 := min_le_right _ _
    linarith only [hc_in a, this, hδcol_pos]
  have hK_cover : Metric.closedBall (0 : Euc2) (1 - δ_col) ⊆ ⋃ a : Fin N, Metric.closedBall (c a) (r / 6) := fun x hx => by
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨y, hy_t, hxy⟩
    exact mem_iUnion.mpr ⟨e_fin.symm ⟨y, hy_t⟩, by
      change x ∈ Metric.closedBall (e_fin (e_fin.symm ⟨y, hy_t⟩)).1.1 (r / 6)
      rw [e_fin.apply_symm_apply]; exact Metric.ball_subset_closedBall hxy⟩
  -- Step 3: Finite induction over `k : ℕ` (`k ≤ N`) applying one Sard normal-bump perturbation per ball `a < k`!
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (C_k : SmoothCap4D b) (ρ_k : ℝ) (w_k : Euc2 → Euc2),
        0 < ρ_k ∧
        (∀ z : Euc4, C_k.disc.extMap z =
          C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2 + w_k (euc4ToEuc2Prod z).1))) ∧
        (∀ u : Euc2, ‖w_k u‖ ≤ (k : ℝ) * (η_0 / ((N : ℝ) + 1))) ∧
        (∀ p : StandardHandle, 1 - δ_col / 2 ≤ ‖(p.1 : Euc2)‖ → C_k.disc.framing p = C.disc.framing p) ∧
        C_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_cap ∧
        (∀ a : Fin N, Set.InjOn C_k.disc.extMap
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a‖ ≤ 7 * r / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_k}) ∧
        (∀ a : Fin N, a.1 < k → ∀ l : Fin L, ∀ x ∈ Metric.closedBall (c a) (r / 6), ∀ y ∈ KE l,
          IsManifoldTransverseAt 4 (fun u => C_k.disc.extMap (euc2ProdToEuc4 (u, 0))) (E l) x y) ∧
        (∀ a b : Fin N, a.1 < k → 2 * r ≤ ‖c a - c b‖ →
          ∀ x ∈ Metric.closedBall (c a) (r / 6), ∀ y ∈ Metric.closedBall (c b) (r / 6),
          IsManifoldTransverseAt 4 (fun u => C_k.disc.extMap (euc2ProdToEuc4 (u, 0)))
            (fun u => C_k.disc.extMap (euc2ProdToEuc4 (u, 0))) x y) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C, 3 * r, fun _ => 0, by positivity,
        fun z => by simp [euc2ProdToEuc4_euc4ToEuc2Prod],
        fun _ => by simp,
        fun _ _ => rfl, hV_sub,
        fun a => (h4r_inj (c a) (mem_closedBall_zero_iff.mpr (hc_in a))).mono
          fun z ⟨h1, h2⟩ => ⟨by linarith only [h1, hr_pos], by linarith only [h2, hr_pos]⟩,
        fun a ha => absurd ha (Nat.not_lt_zero _),
        fun a _ ha => absurd ha (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkN
      obtain ⟨Ck, ρk, wk, hρk0, hCk_w, hwk_bd, hCk_col, hCk_V, hCk_inj, hCk_trE, hCk_trS⟩ := ih (Nat.le_of_succ_le hkN)
      let a₀ : Fin N := ⟨k, hkN⟩
      -- (A) Get normal-bump margin `ε_bm` keeping `C'` inside `V_cap`:
      have hV_loc : Ck.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc2) - c a₀‖ ≤ r} ⊆ V_cap := by
        rintro _ ⟨p, hp, rfl⟩
        apply hCk_V; refine ⟨p, mem_ball_zero_iff.mpr ?_, rfl⟩
        have htri : ‖(p.1 : Euc2)‖ ≤ ‖(p.1 : Euc2) - c a₀‖ + ‖c a₀‖ := by
          have : (p.1 : Euc2) = ((p.1 : Euc2) - c a₀) + c a₀ := by abel
          conv_lhs => rw [this]; exact norm_add_le _ _
        linarith only [htri, hp, hc_r a₀, hδcol_pos]
      obtain ⟨ε_bm, hεbm_pos, hbm⟩ := Ck.exists_normalBump_margin hr_pos
        (by linarith only [hc_r a₀, hδcol_pos]) hV_open hV_loc hV_K hV_bdy
      -- (B) Open diffeo chart `(W_a, Ck.disc.extMap, inv_a)` on `K_a := closedBall (c a₀) (2 * r) × closedBall 0 (ρk / 2)`!
      have hKa_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a₀‖ ≤ 2 * r ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρk / 2} := by
        have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a₀‖ ≤ 2 * r ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρk / 2} =
            euc2ProdToEuc4 '' (Metric.closedBall (c a₀) (2 * r) ×ˢ Metric.closedBall (0 : Euc2) (ρk / 2)) := by
          ext z; constructor
          · rintro ⟨h1, h2⟩; exact ⟨euc4ToEuc2Prod z, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using h1,
              mem_closedBall_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
          · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu, mem_closedBall_zero_iff.mp hw⟩
        rw [hEq]; exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
      -- Build open bijective neighborhood `U_Ck` of `handleToEuc4 '' univ` for `Ck`:
      have hU_Ck_bij : ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 '' Set.univ ⊆ U ∧
          ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ck.disc.extMap z) ∘ Ck.disc.extMap) z) := by
        let U_all : Set Euc4 := {z : Euc4 | Function.Bijective (fderiv ℝ (chartAt Euc4 (Ck.disc.extMap z) ∘ Ck.disc.extMap) z)}
        refine ⟨interior U_all, isOpen_interior, ?_, fun _ hz => interior_subset hz⟩
        rintro _ ⟨p, -, rfl⟩
        let z₀ := handleToEuc4 p
        let e := chartAt Euc4 (Ck.disc.extMap z₀)
        have hU : IsOpen (Ck.disc.extMap ⁻¹' e.source) := e.open_source.preimage Ck.disc.contMDiff_extMap.continuous
        have hcd : ContDiffOn ℝ ∞ (e ∘ Ck.disc.extMap) (Ck.disc.extMap ⁻¹' e.source) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            Ck.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz)
        have hdet_open : IsOpen ((Ck.disc.extMap ⁻¹' e.source) ∩ {z | LinearMap.det (fderiv ℝ (e ∘ Ck.disc.extMap) z).toLinearMap ≠ 0}) := by
          have hcont_fd := hcd.continuousOn_fderiv_of_isOpen hU (by simp)
          have hcont_det : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ Ck.disc.extMap) z).toLinearMap) (Ck.disc.extMap ⁻¹' e.source) :=
            (ContinuousOn.matrix_det (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
              (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
                ((ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ) j)).continuous.comp_continuousOn hcont_fd))).congr
              fun z _ => (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
          exact hcont_det.isOpen_inter_preimage hU isOpen_ne
        refine mem_interior.mpr ⟨_, fun z hzin => ?_, hdet_open, ⟨mem_chart_source Euc4 _, (det_ne_zero_iff_bijective _).mpr (Ck.bij_fderiv p)⟩⟩
        have hbij_e := (det_ne_zero_iff_bijective _).mp hzin.2
        let ez := chartAt Euc4 (Ck.disc.extMap z)
        have htrans_cd : ContDiffAt ℝ ∞ (ez ∘ e.symm) (e (Ck.disc.extMap z)) :=
          contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ez.open_source.mem_nhds (by rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_target.mem_nhds (e.map_source hzin.1))))
        have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ ez.symm) (ez (Ck.disc.extMap z)) :=
          contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (by rw [ez.left_inv (mem_chart_source Euc4 _)]; exact hzin.1))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _)))))
        have htrans_bij : Function.Bijective (fderiv ℝ (ez ∘ e.symm) (e (Ck.disc.extMap z))) := by
          have hev : (e ∘ ez.symm) ∘ (ez ∘ e.symm) =ᶠ[𝓝 (e (Ck.disc.extMap z))] id := by
            have hopen' := e.continuousOn_symm.isOpen_inter_preimage e.open_target ez.open_source
            filter_upwards [hopen'.mem_nhds ⟨e.map_source hzin.1, by change e.symm (e (Ck.disc.extMap z)) ∈ ez.source; rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _⟩] with y hy
            simp only [Function.comp_apply, id_eq]; rw [ez.left_inv hy.2, e.right_inv hy.1]
          have h1 : (ez ∘ e.symm) (e (Ck.disc.extMap z)) = ez (Ck.disc.extMap z) := by simp only [Function.comp_apply, e.left_inv hzin.1]
          have hcomp_id : (fderiv ℝ (e ∘ ez.symm) (ez (Ck.disc.extMap z))).comp (fderiv ℝ (ez ∘ e.symm) (e (Ck.disc.extMap z))) =
              ContinuousLinearMap.id ℝ Euc4 :=
            (((h1 ▸ (htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e (Ck.disc.extMap z))
              (htrans_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
          have hinj : Function.Injective (fderiv ℝ (ez ∘ e.symm) (e (Ck.disc.extMap z))) := fun x y h => by
            have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp_id
            have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp_id
            simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
            rw [← hx, h, hy]
          exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
        have hev_z : (ez ∘ e.symm) ∘ (e ∘ Ck.disc.extMap) =ᶠ[𝓝 z] (ez ∘ Ck.disc.extMap) := by
          filter_upwards [hU.mem_nhds hzin.1] with w hw; simp only [Function.comp_apply, e.left_inv hw]
        have hfd_z : fderiv ℝ (ez ∘ Ck.disc.extMap) z =
            (fderiv ℝ (ez ∘ e.symm) (e (Ck.disc.extMap z))).comp (fderiv ℝ (e ∘ Ck.disc.extMap) z) :=
          (((htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp z
            ((hcd.contDiffAt (hU.mem_nhds hzin.1)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_z.symm).fderiv.symm
        rw [hfd_z]; exact htrans_bij.comp hbij_e
      obtain ⟨U_Ck, hUCk_open, hUCk_sub, hUCk_bij⟩ := hU_Ck_bij
      -- Shrink `ρ_a := min (ρk / 2) 1` so `closedBall (c a₀) (2 * r) × closedBall 0 ρ_a ⊆ handleToEuc4 '' univ ⊆ U_Ck`!
      let ρ_a : ℝ := min (ρk / 2) 1
      have hρa_pos : 0 < ρ_a := lt_min (by positivity) zero_lt_one
      have hKa'_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a₀‖ ≤ 2 * r ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_a} := by
        have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a₀‖ ≤ 2 * r ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_a} =
            euc2ProdToEuc4 '' (Metric.closedBall (c a₀) (2 * r) ×ˢ Metric.closedBall (0 : Euc2) ρ_a) := by
          ext z; constructor
          · rintro ⟨h1, h2⟩; exact ⟨euc4ToEuc2Prod z, ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using h1,
              mem_closedBall_zero_iff.mpr h2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
          · rintro ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            exact ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu, mem_closedBall_zero_iff.mp hw⟩
        rw [hEq]; exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
      have hKa'_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c a₀‖ ≤ 2 * r ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_a} ⊆ U_Ck := fun z ⟨h1, h2⟩ => by
        apply hUCk_sub
        have hu1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
          have htri : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖(euc4ToEuc2Prod z).1 - c a₀‖ + ‖c a₀‖ := by
            have : (euc4ToEuc2Prod z).1 = ((euc4ToEuc2Prod z).1 - c a₀) + c a₀ := by abel
            conv_lhs => rw [this]; exact norm_add_le _ _
          have hr16 : r ≤ δ_col / 16 := min_le_right _ _
          linarith only [htri, h1, hc_in a₀, hr16, hδcol_pos]
        exact ⟨(⟨_, mem_closedBall_zero_iff.mpr hu1⟩, ⟨_, mem_closedBall_zero_iff.mpr (h2.trans (min_le_right _ _))⟩),
          trivial, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      obtain ⟨W_a, inv_a, hWa_open, hKa_Wa, -, -, hFWa_open, hinva_cd, hleft_a, -⟩ :=
        exists_open_diffeo_of_compact_injOn hUCk_open hKa'_cpt hKa'_sub
          Ck.disc.contMDiff_extMap.contMDiffOn hUCk_bij
          ((hCk_inj a₀).mono fun z ⟨h1, h2⟩ => ⟨by linarith only [h1, hr_pos], h2.trans (by linarith only [min_le_left (ρk / 2) 1, hρk0])⟩)
      -- (C) Persistence margin `ε_tr` for all previously transverse pairs (`a < k`) and collar disjointness!
      have htrE_margin : ∀ a : {a : Fin N // a.1 < k}, ∀ l : Fin L, ∃ ε > 0, ∀ v : Euc2, ‖v‖ < ε →
          ∀ x ∈ Metric.closedBall (c a.1) (r / 6), ∀ y ∈ KE l,
          IsManifoldTransverseAt 4 (fun u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0)))) (E l) x y := fun a l =>
        exists_normalShear_preserves_transverse Ck.disc.extMap Ck.disc.contMDiff_extMap (c a₀) r
          (isCompact_closedBall _ _) isOpen_univ (subset_univ _) (hKE_cpt l) (hUE_open l) (hKE_sub l)
          (fun v u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0))))
          (fun _ u => E l u) (fun _ _ => rfl) (Or.inr ⟨E l, hE_cd l, fun _ _ => rfl⟩)
          (by simpa [normalShear4D, euc2ProdToEuc4_euc4ToEuc2Prod] using hCk_trE a.1 a.2 l)
      have htrS_margin : ∀ p : {p : Fin N × Fin N // p.1.1 < k ∧ 2 * r ≤ ‖c p.1 - c p.2‖}, ∃ ε > 0, ∀ v : Euc2, ‖v‖ < ε →
          ∀ x ∈ Metric.closedBall (c p.1.1) (r / 6), ∀ y ∈ Metric.closedBall (c p.1.2) (r / 6),
          IsManifoldTransverseAt 4 (fun u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0))))
            (fun u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0)))) x y := fun p =>
        exists_normalShear_preserves_transverse Ck.disc.extMap Ck.disc.contMDiff_extMap (c a₀) r
          (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
          (isCompact_closedBall _ _) isOpen_univ (subset_univ _)
          (fun v u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0))))
          (fun v u => Ck.disc.extMap (normalShear4D (c a₀) r v (euc2ProdToEuc4 (u, 0))))
          (fun _ _ => rfl) (Or.inl fun _ _ => rfl)
          (by simpa [normalShear4D, euc2ProdToEuc4_euc4ToEuc2Prod] using hCk_trS p.1.1 p.1.2 p.2.1 p.2.2)
      choose εE hεE_pos hεE using htrE_margin
      choose εS hεS_pos hεS using htrS_margin
      -- Combine all positive margins into one `ε_tot > 0`:
      let s_pos : Finset ℝ := ({ε_bm, ρ_a / 2, η_0 / ((N : ℝ) + 1)} : Finset ℝ) ∪
        (Finset.univ.image fun p : {a : Fin N // a.1 < k} × Fin L => εE p.1 p.2) ∪
        (Finset.univ.image fun p : {p : Fin N × Fin N // p.1.1 < k ∧ 2 * r ≤ ‖c p.1 - c p.2‖} => εS p)
      have hs_ne' : s_pos.Nonempty := ⟨ε_bm, by simp [s_pos]⟩
      let ε_tot : ℝ := s_pos.min' hs_ne'
      have hεtot_pos : 0 < ε_tot := by
        dsimp only [ε_tot]; rw [Finset.lt_min'_iff]; intro x hx
        simp only [s_pos, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ((rfl | rfl | rfl) | ⟨p, rfl⟩) | ⟨p, rfl⟩
        · exact hεbm_pos
        · exact div_pos hρa_pos two_pos
        · exact div_pos hη0_pos (by positivity)
        · exact hεE_pos p.1 p.2
        · exact hεS_pos p
      -- (D) Equal-dimension Sard in `Euc2` to pick `v ∈ ball 0 ε_tot` regular for every `E l` AND every `b` with `2*r ≤ ‖c a₀ - c b‖`!
      let U_hitE : Fin L → Set Euc2 := fun l => UE l ∩ E l ⁻¹' (Ck.disc.extMap '' W_a)
      let gE : Fin L → Euc2 → Euc2 := fun l y => (euc4ToEuc2Prod (inv_a (E l y))).2
      let U_hitS : Fin N → Set Euc2 := fun b =>
        Metric.ball (c b) (r / 3) ∩ (fun u => Ck.disc.extMap (euc2ProdToEuc4 (u, 0))) ⁻¹' (Ck.disc.extMap '' W_a)
      let gS : Fin N → Euc2 → Euc2 := fun b y => (euc4ToEuc2Prod (inv_a (Ck.disc.extMap (euc2ProdToEuc4 (y, 0))))).2
      have hcritE_zero : ∀ l : Fin L,
          volume (gE l '' {y ∈ U_hitE l | LinearMap.det (fderiv ℝ (gE l) y).toLinearMap = 0}) = 0 := fun l => by
        have hopen : IsOpen (U_hitE l) := (hE_cd l).continuousOn.isOpen_inter_preimage (hUE_open l) hFWa_open
        have hcd : ContDiffOn ℝ ∞ (gE l) (U_hitE l) :=
          euc4SndCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
            (hinva_cd.comp ((hE_cd l).mono inter_subset_left) fun _ hy => hy.2))
        exact volume_image_critical_eq_zero hopen (hcd.differentiableOn (by simp))
      have hcritS_zero : ∀ b : Fin N,
          volume (gS b '' {y ∈ U_hitS b | LinearMap.det (fderiv ℝ (gS b) y).toLinearMap = 0}) = 0 := fun b => by
        have hcore_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => Ck.disc.extMap (euc2ProdToEuc4 (u, 0))) :=
          Ck.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        have hopen : IsOpen (U_hitS b) := hcore_cd.continuous.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hFWa_open
        have hcd : ContDiffOn ℝ ∞ (gS b) (U_hitS b) :=
          euc4SndCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
            (hinva_cd.comp hcore_cd.contMDiffOn fun _ hy => hy.2))
        exact volume_image_critical_eq_zero hopen (hcd.differentiableOn (by simp))
      let Bad : Set Euc2 :=
        (⋃ l : Fin L, gE l '' {y ∈ U_hitE l | LinearMap.det (fderiv ℝ (gE l) y).toLinearMap = 0}) ∪
        (⋃ b : Fin N, gS b '' {y ∈ U_hitS b | LinearMap.det (fderiv ℝ (gS b) y).toLinearMap = 0})
      have hBad_zero : volume Bad = 0 :=
        measure_union_null (measure_iUnion_null hcritE_zero) (measure_iUnion_null hcritS_zero)
      have hball_pos : 0 < volume (Metric.ball (0 : Euc2) ε_tot) :=
        Metric.isOpen_ball.measure_pos (volume : Measure Euc2) ⟨0, Metric.mem_ball_self hεtot_pos⟩
      have hne_good : (Metric.ball (0 : Euc2) ε_tot \ Bad).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hle : volume (Metric.ball (0 : Euc2) ε_tot) ≤ volume Bad := measure_mono (Set.sdiff_eq_empty.mp hemp)
        rw [hBad_zero] at hle; exact absurd (lt_of_lt_of_le hball_pos hle) (lt_irrefl 0)
      obtain ⟨v, hv_ball, hv_not_bad⟩ := hne_good
      have hv_norm : ‖v‖ < ε_tot := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      have hv_bm : ‖v‖ < ε_bm := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      have hv_ρa : ‖v‖ < ρ_a / 2 := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      have hv_η : ‖v‖ < η_0 / ((N : ℝ) + 1) := lt_of_lt_of_le hv_norm (Finset.min'_le _ _ (by simp [s_pos]))
      obtain ⟨Ck', hCk'_ext, hCk'_V_loc, hCk'_out⟩ := hbm v hv_bm
      -- Helper lemma: regular value `v` of `g(y) = (inv_a (β y)).2` implies `IsManifoldTransverseAt 4`!
      have htr_of_reg : ∀ {β : Euc2 → M} {Uβ : Set Euc2} (hUβ : IsOpen Uβ)
          (hβ_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β Uβ)
          {x : Euc2} (hx : x ∈ Metric.closedBall (c a₀) (r / 6))
          {y : Euc2} (hy : y ∈ Uβ)
          (hreg : β y ∈ Ck.disc.extMap '' W_a → (euc4ToEuc2Prod (inv_a (β y))).2 = v →
            LinearMap.det (fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y).toLinearMap ≠ 0),
          IsManifoldTransverseAt 4 (fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) β x y := by
        intro β Uβ hUβ hβ_cd x hx y hy hreg hhit
        have hxb : ‖x - c a₀‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
        have hbx1 : boxBump2D (c a₀) r x = 1 := boxBump2D_eq_one_on_core hr_pos hxb
        have hzx_Ka : euc2ProdToEuc4 (x, v) ∈ W_a := hKa_Wa (by
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith only [hxb, hr_pos], by linarith only [hv_ρa, hρa_pos]⟩)
        have hhit' : Ck.disc.extMap (euc2ProdToEuc4 (x, v)) = β y := by
          rw [hCk'_ext] at hhit
          simpa [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4, hbx1] using hhit
        have hβy_in : β y ∈ Ck.disc.extMap '' W_a := ⟨euc2ProdToEuc4 (x, v), hzx_Ka, hhit'⟩
        have hinv_v : (euc4ToEuc2Prod (inv_a (β y))).2 = v := by
          rw [← hhit', hleft_a _ hzx_Ka, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hdet := hreg hβy_in hinv_v
        have hg_surj : Function.Surjective (fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y) :=
          (det_ne_zero_iff_surjective _).mp hdet
        let e := chartAt Euc4 (Ck'.disc.extMap (euc2ProdToEuc4 (x, 0)))
        have hinv_diff : DifferentiableAt ℝ (inv_a ∘ e.symm) (e (β y)) := by
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv_a ∘ e.symm) (e (β y)) :=
            (hinva_cd.contMDiffAt (hFWa_open.mem_nhds (by
              rw [e.left_inv (hhit ▸ mem_chart_source Euc4 _)]; exact hβy_in))).comp _
              ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
                (e.open_target.mem_nhds (e.map_source (hhit ▸ mem_chart_source Euc4 _))))
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        have hF_diff : DifferentiableAt ℝ (e ∘ Ck.disc.extMap) (euc2ProdToEuc4 (x, v)) := by
          have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ Ck.disc.extMap) (euc2ProdToEuc4 (x, v)) :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (by rw [hhit', ← hhit]; exact mem_chart_source Euc4 _))).comp _
              Ck.disc.contMDiff_extMap.contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        have hL_bij : Function.Bijective (fderiv ℝ (inv_a ∘ e.symm) (e (β y))) := by
          have hev : (inv_a ∘ e.symm) ∘ (e ∘ Ck.disc.extMap) =ᶠ[𝓝 (euc2ProdToEuc4 (x, v))] id := by
            have hopen := Ck.disc.contMDiff_extMap.continuous.continuousOn.isOpen_inter_preimage hWa_open e.open_source
            filter_upwards [hopen.mem_nhds ⟨hzx_Ka, by change Ck.disc.extMap _ ∈ e.source; rw [hhit', ← hhit]; exact mem_chart_source Euc4 _⟩] with z hz
            simp only [Function.comp_apply, id_eq]; rw [e.left_inv hz.2, hleft_a z hz.1]
          have h1 : HasFDerivAt (inv_a ∘ e.symm) (fderiv ℝ (inv_a ∘ e.symm) (e (β y))) ((e ∘ Ck.disc.extMap) (euc2ProdToEuc4 (x, v))) := by
            change HasFDerivAt _ _ (e (Ck.disc.extMap (euc2ProdToEuc4 (x, v)))); rw [hhit']; exact hinv_diff.hasFDerivAt
          have hc := (h1.comp (euc2ProdToEuc4 (x, v)) hF_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm
          have hcomp_id := hc.unique (hasFDerivAt_id _)
          have hsurj : Function.Surjective (fderiv ℝ (inv_a ∘ e.symm) (e (β y))) := fun z =>
            ⟨fderiv ℝ (e ∘ Ck.disc.extMap) (euc2ProdToEuc4 (x, v)) z, by
              have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L z) hcomp_id
              simpa using h⟩
          exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
        let L : Euc4 →L[ℝ] Euc4 := fderiv ℝ (inv_a ∘ e.symm) (e (β y))
        have hβ_diff : DifferentiableAt ℝ (e ∘ β) y := by
          have hmd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ β) y :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (hhit ▸ mem_chart_source Euc4 _))).comp y (hβ_cd.contMDiffAt (hUβ.mem_nhds hy))
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        have hα_diff : DifferentiableAt ℝ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x := by
          have hmd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x :=
            ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
              (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x
              (Ck'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
          exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
        -- `L (fderiv (e ∘ α) x u) = euc2ProdToEuc4 (u, 0)` (on `x ∈ ball (c a₀) (r/6)` where `boxBump2D = 1`? Note `x` might be on boundary `‖x - c a₀‖ = r/6`, where `boxBump2D` is still `= 1` on `|u i - c i| ≤ r/6` AND `fderiv (boxBump2D) x = 0` because `boxBump2D = 1` on `[-r/6, r/6]^2`? Better: at `x ∈ closedBall (c a₀) (r/6)`, `‖x - c a₀‖ ≤ r/6 < r/4`,Wait: `smoothBoxBump1D (c - r/2) (c + r/2)` equals `1` on `[c - r/6, c + r/6]`, so on the boundary `|x - c| = r/6` `boxBump2D` has `deriv = 0` since `smoothTransition` is `C^∞` and `= 1` on `[1, ∞)`! Even simpler: `euc4FstCLM (L (fderiv (e ∘ α) x u)) = u` AND `euc4SndCLM (L (fderiv (e ∘ α) x u)) = (fderiv (boxBump2D) x u) • v`, wait — at `‖x - c a₀‖ = r/6`, `smoothBoxBump1D` IS `1` on `[c - r/6, c + r/6]` AND `deriv = 0` at `c ± r/6` because `smoothTransition` is flat at `1`!).
        have hbox_fd : fderiv ℝ (boxBump2D (c a₀) r) x = 0 := by
          have h1d_flat : ∀ (a b t : ℝ), a < b → a + (b - a) / 3 ≤ t → t ≤ b - (b - a) / 3 →
              deriv (smoothBoxBump1D a b) t = 0 := fun a b t hab ht1 ht2 => by
            have hd := (contDiff_smoothBoxBump1D a b).differentiable (by simp) t
            have hle : smoothBoxBump1D a b t = 1 := smoothBoxBump1D_eq_one_of_mem hab ht1 ht2
            have hmax : IsLocalMax (smoothBoxBump1D a b) t :=
              Filter.Eventually.of_forall fun s => (smoothBoxBump1D_bounds a b s).2.trans_eq hle.symm
            exact hmax.deriv_eq_zero
          have hxc : ∀ i : Fin 2, |x i - c a₀ i| ≤ r / 6 := fun i =>
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (x - c a₀) i).trans hxb
          have hd0 : deriv (smoothBoxBump1D (c a₀ 0 - r / 2) (c a₀ 0 + r / 2)) (x 0) = 0 :=
            h1d_flat _ _ _ (by linarith only [hr_pos]) (by linarith only [(abs_le.mp (hxc 0)).1, hr_pos])
              (by linarith only [(abs_le.mp (hxc 0)).2, hr_pos])
          have hd1 : deriv (smoothBoxBump1D (c a₀ 1 - r / 2) (c a₀ 1 + r / 2)) (x 1) = 0 :=
            h1d_flat _ _ _ (by linarith only [hr_pos]) (by linarith only [(abs_le.mp (hxc 1)).1, hr_pos])
              (by linarith only [(abs_le.mp (hxc 1)).2, hr_pos])
          have hfd0 : HasFDerivAt (fun u : Euc2 => smoothBoxBump1D (c a₀ 0 - r / 2) (c a₀ 0 + r / 2) (u 0)) 0 x := by
            have h1 := ((contDiff_smoothBoxBump1D _ _).differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.comp x
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
            rwa [hd0, ContinuousLinearMap.smulRight_zero, ContinuousLinearMap.zero_comp] at h1
          have hfd1 : HasFDerivAt (fun u : Euc2 => smoothBoxBump1D (c a₀ 1 - r / 2) (c a₀ 1 + r / 2) (u 1)) 0 x := by
            have h1 := ((contDiff_smoothBoxBump1D _ _).differentiable (by simp) (x 1)).hasDerivAt.hasFDerivAt.comp x
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
            rwa [hd1, ContinuousLinearMap.smulRight_zero, ContinuousLinearMap.zero_comp] at h1
          have hmul := hfd0.mul hfd1
          simpa [boxBump2D] using hmul.fderiv
        have hLα : L.comp (fderiv ℝ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x) =
            euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2) := by
          have hev : (inv_a ∘ e.symm) ∘ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) =ᶠ[𝓝 x]
              (fun u => euc2ProdToEuc4 (u, boxBump2D (c a₀) r u • v)) := by
            have hopen1 : IsOpen ((fun u : Euc2 => euc2ProdToEuc4 (u, boxBump2D (c a₀) r u • v)) ⁻¹' W_a) :=
              hWa_open.preimage (euc2ProdToEuc4CLM.continuous.comp
                (continuous_id.prodMk ((contDiff_boxBump2D (c a₀) r).continuous.smul continuous_const)))
            have hopen2 : IsOpen ((fun u : Euc2 => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) ⁻¹' e.source) :=
              e.open_source.preimage (Ck'.disc.contMDiff_extMap.continuous.comp
                (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
            filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨by simpa [hbx1] using hzx_Ka, mem_chart_source Euc4 _⟩] with u hu
            simp only [Function.comp_apply, e.left_inv hu.2, hCk'_ext, normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4]
            exact hleft_a _ hu.1
          have h1 : HasFDerivAt (inv_a ∘ e.symm) L ((e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x) := by
            change HasFDerivAt _ _ (e (Ck'.disc.extMap (euc2ProdToEuc4 (x, 0)))); rw [hhit]; exact hinv_diff.hasFDerivAt
          have hc := (h1.comp x hα_diff.hasFDerivAt).congr_of_eventuallyEq hev.symm
          have hsh_fd : HasFDerivAt (fun u : Euc2 => euc2ProdToEuc4 (u, boxBump2D (c a₀) r u • v))
              (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)) x := by
            have h2 : HasFDerivAt (fun u : Euc2 => boxBump2D (c a₀) r u • v) (0 : Euc2 →L[ℝ] Euc2) x := by
              have h := ((contDiff_boxBump2D (c a₀) r).differentiable (by simp) x).hasFDerivAt.smul_const v
              rwa [hbox_fd, ContinuousLinearMap.zero_smulRight] at h
            have hp : HasFDerivAt (fun u : Euc2 => (u, boxBump2D (c a₀) r u • v))
                (ContinuousLinearMap.inl ℝ Euc2 Euc2) x := by
              have h := (hasFDerivAt_id x).prodMk h2
              exact h.congr_fderiv (by ext u <;> simp)
            exact euc2ProdToEuc4CLM.hasFDerivAt.comp x hp
          exact hc.unique hsh_fd
        have hLβ : euc4SndCLM.comp (L.comp (fderiv ℝ (e ∘ β) y)) =
            fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) y := by
          have hev : (euc4SndCLM ∘ (inv_a ∘ e.symm)) ∘ (e ∘ β) =ᶠ[𝓝 y] (fun w => (euc4ToEuc2Prod (inv_a (β w))).2) := by
            have hopen := hβ_cd.continuousOn.isOpen_inter_preimage hUβ e.open_source
            filter_upwards [hopen.mem_nhds ⟨hy, hhit ▸ mem_chart_source Euc4 _⟩] with w hw
            simp only [Function.comp_apply, e.left_inv hw.2]; rfl
          have h1 := (euc4SndCLM.hasFDerivAt.comp (e (β y)) hinv_diff.hasFDerivAt).comp y hβ_diff.hasFDerivAt
          exact (h1.congr_of_eventuallyEq hev.symm).fderiv.symm
        -- Conclude `range (fderiv (e ∘ α) x) ⊔ range (fderiv (e ∘ β) y) = ⊤`!
        rw [eq_top_iff]; intro w _
        obtain ⟨u₂, hu₂⟩ := hg_surj (euc4SndCLM (L w))
        let u₁ : Euc2 := euc4FstCLM (L w - L (fderiv ℝ (e ∘ β) y u₂))
        have hLw : L w = L (fderiv ℝ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x u₁ +
            fderiv ℝ (e ∘ β) y u₂) := by
          rw [map_add]
          have h1 : L (fderiv ℝ (e ∘ fun u => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) x u₁) = euc2ProdToEuc4 (u₁, 0) :=
            DFunLike.congr_fun hLα u₁
          rw [h1]
          have h2 : euc4SndCLM (L (fderiv ℝ (e ∘ β) y u₂)) = euc4SndCLM (L w) := by
            have := DFunLike.congr_fun hLβ u₂; simpa [hu₂] using this
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod (L w), ← euc2ProdToEuc4_euc4ToEuc2Prod (L (fderiv ℝ (e ∘ β) y u₂))]
          ext i; fin_cases i <;> simp [u₁, euc2ProdToEuc4, euc4FstCLM, euc4SndCLM] <;>
            [ring; ring; (have := congrArg (fun p : Euc2 => p 0) h2; simpa [euc4SndCLM] using this.symm);
             (have := congrArg (fun p : Euc2 => p 1) h2; simpa [euc4SndCLM] using this.symm)]
        have hw_eq := hL_bij.1 hLw
        rw [hw_eq]
        exact Submodule.add_mem_sup ⟨u₁, rfl⟩ ⟨u₂, rfl⟩
      -- Assemble induction step `k + 1`!
      refine ⟨Ck', ρ_a / 2, fun u => wk u + boxBump2D (c a₀) r u • v, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z
        rw [hCk'_ext, hCk_w]
        unfold normalShear4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        congr 1; congr 1; ext <;> [rfl; abel]
      · intro u
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds _ _ _).1]
        have hbv : boxBump2D (c a₀) r u * ‖v‖ ≤ η_0 / ((N : ℝ) + 1) :=
          (mul_le_of_le_one_left (norm_nonneg v) (boxBump2D_bounds _ _ _).2).trans hv_η.le
        have hsucc : ((k + 1 : ℕ) : ℝ) * (η_0 / ((N : ℝ) + 1)) = (k : ℝ) * (η_0 / ((N : ℝ) + 1)) + η_0 / ((N : ℝ) + 1) := by
          push_cast; ring
        linarith only [hwk_bd u, hbv, hsucc]
      · intro p hp
        have htri : ‖(p.1 : Euc2)‖ ≤ ‖(p.1 : Euc2) - c a₀‖ + ‖c a₀‖ := by
          have : (p.1 : Euc2) = ((p.1 : Euc2) - c a₀) + c a₀ := by abel
          conv_lhs => rw [this]; exact norm_add_le _ _
        rw [hCk'_out p (by linarith only [htri, hp, hc_r a₀, hr_pos]), hCk_col p hp]
      · rintro _ ⟨p, hp, rfl⟩
        by_cases hpc : ‖(p.1 : Euc2) - c a₀‖ ≤ r
        · exact hCk'_V_loc p hpc
        · push Not at hpc; rw [hCk'_out p (by linarith only [hpc, hr_pos])]; exact hCk_V ⟨p, hp, rfl⟩
      · -- Injectivity on `closedBall (c a) (7*r/2) × closedBall 0 (ρ_a/2)`:
        intro a z₁ hz₁ z₂ hz₂ hEq
        rw [hCk'_ext, hCk'_ext] at hEq
        have hsh_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - c a‖ ≤ 7 * r / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ ρ_a / 2 →
            ‖(euc4ToEuc2Prod (normalShear4D (c a₀) r v z)).1 - c a‖ ≤ 7 * r / 2 ∧
            ‖(euc4ToEuc2Prod (normalShear4D (c a₀) r v z)).2‖ ≤ ρk := fun z h1 h2 => by
          unfold normalShear4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          refine ⟨h1, (norm_add_le _ _).trans ?_⟩
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (boxBump2D_bounds _ _ _).1]
          have hbv : boxBump2D (c a₀) r (euc4ToEuc2Prod z).1 * ‖v‖ ≤ ρ_a / 2 :=
            (mul_le_of_le_one_left (norm_nonneg v) (boxBump2D_bounds _ _ _).2).trans hv_ρa.le
          have hρa_le : ρ_a ≤ ρk / 2 := min_le_left _ _
          linarith only [h2, hbv, hρa_le, hρk0]
        have hsh_eq := hCk_inj a (hsh_in z₁ hz₁.1 hz₁.2) (hsh_in z₂ hz₂.1 hz₂.2) hEq
        have hinv := congrArg (normalShear4D (c a₀) r (-v)) hsh_eq
        rwa [normalShear4D_leftInv, normalShear4D_leftInv] at hinv
      · intro a ha l x hx y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · have hv_e : ‖v‖ < εE ⟨a, hlt⟩ l := lt_of_lt_of_le hv_norm
            (Finset.min'_le _ _ (by simp only [s_pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; left; right; exact ⟨(⟨a, hlt⟩, l), rfl⟩))
          have htr := hεE ⟨a, hlt⟩ l v hv_e x hx y hy
          simpa [hCk'_ext] using htr
        · have ha_eq : a = a₀ := Fin.ext heq
          subst ha_eq
          refine htr_of_reg (hUE_open l) (hE_cd l) hx (hKE_sub l hy) fun hyh hgv => ?_
          intro hdet0; apply hv_not_bad; left; rw [mem_iUnion]
          exact ⟨l, y, ⟨⟨hKE_sub l hy, hyh⟩, hdet0⟩, hgv⟩
      · intro a b ha hdist x hx y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
        · have hv_s : ‖v‖ < εS ⟨(a, b), ⟨hlt, hdist⟩⟩ := lt_of_lt_of_le hv_norm
            (Finset.min'_le _ _ (by simp only [s_pos, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]; right; exact ⟨⟨(a, b), ⟨hlt, hdist⟩⟩, rfl⟩))
          have htr := hεS ⟨(a, b), ⟨hlt, hdist⟩⟩ v hv_s x hx y hy
          simpa [hCk'_ext] using htr
        · have ha_eq : a = a₀ := Fin.ext heq
          subst ha_eq
          have hcore'_cd : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
              (fun u : Euc2 => Ck'.disc.extMap (euc2ProdToEuc4 (u, 0))) (Metric.ball (c b) (r / 3)) :=
            (Ck'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
          have hy_open : y ∈ Metric.ball (c b) (r / 3) :=
            Metric.closedBall_subset_ball (by linarith only [hr_pos]) hy
          have hagree : ∀ w ∈ Metric.ball (c b) (r / 3),
              Ck'.disc.extMap (euc2ProdToEuc4 (w, 0)) = Ck.disc.extMap (euc2ProdToEuc4 (w, 0)) := fun w hw => by
            rw [hCk'_ext]
            have hwb : ‖w - c b‖ < r / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have hwa : ‖w - c a₀‖ ≥ 3 * r / 4 := by
              have htri : ‖c a₀ - c b‖ ≤ ‖w - c a₀‖ + ‖w - c b‖ := by
                have : c a₀ - c b = -(w - c a₀) + (w - c b) := by abel
                rw [this]; exact (norm_add_le _ _).trans (by rw [norm_neg])
              linarith only [htri, hdist, hwb, hr_pos]
            have h0 : boxBump2D (c a₀) r w = 0 := boxBump2D_eq_zero_outside hr_pos (fun hb => by
              have : ‖w - c a₀‖ < 3 * r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
              linarith only [this, hwa])
            simp [normalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4, h0]
          refine htr_of_reg Metric.isOpen_ball hcore'_cd hx hy_open fun hyh hgv => ?_
          intro hdet0; apply hv_not_bad; right; rw [mem_iUnion]
          have hfd_eq : fderiv ℝ (fun w => (euc4ToEuc2Prod (inv_a (Ck'.disc.extMap (euc2ProdToEuc4 (w, 0))))).2) y =
              fderiv ℝ (gS b) y := by
            apply Filter.EventuallyEq.fderiv_eq
            filter_upwards [Metric.isOpen_ball.mem_nhds hy_open] with w hw
            simp only [gS, hagree w hw]
          rw [hfd_eq] at hdet0
          rw [hagree y hy_open] at hyh hgv
          exact ⟨b, y, ⟨⟨hy_open, hyh⟩, hdet0⟩, hgv⟩
  -- Step 4: Final assembly at `k = N`!
  obtain ⟨C', ρ', w', hρ'0, hC'_w, hw'_bd, hC'_col, hC'_V, hC'_inj, hC'_trE, hC'_trS⟩ := hind N le_rfl
  have hw'_lt : ∀ u : Euc2, ‖w' u‖ < η_0 := fun u => by
    have h1 : (N : ℝ) < (N : ℝ) + 1 := lt_add_one (N : ℝ)
    have h2 : (N : ℝ) * (η_0 / ((N : ℝ) + 1)) < η_0 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [h1, hη0_pos]
    exact (hw'_bd u).trans_lt h2
  have hC'_core_w : ∀ u : Euc2, C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.disc.extMap (euc2ProdToEuc4 (u, w' u)) := fun u => by
    rw [hC'_w, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add]
  have hC'_core_eq : ∀ u : ClosedD2, C'.disc.core u = C'.disc.extMap (euc2ProdToEuc4 (u.1, 0)) := fun u =>
    (C'.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  -- No collisions involving the outer collar `{1 - δ_col < ‖u‖ ≤ 1}`:
  have hno_outer_self : ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
      (1 - δ_col < ‖x‖ ∨ 1 - δ_col < ‖y‖) →
      C'.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C'.disc.extMap (euc2ProdToEuc4 (y, 0)) := by
    have hsym : ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y → 1 - δ_col < ‖y‖ →
        C'.disc.extMap (euc2ProdToEuc4 (x, 0)) ≠ C'.disc.extMap (euc2ProdToEuc4 (y, 0)) := fun x hx y hy hne hy_out hEq => by
      rw [hC'_core_w, hC'_core_w] at hEq
      have hy_lo : 1 - 2 * δ_bdy ≤ ‖y‖ := by linarith only [hy_out, hδcol_le_half_bdy, hδbdy_pos]
      have hy_hi : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
      by_cases hx_in : ‖x‖ ≤ 1 - 2 * δ_bdy
      · exact hηsep x hx_in y hy_out.le hy_hi (w' x) (w' y)
          ((hw'_lt x).trans_le (min_le_right _ _)) ((hw'_lt y).trans_le (min_le_right _ _)) hEq
      · push Not at hx_in
        have hx_hi : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
        have hzx : euc2ProdToEuc4 (x, w' x) ∈ W_bdy := (hcol_w_in_Wbdy x (w' x) hx_in.le hx_hi (hw'_lt x)).1
        have hzy : euc2ProdToEuc4 (y, w' y) ∈ W_bdy := (hcol_w_in_Wbdy y (w' y) hy_lo hy_hi (hw'_lt y)).1
        have hzeq := hWbdy_inj hzx hzy hEq
        have hxy : x = y := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hne hxy
    intro x hx y hy hne hcase
    rcases hcase with hx_out | hy_out
    · exact Ne.symm (hsym y hy x hx hne.symm hx_out)
    · exact hsym x hx y hy hne hy_out
  have htr_self : ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
      IsManifoldTransverseAt 4 (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0)))
        (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) x y := fun x hx y hy hne hhit => by
    have hx_le : ‖x‖ ≤ 1 - δ_col := by
      by_contra hgt; push Not at hgt; exact hno_outer_self x hx y hy hne (Or.inl hgt) hhit
    have hy_le : ‖y‖ ≤ 1 - δ_col := by
      by_contra hgt; push Not at hgt; exact hno_outer_self x hx y hy hne (Or.inr hgt) hhit
    rcases mem_iUnion.mp (hK_cover (mem_closedBall_zero_iff.mpr hx_le)) with ⟨a, hxa⟩
    rcases mem_iUnion.mp (hK_cover (mem_closedBall_zero_iff.mpr hy_le)) with ⟨b, hyb⟩
    by_cases hdist : 2 * r ≤ ‖c a - c b‖
    · exact hC'_trS a b a.2 hdist x hxa y hyb hhit
    · push Not at hdist
      have hxa' : ‖x - c a‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxa
      have hyb' : ‖y - c b‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hyb
      have hya : ‖y - c a‖ ≤ 7 * r / 2 := by
        have htri : ‖y - c a‖ ≤ ‖y - c b‖ + ‖c a - c b‖ := by
          have : y - c a = (y - c b) - (c a - c b) := by abel
          rw [this]; exact norm_sub_le _ _
        linarith only [htri, hyb', hdist, hr_pos]
      have hzeq := hC'_inj a (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith only [hxa', hr_pos], by rw [norm_zero]; exact hρ'0.le⟩)
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hya, by rw [norm_zero]; exact hρ'0.le⟩) hhit
      have hxy : x = y := by
        have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
      exact False.elim (hne hxy)
  have htr_E : ∀ l : Fin L, ∀ x ∈ ClosedD2, ∀ y ∈ KE l,
      IsManifoldTransverseAt 4 (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) (E l) x y := fun l x hx y hy hhit => by
    by_cases hx_le : ‖x‖ ≤ 1 - δ_col
    · rcases mem_iUnion.mp (hK_cover (mem_closedBall_zero_iff.mpr hx_le)) with ⟨a, hxa⟩
      exact hC'_trE a a.2 l x hxa y hy hhit
    · push Not at hx_le
      rw [hC'_core_w] at hhit
      have hx_lo : 1 - 2 * δ_bdy ≤ ‖x‖ := by linarith only [hx_le, hδcol_le_half_bdy, hδbdy_pos]
      have hx_hi : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
      have hnot := (hcol_w_in_Wbdy x (w' x) hx_lo hx_hi (hw'_lt x)).2
      exact False.elim (hnot (mem_iUnion.mpr ⟨l, y, hy, hhit.symm⟩))
  have hcore'_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
      (fun u : Euc2 => C'.disc.extMap (euc2ProdToEuc4 (u, 0))) Set.univ :=
    (C'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
  have hfin_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    let Big : Set (Euc2 × Euc2) :=
      ⋃ p : {p : Fin N × Fin N // 2 * r ≤ ‖c p.1 - c p.2‖},
        {q : Euc2 × Euc2 | q.1 ∈ Metric.closedBall (c p.1.1) (r / 6) ∧ q.2 ∈ Metric.closedBall (c p.1.2) (r / 6) ∧
          C'.disc.extMap (euc2ProdToEuc4 (q.1, 0)) = C'.disc.extMap (euc2ProdToEuc4 (q.2, 0))}
    have hBig_fin : Big.Finite := Set.finite_iUnion fun p =>
      finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
        (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hcore'_sm
        (isCompact_closedBall _ _) isOpen_univ (subset_univ _) hcore'_sm
        (hC'_trS p.1.1 p.1.2 p.1.1.2 p.2)
    have hsub : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2} ⊆
        (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) ⁻¹' Big := by
      rintro ⟨x, y⟩ ⟨hne, hEq⟩
      rw [hC'_core_eq, hC'_core_eq] at hEq
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hx_le : ‖x.1‖ ≤ 1 - δ_col := by
        by_contra hgt; push Not at hgt; exact hno_outer_self x.1 x.2 y.1 y.2 hne' (Or.inl hgt) hEq
      have hy_le : ‖y.1‖ ≤ 1 - δ_col := by
        by_contra hgt; push Not at hgt; exact hno_outer_self x.1 x.2 y.1 y.2 hne' (Or.inr hgt) hEq
      rcases mem_iUnion.mp (hK_cover (mem_closedBall_zero_iff.mpr hx_le)) with ⟨a, hxa⟩
      rcases mem_iUnion.mp (hK_cover (mem_closedBall_zero_iff.mpr hy_le)) with ⟨b, hyb⟩
      have hdist : 2 * r ≤ ‖c a - c b‖ := by
        by_contra hlt; push Not at hlt
        have hxa' : ‖x.1 - c a‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hxa
        have hyb' : ‖y.1 - c b‖ ≤ r / 6 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hyb
        have hya : ‖y.1 - c a‖ ≤ 7 * r / 2 := by
          have htri : ‖y.1 - c a‖ ≤ ‖y.1 - c b‖ + ‖c a - c b‖ := by
            have : y.1 - c a = (y.1 - c b) - (c a - c b) := by abel
            rw [this]; exact norm_sub_le _ _
          linarith only [htri, hyb', hlt, hr_pos]
        have hzeq := hC'_inj a (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith only [hxa', hr_pos], by rw [norm_zero]; exact hρ'0.le⟩)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hya, by rw [norm_zero]; exact hρ'0.le⟩) hEq
        have hxy : x.1 = y.1 := by
          have := congrArg (fun z => (euc4ToEuc2Prod z).1) hzeq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hne' hxy
      exact mem_iUnion.mpr ⟨⟨(a, b), hdist⟩, hxa, hyb, hEq⟩
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) := fun p q h => by
      cases p; cases q; simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    exact (hBig_fin.preimage hinj.injOn).subset hsub
  have hfin_E : ∀ l : Fin L, {p : ClosedD2 × Euc2 | p.2 ∈ KE l ∧ C'.disc.core p.1 = E l p.2}.Finite := fun l => by
    have hfin := finite_manifold_transverse_intersections (by omega : 2 + 2 = 4)
      (isCompact_closedBall (0 : Euc2) 1) isOpen_univ (subset_univ _) hcore'_sm
      (hKE_cpt l) (hUE_open l) (hKE_sub l) (hE_cd l) (htr_E l)
    have hinj : Function.Injective (fun p : ClosedD2 × Euc2 => (p.1.1, p.2)) := fun p q h => by
      cases p; cases q; simp only [Prod.mk.injEq] at h; exact Prod.ext (Subtype.ext h.1) h.2
    refine (hfin.preimage hinj.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hy, hEq⟩
    exact ⟨x.2, hy, (hC'_core_eq x).symm.trans hEq⟩
  exact ⟨C', 1 - δ_col / 2, by linarith only [hδcol_pos], hC'_col, hC'_V, htr_self, hfin_self, htr_E, hfin_E⟩

end CapNormalBumpTransversality

/-! ## Part 3 — Immersed Cap Arc-Tube Embedding & Simultaneous Thinning Disjointness -/

section CapArcTubeEmbedding

/-- **Open Bijective Neighborhood of `handleToEuc4 '' univ` for any `SmoothCap4D b`**:
Extracts an open set `U ⊆ Euc4` containing `handleToEuc4 '' Set.univ` on which
`fderiv (chartAt ∘ C.disc.extMap)` is everywhere bijective. -/
lemma SmoothCap4D.exists_open_bij_nhds
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    ∃ U : Set Euc4, IsOpen U ∧ handleToEuc4 '' Set.univ ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
  let U_all : Set Euc4 := {z : Euc4 | Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
  refine ⟨interior U_all, isOpen_interior, ?_, fun _ hz => interior_subset hz⟩
  rintro _ ⟨p, -, rfl⟩
  let z₀ := handleToEuc4 p
  let e := chartAt Euc4 (C.disc.extMap z₀)
  have hU : IsOpen (C.disc.extMap ⁻¹' e.source) := e.open_source.preimage C.disc.contMDiff_extMap.continuous
  have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) (C.disc.extMap ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
        C.disc.contMDiff_extMap.contMDiffOn fun _ hz => hz)
  have hdet_open : IsOpen ((C.disc.extMap ⁻¹' e.source) ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0}) := by
    have hcont_fd := hcd.continuousOn_fderiv_of_isOpen hU (by simp)
    have hcont_det : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) (C.disc.extMap ⁻¹' e.source) :=
      (ContinuousOn.matrix_det (continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
          ((ContinuousLinearMap.apply ℝ Euc4 ((EuclideanSpace.basisFun (Fin 4) ℝ) j)).continuous.comp_continuousOn hcont_fd))).congr
        fun z _ => (LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis _).symm
    exact hcont_det.isOpen_inter_preimage hU isOpen_ne
  refine mem_interior.mpr ⟨_, fun z hzin => ?_, hdet_open, ⟨mem_chart_source Euc4 _, (det_ne_zero_iff_bijective _).mpr (C.bij_fderiv p)⟩⟩
  have hbij_e := (det_ne_zero_iff_bijective _).mp hzin.2
  let ez := chartAt Euc4 (C.disc.extMap z)
  have htrans_cd : ContDiffAt ℝ ∞ (ez ∘ e.symm) (e (C.disc.extMap z)) :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (ez.open_source.mem_nhds (by rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _))).comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hzin.1))))
  have htrans_inv_cd : ContDiffAt ℝ ∞ (e ∘ ez.symm) (ez (C.disc.extMap z)) :=
    contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (by rw [ez.left_inv (mem_chart_source Euc4 _)]; exact hzin.1))).comp _
      ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (ez.open_target.mem_nhds (ez.map_source (mem_chart_source Euc4 _)))))
  have htrans_bij : Function.Bijective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := by
    have hev : (e ∘ ez.symm) ∘ (ez ∘ e.symm) =ᶠ[𝓝 (e (C.disc.extMap z))] id := by
      have hopen' := e.continuousOn_symm.isOpen_inter_preimage e.open_target ez.open_source
      filter_upwards [hopen'.mem_nhds ⟨e.map_source hzin.1, by change e.symm (e (C.disc.extMap z)) ∈ ez.source; rw [e.left_inv hzin.1]; exact mem_chart_source Euc4 _⟩] with y hy
      simp only [Function.comp_apply, id_eq]; rw [ez.left_inv hy.2, e.right_inv hy.1]
    have h1 : (ez ∘ e.symm) (e (C.disc.extMap z)) = ez (C.disc.extMap z) := by simp only [Function.comp_apply, e.left_inv hzin.1]
    have hcomp_id : (fderiv ℝ (e ∘ ez.symm) (ez (C.disc.extMap z))).comp (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) =
        ContinuousLinearMap.id ℝ Euc4 :=
      (((h1 ▸ (htrans_inv_cd.differentiableAt (by simp)).hasFDerivAt).comp (e (C.disc.extMap z))
        (htrans_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
    have hinj : Function.Injective (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))) := fun x y h => by
      have hx := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x) hcomp_id
      have hy := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L y) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx hy
      rw [← hx, h, hy]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev_z : (ez ∘ e.symm) ∘ (e ∘ C.disc.extMap) =ᶠ[𝓝 z] (ez ∘ C.disc.extMap) := by
    filter_upwards [hU.mem_nhds hzin.1] with w hw; simp only [Function.comp_apply, e.left_inv hw]
  have hfd_z : fderiv ℝ (ez ∘ C.disc.extMap) z =
      (fderiv ℝ (ez ∘ e.symm) (e (C.disc.extMap z))).comp (fderiv ℝ (e ∘ C.disc.extMap) z) :=
    (((htrans_cd.differentiableAt (by simp)).hasFDerivAt.comp z
      ((hcd.contDiffAt (hU.mem_nhds hzin.1)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_z.symm).fderiv.symm
  rw [hfd_z]; exact htrans_bij.comp hbij_e

/-- Helper: Euclidean distance between `euc2ProdToEuc4 (u₁, w₁)` and `euc2ProdToEuc4 (u₂, w₂)`. -/
lemma norm_euc2ProdToEuc4_sub_le (u₁ w₁ u₂ w₂ : Euc2) :
    ‖euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)‖ ≤ ‖u₁ - u₂‖ + ‖w₁ - w₂‖ := by
  have hsq : ‖euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)‖ ^ 2 = ‖u₁ - u₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp [euc2ProdToEuc4]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (u₁, w₁) - euc2ProdToEuc4 (u₂, w₂)),
    norm_nonneg (u₁ - u₂), norm_nonneg (w₁ - w₂)]

/-- **Immersed Cap Arc-Tube Embedding (`exists_cap_arc_tube_emb`)**:
Given ANY `C : SmoothCap4D b` and smooth embedded arc `γ : [0, 1] → ClosedD2` (`γ([0, 1)) ⊂ OpenD2`,
`‖γ 1‖ = 1`) along which `C.disc.core` has no self-double points, yields uniform thresholds
`r_min ∈ (0, 1)` and `ρ_max ∈ (0, 1]` AND an open neighborhood `U_arc` of `γ '' Icc 0 1` such that
for **ANY** `r_thin ∈ [r_min, 1)` and **ANY** `ρ_thin ∈ (0, ρ_max]`, the thinned cap
`C' := C.thinNormal hρ0 hρ1 hr0 hr1` (which preserves 100% unthinned normal scale on
`[(1 + r_thin)/2, 1] × ClosedD2`!) admits a smooth open diffeomorphism `(W_tube, C'.disc.extMap, inv_tube)`
covering `(γ '' Icc 0 1) × ClosedD2` with **ZERO other-sheet collisions** against `C'`! -/
theorem exists_cap_arc_tube_emb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_open : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ t‖ < 1) (hγ_end : ‖γ 1‖ = 1)
    (hγ_no_self : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2, γ t ≠ y →
      C.disc.extMap (euc2ProdToEuc4 (γ t, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (y, 0))) :
    ∃ (r_min ρ_max : ℝ) (U_arc : Set Euc2),
      0 < r_min ∧ r_min < 1 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      IsOpen U_arc ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc ∧
      ∀ (r_thin ρ_thin : ℝ) (hr_ge : r_min ≤ r_thin) (hr1 : r_thin < 1)
        (hρ0 : 0 < ρ_thin) (hρ_le : ρ_thin ≤ ρ_max),
        let C' : SmoothCap4D b := C.thinNormal hρ0 (hρ_le.trans (by linarith only [hρ_le, show ρ_max ≤ 1 from ‹_›]))
          (lt_of_lt_of_le ‹0 < r_min› hr_ge) hr1
        ∃ (W_tube : Set Euc4) (inv_tube : M → Euc4),
          IsOpen W_tube ∧ IsOpen (C'.disc.extMap '' W_tube) ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C'.disc.extMap W_tube ∧
          ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_tube (C'.disc.extMap '' W_tube) ∧
          (∀ z ∈ W_tube, inv_tube (C'.disc.extMap z) = z) ∧
          (∀ y ∈ C'.disc.extMap '' W_tube, C'.disc.extMap (inv_tube y) = y) ∧
          (∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 → euc2ProdToEuc4 (u, w) ∈ W_tube) ∧
          (∀ z ∈ W_tube, (euc4ToEuc2Prod z).1 ∈ U_arc → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → ∀ p : StandardHandle,
            C'.disc.extMap z = C'.disc.framing p → handleToEuc4 p = z) := by
  classical
  let A : Set Euc2 := γ '' Set.Icc (0 : ℝ) 1
  have hA_cpt : IsCompact A := isCompact_Icc.image hγ_cd.continuous
  have hA_sub_D2 : A ⊆ ClosedD2 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_closedBall_zero_iff]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hγ_end.le
    · exact (hγ_open t ⟨ht.1, hlt⟩).le
  -- Compact set `K₁ := (A × {0}) ∪ ({γ 1} × ClosedD2)` on which `C.disc.extMap` is injective!
  let K1 : Set Euc4 :=
    euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ({γ 1} ×ˢ ClosedD2))
  have hK1_cpt : IsCompact K1 :=
    ((hA_cpt.prod isCompact_singleton).union (isCompact_singleton.prod (isCompact_closedBall _ _))).image
      euc2ProdToEuc4CLM.continuous
  have hK1_sub_H : K1 ⊆ handleToEuc4 '' Set.univ := by
    rintro _ ⟨⟨u, w⟩, hmem, rfl⟩
    rcases hmem with ⟨hu, rfl⟩ | ⟨rfl, hw⟩
    · exact ⟨(⟨u, hA_sub_D2 hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    · exact ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨w, hw⟩), trivial, rfl⟩
  have hK1_inj : Set.InjOn C.disc.extMap K1 := by
    rintro _ ⟨⟨u₁, w₁⟩, h1, rfl⟩ _ ⟨⟨u₂, w₂⟩, h2, rfl⟩ hEq
    have hcase_bdy : ∀ (u_a : Euc2), u_a ∈ A → ∀ (w_b : Euc2), w_b ∈ ClosedD2 →
        C.disc.extMap (euc2ProdToEuc4 (u_a, 0)) = C.disc.extMap (euc2ProdToEuc4 (γ 1, w_b)) →
        euc2ProdToEuc4 (u_a, 0) = euc2ProdToEuc4 (γ 1, w_b) := fun u_a ⟨t, ht, htu⟩ w_b hw_b hE => by
      subst htu
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · let p₁ : attachingRegion := ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hγ_end⟩
        let p₂ : attachingRegion := ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨w_b, hw_b⟩), mem_sphere_zero_iff_norm.mpr hγ_end⟩
        have hbEq : b.map p₁ = b.map p₂ := by
          rw [← C.disc.agrees_boundary p₁, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact hE
        have hpEq := b.isEmbedding.injective hbEq
        exact congrArg (fun p : attachingRegion => handleToEuc4 p.1) hpEq
      · let q : StandardHandle := (⟨γ t, mem_closedBall_zero_iff.mpr (hγ_open t ⟨ht.1, hlt⟩).le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let p₂ : attachingRegion := ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨w_b, hw_b⟩), mem_sphere_zero_iff_norm.mpr hγ_end⟩
        have hfb : C.disc.framing q = b.map p₂ := by
          rw [← C.disc.extMap_eq q, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq]; exact hE
        exact False.elim (Set.disjoint_left.mp C.open_disj_bdy ⟨q, mem_ball_zero_iff.mpr (hγ_open t ⟨ht.1, hlt⟩), hfb⟩ ⟨p₂, rfl⟩)
    rcases h1 with ⟨hu₁, rfl⟩ | ⟨rfl, hw₁⟩
    · rcases h2 with ⟨hu₂, rfl⟩ | ⟨rfl, hw₂⟩
      · rcases hu₁ with ⟨t₁, ht₁, rfl⟩
        by_cases hne : γ t₁ = u₂
        · rw [hne]
        · exact False.elim (hγ_no_self t₁ ht₁ u₂ (hA_sub_D2 hu₂) hne hEq)
      · exact hcase_bdy u₁ hu₁ w₂ hw₂ hEq
    · rcases h2 with ⟨hu₂, rfl⟩ | ⟨rfl, hw₂⟩
      · exact (hcase_bdy u₂ hu₂ w₁ hw₁ hEq.symm).symm
      · let p₁ : attachingRegion := ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨w₁, hw₁⟩), mem_sphere_zero_iff_norm.mpr hγ_end⟩
        let p₂ : attachingRegion := ⟨(⟨γ 1, mem_closedBall_zero_iff.mpr hγ_end.le⟩, ⟨w₂, hw₂⟩), mem_sphere_zero_iff_norm.mpr hγ_end⟩
        have hbEq : b.map p₁ = b.map p₂ := by
          rw [← C.disc.agrees_boundary p₁, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact hEq
        exact congrArg (fun p : attachingRegion => handleToEuc4 p.1) (b.isEmbedding.injective hbEq)
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := C.exists_open_bij_nhds
  obtain ⟨W0, inv0, hW0_open, hK1_W0, -, -, hFW0_open, hinv0_cd, hleft0, hright0⟩ :=
    exists_open_diffeo_of_compact_injOn hUbij_open hK1_cpt (hK1_sub_H.trans hUbij_sub)
      C.disc.contMDiff_extMap.contMDiffOn hUbij hK1_inj
  obtain ⟨η_W, hηW_pos, hηW_sub⟩ := hK1_cpt.exists_thickening_subset_open hW0_open hK1_W0
  -- Choose `δ_t > 0` so `‖γ t - γ 1‖ < η_W / 4` on `[1 - δ_t, 1]`, and `r_inner < 1` bounding `‖γ t‖` on `[0, 1 - δ_t]`:
  obtain ⟨δ_t0, hδt0_pos, hδt0⟩ := Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt (η_W / 4) (by positivity)
  let δ_t : ℝ := min (δ_t0 / 2) (1 / 2)
  have hδt_pos : 0 < δ_t := lt_min (by positivity) (by norm_num)
  have hδt_le : δ_t ≤ 1 / 2 := min_le_right _ _
  have hγ_tail : ∀ t ∈ Set.Icc (1 - δ_t) 1, ‖γ t - γ 1‖ < η_W / 4 := fun t ht => by
    have hdt : dist t 1 < δ_t0 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [ht.2])]
      have : δ_t ≤ δ_t0 / 2 := min_le_left _ _
      linarith only [ht.1, this, hδt0_pos]
    simpa [dist_eq_norm] using hδt0 hdt
  have hhead_cpt : IsCompact ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)) :=
    isCompact_Icc.image (continuous_norm.comp hγ_cd.continuous)
  have hhead_ne : ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)).Nonempty :=
    ⟨‖γ 0‖, 0, ⟨le_rfl, by linarith only [hδt_le]⟩, rfl⟩
  obtain ⟨r_inner, ⟨t_max, ht_max, hr_inner_eq⟩, hr_inner_max⟩ := hhead_cpt.exists_isMaxOn hhead_ne continuousOn_id
  have hr_inner_lt : r_inner < 1 := by
    rw [← hr_inner_eq]; exact hγ_open t_max ⟨ht_max.1, by linarith only [ht_max.2, hδt_pos]⟩
  -- Nested open neighborhoods `U_arc ⊂ U_tube` of `A`!
  let δ_u : ℝ := min (η_W / 4) ((1 - r_inner) / 4)
  have hδu_pos : 0 < δ_u := lt_min (by positivity) (by linarith only [hr_inner_lt])
  let U_arc : Set Euc2 := Metric.thickening (δ_u / 2) A
  let U_tube : Set Euc2 := Metric.thickening δ_u A
  have hUarc_open : IsOpen U_arc := Metric.isOpen_thickening
  have hA_Uarc : A ⊆ U_arc := Metric.self_subset_thickening (by positivity) A
  -- Compact outer complement `K_out := ClosedD2 \ U_arc` and `K2 := (K_out × {0}) ∪ ((K_out ∩ S¹) × ClosedD2)`:
  let K_out : Set Euc2 := ClosedD2 \ U_arc
  have hKout_cpt : IsCompact K_out := (isCompact_closedBall _ _).diff hUarc_open
  have hKoutS1_cpt : IsCompact (K_out ∩ Metric.sphere (0 : Euc2) 1) :=
    hKout_cpt.inter_right (isClosed_sphere (x := (0 : Euc2)) (ε := 1))
  let K2 : Set Euc4 :=
    euc2ProdToEuc4 '' ((K_out ×ˢ {(0 : Euc2)}) ∪ ((K_out ∩ Metric.sphere (0 : Euc2) 1) ×ˢ ClosedD2))
  have hK2_cpt : IsCompact K2 :=
    ((hKout_cpt.prod isCompact_singleton).union (hKoutS1_cpt.prod (isCompact_closedBall _ _))).image
      euc2ProdToEuc4CLM.continuous
  have hK1_K2_disj : ∀ z₁ ∈ K1, ∀ z₂ ∈ K2, C.disc.extMap z₁ ≠ C.disc.extMap z₂ := by
    rintro _ ⟨⟨u₁, w₁⟩, h1, rfl⟩ _ ⟨⟨u₂, w₂⟩, h2, rfl⟩ hEq
    have hu2_notA : u₂ ∉ A := by
      rcases h2 with ⟨hu2, _⟩ | ⟨hu2, _⟩
      · exact fun hA => hu2.2 (hA_Uarc hA)
      · exact fun hA => hu2.1.2 (hA_Uarc hA)
    have hcase_open_bdy : ∀ (u_o : Euc2), ‖u_o‖ < 1 → ∀ (u_s w_s : Euc2), ‖u_s‖ = 1 → ‖w_s‖ ≤ 1 →
        C.disc.extMap (euc2ProdToEuc4 (u_o, 0)) ≠ C.disc.extMap (euc2ProdToEuc4 (u_s, w_s)) :=
      fun u_o huo u_s w_s hus hws hE => by
        let q : StandardHandle := (⟨u_o, mem_closedBall_zero_iff.mpr huo.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let p : attachingRegion := ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hus.le⟩, ⟨w_s, mem_closedBall_zero_iff.mpr hws⟩), mem_sphere_zero_iff_norm.mpr hus⟩
        have hfb : C.disc.framing q = b.map p := by
          rw [← C.disc.extMap_eq q, ← C.disc.agrees_boundary p, ← C.disc.extMap_eq]; exact hE
        exact Set.disjoint_left.mp C.open_disj_bdy ⟨q, mem_ball_zero_iff.mpr huo, hfb⟩ ⟨p, rfl⟩
    have hcase_bdy_bdy : ∀ (u₁' w₁' u₂' w₂' : Euc2), ‖u₁'‖ = 1 → ‖w₁'‖ ≤ 1 → ‖u₂'‖ = 1 → ‖w₂'‖ ≤ 1 →
        u₁' ≠ u₂' → C.disc.extMap (euc2ProdToEuc4 (u₁', w₁')) ≠ C.disc.extMap (euc2ProdToEuc4 (u₂', w₂')) :=
      fun u₁' w₁' u₂' w₂' h1n h1w h2n h2w hne hE => by
        let p₁ : attachingRegion := ⟨(⟨u₁', mem_closedBall_zero_iff.mpr h1n.le⟩, ⟨w₁', mem_closedBall_zero_iff.mpr h1w⟩), mem_sphere_zero_iff_norm.mpr h1n⟩
        let p₂ : attachingRegion := ⟨(⟨u₂', mem_closedBall_zero_iff.mpr h2n.le⟩, ⟨w₂', mem_closedBall_zero_iff.mpr h2w⟩), mem_sphere_zero_iff_norm.mpr h2n⟩
        have hbEq : b.map p₁ = b.map p₂ := by
          rw [← C.disc.agrees_boundary p₁, ← C.disc.agrees_boundary p₂, ← C.disc.extMap_eq, ← C.disc.extMap_eq]; exact hE
        have hpEq := b.isEmbedding.injective hbEq
        exact hne (congrArg (fun p : attachingRegion => (p.1.1 : Euc2)) hpEq)
    rcases h1 with ⟨⟨t₁, ht₁, rfl⟩, rfl⟩ | ⟨rfl, hw₁⟩
    · rcases h2 with ⟨hu2, rfl⟩ | ⟨⟨hu2, hu2S⟩, hw2⟩
      · exact hγ_no_self t₁ ht₁ u₂ hu2.1 (fun h => hu2_notA (h ▸ ⟨t₁, ht₁, rfl⟩)) hEq
      · rcases eq_or_lt_of_le ht₁.2 with rfl | hlt
        · exact hcase_bdy_bdy (γ 1) 0 u₂ w₂ hγ_end (by simp) (mem_sphere_zero_iff_norm.mp hu2S)
            (mem_closedBall_zero_iff.mp hw2) (fun h => hu2_notA (h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) hEq
        · exact hcase_open_bdy (γ t₁) (hγ_open t₁ ⟨ht₁.1, hlt⟩) u₂ w₂ (mem_sphere_zero_iff_norm.mp hu2S)
            (mem_closedBall_zero_iff.mp hw2) hEq
    · rcases h2 with ⟨hu2, rfl⟩ | ⟨⟨hu2, hu2S⟩, hw2⟩
      · by_cases hlt : ‖u₂‖ < 1
        · exact (hcase_open_bdy u₂ hlt (γ 1) w₁ hγ_end (mem_closedBall_zero_iff.mp hw₁)) hEq.symm
        · have hu2n : ‖u₂‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu2.1) (not_lt.mp hlt)
          exact hcase_bdy_bdy (γ 1) w₁ u₂ 0 hγ_end (mem_closedBall_zero_iff.mp hw₁) hu2n (by simp)
            (fun h => hu2_notA (h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) hEq
      · exact hcase_bdy_bdy (γ 1) w₁ u₂ w₂ hγ_end (mem_closedBall_zero_iff.mp hw₁) (mem_sphere_zero_iff_norm.mp hu2S)
          (mem_closedBall_zero_iff.mp hw2) (fun h => hu2_notA (h ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)) hEq
  let U_ne : Set (Euc4 × Euc4) :=
    (fun p : Euc4 × Euc4 => (C.disc.extMap p.1, C.disc.extMap p.2)) ⁻¹' (Set.diagonal M)ᶜ
  have hUne_open : IsOpen U_ne := isClosed_diagonal.isOpen_compl.preimage
    ((C.disc.contMDiff_extMap.continuous.comp continuous_fst).prodMk (C.disc.contMDiff_extMap.continuous.comp continuous_snd))
  obtain ⟨η_sep, hηsep_pos, hηsep_sub⟩ := (hK1_cpt.prod hK2_cpt).exists_thickening_subset_open hUne_open
    fun p hp => hK1_K2_disj p.1 hp.1 p.2 hp.2
  let η : ℝ := min η_W η_sep
  have hη_pos : 0 < η := lt_min hηW_pos hηsep_pos
  -- Shrink `U_arc' ⊂ U_tube'` to match `η`:
  let δ_u' : ℝ := min (η / 4) (min δ_u ((1 - r_inner) / 4))
  have hδu'_pos : 0 < δ_u' := lt_min (by positivity) (lt_min hδu_pos (by linarith only [hr_inner_lt]))
  -- Also tighten `δ_t'` for `η / 4`!
  obtain ⟨δ_t1, hδt1_pos, hδt1⟩ := Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt (η / 4) (by positivity)
  let δ_t' : ℝ := min (δ_t1 / 2) δ_t
  have hδt'_pos : 0 < δ_t' := lt_min (by positivity) hδt_pos
  have hγ_tail' : ∀ t ∈ Set.Icc (1 - δ_t') 1, ‖γ t - γ 1‖ < η / 4 := fun t ht => by
    have hdt : dist t 1 < δ_t1 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [ht.2])]
      have : δ_t' ≤ δ_t1 / 2 := min_le_left _ _
      linarith only [ht.1, this, hδt1_pos]
    simpa [dist_eq_norm] using hδt1 hdt
  have hhead'_cpt : IsCompact ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t')) :=
    isCompact_Icc.image (continuous_norm.comp hγ_cd.continuous)
  have hhead'_ne : ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t')).Nonempty :=
    ⟨‖γ 0‖, 0, ⟨le_rfl, by have : δ_t' ≤ δ_t := min_le_right _ _; linarith only [this, hδt_le]⟩, rfl⟩
  obtain ⟨r_in', ⟨t_m', ht_m', hrm'_eq⟩, hrm'_max⟩ := hhead'_cpt.exists_isMaxOn hhead'_ne continuousOn_id
  have hrin'_lt : r_in' < 1 := by
    rw [← hrm'_eq]; exact hγ_open t_m' ⟨ht_m'.1, by linarith only [ht_m'.2, hδt'_pos]⟩
  let δ_2 : ℝ := min (η / 4) (min (δ_u / 4) ((1 - r_in') / 4))
  have hδ2_pos : 0 < δ_2 := lt_min (by positivity) (lt_min (by positivity) (by linarith only [hrin'_lt]))
  let r_min : ℝ := max (1 / 2) (max (1 - δ_2 / 2) (max (1 - (1 - r_inner) / 4) (1 - (1 - r_in') / 4)))
  have hrmin_pos : 0 < r_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrmin_lt1 : r_min < 1 := max_lt (by norm_num) (max_lt (by linarith only [hδ2_pos]) (max_lt (by linarith only [hr_inner_lt]) (by linarith only [hrin'_lt])))
  let ρ_max : ℝ := min 1 (η / 4)
  have hρmax_pos : 0 < ρ_max := lt_min zero_lt_one (by positivity)
  have hρmax_le1 : ρ_max ≤ 1 := min_le_left _ _
  refine ⟨r_min, ρ_max, Metric.thickening δ_2 A, hrmin_pos, hrmin_lt1, hρmax_pos, hρmax_le1,
    Metric.isOpen_thickening, Metric.self_subset_thickening hδ2_pos A, ?_⟩
  intro r_thin ρ_thin hr_ge hr1 hρ0 hρ_le
  have hρ1 : ρ_thin ≤ 1 := hρ_le.trans hρmax_le1
  have hr0 : 0 < r_thin := lt_of_lt_of_le hrmin_pos hr_ge
  let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 hr0 hr1
  let W_tube : Set Euc4 := thinNormalMap4D ρ_thin r_thin ⁻¹' W0
  let inv_tube : M → Euc4 := thinNormalInv4D ρ_thin r_thin ∘ inv0
  have hT_cd : ContDiff ℝ ∞ (thinNormalMap4D ρ_thin r_thin) := contDiff_thinNormalMap4D hr0 hr1
  have hTi_cd : ContDiff ℝ ∞ (thinNormalInv4D ρ_thin r_thin) := contDiff_thinNormalInv4D hρ0 hρ1 hr0 hr1
  have hWt_open : IsOpen W_tube := hW0_open.preimage hT_cd.continuous
  have hImg_eq : C'.disc.extMap '' W_tube = C.disc.extMap '' W0 := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨thinNormalMap4D ρ_thin r_thin z, hz, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨thinNormalInv4D ρ_thin r_thin w, ?_, ?_⟩
      · change thinNormalMap4D ρ_thin r_thin (thinNormalInv4D ρ_thin r_thin w) ∈ W0
        rwa [thinNormalMap4D_rightInv hρ0 hρ1]
      · change C.disc.extMap (thinNormalMap4D ρ_thin r_thin (thinNormalInv4D ρ_thin r_thin w)) = C.disc.extMap w
        rw [thinNormalMap4D_rightInv hρ0 hρ1]
  have hthin_in_W0 : ∀ u : Euc2, u ∈ U_tube → ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      thinNormalMap4D ρ_thin r_thin (euc2ProdToEuc4 (u, w)) ∈ Metric.thickening η_W K1 := fun u hu hu1 w hw1 => by
    rcases Metric.mem_thickening_iff.mp hu with ⟨_, ⟨t, ht, rfl⟩, hut⟩
    rw [dist_eq_norm] at hut
    have hδu_ηW : δ_u ≤ η_W / 4 := min_le_left _ _
    have hδu_r : δ_u ≤ (1 - r_inner) / 4 := min_le_right _ _
    have hρ_ηW : ρ_thin ≤ η_W / 4 := (hρ_le.trans (min_le_right _ _)).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    by_cases hle : ‖u‖ ≤ r_thin
    · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ t, 0), ⟨(γ t, 0), Or.inl ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (ρ_thin • w) (γ t) 0
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
      nlinarith only [h1, hut, hδu_ηW, hρ_ηW, hρ0, hw1, hηW_pos]
    · push Not at hle
      have hgt_rin : r_inner < ‖γ t‖ := by
        have htri : ‖u‖ ≤ ‖γ t‖ + ‖u - γ t‖ := by
          have : u = γ t + (u - γ t) := by abel
          conv_lhs => rw [this]; exact norm_add_le _ _
        have hrm : 1 - (1 - r_inner) / 4 ≤ r_thin :=
          (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr_ge))
        linarith only [htri, hle, hrm, hut, hδu_r, hr_inner_lt]
      have ht_tail : 1 - δ_t ≤ t := by
        by_contra hlt; push Not at hlt
        have hle_m : ‖γ t‖ ≤ r_inner := hr_inner_max ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
        linarith only [hle_m, hgt_rin]
      have hγ1 := hγ_tail t ⟨ht_tail, ht.2⟩
      let s : ℝ := thinNormalScale ρ_thin r_thin ‖u‖
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsw1 : ‖s • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, hw1]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ 1, s • w),
        ⟨(γ 1, s • w), Or.inr ⟨rfl, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold thinNormalMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (s • w) (γ 1) (s • w)
      rw [sub_self, norm_zero, add_zero] at h1
      have htri : ‖u - γ 1‖ ≤ ‖u - γ t‖ + ‖γ t - γ 1‖ := by
        have : u - γ 1 = (u - γ t) + (γ t - γ 1) := by abel
        rw [this]; exact norm_add_le _ _
      linarith only [h1, htri, hut, hγ1, hδu_ηW, hηW_pos]
  have hthin_in_K1 : ∀ u : Euc2, u ∈ Metric.thickening δ_2 A → ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
      thinNormalMap4D ρ_thin r_thin (euc2ProdToEuc4 (u, w)) ∈ Metric.thickening η K1 := fun u hu hu1 w hw1 => by
    rcases Metric.mem_thickening_iff.mp hu with ⟨_, ⟨t, ht, rfl⟩, hut⟩
    rw [dist_eq_norm] at hut
    have hδ2_η : δ_2 ≤ η / 4 := min_le_left _ _
    have hδ2_r : δ_2 ≤ (1 - r_in') / 4 := (min_le_right _ _).trans (min_le_right _ _)
    by_cases hle : ‖u‖ ≤ r_thin
    · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ t, 0), ⟨(γ t, 0), Or.inl ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (ρ_thin • w) (γ t) 0
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
      have hρ_η : ρ_thin ≤ η / 4 := hρ_le.trans (min_le_right _ _)
      nlinarith only [h1, hut, hδ2_η, hρ_η, hρ0, hw1, hη_pos]
    · push Not at hle
      have hgt_rin : r_in' < ‖γ t‖ := by
        have htri : ‖u‖ ≤ ‖γ t‖ + ‖u - γ t‖ := by
          have : u = γ t + (u - γ t) := by abel
          conv_lhs => rw [this]; exact norm_add_le _ _
        have hrm : 1 - (1 - r_in') / 4 ≤ r_thin :=
          (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hr_ge))
        linarith only [htri, hle, hrm, hut, hδ2_r, hrin'_lt]
      have ht_tail : 1 - δ_t' ≤ t := by
        by_contra hlt; push Not at hlt
        have hle_m : ‖γ t‖ ≤ r_in' := hrm'_max ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩
        linarith only [hle_m, hgt_rin]
      have hγ1 := hγ_tail' t ⟨ht_tail, ht.2⟩
      let s : ℝ := thinNormalScale ρ_thin r_thin ‖u‖
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsw1 : ‖s • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, hw1]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ 1, s • w),
        ⟨(γ 1, s • w), Or.inr ⟨rfl, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold thinNormalMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (s • w) (γ 1) (s • w)
      rw [sub_self, norm_zero, add_zero] at h1
      have htri : ‖u - γ 1‖ ≤ ‖u - γ t‖ + ‖γ t - γ 1‖ := by
        have : u - γ 1 = (u - γ t) + (γ t - γ 1) := by abel
        rw [this]; exact norm_add_le _ _
      linarith only [h1, htri, hut, hγ1, hδ2_η, hη_pos]
  refine ⟨W_tube, inv_tube, hWt_open, hImg_eq ▸ hFW0_open,
    C'.disc.contMDiff_extMap.contMDiffOn,
    hTi_cd.contMDiff.comp_contMDiffOn (hImg_eq ▸ hinv0_cd),
    fun z hz => by dsimp only [inv_tube]; rw [hleft0 _ hz, thinNormalMap4D_leftInv hρ0 hρ1],
    fun y hy => by
      rw [hImg_eq] at hy
      change C.disc.extMap (thinNormalMap4D ρ_thin r_thin (thinNormalInv4D ρ_thin r_thin (inv0 y))) = y
      rw [thinNormalMap4D_rightInv hρ0 hρ1, hright0 y hy],
    fun u hu hu1 w hw1 => hηW_sub (Metric.thickening_mono (min_le_left _ _) K1 (hthin_in_K1 u hu hu1 w hw1)),
    ?_⟩
  intro z hz hzu hzu1 hzw1 p hEq
  by_cases hp_in : (p.1 : Euc2) ∈ U_tube
  · have hp_Wt : handleToEuc4 p ∈ W_tube :=
      hηW_sub (hthin_in_W0 p.1.1 hp_in (mem_closedBall_zero_iff.mp p.1.2)
        p.2.1 (mem_closedBall_zero_iff.mp p.2.2))
    rw [← C'.disc.extMap_eq p] at hEq
    have h1 := congrArg inv_tube hEq
    have hl1 : inv_tube (C'.disc.extMap z) = z := by dsimp only [inv_tube]; rw [hleft0 _ hz, thinNormalMap4D_leftInv hρ0 hρ1]
    have hl2 : inv_tube (C'.disc.extMap (handleToEuc4 p)) = handleToEuc4 p := by
      dsimp only [inv_tube]; rw [hleft0 _ hp_Wt, thinNormalMap4D_leftInv hρ0 hρ1]
    rw [hl1, hl2] at h1; exact h1.symm
  · -- `p.1 ∉ U_tube`: show `thinNormalMap4D (handleToEuc4 p) ∈ thickening η_sep K2`, contradicting `hηsep_sub`!
    have hz_K1 : thinNormalMap4D ρ_thin r_thin z ∈ Metric.thickening η_sep K1 := by
      have h1 := hthin_in_K1 (euc4ToEuc2Prod z).1 hzu hzu1 (euc4ToEuc2Prod z).2 hzw1
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
      exact Metric.thickening_mono (min_le_right _ _) K1 h1
    have hρ_η : ρ_thin ≤ η / 4 := hρ_le.trans (min_le_right _ _)
    have hη_sep' : η ≤ η_sep := min_le_right _ _
    have hp_K2 : thinNormalMap4D ρ_thin r_thin (handleToEuc4 p) ∈ Metric.thickening η_sep K2 := by
      by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_thin
      · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
        have hp_notU : (p.1 : Euc2) ∉ U_arc := fun hU =>
          hp_in (Metric.thickening_mono (by linarith only [hδu_pos]) A hU)
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
          ⟨(p.1.1, 0), Or.inl ⟨⟨p.1.2, hp_notU⟩, rfl⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_thin • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
        have hw1 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith only [h1, hρ_η, hη_sep', hρ0, hw1, hη_pos]
      · push Not at hle
        have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_trans hr0 hle
        let u1 : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • p.1.1
        have hu1_norm : ‖u1‖ = 1 := by
          dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
        have hp_u1 : ‖(p.1 : Euc2) - u1‖ = 1 - ‖(p.1 : Euc2)‖ := by
          have hsub : p.1.1 - u1 = (‖(p.1 : Euc2)‖ - 1) • u1 := by
            dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
          rw [hsub, norm_smul, Real.norm_eq_abs, hu1_norm, mul_one,
            abs_of_nonpos (by linarith only [mem_closedBall_zero_iff.mp p.1.2])]; ring
        have h1mr : 1 - r_thin ≤ δ_2 / 2 := by
          have : 1 - δ_2 / 2 ≤ r_thin := (le_max_left _ _).trans ((le_max_right _ _).trans hr_ge)
          linarith only [this]
        have hδ2_u : δ_2 ≤ δ_u / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ2_η : δ_2 ≤ η / 4 := min_le_left _ _
        have hu1_notU : u1 ∉ U_arc := fun hU => by
          rcases Metric.mem_thickening_iff.mp hU with ⟨a, haA, hda⟩
          apply hp_in
          refine Metric.mem_thickening_iff.mpr ⟨a, haA, ?_⟩
          have htri : dist p.1.1 a ≤ dist p.1.1 u1 + dist u1 a := dist_triangle p.1.1 u1 a
          rw [dist_eq_norm, hp_u1] at htri
          linarith only [htri, hda, hle, h1mr, hδ2_u, hδu_pos]
        let s : ℝ := thinNormalScale ρ_thin r_thin ‖(p.1 : Euc2)‖
        have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
        have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
        have hsw1 : ‖s • p.2.1‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
          nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, s • p.2.1),
          ⟨(u1, s • p.2.1), Or.inr ⟨⟨⟨mem_closedBall_zero_iff.mpr hu1_norm.le, hu1_notU⟩,
            mem_sphere_zero_iff_norm.mpr hu1_norm⟩, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm]; unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (s • p.2.1) u1 (s • p.2.1)
        rw [sub_self, norm_zero, add_zero, hp_u1] at h1
        linarith only [h1, hle, h1mr, hδ2_η, hη_sep', hη_pos]
    rcases Metric.mem_thickening_iff.mp hz_K1 with ⟨k1, hk1, hd1⟩
    rcases Metric.mem_thickening_iff.mp hp_K2 with ⟨k2, hk2, hd2⟩
    rw [← C'.disc.extMap_eq p] at hEq
    exact False.elim (hηsep_sub (Metric.mem_thickening_iff.mpr ⟨(k1, k2), ⟨hk1, hk2⟩, by
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨hd1, hd2⟩⟩) hEq)

/-- **Simultaneous Thinning Disjointness (`exists_thinNormal_disjoint_of_core_and_bdy_disjoint`)**:
Given two smooth caps `C₁ : SmoothCap4D b₁`, `C₂ : SmoothCap4D b₂` and an arc `γ : [0, 1] → ClosedD2`
on `C₁` (`γ([0, 1)) ⊂ OpenD2`, `‖γ 1‖ = 1`) whose core `C₁(γ([0, 1]), 0)` and boundary fiber
`C₁({γ 1} × ClosedD2)` are disjoint from both `C₂.core` and `Set.range b₂.map`, yields uniform
`r_min ∈ (0, 1)` and `ρ_max ∈ (0, 1]` such that for ALL `r_thin ∈ [r_min, 1)` and `ρ_thin ∈ (0, ρ_max]`,
the thinned tube `(C₁.thinNormal ...)(U_arc × ClosedD2)` is completely disjoint from
`Set.range (C₂.thinNormal ...).disc.framing`! -/
theorem exists_thinNormal_disjoint_of_core_and_bdy_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (C₁ : SmoothCap4D b₁) (C₂ : SmoothCap4D b₂)
    {γ : ℝ → Euc2} (hγ_cd : ContDiff ℝ ∞ γ)
    (hγ_open : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖γ t‖ < 1) (hγ_end : ‖γ 1‖ = 1)
    (h_core_core : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (γ t, 0)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_core_bdy : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : attachingRegion,
      C₁.disc.extMap (euc2ProdToEuc4 (γ t, 0)) ≠ b₂.map p)
    (h_bdy_core : ∀ w ∈ ClosedD2, ∀ y ∈ ClosedD2,
      C₁.disc.extMap (euc2ProdToEuc4 (γ 1, w)) ≠ C₂.disc.extMap (euc2ProdToEuc4 (y, 0)))
    (h_bdy_bdy : ∀ w ∈ ClosedD2, ∀ p : attachingRegion,
      C₁.disc.extMap (euc2ProdToEuc4 (γ 1, w)) ≠ b₂.map p) :
    ∃ (r_min ρ_max : ℝ) (U_arc : Set Euc2),
      0 < r_min ∧ r_min < 1 ∧ 0 < ρ_max ∧ ρ_max ≤ 1 ∧
      IsOpen U_arc ∧ γ '' Set.Icc (0 : ℝ) 1 ⊆ U_arc ∧
      ∀ (r_thin ρ_thin : ℝ) (hr_ge : r_min ≤ r_thin) (hr1 : r_thin < 1)
        (hρ0 : 0 < ρ_thin) (hρ_le : ρ_thin ≤ ρ_max),
        let C₁' : SmoothCap4D b₁ := C₁.thinNormal hρ0 (hρ_le.trans ‹ρ_max ≤ 1›) (lt_of_lt_of_le ‹0 < r_min› hr_ge) hr1
        let C₂' : SmoothCap4D b₂ := C₂.thinNormal hρ0 (hρ_le.trans ‹ρ_max ≤ 1›) (lt_of_lt_of_le ‹0 < r_min› hr_ge) hr1
        ∀ u ∈ U_arc, ‖u‖ ≤ 1 → ∀ w : Euc2, ‖w‖ ≤ 1 →
          C₁'.disc.extMap (euc2ProdToEuc4 (u, w)) ∉ Set.range C₂'.disc.framing := by
  classical
  let A : Set Euc2 := γ '' Set.Icc (0 : ℝ) 1
  have hA_cpt : IsCompact A := isCompact_Icc.image hγ_cd.continuous
  let K1 : Set Euc4 := euc2ProdToEuc4 '' ((A ×ˢ {(0 : Euc2)}) ∪ ({γ 1} ×ˢ ClosedD2))
  let K2 : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 ×ˢ {(0 : Euc2)}) ∪ (Metric.sphere (0 : Euc2) 1 ×ˢ ClosedD2))
  have hK1_cpt : IsCompact K1 :=
    ((hA_cpt.prod isCompact_singleton).union (isCompact_singleton.prod (isCompact_closedBall _ _))).image
      euc2ProdToEuc4CLM.continuous
  have hK2_cpt : IsCompact K2 :=
    (((isCompact_closedBall _ _).prod isCompact_singleton).union
      ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))).image euc2ProdToEuc4CLM.continuous
  let U_ne : Set (Euc4 × Euc4) :=
    (fun p : Euc4 × Euc4 => (C₁.disc.extMap p.1, C₂.disc.extMap p.2)) ⁻¹' (Set.diagonal M)ᶜ
  have hUne_open : IsOpen U_ne := isClosed_diagonal.isOpen_compl.preimage
    ((C₁.disc.contMDiff_extMap.continuous.comp continuous_fst).prodMk
      (C₂.disc.contMDiff_extMap.continuous.comp continuous_snd))
  have hK12_sub : K1 ×ˢ K2 ⊆ U_ne := by
    rintro ⟨_, _⟩ ⟨⟨⟨u₁, w₁⟩, h1, rfl⟩, ⟨⟨u₂, w₂⟩, h2, rfl⟩⟩ hEq
    have hEq' : C₁.disc.extMap (euc2ProdToEuc4 (u₁, w₁)) = C₂.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) := hEq
    rcases h1 with ⟨⟨t, ht, rfl⟩, rfl⟩ | ⟨rfl, hw₁⟩
    · rcases h2 with ⟨hu₂, rfl⟩ | ⟨hu₂S, hw₂⟩
      · exact h_core_core t ht u₂ hu₂ hEq'
      · let p : attachingRegion := ⟨(⟨u₂, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu₂S).le⟩, ⟨w₂, hw₂⟩), hu₂S⟩
        have hb2 : C₂.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) = b₂.map p := by
          rw [← C₂.disc.agrees_boundary p, ← C₂.disc.extMap_eq]; rfl
        exact h_core_bdy t ht p (hEq'.trans hb2)
    · rcases h2 with ⟨hu₂, rfl⟩ | ⟨hu₂S, hw₂⟩
      · exact h_bdy_core w₁ hw₁ u₂ hu₂ hEq'
      · let p : attachingRegion := ⟨(⟨u₂, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp hu₂S).le⟩, ⟨w₂, hw₂⟩), hu₂S⟩
        have hb2 : C₂.disc.extMap (euc2ProdToEuc4 (u₂, w₂)) = b₂.map p := by
          rw [← C₂.disc.agrees_boundary p, ← C₂.disc.extMap_eq]; rfl
        exact h_bdy_bdy w₁ hw₁ p (hEq'.trans hb2)
  obtain ⟨η, hη_pos, hη_sub⟩ := (hK1_cpt.prod hK2_cpt).exists_thickening_subset_open hUne_open hK12_sub
  obtain ⟨δ_t0, hδt0_pos, hδt0⟩ := Metric.continuousAt_iff.mp hγ_cd.continuous.continuousAt (η / 4) (by positivity)
  let δ_t : ℝ := min (δ_t0 / 2) (1 / 2)
  have hδt_pos : 0 < δ_t := lt_min (by positivity) (by norm_num)
  have hδt_le : δ_t ≤ 1 / 2 := min_le_right _ _
  have hγ_tail : ∀ t ∈ Set.Icc (1 - δ_t) 1, ‖γ t - γ 1‖ < η / 4 := fun t ht => by
    have hdt : dist t 1 < δ_t0 := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith only [ht.2])]
      have : δ_t ≤ δ_t0 / 2 := min_le_left _ _
      linarith only [ht.1, this, hδt0_pos]
    simpa [dist_eq_norm] using hδt0 hdt
  have hhead_cpt : IsCompact ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)) :=
    isCompact_Icc.image (continuous_norm.comp hγ_cd.continuous)
  have hhead_ne : ((fun t => ‖γ t‖) '' Set.Icc (0 : ℝ) (1 - δ_t)).Nonempty :=
    ⟨‖γ 0‖, 0, ⟨le_rfl, by linarith only [hδt_le]⟩, rfl⟩
  obtain ⟨r_in, ⟨t_m, ht_m, hrm_eq⟩, hrm_max⟩ := hhead_cpt.exists_isMaxOn hhead_ne continuousOn_id
  have hrin_lt : r_in < 1 := by
    rw [← hrm_eq]; exact hγ_open t_m ⟨ht_m.1, by linarith only [ht_m.2, hδt_pos]⟩
  let δ_u : ℝ := min (η / 4) ((1 - r_in) / 4)
  have hδu_pos : 0 < δ_u := lt_min (by positivity) (by linarith only [hrin_lt])
  let r_min : ℝ := max (1 / 2) (max (1 - η / 4) (1 - (1 - r_in) / 4))
  have hrmin_pos : 0 < r_min := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrmin_lt1 : r_min < 1 := max_lt (by norm_num) (max_lt (by linarith only [hη_pos]) (by linarith only [hrin_lt]))
  let ρ_max : ℝ := min 1 (η / 4)
  have hρmax_pos : 0 < ρ_max := lt_min zero_lt_one (by positivity)
  have hρmax_le1 : ρ_max ≤ 1 := min_le_left _ _
  refine ⟨r_min, ρ_max, Metric.thickening δ_u A, hrmin_pos, hrmin_lt1, hρmax_pos, hρmax_le1,
    Metric.isOpen_thickening, Metric.self_subset_thickening hδu_pos A, ?_⟩
  intro r_thin ρ_thin hr_ge hr1 hρ0 hρ_le u hu hu1 w hw1 hmem
  rcases hmem with ⟨p, hEq⟩
  have hρ1 : ρ_thin ≤ 1 := hρ_le.trans hρmax_le1
  have hr0 : 0 < r_thin := lt_of_lt_of_le hrmin_pos hr_ge
  have hρ_η : ρ_thin ≤ η / 4 := hρ_le.trans (min_le_right _ _)
  have hz1_K1 : thinNormalMap4D ρ_thin r_thin (euc2ProdToEuc4 (u, w)) ∈ Metric.thickening η K1 := by
    rcases Metric.mem_thickening_iff.mp hu with ⟨_, ⟨t, ht, rfl⟩, hut⟩
    rw [dist_eq_norm] at hut
    have hδu_η : δ_u ≤ η / 4 := min_le_left _ _
    have hδu_r : δ_u ≤ (1 - r_in) / 4 := min_le_right _ _
    by_cases hle : ‖u‖ ≤ r_thin
    · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ t, 0), ⟨(γ t, 0), Or.inl ⟨⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (ρ_thin • w) (γ t) 0
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
      nlinarith only [h1, hut, hδu_η, hρ_η, hρ0, hw1, hη_pos]
    · push Not at hle
      have hgt_rin : r_in < ‖γ t‖ := by
        have htri : ‖u‖ ≤ ‖γ t‖ + ‖u - γ t‖ := by
          have : u = γ t + (u - γ t) := by abel
          conv_lhs => rw [this]; exact norm_add_le _ _
        have hrm : 1 - (1 - r_in) / 4 ≤ r_thin := (le_max_right _ _).trans ((le_max_right _ _).trans hr_ge)
        linarith only [htri, hle, hrm, hut, hδu_r, hrin_lt]
      have ht_tail : 1 - δ_t ≤ t := by
        by_contra hlt; push Not at hlt
        linarith only [hrm_max ⟨t, ⟨ht.1, hlt.le⟩, rfl⟩, hgt_rin]
      have hγ1 := hγ_tail t ⟨ht_tail, ht.2⟩
      let s : ℝ := thinNormalScale ρ_thin r_thin ‖u‖
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsw1 : ‖s • w‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; nlinarith only [hs0, hs1, hw1]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (γ 1, s • w),
        ⟨(γ 1, s • w), Or.inr ⟨rfl, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold thinNormalMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le u (s • w) (γ 1) (s • w)
      rw [sub_self, norm_zero, add_zero] at h1
      have htri : ‖u - γ 1‖ ≤ ‖u - γ t‖ + ‖γ t - γ 1‖ := by
        have : u - γ 1 = (u - γ t) + (γ t - γ 1) := by abel
        rw [this]; exact norm_add_le _ _
      linarith only [h1, htri, hut, hγ1, hδu_η, hη_pos]
  have hz2_K2 : thinNormalMap4D ρ_thin r_thin (handleToEuc4 p) ∈ Metric.thickening η K2 := by
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_thin
    · rw [thinNormalMap4D_eq_scaleV4D_of_le hr1 (by rw [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hle)]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), Or.inl ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ_thin • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h1
      nlinarith only [h1, hρ_η, hρ0, mem_closedBall_zero_iff.mp p.2.2, hη_pos]
    · push Not at hle
      have hp_pos : 0 < ‖(p.1 : Euc2)‖ := lt_trans hr0 hle
      let u1 : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • p.1.1
      have hu1_norm : ‖u1‖ = 1 := by
        dsimp only [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
      have hp_u1 : ‖(p.1 : Euc2) - u1‖ = 1 - ‖(p.1 : Euc2)‖ := by
        have hsub : p.1.1 - u1 = (‖(p.1 : Euc2)‖ - 1) • u1 := by
          dsimp only [u1]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, hu1_norm, mul_one,
          abs_of_nonpos (by linarith only [mem_closedBall_zero_iff.mp p.1.2])]; ring
      let s : ℝ := thinNormalScale ρ_thin r_thin ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := le_trans hρ0.le (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsw1 : ‖s • p.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u1, s • p.2.1),
        ⟨(u1, s • p.2.1), Or.inr ⟨mem_sphere_zero_iff_norm.mpr hu1_norm, mem_closedBall_zero_iff.mpr hsw1⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold thinNormalMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 := norm_euc2ProdToEuc4_sub_le p.1.1 (s • p.2.1) u1 (s • p.2.1)
      rw [sub_self, norm_zero, add_zero, hp_u1] at h1
      have hrm : 1 - η / 4 ≤ r_thin := (le_max_left _ _).trans ((le_max_right _ _).trans hr_ge)
      linarith only [h1, hle, hrm, hη_pos]
  rcases Metric.mem_thickening_iff.mp hz1_K1 with ⟨k1, hk1, hd1⟩
  rcases Metric.mem_thickening_iff.mp hz2_K2 with ⟨k2, hk2, hd2⟩
  rw [← (C₂.thinNormal hρ0 hρ1 hr0 hr1).disc.extMap_eq p] at hEq
  exact hη_sub (Metric.mem_thickening_iff.mpr ⟨(k1, k2), ⟨hk1, hk2⟩, by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨hd1, hd2⟩⟩) hEq.symm

end CapArcTubeEmbedding

end Poincare4DModern.Core
