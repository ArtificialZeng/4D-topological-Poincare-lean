import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_23_SelectedCaseAClosure4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CaseASep Module 04: Exact 4D B-B Linking & Single-Cap Self-Plumbing Obstructions

Establishes the exact topological obstructions preventing a B-side core-injective
`Extra05EGenericCapFamily` over a FIXED initial cap family `C₀` (in particular over an arbitrary
fixed `sep : Extra05Round1SeparatedCapsV2`, where `G.sub` confines `(G.C x).disc.framing` inside
`Set.range (C₀ x).disc.framing`):

1. **Two-Cap Crossing-Slab Obstruction (`CaseASepBBCrossingSlabCert`)**:
   If two distinct B-side caps `C₀ x`, `C₀ y` lie in complementary open slabs of a local injective
   coordinate chart with Hopf-linked boundary circles, then EVERY
   `G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core` MUST satisfy
   `∃ u v, (G.C x).disc.core u = (G.C y).disc.core v`, forcing EVERY puncture selection `Sel` to
   retain at least one Case-B target.
2. **Single-Cap Self-Plumbing Obstruction (`CaseASepSelfPlumbingCert`)**:
   If a SINGLE B-side cap `C₀ x` admits a covering space `W_cov → M` with a fixed-point-free deck
   map `deck` and an injective Hopf-boundary embedding `W_cov ↪ Euc2 × Euc2` (the exact geometry of
   a balanced 2-kink self-plumbing with nonzero Wall self-intersection invariant `μ`), then EVERY
   `G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core` MUST have a self-intersection
   `u ≠ v`, `(G.C x).disc.core u = (G.C x).disc.core v`, again forcing a Case-B target.
3. **Concrete Smooth Non-Vacuity (`caseASep_local_crossing_B_pair_obstruction`)**:
   In `M = Euc4`, exhibits concrete smooth embedded caps `C₀ : Fin 2 → SmoothCap4D (b ·)` that
   possess `Extra05EGenericCapFamily` unconditionally, yet allow NO B-core-injective `G` inside
   `Set.range (C₀ ·).disc.framing`, while enlarging the slab separates their full framings smoothly.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CrossingSlabObstruction

private def caseASepClamp (x : Euc2) : ClosedD2 :=
  ⟨(max 1 ‖x‖)⁻¹ • x, by
    have hp : 0 < max 1 ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp),
      inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

private lemma continuous_caseASepClamp : Continuous caseASepClamp :=
  Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀
      (fun x => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖x‖)))).smul continuous_id) _

private lemma caseASepClamp_eq_of_le {x : Euc2} (h : ‖x‖ ≤ 1) : (caseASepClamp x : Euc2) = x := by
  change (max 1 ‖x‖)⁻¹ • x = x
  rw [max_eq_left h, inv_one, one_smul]

private lemma caseASepClamp_eq_of_norm_lt {x : Euc2} (h : ‖(caseASepClamp x : Euc2)‖ < 1) :
    (caseASepClamp x : Euc2) = x := by
  apply caseASepClamp_eq_of_le
  by_contra! hn
  change ‖(max 1 ‖x‖)⁻¹ • x‖ < 1 at h
  rw [max_eq_right hn.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (zero_lt_one.trans hn)),
    inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans hn))] at h
  exact lt_irrefl _ h

/-- Self-contained 4D Brouwer crossing-disk intersection theorem in `ClosedD2 × ClosedD2`. -/
theorem caseASep_crossing_disks_intersect
    (f g : C(ClosedD2, Euc2 × Euc2))
    (hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1, 0))
    (hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → g v = (0, v.1))
    (hfsmall : ∀ u, ‖(f u).2‖ < 1) (hgsmall : ∀ v, ‖(g v).1‖ < 1) :
    ∃ u v, f u = g v := by
  let e : ClosedD2 × ClosedD2 → stdDisk 4 := fun p =>
    ⟨(1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1), by
      have h0 : euc2ProdToEuc4 ((0 : Euc2), (0 : Euc2)) = 0 := by ext i; fin_cases i <;> rfl
      have hnorm : ‖euc2ProdToEuc4 (p.1.1, p.2.1)‖ ≤ ‖p.1.1‖ + ‖p.2.1‖ := by
        simpa only [h0, sub_zero, norm_zero] using norm_euc2ProdToEuc4_sub_le p.1.1 p.2.1 0 0
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]⟩
  let d : stdDisk 4 → ClosedD2 × ClosedD2 := fun z =>
    (caseASepClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).1),
     caseASepClamp ((2 : ℝ) • (euc4ToEuc2Prod z.1).2))
  have he : Continuous e := Continuous.subtype_mk ((continuous_const (y := (1 / 2 : ℝ))).smul
    (contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))) _
  have hd : Continuous d :=
    (continuous_caseASepClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_fst.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val)))).prodMk
    (continuous_caseASepClamp.comp ((continuous_const (y := (2 : ℝ))).smul
      (continuous_snd.comp (contDiff_euc4ToEuc2Prod.continuous.comp continuous_subtype_val))))
  have hde (p : ClosedD2 × ClosedD2) : d (e p) = p := by
    have hz : euc4ToEuc2Prod ((1 / 2 : ℝ) • euc2ProdToEuc4 (p.1.1, p.2.1)) =
        ((1 / 2 : ℝ) • p.1.1, (1 / 2 : ℝ) • p.2.1) := by apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
    have hc (u : Euc2) : (2 : ℝ) • ((1 / 2 : ℝ) • u) = u := by rw [smul_smul]; norm_num
    apply Prod.ext <;> apply Subtype.ext
    · change (caseASepClamp ((2 : ℝ) • (euc4ToEuc2Prod _).1) : Euc2) = p.1.1
      rw [hz, hc, caseASepClamp_eq_of_le (mem_closedBall_zero_iff.mp p.1.2)]
    · change (caseASepClamp ((2 : ℝ) • (euc4ToEuc2Prod _).2) : Euc2) = p.2.1
      rw [hz, hc, caseASepClamp_eq_of_le (mem_closedBall_zero_iff.mp p.2.2)]
  let F : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
    (caseASepClamp (p.1.1 - (f p.1).1 + (g p.2).1), caseASepClamp (p.2.1 - (g p.2).2 + (f p.1).2))
  have hF : Continuous F :=
    (continuous_caseASepClamp.comp (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_fst.comp (f.continuous.comp continuous_fst))).add
      (continuous_fst.comp (g.continuous.comp continuous_snd)))).prodMk
    (continuous_caseASepClamp.comp (((continuous_subtype_val.comp continuous_snd).sub
      (continuous_snd.comp (g.continuous.comp continuous_snd))).add
      (continuous_snd.comp (f.continuous.comp continuous_fst))))
  obtain ⟨z, hz⟩ := brouwer_fixed_point_stdDisk 4 ⟨e ∘ F ∘ d, he.comp (hF.comp hd)⟩
  have hp : F (d z) = d z := (hde (F (d z))).symm.trans (congrArg d hz)
  rcases hdz : d z with ⟨u, v⟩
  rw [hdz] at hp
  have h₁ : (caseASepClamp (u.1 - (f u).1 + (g v).1) : Euc2) = u.1 := congrArg (fun p => p.1.1) hp
  have h₂ : (caseASepClamp (v.1 - (g v).2 + (f u).2) : Euc2) = v.1 := congrArg (fun p => p.2.1) hp
  have hu : ‖u.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) fun hn => by
    rw [hf u hn, sub_self, zero_add, caseASepClamp_eq_of_le (hgsmall v).le] at h₁
    exact (ne_of_lt (hgsmall v)) (h₁.symm ▸ hn)
  have hv : ‖v.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) fun hn => by
    rw [hg v hn, sub_self, zero_add, caseASepClamp_eq_of_le (hfsmall u).le] at h₂
    exact (ne_of_lt (hfsmall u)) (h₂.symm ▸ hn)
  rw [caseASepClamp_eq_of_norm_lt (h₁.symm ▸ hu)] at h₁
  rw [caseASepClamp_eq_of_norm_lt (h₂.symm ▸ hv)] at h₂
  refine ⟨u, v, Prod.ext ?_ ?_⟩
  · calc (f u).1 = u.1 - (u.1 - (f u).1 + (g v).1) + (g v).1 := by abel
      _ = (g v).1 := by rw [h₁, sub_self, zero_add]
  · calc (f u).2 = v.1 - (g v).2 + (f u).2 - v.1 + (g v).2 := by abel
      _ = (g v).2 := by rw [h₂, sub_self, zero_add]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local 4D crossing-slab certificate for two distinct initial caps `C₀ x`, `C₀ y`:
an injective continuous chart on `range (C₀ x).framing ∪ range (C₀ y).framing` into `Euc2 × Euc2`
sending the two framings into complementary open slabs and their boundary cores to the Hopf link. -/
structure CaseASepBBCrossingSlabCert
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    (C₀ : ∀ x : Idx, SmoothCap4D (b x))
    (x y : Idx) where
  coords : M → Euc2 × Euc2
  hCont : ContinuousOn coords
    (Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing)
  hInj : Set.InjOn coords
    (Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing)
  hSlabX : ∀ p : StandardHandle, ‖(coords ((C₀ x).disc.framing p)).2‖ < 1
  hSlabY : ∀ q : StandardHandle, ‖(coords ((C₀ y).disc.framing q)).1‖ < 1
  hBdyX : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → coords ((C₀ x).disc.core u) = (u.1, 0)
  hBdyY : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → coords ((C₀ y).disc.core v) = (0, v.1)

/-- **Two-Cap Crossing-Slab Obstruction for `Extra05EGenericCapFamily`**:
No generic family `G` confined inside `C₀` (`G.sub`) can separate the cores of `x` and `y`. -/
theorem caseASep_generic_pair_hits_of_crossingSlab
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
    {x y : Idx} (H : CaseASepBBCrossingSlabCert C₀ x y) :
    ∃ u v : ClosedD2, (G.C x).disc.core u = (G.C y).disc.core v := by
  have hSubX : ∀ u : ClosedD2,
      (G.C x).disc.core u ∈ Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing :=
    fun u => Or.inl (G.sub x ((G.C x).disc.range_core_subset ⟨u, rfl⟩))
  have hSubY : ∀ v : ClosedD2,
      (G.C y).disc.core v ∈ Set.range (C₀ x).disc.framing ∪ Set.range (C₀ y).disc.framing :=
    fun v => Or.inr (G.sub y ((G.C y).disc.range_core_subset ⟨v, rfl⟩))
  let f : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun u => H.coords ((G.C x).disc.core u),
      H.hCont.comp_continuous (G.C x).disc.core.continuous hSubX⟩
  let g : C(ClosedD2, Euc2 × Euc2) :=
    ⟨fun v => H.coords ((G.C y).disc.core v),
      H.hCont.comp_continuous (G.C y).disc.core.continuous hSubY⟩
  have hf : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → f u = (u.1, 0) := fun u hu => by
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.coords ((G.C x).disc.core u) = (u.1, 0)
    rw [← hz, (G.C x).disc.toFramedImmersedDisc.core_agrees_boundary,
      ← (C₀ x).disc.toFramedImmersedDisc.core_agrees_boundary z, hz]
    exact H.hBdyX u hu
  have hg : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → g v = (0, v.1) := fun v hv => by
    let z : BoundaryS1 := ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.coords ((G.C y).disc.core v) = (0, v.1)
    rw [← hz, (G.C y).disc.toFramedImmersedDisc.core_agrees_boundary,
      ← (C₀ y).disc.toFramedImmersedDisc.core_agrees_boundary z, hz]
    exact H.hBdyY v hv
  have hfs : ∀ u : ClosedD2, ‖(f u).2‖ < 1 := fun u => by
    obtain ⟨p, hp⟩ := G.sub x ((G.C x).disc.range_core_subset ⟨u, rfl⟩)
    change ‖(H.coords ((G.C x).disc.core u)).2‖ < 1
    rw [← hp]
    exact H.hSlabX p
  have hgs : ∀ v : ClosedD2, ‖(g v).1‖ < 1 := fun v => by
    obtain ⟨q, hq⟩ := G.sub y ((G.C y).disc.range_core_subset ⟨v, rfl⟩)
    change ‖(H.coords ((G.C y).disc.core v)).1‖ < 1
    rw [← hq]
    exact H.hSlabY q
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect f g hf hg hfs hgs
  exact ⟨u, v, H.hInj (hSubX u) (hSubY v) hEq⟩

/-- **Single-Cap Self-Plumbing Covering Obstruction Certificate (`CaseASepSelfPlumbingCert`)**:
Captures a covering space `W_cov → M` over `Set.range C₀.disc.framing` with a fixed-point-free
deck transformation `deck` and an injective Hopf-linked embedding `embed : W_cov ↪ Euc2 × Euc2`
sending boundary sheets `0` and `1` to `(S¹, 0)` and `(0, S¹)` and non-boundary points strictly
into `OpenD2 × OpenD2`. -/
structure CaseASepSelfPlumbingCert
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C₀ : SmoothCap4D b) where
  W_cov : Type
  instTop : TopologicalSpace W_cov
  proj : @ContinuousMap W_cov M instTop inferInstance
  deck : @ContinuousMap W_cov W_cov instTop instTop
  hDeck_proj : ∀ w : W_cov, proj (deck w) = proj w
  hDeck_free : ∀ w : W_cov, deck w ≠ w
  baseBdy : BoundaryS1 → W_cov
  hLift : ∀ (f : C(ClosedD2, M)),
    Set.range f ⊆ Set.range C₀.disc.framing →
    (∀ z : BoundaryS1, f (boundaryS1ToD2 z) = C₀.disc.core (boundaryS1ToD2 z)) →
    ∃ fhat : @ContinuousMap ClosedD2 W_cov inferInstance instTop,
      (∀ u : ClosedD2, proj (fhat u) = f u) ∧
      (∀ z : BoundaryS1, fhat (boundaryS1ToD2 z) = baseBdy z)
  embed : @ContinuousMap W_cov (Euc2 × Euc2) instTop inferInstance
  hEmbed_inj : Function.Injective embed
  hEmbed_bdy0 : ∀ z : BoundaryS1, embed (baseBdy z) = (z.1, 0)
  hEmbed_bdy1 : ∀ z : BoundaryS1, embed (deck (baseBdy z)) = (0, z.1)
  hEmbed_int : ∀ w : W_cov, proj w ∉ Set.range b.map →
    ‖(embed w).1‖ < 1 ∧ ‖(embed w).2‖ < 1

/-- **Single-Cap Self-Plumbing Obstruction for `Extra05EGenericCapFamily`**:
If a single cap `C₀ x` admits a `CaseASepSelfPlumbingCert` and `Set.range (b x).map ⊆ Z_open`,
then EVERY `G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core` has a genuine self-intersection
`u ≠ v` with `(G.C x).disc.core u = (G.C x).disc.core v`. -/
theorem caseASep_generic_self_hits_of_selfPlumbing
    {Idx : Type} {K_obs : Set M}
    {b : Idx → FramedDiskBoundary M K_obs}
    {C₀ : ∀ x : Idx, SmoothCap4D (b x)}
    {orient : SmoothOrientation4D M}
    {Z_open : Set M} {Z_core : Idx → Set M}
    (G : Extra05EGenericCapFamily b C₀ orient Z_open Z_core)
    {x : Idx}
    (hBdy_sub : Set.range (b x).map ⊆ Z_open)
    (H : CaseASepSelfPlumbingCert (C₀ x)) :
    ∃ u v : ClosedD2, u ≠ v ∧ (G.C x).disc.core u = (G.C x).disc.core v := by
  let _ : TopologicalSpace H.W_cov := H.instTop
  have hSub : Set.range (G.C x).disc.core ⊆ Set.range (C₀ x).disc.framing :=
    (G.C x).disc.range_core_subset.trans (G.sub x)
  have hBdy : ∀ z : BoundaryS1,
      (G.C x).disc.core (boundaryS1ToD2 z) = (C₀ x).disc.core (boundaryS1ToD2 z) := fun z =>
    ((G.C x).disc.toFramedImmersedDisc.core_agrees_boundary z).trans
      ((C₀ x).disc.toFramedImmersedDisc.core_agrees_boundary z).symm
  obtain ⟨fhat, hProj, hFhat_bdy⟩ := H.hLift (G.C x).disc.core hSub hBdy
  let F : C(ClosedD2, Euc2 × Euc2) := H.embed.comp fhat
  let K : C(ClosedD2, Euc2 × Euc2) := H.embed.comp (H.deck.comp fhat)
  have hF_bdy : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → F u = (u.1, 0) := fun u hu => by
    let z : BoundaryS1 := ⟨u.1, mem_sphere_zero_iff_norm.mpr hu⟩
    have hz : boundaryS1ToD2 z = u := Subtype.ext rfl
    change H.embed (fhat u) = (u.1, 0)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy0 z]; rfl
  have hK_bdy : ∀ v : ClosedD2, ‖(v : Euc 2)‖ = 1 → K v = (0, v.1) := fun v hv => by
    let z : BoundaryS1 := ⟨v.1, mem_sphere_zero_iff_norm.mpr hv⟩
    have hz : boundaryS1ToD2 z = v := Subtype.ext rfl
    change H.embed (H.deck (fhat v)) = (0, v.1)
    rw [← hz, hFhat_bdy z, H.hEmbed_bdy1 z]; rfl
  have hF_sm : ∀ u : ClosedD2, ‖(F u).2‖ < 1 := fun u => by
    by_cases hu : ‖(u : Euc 2)‖ = 1
    · rw [hF_bdy u hu]; simp
    · have hu_open : (u : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2) hu)
      have hnotBdy : H.proj (fhat u) ∉ Set.range (b x).map := fun hb =>
        G.open_disj x u hu_open (hBdy_sub (hProj u ▸ hb))
      exact (H.hEmbed_int (fhat u) hnotBdy).2
  have hK_sm : ∀ v : ClosedD2, ‖(K v).1‖ < 1 := fun v => by
    by_cases hv : ‖(v : Euc 2)‖ = 1
    · rw [hK_bdy v hv]; simp
    · have hv_open : (v : Euc 2) ∈ OpenD2 :=
        mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.2) hv)
      have hnotBdy : H.proj (H.deck (fhat v)) ∉ Set.range (b x).map := fun hb => by
        rw [H.hDeck_proj] at hb
        exact G.open_disj x v hv_open (hBdy_sub (hProj v ▸ hb))
      exact (H.hEmbed_int (H.deck (fhat v)) hnotBdy).1
  obtain ⟨u, v, hEq⟩ := caseASep_crossing_disks_intersect F K hF_bdy hK_bdy hF_sm hK_sm
  have hLiftEq : fhat u = H.deck (fhat v) := H.hEmbed_inj hEq
  have hne : u ≠ v := by
    intro huv
    subst huv
    exact H.hDeck_free (fhat u) hLiftEq.symm
  have hCoreEq : (G.C x).disc.core u = (G.C x).disc.core v := by
    rw [← hProj u, ← hProj v, hLiftEq, H.hDeck_proj]
  exact ⟨u, v, hne, hCoreEq⟩

end CrossingSlabObstruction

section Sub25Consequences

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- Literal Sub2.5 consequence of a B-B crossing slab: NO `Extra05EGenericCapFamily` over `sep`
can have injective B-side collective core, and EVERY puncture selection must retain a Case-B
target. -/
theorem caseASep_no_caseA_only_of_crossingSlab
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hne : x ≠ y) (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = true)
    (H : CaseASepBBCrossingSlabCert (extra05E_sub25_initCap sep) x y)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    (¬ ∀ a b (u v : ClosedD2), a.2.1.isRight = true → b.2.1.isRight = true →
        (G.C a).disc.core u = (G.C b).disc.core v → (a, u) = (b, v)) ∧
    (¬ ∃ Sel : Extra05EPunctureSelection G,
        ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false) := by
  have hNotB : ¬ ∀ a b (u v : ClosedD2), a.2.1.isRight = true → b.2.1.isRight = true →
      (G.C a).disc.core u = (G.C b).disc.core v → (a, u) = (b, v) := by
    intro hB
    obtain ⟨u, v, hEq⟩ := caseASep_generic_pair_hits_of_crossingSlab G H
    exact hne (congrArg Prod.fst (hB x y u v hx hy hEq))
  exact ⟨hNotB, fun hSel => hNotB ((cdxUltra25_sub25_caseA_targets_iff G).mp hSel)⟩

/-- Literal Sub2.5 consequence of a single B-cap self-plumbing: NO `Extra05EGenericCapFamily` over
`sep` can have injective B-side collective core, and EVERY puncture selection must retain a Case-B
target. -/
theorem caseASep_no_caseA_only_of_selfPlumbing
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true)
    (H : CaseASepSelfPlumbingCert (extra05E_sub25_initCap sep x))
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)) :
    (¬ ∀ a b (u v : ClosedD2), a.2.1.isRight = true → b.2.1.isRight = true →
        (G.C a).disc.core u = (G.C b).disc.core v → (a, u) = (b, v)) ∧
    (¬ ∃ Sel : Extra05EPunctureSelection G,
        ∀ z (u : Sel.P z), (Sel.partner z u).1.2.1.isRight = false) := by
  have hBdy_sub : Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq) x).map ⊆
      extra05E_sub25_Zopen Qv S1 := by
    rcases x with ⟨k, ⟨j | j, h⟩⟩
    · simp at hx
    · exact ((S1.T k).stage.toThickened.basisB_subset j).trans
        ((Set.subset_iUnion (fun l => (S1.T l).stage.toThickened.thickening) k).trans
          (subset_union_left.trans subset_union_left))
  have hNotB : ¬ ∀ a b (u v : ClosedD2), a.2.1.isRight = true → b.2.1.isRight = true →
      (G.C a).disc.core u = (G.C b).disc.core v → (a, u) = (b, v) := by
    intro hB
    obtain ⟨u, v, huv, hEq⟩ := caseASep_generic_self_hits_of_selfPlumbing G hBdy_sub H
    exact huv (congrArg Prod.snd (hB x x u v hx hx hEq))
  exact ⟨hNotB, fun hSel => hNotB ((cdxUltra25_sub25_caseA_targets_iff G).mp hSel)⟩

end Sub25Consequences

section ConcreteNonVacuity

private def caseASepShear (a : Euc2 → Euc2) (ha : ContDiff ℝ ∞ a) : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      a (euc4ToEuc2Prod z).1 + (1 / 4 : ℝ) • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (4 : ℝ) • ((euc4ToEuc2Prod z).2 - a (euc4ToEuc2Prod z).1))
    left_inv := fun z => by simp [add_sub_cancel_left, smul_smul]
    right_inv := fun z => by simp [smul_smul] }
  contDiff_toFun := by
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk ((ha.comp h1).add (h2.const_smul (1 / 4 : ℝ))))
  contDiff_invFun := by
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk ((h2.sub (ha.comp h1)).const_smul (4 : ℝ)))

private def caseASepSwap : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).2, (euc4ToEuc2Prod z).1)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  contDiff_toFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod))
  contDiff_invFun := contDiff_euc2ProdToEuc4.comp
    ((contDiff_snd.comp contDiff_euc4ToEuc2Prod).prodMk
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod))

private def caseASepDiffeoBdy (F : SmoothEucDiffeo 4) : FramedDiskBoundary Euc4 ∅ where
  map p := F.toEquiv (handleToEuc4 p.1)
  isEmbedding := by
    let H : Euc4 ≃ₜ Euc4 := {
      toEquiv := F.toEquiv
      continuous_toFun := F.contDiff_toFun.continuous
      continuous_invFun := F.contDiff_invFun.continuous }
    exact H.isEmbedding.comp (isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal)
  disjoint_obstacle := disjoint_empty _

private def caseASepDiffeoCap (F G : SmoothEucDiffeo 4)
    (h : ∀ p : attachingRegion, G.toEquiv (handleToEuc4 p.1) = F.toEquiv (handleToEuc4 p.1)) :
    SmoothCap4D (caseASepDiffeoBdy F) where
  disc := {
    framing := ⟨fun p => G.toEquiv (handleToEuc4 p),
      G.contDiff_toFun.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := h
    disjoint_K := disjoint_empty _
    locally_injective := fun _ => ⟨univ, Filter.univ_mem, fun _ _ _ _ he =>
      isEmbedding_handleToEuc4.injective (G.toEquiv.injective he)⟩
    extMap := G.toEquiv
    contMDiff_extMap := G.contDiff_toFun.contMDiff
    extMap_eq := fun _ => rfl }
  bij_fderiv p := by simpa [chartAt_self_eq] using G.bijective_fderiv (handleToEuc4 p)
  open_disj_bdy := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    change F.toEquiv (handleToEuc4 q.1) = G.toEquiv (handleToEuc4 p) at hq
    rw [← h q] at hq
    have hpeq := isEmbedding_handleToEuc4.injective (G.toEquiv.injective hq)
    have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hp1 : ‖p.1.1‖ < 1 := mem_ball_zero_iff.mp hp
    rw [← hpeq, hq1] at hp1
    exact lt_irrefl _ hp1

private def caseASepBump (u : Euc2) : Euc2 :=
  Real.smoothTransition (2 - 4 * ‖u‖ ^ 2) • EuclideanSpace.single 0 (2 : ℝ)

private lemma caseASepBump_smooth : ContDiff ℝ ∞ caseASepBump :=
  (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))).smul contDiff_const

private lemma caseASepBump_bdy {u : Euc2} (h : ‖u‖ = 1) : caseASepBump u = 0 := by
  unfold caseASepBump
  rw [h, Real.smoothTransition.zero_of_nonpos (by norm_num), zero_smul]

private lemma caseASepBump_center {u : Euc2} (h : ‖u‖ ≤ 1 / 4) :
    caseASepBump u = EuclideanSpace.single 0 (2 : ℝ) := by
  unfold caseASepBump
  rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg u]), one_smul]

/-- **Concrete Non-Vacuous Smooth B-B Crossing Obstruction in `M = Euc4`**:
Exhibits two smooth embedded caps `C₀ false`, `C₀ true` in `Euc4` with pairwise disjoint boundaries
such that:
1. `Extra05EGenericCapFamily` exists unconditionally (via `extra05E_exists_generic_capFamily`),
2. EVERY `G : Extra05EGenericCapFamily` over `C₀` has a core collision `(G.C false).core u = (G.C true).core v`,
   so NO `G` has collectively injective B-cores,
3. YET there exists a smooth replacement `C_sep : SmoothCap4D (b false)` (leaving
   `Set.range (C₀ false).disc.framing`) whose full framing is disjoint from `C₀ true`. -/
theorem caseASep_local_crossing_B_pair_obstruction (orient : SmoothOrientation4D Euc4) :
    ∃ (b : Bool → FramedDiskBoundary Euc4 ∅)
      (C₀ : ∀ i : Bool, SmoothCap4D (b i))
      (C_sep : SmoothCap4D (b false)),
      let Z_open : Set Euc4 := Set.range (b false).map ∪ Set.range (b true).map
      Nonempty (Extra05EGenericCapFamily b C₀ orient Z_open (fun _ => ∅)) ∧
      (∀ G : Extra05EGenericCapFamily b C₀ orient Z_open (fun _ => ∅),
        ∃ u v : ClosedD2, (G.C false).disc.core u = (G.C true).disc.core v) ∧
      Disjoint (Set.range C_sep.disc.framing) (Set.range (C₀ true).disc.framing) := by
  let F := caseASepShear (fun _ => 0) contDiff_const
  let Gsh := caseASepShear caseASepBump caseASepBump_smooth
  let J := F.trans caseASepSwap
  have hGsh_bdy (p : attachingRegion) :
      Gsh.toEquiv (handleToEuc4 p.1) = F.toEquiv (handleToEuc4 p.1) := by
    simp only [Gsh, F, caseASepShear, handleToEuc4, Equiv.coe_fn_mk, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [caseASepBump_bdy (mem_sphere_zero_iff_norm.mp p.2)]
  let A : SmoothCap4D (caseASepDiffeoBdy F) := caseASepDiffeoCap F F (fun _ => rfl)
  let A' : SmoothCap4D (caseASepDiffeoBdy F) := caseASepDiffeoCap F Gsh hGsh_bdy
  let B : SmoothCap4D (caseASepDiffeoBdy J) := caseASepDiffeoCap J J (fun _ => rfl)
  let b : Bool → FramedDiskBoundary Euc4 ∅ := fun i =>
    match i with | false => caseASepDiffeoBdy F | true => caseASepDiffeoBdy J
  let C₀ : ∀ i : Bool, SmoothCap4D (b i) := fun i =>
    match i with | false => A | true => B
  let Z_open : Set Euc4 := Set.range (b false).map ∪ Set.range (b true).map
  have hA_coord (p : StandardHandle) :
      euc4ToEuc2Prod (A.disc.framing p) = (p.1.1, (1 / 4 : ℝ) • p.2.1) := by
    change euc4ToEuc2Prod (F.toEquiv (handleToEuc4 p)) = _
    simp [F, caseASepShear, handleToEuc4]
  have hB_coord (q : StandardHandle) :
      euc4ToEuc2Prod (B.disc.framing q) = ((1 / 4 : ℝ) • q.2.1, q.1.1) := by
    change euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q)) = _
    simp [J, F, SmoothEucDiffeo.trans, caseASepShear, caseASepSwap, handleToEuc4]
  have hBdy_F (p : attachingRegion) :
      euc4ToEuc2Prod ((b false).map p) = (p.1.1.1, (1 / 4 : ℝ) • p.1.2.1) := by
    simpa [b, A.disc.agrees_boundary p] using hA_coord p.1
  have hBdy_T (q : attachingRegion) :
      euc4ToEuc2Prod ((b true).map q) = ((1 / 4 : ℝ) • q.1.2.1, q.1.1.1) := by
    simpa [b, B.disc.agrees_boundary q] using hB_coord q.1
  have hSlabA (p : StandardHandle) : ‖(euc4ToEuc2Prod (A.disc.framing p)).2‖ < 1 := by
    rw [hA_coord, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith [mem_closedBall_zero_iff.mp p.2.2]
  have hSlabB (q : StandardHandle) : ‖(euc4ToEuc2Prod (B.disc.framing q)).1‖ < 1 := by
    rw [hB_coord, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith [mem_closedBall_zero_iff.mp q.2.2]
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  have hZopen_cl : IsClosed Z_open :=
    (isCompact_range (b false).isEmbedding.continuous).isClosed.union
      (isCompact_range (b true).isEmbedding.continuous).isClosed
  have hBdy_sub : ∀ i : Bool, Set.range (b i).map ⊆ Z_open := by
    intro i; cases i; exact subset_union_left; exact subset_union_right
  have hFT : Disjoint (Set.range (b false).map) (Set.range (b true).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hq
    rw [hBdy_F p, hBdy_T q] at h1
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq2 : ‖(1 / 4 : ℝ) • (q.1.2 : Euc 2)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp q.1.2.2]
    dsimp only at h1
    linarith
  have hBdy_pw : Pairwise (fun i j : Bool => Disjoint (Set.range (b i).map) (Set.range (b j).map)) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hFT
    · exact hFT.symm
    · exact (hij rfl).elim
  have hInit_lf : LocallyFinite (fun i : Bool => Set.range (C₀ i).disc.framing) :=
    locallyFinite_of_finite _
  have hA0 (u : ClosedD2) : euc4ToEuc2Prod (A.disc.core u) = (u.1, 0) := by
    change euc4ToEuc2Prod (A.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = (u.1, 0)
    rw [hA_coord]; simp
  have hB0 (u : ClosedD2) : euc4ToEuc2Prod (B.disc.core u) = (0, u.1) := by
    change euc4ToEuc2Prod (B.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = (0, u.1)
    rw [hB_coord]; simp
  have hInit_open : ∀ (i : Bool) (u : ClosedD2), (u : Euc 2) ∈ OpenD2 →
      (C₀ i).disc.core u ∉ Z_open := by
    intro i u hu hmem
    have hu1 : ‖(u : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hu
    cases i
    · rcases hmem with ⟨p, hp⟩ | ⟨q, hq⟩
      · have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hp
        change ‖(euc4ToEuc2Prod ((b false).map p)).1‖ = ‖(euc4ToEuc2Prod (A.disc.core u)).1‖ at h1
        rw [hBdy_F p, hA0 u] at h1; dsimp only at h1; linarith [mem_sphere_zero_iff_norm.mp p.2]
      · have h2 := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hq
        change ‖(euc4ToEuc2Prod ((b true).map q)).2‖ = ‖(euc4ToEuc2Prod (A.disc.core u)).2‖ at h2
        rw [hBdy_T q, hA0 u] at h2; simp [mem_sphere_zero_iff_norm.mp q.2] at h2
    · rcases hmem with ⟨p, hp⟩ | ⟨q, hq⟩
      · have h1 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) hp
        change ‖(euc4ToEuc2Prod ((b false).map p)).1‖ = ‖(euc4ToEuc2Prod (B.disc.core u)).1‖ at h1
        rw [hBdy_F p, hB0 u] at h1; simp [mem_sphere_zero_iff_norm.mp p.2] at h1
      · have h2 := congrArg (fun z => ‖(euc4ToEuc2Prod z).2‖) hq
        change ‖(euc4ToEuc2Prod ((b true).map q)).2‖ = ‖(euc4ToEuc2Prod (B.disc.core u)).2‖ at h2
        rw [hBdy_T q, hB0 u] at h2; dsimp only at h2; linarith [mem_sphere_zero_iff_norm.mp q.2]
  have hEx := extra05E_exists_generic_capFamily b C₀ orient Z_open (fun _ => ∅)
    hZopen_cl (fun _ => isClosed_empty) hBdy_sub hBdy_pw hInit_lf hInit_open (fun _ => disjoint_empty _)
  let H : CaseASepBBCrossingSlabCert C₀ false true := {
    coords := euc4ToEuc2Prod
    hCont := contDiff_euc4ToEuc2Prod.continuous.continuousOn
    hInj := fun x _ y _ h => by
      have := congrArg euc2ProdToEuc4 h
      simpa [euc2ProdToEuc4_euc4ToEuc2Prod] using this
    hSlabX := hSlabA, hSlabY := hSlabB, hBdyX := fun u _ => hA0 u, hBdyY := fun v _ => hB0 v }
  have hSepDisj : Disjoint (Set.range A'.disc.framing) (Set.range (C₀ true).disc.framing) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have he := congrArg euc4ToEuc2Prod hq
    change euc4ToEuc2Prod (J.toEquiv (handleToEuc4 q)) =
      euc4ToEuc2Prod (Gsh.toEquiv (handleToEuc4 p)) at he
    simp only [J, F, Gsh, SmoothEucDiffeo.trans, Equiv.trans_apply, caseASepShear, caseASepSwap,
      handleToEuc4, Equiv.coe_fn_mk, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add] at he
    have h1 : (1 / 4 : ℝ) • q.2.1 = p.1.1 := congrArg Prod.fst he
    have h2 : q.1.1 = caseASepBump p.1.1 + (1 / 4 : ℝ) • p.2.1 := congrArg Prod.snd he
    have hp : ‖p.1.1‖ ≤ 1 / 4 := by
      rw [← h1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      linarith [mem_closedBall_zero_iff.mp q.2.2]
    have hn : ‖(EuclideanSpace.single 0 (2 : ℝ) : Euc2)‖ = 2 := by simp
    have hdiff : q.1.1 - (1 / 4 : ℝ) • p.2.1 = EuclideanSpace.single 0 (2 : ℝ) := by
      rw [h2, add_sub_cancel_right, caseASepBump_center hp]
    have hb := norm_sub_le q.1.1 ((1 / 4 : ℝ) • p.2.1)
    rw [hdiff, hn, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hb
    linarith [mem_closedBall_zero_iff.mp q.1.2, mem_closedBall_zero_iff.mp p.2.2]
  exact ⟨b, C₀, A', hEx, fun G => caseASep_generic_pair_hits_of_crossingSlab G H, hSepDisj⟩

end ConcreteNonVacuity

#print axioms caseASep_crossing_disks_intersect
#print axioms caseASep_generic_pair_hits_of_crossingSlab
#print axioms caseASep_generic_self_hits_of_selfPlumbing
#print axioms caseASep_no_caseA_only_of_crossingSlab
#print axioms caseASep_no_caseA_only_of_selfPlumbing
#print axioms caseASep_local_crossing_B_pair_obstruction

end Poincare4DModern.Core
