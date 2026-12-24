import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3DiscStripRouting4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3OrientedStripCollars4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PreparedScales4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePrepared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Disc–Disc Whitney Pairing, Simultaneous Strips, Oriented Collars, and Framed Whitney Discs

For any clean Stage 3 Casson output `A : Stage3CassonGeometricData P δ`, we construct:
1. An injective, countable, covering pairing `pair : κ → Stage3WhitneyDoublePointPair P A.F`
   of all disc–disc and disc self double points (using `A.no_triple` and half-selection on
   self-intersections).
2. Simultaneous smooth pairwise-disjoint parameter strips on every disc `A.F i` avoiding
   `A.dualPreimage i` and `∂D²` (`exists_stage3_disc_pair_strips`), yielding pairwise-disjoint
   compact locally finite Whitney circles avoiding `K ∪ (⋃ bdy) ∪ (⋃ (A.G i).core)`.
3. Pairwise-disjoint, locally finite, control-small compact neighborhoods `N k` avoiding
   `K ∪ (⋃ bdy) ∪ (⋃ (A.G i).core)`.
4. Sign-normalized smooth embedded collar charts `Φ_col k` inside `interior (N k)` matching
   both disc strips on `parabSheetF` and `parabSheetG` (`exists_whitney_circle_collar_chart_4d`).
5. Locally finite controlled framed Whitney discs `W k : FramedWhitneyDiscOnCollar4D` on those
   prepared collars (`stage3_framedWhitneyDisc_from_prepared_collar`), including the exact
   `p1aPreparedCassonRadius δ_piece` → `p1aPreparedDiscWhitneyRadius δ_piece` family theorem.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section PrivateHelpers

private def a4ArcAffineInv (y : ℝ) (swap : Bool) (q : Euc 2) : Euc 2 :=
  if swap then WithLp.toLp 2 ![q 1 - y, 4 * q 0]
  else WithLp.toLp 2 ![4 * q 0, q 1 - y]

private theorem a4_arcAffine_regular (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stage3ArcAffine y swap) ∧
      ∀ q, Function.Bijective (fderiv ℝ (stage3ArcAffine y swap) q) := by
  have hφ : ContDiff ℝ ∞ (stage3ArcAffine y swap) := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 0 / 4, y + q 1] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const (4 : ℝ)
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 / 4, y + q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const (4 : ℝ)
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hψ : ContDiff ℝ ∞ (a4ArcAffineInv y swap) := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![4 * q 0, q 1 - y] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiff_const (c := (4 : ℝ))).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 - y, 4 * q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
      · exact (contDiff_const (c := (4 : ℝ))).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  refine ⟨hφ, fun q => ?_⟩
  have hcomp : a4ArcAffineInv y swap ∘ stage3ArcAffine y swap = id := by
    funext q
    cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine, a4ArcAffineInv] <;> ring
  have hc := fderiv_comp q (hψ.differentiable (by simp) (stage3ArcAffine y swap q))
    (hφ.differentiable (by simp) q)
  rw [hcomp, fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ (stage3ArcAffine y swap) q).toLinearMap := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
    have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : (fderiv ℝ (stage3ArcAffine y swap) q) v₁ =
        (fderiv ℝ (stage3ArcAffine y swap) q) v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private theorem a4_chart_diff_2d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {f : Euc 2 → M}
    (hf : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f) (x : Euc 2) :
    DifferentiableAt ℝ (chartAt Euc4 (f x) ∘ f) x :=
  (contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp x
        hf.contMDiffAt).differentiableAt (by simp)

private lemma a4_modelCore_decomp (p : Euc 2) :
    (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (p, 0) := by
  ext j; fin_cases j <;> rfl

private lemma a4_norm_normal_le_one (z : Euc4) {d : ℝ}
    (h₁ : |z 2| < d) (h₂ : |z 3| < d) (hd : d < 1 / 4) :
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
  have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rfl
  have h₁' : |z 2| < 1 / 4 := h₁.trans hd
  have h₂' : |z 3| < 1 / 4 := h₂.trans hd
  nlinarith [abs_nonneg (z 2), abs_nonneg (z 3), norm_nonneg (euc4ToEuc2Prod z).2]

private lemma a4_flip_sign (b : Bool) (x : Euc 2) :
    (if 0 < LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap
      then (1 : ℤ) else -1) = if b then -1 else 1 := by
  have hdet : LinearMap.det (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) x).toLinearMap =
      if b then -1 else 1 := by
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix B, Matrix.det_fin_two]
    cases b <;> simp [B, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
  rw [hdet]
  cases b <;> norm_num

private lemma a4_stripFlip_apply (b : Bool) (z : Euc4) :
    stage3StripBaseLift (flipEuc2 b) z =
      (WithLp.toLp 2 ![z 0, (if b then -(z 1) else z 1), z 2, z 3] : Euc4) := by
  cases b <;> ext j <;> fin_cases j <;>
    simp [stage3StripBaseLift, flipEuc2, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4]

private lemma a4_stripFlip_abs (b : Bool) (z : Euc4) (j : Fin 4) :
    |stage3StripBaseLift (flipEuc2 b) z j| = |z j| := by
  rw [a4_stripFlip_apply]
  cases b <;> fin_cases j <;> simp

private lemma a4_stripClock_affine (y : ℝ) (swap : Bool) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    stage3ArcAffine y swap (if swap then WithLp.toLp 2 ![(0 : ℝ), s] else WithLp.toLp 2 ![s, (0 : ℝ)]) =
      stripLine y (stripClock s hs) := by
  cases swap <;> ext j <;> fin_cases j <;>
    simp [stage3ArcAffine, stripLine, stripClock] <;> ring

end PrivateHelpers

section DiscWhitneyFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- **Injective, countable, covering disc–disc Whitney pairing**:
Strengthens `exists_stage3_whitney_doublePoint_pairs_of_casson` with global injectivity of
all tagged endpoints `(k, side, sign) ↦ (pair k).endpoint side sign` (from `A.no_triple`)
and `Countable κ`. -/
theorem exists_stage3_disc_whitney_pairs_inj_A4
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (_ : Countable κ) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      Function.Injective (fun z : κ × Bool × Bool => (pair z.1).endpoint z.2.1 z.2.2) ∧
      ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s,
          (((pair k).firstDisc, (pair k).firstPoint s) = (i, x) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (j, y)) ∨
          (((pair k).firstDisc, (pair k).firstPoint s) = (j, y) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (i, x)) := by
  classical
  obtain ⟨enum, henum⟩ := @exists_injective_nat ι P.countable_index
  let sig (i j : ι) (p : ClosedD2 × ClosedD2) :=
    manifoldTransverseSign4D P.orient (discCoreMap4D (A.F i))
      (discCoreMap4D (A.F j)) p.1.1 p.2.1
  let D (i : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2}
  have hhalf (i : ι) :
      ∃ H : Set (ClosedD2 × ClosedD2), H ⊆ D i ∧
        Disjoint H (Prod.swap '' H) ∧ D i = H ∪ Prod.swap '' H ∧
        IsAlgebraicallyBalanced H (sig i i) := by
    refine IsAlgebraicallyBalanced.unordered_of_symmetric (A.FF_self_balanced i)
      (fun p hp => hp.1) (fun p hp => ⟨hp.1.symm, hp.2.symm⟩) ?_
    intro p hp
    dsimp [sig]
    apply manifoldTransverseSign4D_swap P.orient
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hp.2
  choose H hHsub hHdisj hHunion hHbal using hhalf
  let C (i j : ι) : Set (ClosedD2 × ClosedD2) :=
    if i = j then H i else if enum i < enum j then
      {p | (A.F i).core p.1 = (A.F j).core p.2}
    else ∅
  have hCbal (i j : ι) : IsAlgebraicallyBalanced (C i j) (sig i j) := by
    by_cases hij : i = j
    · subst j
      simpa [C] using hHbal i
    · by_cases hlt : enum i < enum j
      · simpa [C, hij, hlt, sig] using A.FF_ne_balanced i j hij
      · simpa [C, hij, hlt] using IsAlgebraicallyBalanced.empty (sig i j)
  have hCsub (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      (i, p.1) ≠ (j, p.2) ∧ (A.F i).core p.1 = (A.F j).core p.2 := by
    by_cases hij : i = j
    · subst j
      have hp' : p ∈ H i := by simpa [C] using hp
      have h : p ∈ D i := hHsub i hp'
      exact ⟨fun heq => h.1 (congrArg Prod.snd heq), h.2⟩
    · by_cases hlt : enum i < enum j
      · refine ⟨fun heq => hij (congrArg Prod.fst heq), ?_⟩
        simpa [C, hij, hlt] using hp
      · exfalso; simp [C, hij, hlt] at hp
  have hC_asym (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      (p.2, p.1) ∉ C j i := by
    by_cases hij : i = j
    · subst j
      have hp' : p ∈ H i := by simpa [C] using hp
      intro hswap
      have hswap' : (p.2, p.1) ∈ H i := by simpa [C] using hswap
      exact Set.disjoint_left.mp (hHdisj i) hp' ⟨(p.2, p.1), hswap', rfl⟩
    · by_cases hlt : enum i < enum j
      · intro hswap
        have hji : j ≠ i := fun h => hij h.symm
        have hnotlt : ¬ enum j < enum i := not_lt.mpr hlt.le
        simp [C, hji, hnotlt] at hswap
      · exfalso; simp [C, hij, hlt] at hp
  let Pos (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = 1}
  let Neg (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = -1}
  let e (i j : ι) : Pos i j ≃ Neg i j := (hCbal i j).2.2.some
  let κ := Σ i : ι, Σ j : ι, Pos i j
  let pt (k : κ) (s : Bool) : ClosedD2 × ClosedD2 :=
    if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : κ) (s : Bool) : pt k s ∈ C k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : κ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  let pair (k : κ) : Stage3WhitneyDoublePointPair P A.F :=
    { firstDisc := k.1
      secondDisc := k.2.1
      firstPoint := fun s => (pt k s).1
      secondPoint := fun s => (pt k s).2
      distinct := fun s => (hCsub _ _ _ (hpt k s)).1
      same_image := fun s => (hCsub _ _ _ (hpt k s)).2
      signed := hsign k }
  have hCount : Countable κ := by
    have : Countable ι := P.countable_index
    have : ∀ i j : ι, Countable (Pos i j) := fun i j => by
      have hfin : (C i j).Finite := (hCbal i j).1
      have hsub : {p : ClosedD2 × ClosedD2 | p ∈ C i j ∧ sig i j p = 1}.Finite :=
        hfin.subset fun _ hp => hp.1
      have : Finite (Pos i j) := hsub.to_subtype
      infer_instance
    infer_instance
  have hinj : Function.Injective (fun z : κ × Bool × Bool => (pair z.1).endpoint z.2.1 z.2.2) := by
    rintro ⟨⟨i₁, j₁, p₁⟩, b₁, s₁⟩ ⟨⟨i₂, j₂, p₂⟩, b₂, s₂⟩ heq
    let k₁ : κ := ⟨i₁, j₁, p₁⟩
    let k₂ : κ := ⟨i₂, j₂, p₂⟩
    have heq' : (pair k₁).endpoint b₁ s₁ = (pair k₂).endpoint b₂ s₂ := heq
    have h1 := pairArc_endpoint_partner A pair (k₁, b₁) s₁
    have h2 := pairArc_endpoint_partner A pair (k₂, b₂) s₂
    have hpartner : (pair k₁).endpoint (!b₁) s₁ = (pair k₂).endpoint (!b₂) s₂ := by
      by_contra hne
      have hne1 : (Sum.inl ((pair k₁).endpoint b₁ s₁) : SheetDom ι) ≠
          Sum.inl ((pair k₁).endpoint (!b₁) s₁) := fun h => h1.1 (Sum.inl.inj h)
      have hne2 : (Sum.inl ((pair k₁).endpoint b₁ s₁) : SheetDom ι) ≠
          Sum.inl ((pair k₂).endpoint (!b₂) s₂) := fun h => h2.1 (heq'.symm.trans (Sum.inl.inj h))
      have hne3 : (Sum.inl ((pair k₁).endpoint (!b₁) s₁) : SheetDom ι) ≠
          Sum.inl ((pair k₂).endpoint (!b₂) s₂) := fun h => hne (Sum.inl.inj h)
      have hImg2 : (A.F ((pair k₁).endpoint b₁ s₁).1).core ((pair k₁).endpoint b₁ s₁).2 =
          (A.F ((pair k₂).endpoint (!b₂) s₂).1).core ((pair k₂).endpoint (!b₂) s₂).2 := by
        rw [heq']; exact h2.2
      exact A.no_triple _ _ _ hne1 hne2 hne3 h1.2 hImg2
    have hb : b₁ = b₂ := by
      by_contra hbne
      cases b₁ <;> cases b₂
      · exact hbne rfl
      · have hfirst : (j₁, (pt k₁ s₁).2) = (i₂, (pt k₂ s₂).1) := heq'
        have hsec : (i₁, (pt k₁ s₁).1) = (j₂, (pt k₂ s₂).2) := hpartner
        have hi1 : j₁ = i₂ := congrArg Prod.fst hfirst
        have hi2 : i₁ = j₂ := congrArg Prod.fst hsec
        have hp1 : (pt k₁ s₁).2 = (pt k₂ s₂).1 := congrArg Prod.snd hfirst
        have hp2 : (pt k₁ s₁).1 = (pt k₂ s₂).2 := congrArg Prod.snd hsec
        have hmem2 : ((pt k₁ s₁).2, (pt k₁ s₁).1) ∈ C j₁ i₁ := by
          rw [hi1, hi2, hp1, hp2]; exact hpt k₂ s₂
        exact hC_asym i₁ j₁ (pt k₁ s₁) (hpt k₁ s₁) hmem2
      · have hfirst : (i₁, (pt k₁ s₁).1) = (j₂, (pt k₂ s₂).2) := heq'
        have hsec : (j₁, (pt k₁ s₁).2) = (i₂, (pt k₂ s₂).1) := hpartner
        have hi1 : i₁ = j₂ := congrArg Prod.fst hfirst
        have hi2 : j₁ = i₂ := congrArg Prod.fst hsec
        have hp1 : (pt k₁ s₁).1 = (pt k₂ s₂).2 := congrArg Prod.snd hfirst
        have hp2 : (pt k₁ s₁).2 = (pt k₂ s₂).1 := congrArg Prod.snd hsec
        have hmem2 : ((pt k₁ s₁).2, (pt k₁ s₁).1) ∈ C j₁ i₁ := by
          rw [hi1, hi2, hp1, hp2]; exact hpt k₂ s₂
        exact hC_asym i₁ j₁ (pt k₁ s₁) (hpt k₁ s₁) hmem2
      · exact hbne rfl
    subst hb
    have hF_eq : (i₁, (pt k₁ s₁).1) = (i₂, (pt k₂ s₂).1) := by
      cases b₁
      · exact hpartner
      · exact heq'
    have hS_eq : (j₁, (pt k₁ s₁).2) = (j₂, (pt k₂ s₂).2) := by
      cases b₁
      · exact heq'
      · exact hpartner
    have hi : i₁ = i₂ := (Prod.mk.inj hF_eq).1
    have hj : j₁ = j₂ := (Prod.mk.inj hS_eq).1
    have hpt1 : (pt k₁ s₁).1 = (pt k₂ s₂).1 := (Prod.mk.inj hF_eq).2
    have hpt2 : (pt k₁ s₁).2 = (pt k₂ s₂).2 := (Prod.mk.inj hS_eq).2
    have hpt_eq : pt k₁ s₁ = pt k₂ s₂ := Prod.ext hpt1 hpt2
    have hs : s₁ = s₂ := by
      have hsig_eq : signToInt s₁ = signToInt s₂ := by
        have h1s : sig i₁ j₁ (pt k₁ s₁) = signToInt s₁ := hsign k₁ s₁
        have h2s : sig i₂ j₂ (pt k₂ s₂) = signToInt s₂ := hsign k₂ s₂
        rw [← h1s, ← h2s, hi, hj, hpt_eq]
      cases s₁ <;> cases s₂ <;> simp [signToInt] at hsig_eq ⊢
    subst hs
    subst hi; subst hj
    have hp : p₁ = p₂ := by
      cases s₁
      · have heval : e i₁ j₁ p₁ = e i₁ j₁ p₂ := Subtype.ext (by simpa [pt, k₁, k₂] using hpt_eq)
        exact (e i₁ j₁).injective heval
      · exact Subtype.ext (by simpa [pt, k₁, k₂] using hpt_eq)
    subst hp; rfl
  have hhit (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      ∃ k : κ, ∃ s : Bool,
        ((pair k).firstDisc, (pair k).firstPoint s) = (i, p.1) ∧
        ((pair k).secondDisc, (pair k).secondPoint s) = (j, p.2) := by
    rcases (hCbal i j).2.1 p hp with hpos | hneg
    · exact ⟨⟨i, j, ⟨p, hp, hpos⟩⟩, true, rfl, rfl⟩
    · let q : Neg i j := ⟨p, hp, hneg⟩
      refine ⟨⟨i, j, (e i j).symm q⟩, false, ?_, ?_⟩
      · change (i, ((e i j) ((e i j).symm q)).1.1) = (i, p.1)
        rw [Equiv.apply_symm_apply]
      · change (j, ((e i j) ((e i j).symm q)).1.2) = (j, p.2)
        rw [Equiv.apply_symm_apply]
  refine ⟨κ, hCount, pair, hinj, ?_⟩
  intro i j x y hne heq
  by_cases hij : i = j
  · subst j
    have hxy : x ≠ y := fun h => hne (by rw [h])
    have hmem : (x, y) ∈ D i := ⟨hxy, heq⟩
    rw [hHunion i] at hmem
    rcases hmem with hH | ⟨p, hp, hp_eq⟩
    · have hp : (x, y) ∈ C i i := by simpa [C] using hH
      obtain ⟨k, s, h1, h2⟩ := hhit i i (x, y) hp
      exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
    · have hp' : p ∈ C i i := by simpa [C] using hp
      obtain ⟨k, s, h1, h2⟩ := hhit i i p hp'
      have hx : p.2 = x := congrArg Prod.fst hp_eq
      have hy : p.1 = y := congrArg Prod.snd hp_eq
      exact ⟨k, s, Or.inr ⟨by simpa [hy] using h1, by simpa [hx] using h2⟩⟩
  · have henum_ne : enum i ≠ enum j := fun h => hij (henum h)
    rcases lt_or_gt_of_ne henum_ne with hlt | hgt
    · have hp : (x, y) ∈ C i j := by simpa [C, hij, hlt] using heq
      obtain ⟨k, s, h1, h2⟩ := hhit i j (x, y) hp
      exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
    · have hp : (y, x) ∈ C j i := by
        simpa [C, (show j ≠ i from fun h => hij h.symm), hgt] using heq.symm
      obtain ⟨k, s, h1, h2⟩ := hhit j i (y, x) hp
      exact ⟨k, s, Or.inr ⟨h1, h2⟩⟩

/-- Global disc–disc Whitney pairing together with simultaneous pairwise-disjoint smooth
parameter strips on every disc `A.F i` avoiding `A.dualPreimage i` and `∂D²`. -/
structure Stage3DiscWhitneyArcs_A4 (A : Stage3CassonGeometricData P δ) where
  κ : Type
  countable_κ : Countable κ
  pair : κ → Stage3WhitneyDoublePointPair P A.F
  endpoint_inj : Function.Injective (fun z : κ × Bool × Bool => (pair z.1).endpoint z.2.1 z.2.2)
  covers : ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
    (A.F i).core x = (A.F j).core y →
    ∃ k s,
      (((pair k).firstDisc, (pair k).firstPoint s) = (i, x) ∧
        ((pair k).secondDisc, (pair k).secondPoint s) = (j, y)) ∨
      (((pair k).firstDisc, (pair k).firstPoint s) = (j, y) ∧
        ((pair k).secondDisc, (pair k).secondPoint s) = (i, x))
  stripMap : κ → Bool → Euc 2 ≃ₜ Euc 2
  stripY : κ → Bool → ℝ
  stripMargin : κ → Bool → ℝ
  stripMargin_pos : ∀ k b, 0 < stripMargin k b
  stripSmooth : ∀ k b, ContDiff ℝ ∞ (stripMap k b)
  stripInverseSmooth : ∀ k b, ContDiff ℝ ∞ (stripMap k b).symm
  stripMap_fix : ∀ k b u, ‖u‖ ≥ 1 → stripMap k b u = u ∧ (stripMap k b).symm u = u
  stripLo : ∀ k b, stripMap k b (WithLp.toLp 2 ![-(1 / 4 : ℝ), stripY k b]) =
    (((pair k).endpoint b false).2 : Euc 2)
  stripHi : ∀ k b, stripMap k b (WithLp.toLp 2 ![(1 / 4 : ℝ), stripY k b]) =
    (((pair k).endpoint b true).2 : Euc 2)
  stripRect : ∀ k b (u : Euc 2), |u 0| ≤ 1 / 4 + stripMargin k b →
    |u 1 - stripY k b| ≤ stripMargin k b →
    stripMap k b u ∈ OpenD2 ∧ stripMap k b u ≠ (A.dualPreimage (pairArcIndex A pair (k, b)) : Euc 2)
  stripMap_same : ∀ k l b₁ b₂,
    pairArcIndex A pair (k, b₁) = pairArcIndex A pair (l, b₂) →
    stripMap k b₁ = stripMap l b₂
  stripSep : ∀ k l b₁ b₂, (k, b₁) ≠ (l, b₂) →
    pairArcIndex A pair (k, b₁) = pairArcIndex A pair (l, b₂) →
    2 * stripMargin k b₁ < |stripY k b₁ - stripY l b₂|

/-- Existence of the global disc–disc Whitney strip family for any `Stage3CassonGeometricData`. -/
theorem exists_stage3_disc_whitney_arcs_A4
    (A : Stage3CassonGeometricData P δ) :
    Nonempty (Stage3DiscWhitneyArcs_A4 A) := by
  classical
  obtain ⟨κ, hCount, pair, hinj, hcover⟩ := exists_stage3_disc_whitney_pairs_inj_A4 A
  choose m e Ψ y d hd hΨsm hΨinv hΨfix hLo hHi hRect hSep using
    fun i => exists_stage3_disc_pair_strips A pair hinj i
  let idx (k : κ) (b : Bool) : Fin (m (pairArcIndex A pair (k, b))) :=
    (e (pairArcIndex A pair (k, b))).symm ⟨(k, b), rfl⟩
  refine ⟨{
    κ := κ
    countable_κ := hCount
    pair := pair
    endpoint_inj := hinj
    covers := hcover
    stripMap := fun k b => Ψ (pairArcIndex A pair (k, b))
    stripY := fun k b => y (pairArcIndex A pair (k, b)) (idx k b)
    stripMargin := fun k b => d (pairArcIndex A pair (k, b))
    stripMargin_pos := fun k b => hd _
    stripSmooth := fun k b => hΨsm _
    stripInverseSmooth := fun k b => hΨinv _
    stripMap_fix := fun k b => hΨfix _
    stripLo := fun k b => by
      have h := hLo (pairArcIndex A pair (k, b)) (idx k b)
      have he : (e (pairArcIndex A pair (k, b)) (idx k b)).1 = (k, b) := by
        simp [idx]
      simpa [he] using h
    stripHi := fun k b => by
      have h := hHi (pairArcIndex A pair (k, b)) (idx k b)
      have he : (e (pairArcIndex A pair (k, b)) (idx k b)).1 = (k, b) := by
        simp [idx]
      simpa [he] using h
    stripRect := fun k b u hu0 hu1 => by
      have h := hRect (pairArcIndex A pair (k, b)) (idx k b) u hu0 hu1
      exact ⟨h.1, fun heq => h.2 (Set.mem_singleton_iff.mpr heq)⟩
    stripMap_same := fun k l b₁ b₂ heq => by rw [heq]
    stripSep := fun k l b₁ b₂ hne heq => by
      set i := pairArcIndex A pair (k, b₁)
      have hl : pairArcIndex A pair (l, b₂) = i := heq.symm
      let a₁ : Fin (m i) := (e i).symm ⟨(k, b₁), rfl⟩
      let a₂ : Fin (m i) := (e i).symm ⟨(l, b₂), hl⟩
      have ha_ne : a₁ ≠ a₂ := fun h => hne (congrArg Subtype.val ((e i).symm.injective h))
      have hsep := hSep i a₁ a₂ ha_ne
      have hy₂ : y (pairArcIndex A pair (l, b₂)) (idx l b₂) = y i a₂ := by
        have hgen : ∀ (j : ι) (hj : pairArcIndex A pair (l, b₂) = j),
            y (pairArcIndex A pair (l, b₂)) (idx l b₂) = y j ((e j).symm ⟨(l, b₂), hj⟩) := by
          rintro j rfl; rfl
        exact hgen i hl
      simpa only [hy₂, a₁, idx] using hsep }⟩

namespace Stage3DiscWhitneyArcs_A4

variable {A : Stage3CassonGeometricData P δ} (D : Stage3DiscWhitneyArcs_A4 A)

/-- The parameter curve `[0, 1] → ClosedD2` on side `b` (`true` = first disc, `false` = second disc). -/
def sideParam (k : D.κ) (b : Bool) : C(unitInterval, ClosedD2) :=
  ⟨fun t => ⟨D.stripMap k b (stripLine (D.stripY k b) t),
    ball_subset_closedBall (D.stripRect k b (stripLine (D.stripY k b) t)
      (by
        change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 + D.stripMargin k b
        have h0 : (0 : ℝ) ≤ t := t.2.1
        have h1 : (t : ℝ) ≤ 1 := t.2.2
        have hm : 0 < D.stripMargin k b := D.stripMargin_pos k b
        rw [abs_le]; constructor <;> linarith)
      (by
        change |D.stripY k b - D.stripY k b| ≤ D.stripMargin k b
        rw [sub_self, abs_zero]; exact (D.stripMargin_pos k b).le)).1⟩,
    ((D.stripMap k b).continuous.comp (by
      unfold stripLine
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.add (continuous_subtype_val.div_const 2)
      · exact continuous_const)).subtype_mk _⟩

lemma sideParam_open (k : D.κ) (b : Bool) (t : unitInterval) :
    ((D.sideParam k b t : ClosedD2) : Euc 2) ∈ OpenD2 :=
  (D.stripRect k b (stripLine (D.stripY k b) t)
    (by
      change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 + D.stripMargin k b
      have h0 : (0 : ℝ) ≤ t := t.2.1; have h1 : (t : ℝ) ≤ 1 := t.2.2
      rw [abs_le]; constructor <;> linarith [D.stripMargin_pos k b])
    (by change |D.stripY k b - D.stripY k b| ≤ _; rw [sub_self, abs_zero]; exact (D.stripMargin_pos k b).le)).1

lemma sideParam_avoid_dual (k : D.κ) (b : Bool) (t : unitInterval) :
    D.sideParam k b t ≠ A.dualPreimage (pairArcIndex A D.pair (k, b)) := fun h =>
  (D.stripRect k b (stripLine (D.stripY k b) t)
    (by
      change |-(1 / 4 : ℝ) + (t : ℝ) / 2| ≤ 1 / 4 + D.stripMargin k b
      have h0 : (0 : ℝ) ≤ t := t.2.1; have h1 : (t : ℝ) ≤ 1 := t.2.2
      rw [abs_le]; constructor <;> linarith [D.stripMargin_pos k b])
    (by change |D.stripY k b - D.stripY k b| ≤ _; rw [sub_self, abs_zero]; exact (D.stripMargin_pos k b).le)).2
    (congrArg Subtype.val h)

lemma sideParam_end (k : D.κ) (b s : Bool) :
    D.sideParam k b (endParam s) = ((D.pair k).endpoint b s).2 := by
  apply Subtype.ext
  cases s
  · change D.stripMap k b (stripLine (D.stripY k b) 0) = _
    have hline : stripLine (D.stripY k b) 0 = WithLp.toLp 2 ![-(1 / 4 : ℝ), D.stripY k b] := by
      ext i; fin_cases i <;> simp [stripLine]
    rw [hline]; exact D.stripLo k b
  · change D.stripMap k b (stripLine (D.stripY k b) 1) = _
    have hline : stripLine (D.stripY k b) 1 = WithLp.toLp 2 ![(1 / 4 : ℝ), D.stripY k b] := by
      ext i; fin_cases i
      · simp [stripLine]; norm_num
      · simp [stripLine]
    rw [hline]; exact D.stripHi k b

lemma sideParam_tagged_inj {k l : D.κ} {b₁ b₂ : Bool} {s t : unitInterval}
    (hi : pairArcIndex A D.pair (k, b₁) = pairArcIndex A D.pair (l, b₂))
    (hx : D.sideParam k b₁ s = D.sideParam l b₂ t) :
    (k, b₁) = (l, b₂) ∧ s = t := by
  have hval : D.stripMap k b₁ (stripLine (D.stripY k b₁) s) =
      D.stripMap l b₂ (stripLine (D.stripY l b₂) t) := congrArg Subtype.val hx
  rw [D.stripMap_same k l b₁ b₂ hi] at hval
  have hline : stripLine (D.stripY k b₁) s = stripLine (D.stripY l b₂) t :=
    (D.stripMap l b₂).injective hval
  have hy : D.stripY k b₁ = D.stripY l b₂ := by
    have h1 := congrArg (fun u : Euc 2 => u 1) hline
    simpa [stripLine] using h1
  have hkb : (k, b₁) = (l, b₂) := by
    by_contra hne
    have hsep := D.stripSep k l b₁ b₂ hne hi
    rw [hy, sub_self, abs_zero] at hsep
    linarith [D.stripMargin_pos k b₁]
  have hst : s = t := by
    have h0 := congrArg (fun u : Euc 2 => u 0) hline
    change -(1 / 4 : ℝ) + (s : ℝ) / 2 = -(1 / 4 : ℝ) + (t : ℝ) / 2 at h0
    exact Subtype.ext (by linarith)
  exact ⟨hkb, hst⟩

/-- Ambient Whitney guide arc on side `b` of pair `k`. -/
def sideArc (k : D.κ) (b : Bool) : C(unitInterval, M) :=
  (A.F (pairArcIndex A D.pair (k, b))).core.comp (D.sideParam k b)

/-- Compact ambient Whitney circle image of pair `k`. -/
def image (k : D.κ) : Set M :=
  Set.range (D.sideArc k true) ∪ Set.range (D.sideArc k false)

lemma sideArc_endpoint_eq (k : D.κ) (s : Bool) :
    D.sideArc k true (endParam s) = D.sideArc k false (endParam s) := by
  change (A.F (D.pair k).firstDisc).core (D.sideParam k true (endParam s)) =
    (A.F (D.pair k).secondDisc).core (D.sideParam k false (endParam s))
  rw [D.sideParam_end k true s, D.sideParam_end k false s]
  exact (D.pair k).same_image s

lemma sideArc_hit {k l : D.κ} {b₁ b₂ : Bool} {s t : unitInterval}
    (heq : D.sideArc k b₁ s = D.sideArc l b₂ t) :
    k = l ∧ ((b₁ = b₂ ∧ s = t) ∨ (b₁ = !b₂ ∧ ∃ e : Bool, s = endParam e ∧ t = endParam e)) := by
  let i₁ := pairArcIndex A D.pair (k, b₁)
  let i₂ := pairArcIndex A D.pair (l, b₂)
  let x₁ := D.sideParam k b₁ s
  let x₂ := D.sideParam l b₂ t
  by_cases hsame : (i₁, x₁) = (i₂, x₂)
  · have hi : i₁ = i₂ := (Prod.mk.inj hsame).1
    have hx : x₁ = x₂ := (Prod.mk.inj hsame).2
    obtain ⟨hkb, hst⟩ := D.sideParam_tagged_inj hi hx
    exact ⟨congrArg Prod.fst hkb, Or.inl ⟨congrArg Prod.snd hkb, hst⟩⟩
  · obtain ⟨m, e, hm | hm⟩ := D.covers i₁ i₂ x₁ x₂ hsame heq
    · have h1 : D.sideParam k b₁ s = ((D.pair m).endpoint true e).2 := by
        simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.1).symm
      have hi1 : i₁ = pairArcIndex A D.pair (m, true) := by
        simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.1).symm
      rw [← D.sideParam_end m true e] at h1
      obtain ⟨hkm, hs⟩ := D.sideParam_tagged_inj hi1 h1
      have h2 : D.sideParam l b₂ t = ((D.pair m).endpoint false e).2 := by
        simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.2).symm
      have hi2 : i₂ = pairArcIndex A D.pair (m, false) := by
        simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.2).symm
      rw [← D.sideParam_end m false e] at h2
      obtain ⟨hlm, ht⟩ := D.sideParam_tagged_inj hi2 h2
      have hk : k = m := congrArg Prod.fst hkm
      have hb1 : b₁ = true := congrArg Prod.snd hkm
      have hl : l = m := congrArg Prod.fst hlm
      have hb2 : b₂ = false := congrArg Prod.snd hlm
      exact ⟨hk.trans hl.symm, Or.inr ⟨by rw [hb1, hb2]; rfl, e, hs, ht⟩⟩
    · have h1 : D.sideParam l b₂ t = ((D.pair m).endpoint true e).2 := by
        simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.1).symm
      have hi1 : i₂ = pairArcIndex A D.pair (m, true) := by
        simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.1).symm
      rw [← D.sideParam_end m true e] at h1
      obtain ⟨hlm, ht⟩ := D.sideParam_tagged_inj hi1 h1
      have h2 : D.sideParam k b₁ s = ((D.pair m).endpoint false e).2 := by
        simpa [Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.snd hm.2).symm
      have hi2 : i₁ = pairArcIndex A D.pair (m, false) := by
        simpa [pairArcIndex, Stage3WhitneyDoublePointPair.endpoint] using (congrArg Prod.fst hm.2).symm
      rw [← D.sideParam_end m false e] at h2
      obtain ⟨hkm, hs⟩ := D.sideParam_tagged_inj hi2 h2
      have hk : k = m := congrArg Prod.fst hkm
      have hb1 : b₁ = false := congrArg Prod.snd hkm
      have hl : l = m := congrArg Prod.fst hlm
      have hb2 : b₂ = true := congrArg Prod.snd hlm
      exact ⟨hk.trans hl.symm, Or.inr ⟨by rw [hb1, hb2]; rfl, e, hs, ht⟩⟩

theorem image_pairwise_disjoint : Pairwise (Disjoint on D.image) := by
  intro k l hkl
  change Disjoint (D.image k) (D.image l)
  rw [Set.disjoint_left]
  rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) (⟨t, ht⟩ | ⟨t, ht⟩)
  · exact hkl (D.sideArc_hit ht.symm).1
  · exact hkl (D.sideArc_hit ht.symm).1
  · exact hkl (D.sideArc_hit ht.symm).1
  · exact hkl (D.sideArc_hit ht.symm).1

theorem isCompact_image (k : D.κ) : IsCompact (D.image k) :=
  (isCompact_range (D.sideArc k true).continuous).union
    (isCompact_range (D.sideArc k false).continuous)

theorem image_disjoint_obstacle_and_duals (k : D.κ) :
    Disjoint (D.image k)
      ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core) := by
  rw [Set.disjoint_left]
  have hside : ∀ (b : Bool) (t : unitInterval),
      D.sideArc k b t ∉ (K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core := by
    intro b t hmem
    let i := pairArcIndex A D.pair (k, b)
    let x := D.sideParam k b t
    have hx_open : (x : Euc 2) ∈ OpenD2 := D.sideParam_open k b t
    rcases hmem with (hK | hbdy) | hG
    · exact Set.disjoint_left.mp (A.F i).disjoint_K ((A.F i).range_core_subset ⟨x, rfl⟩) hK
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbdy
      by_cases hij : i = j
      · subst j
        have hx_int : (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ handleInterior :=
          ⟨hx_open, mem_ball_zero_iff.mpr (by norm_num)⟩
        exact Set.disjoint_left.mp (A.F_int_disj_bdy i) ⟨_, hx_int, rfl⟩ hj
      · exact Set.disjoint_left.mp (A.F_disj_bdy_ne i j hij)
          ((A.F i).range_core_subset ⟨x, rfl⟩) hj
    · obtain ⟨j, u, hu⟩ := Set.mem_iUnion.mp hG
      by_cases hij : i = j
      · subst j
        let u₀ := (A.diag i).choose_spec.choose
        have hu₀ : (A.F i).core (A.dualPreimage i) = (A.G i).core u₀ :=
          (A.diag i).choose_spec.choose_spec
        have hx_eq : x = A.dualPreimage i :=
          (A.diag_unique i x (A.dualPreimage i) u u₀ hu.symm hu₀).1
        exact D.sideParam_avoid_dual k b t hx_eq
      · exact Set.disjoint_left.mp (A.off_diag i j hij) ⟨x, rfl⟩ ⟨u, hu⟩
  rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) hmem
  · exact hside true t hmem
  · exact hside false t hmem

theorem locallyFinite_image : LocallyFinite D.image := by
  intro x
  obtain ⟨U, hU, hfin⟩ := A.FG_lf x
  let S_i : Set ι := {i | ((Set.range (A.F i).framing ∪ Set.range (A.G i).framing) ∩ U).Nonempty}
  have hS_fin : S_i.Finite := hfin
  have hfib_fin : ∀ i : ι, {k : D.κ | (D.pair k).firstDisc = i ∨ (D.pair k).secondDisc = i}.Finite := by
    intro i
    have hf := finite_pairArc_fiber A D.pair D.endpoint_inj i
    refine (hf.image Prod.fst).subset ?_
    rintro k (h1 | h2)
    · exact ⟨(k, true), h1, rfl⟩
    · exact ⟨(k, false), h2, rfl⟩
  refine ⟨U, hU, (hS_fin.biUnion fun i _ => hfib_fin i).subset ?_⟩
  rintro k ⟨y, (⟨t, rfl⟩ | ⟨t, rfl⟩), hyU⟩
  · refine Set.mem_biUnion ?_ (Or.inl rfl)
    exact ⟨_, Or.inl ((A.F _).range_core_subset ⟨_, rfl⟩), hyU⟩
  · refine Set.mem_biUnion ?_ (Or.inr rfl)
    exact ⟨_, Or.inl ((A.F _).range_core_subset ⟨_, rfl⟩), hyU⟩

theorem image_small (ρ : ControlRadius)
    (hδ : ∀ t, δ t ≤ chainControlRadius ρ 2 (by omega) t) (k : D.κ) :
    HasControlDiameter r ρ (D.image k) := by
  have h1 : HasControlDiameter r (chainControlRadius ρ 2 (by omega))
      (Set.range (D.sideArc k true)) :=
    (hasControlDiameter_mono_radius hδ (A.F_small (D.pair k).firstDisc)).mono (by
      rintro _ ⟨t, rfl⟩; exact (A.F _).range_core_subset ⟨_, rfl⟩)
  have h2 : HasControlDiameter r (chainControlRadius ρ 2 (by omega))
      (Set.range (D.sideArc k false)) :=
    (hasControlDiameter_mono_radius hδ (A.F_small (D.pair k).secondDisc)).mono (by
      rintro _ ⟨t, rfl⟩; exact (A.F _).range_core_subset ⟨_, rfl⟩)
  have hmeet : ∃ m : M, m ∈ Set.range (D.sideArc k true) ∧ m ∈ Set.range (D.sideArc k false) :=
    ⟨D.sideArc k true (endParam true), ⟨endParam true, rfl⟩,
      ⟨endParam true, (D.sideArc_endpoint_eq k true).symm⟩⟩
  obtain ⟨m, hm1, hm2⟩ := hmeet
  refine hasControlDiameter_of_chain (N := 2) (by omega) ?_
  intro x hx y hy
  rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
  · refine ⟨![x, y, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact h1 x hx1 y hy1
    · change dist (r y) (r y) < _
      rw [dist_self]; exact (chainControlRadius ρ 2 (by omega)).pos _
  · refine ⟨![x, m, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact h1 x hx1 m hm1
    · exact h2 m hm2 y hy2
  · refine ⟨![x, m, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact h2 x hx2 m hm2
    · exact h1 m hm1 y hy1
  · refine ⟨![x, y, y], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact h2 x hx2 y hy2
    · change dist (r y) (r y) < _
      rw [dist_self]; exact (chainControlRadius ρ 2 (by omega)).pos _

/-- Pairwise-disjoint, locally finite, controlled compact neighborhoods of all disc–disc
Whitney circles avoiding `K ∪ (⋃ bdy) ∪ (⋃ (A.G i).core)`. -/
theorem exists_control_neighborhoods_A4 (δW : ControlRadius)
    (hδ : ∀ t, δ t ≤ stage3WhitneySourceRadius δW t) :
    ∃ N : D.κ → Set M,
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, HasControlDiameter r (stage3WhitneyLoopRadius δW) (N k)) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hG_cl : IsClosed (⋃ i, Set.range (A.G i).core) :=
    (A.FG_lf.subset fun i => (A.G i).range_core_subset.trans Set.subset_union_right).isClosed_iUnion
      fun i => (isCompact_range (A.G i).core.continuous).isClosed
  exact exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r
    (P.isClosed_K_union_bdy.union hG_cl) D.isCompact_image D.image_disjoint_obstacle_and_duals
    D.image_pairwise_disjoint D.locallyFinite_image
    (D.image_small (chainControlRadius (stage3WhitneyLoopRadius δW) 3 (by omega)) hδ)

/-- Base strip maps putting the first disc arc on axis 0 and the second disc arc on axis 1. -/
def firstStripBase (k : D.κ) : Euc 2 → Euc 2 :=
  D.stripMap k true ∘ stage3ArcAffine (D.stripY k true) false

def secondStripBase (k : D.κ) : Euc 2 → Euc 2 :=
  D.stripMap k false ∘ stage3ArcAffine (D.stripY k false) true

theorem firstStripBase_regular (k : D.κ) :
    ContDiff ℝ ∞ (D.firstStripBase k) ∧
      ∀ q, Function.Bijective (fderiv ℝ (D.firstStripBase k) q) := by
  have hA := a4_arcAffine_regular (D.stripY k true) false
  refine ⟨(D.stripSmooth k true).comp hA.1, fun q => ?_⟩
  unfold firstStripBase
  rw [fderiv_comp q ((D.stripSmooth k true).differentiable (by simp) _)
    (hA.1.differentiable (by simp) q)]
  exact (stage3_strip_base_diffeo_regular (D.stripMap k true) (D.stripSmooth k true)
    (D.stripInverseSmooth k true) _).comp (hA.2 q)

theorem secondStripBase_regular (k : D.κ) :
    ContDiff ℝ ∞ (D.secondStripBase k) ∧
      ∀ q, Function.Bijective (fderiv ℝ (D.secondStripBase k) q) := by
  have hA := a4_arcAffine_regular (D.stripY k false) true
  refine ⟨(D.stripSmooth k false).comp hA.1, fun q => ?_⟩
  unfold secondStripBase
  rw [fderiv_comp q ((D.stripSmooth k false).differentiable (by simp) _)
    (hA.1.differentiable (by simp) q)]
  exact (stage3_strip_base_diffeo_regular (D.stripMap k false) (D.stripSmooth k false)
    (D.stripInverseSmooth k false) _).comp (hA.2 q)

/-- Full 4D framing extensions in strip coordinates. -/
def firstStripMap (k : D.κ) : Euc4 → M :=
  (A.F (D.pair k).firstDisc).extMap ∘ stage3StripBaseLift (D.firstStripBase k)

def secondStripMap (k : D.κ) : Euc4 → M :=
  (A.F (D.pair k).secondDisc).extMap ∘ stage3StripBaseLift (D.secondStripBase k)

def orientedFirstStripMap (k : D.κ) (b : Bool) : Euc4 → M :=
  D.firstStripMap k ∘ stage3StripBaseLift (flipEuc2 b)

def stripRadius (k : D.κ) : ℝ :=
  min (1 / 8) (min (D.stripMargin k true) (D.stripMargin k false))

theorem stripRadius_pos (k : D.κ) : 0 < D.stripRadius k :=
  lt_min (by norm_num) (lt_min (D.stripMargin_pos k true) (D.stripMargin_pos k false))

theorem stripRadius_lt (k : D.κ) : D.stripRadius k < 1 / 4 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

theorem firstStripMap_smooth (k : D.κ) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.firstStripMap k) :=
  (stage3_disc_strip_regular (A.F (D.pair k).firstDisc) (A.F_bij (D.pair k).firstDisc)
    (D.firstStripBase k) (D.firstStripBase_regular k).1 (D.firstStripBase_regular k).2).1

theorem secondStripMap_smooth (k : D.κ) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.secondStripMap k) :=
  (stage3_disc_strip_regular (A.F (D.pair k).secondDisc) (A.F_bij (D.pair k).secondDisc)
    (D.secondStripBase k) (D.secondStripBase_regular k).1 (D.secondStripBase_regular k).2).1

theorem firstStripMap_regular (k : D.κ) (z : Euc4)
    (h0 : |z 0| < 1 + D.stripRadius k) (h1 : |z 1| < D.stripRadius k)
    (h2 : |z 2| < D.stripRadius k) (h3 : |z 3| < D.stripRadius k) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (D.firstStripMap k z) ∘ D.firstStripMap k) z) := by
  have hd : D.stripRadius k ≤ D.stripMargin k true := (min_le_right _ _).trans (min_le_left _ _)
  let q := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  have hq0 : |(stage3ArcAffine (D.stripY k true) false q) 0| ≤ 1 / 4 + D.stripMargin k true := by
    change |z 0 / 4| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [D.stripRadius_pos k]
  have hq1 : |(stage3ArcAffine (D.stripY k true) false q) 1 - D.stripY k true| ≤
      D.stripMargin k true := by
    change |D.stripY k true + z 1 - D.stripY k true| ≤ _
    rw [add_sub_cancel_left]; exact h1.le.trans hd
  have hb : ‖D.firstStripBase k q‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (D.stripRect k true _ hq0 hq1).1).le
  have hreg := (stage3_disc_strip_regular (A.F (D.pair k).firstDisc) (A.F_bij (D.pair k).firstDisc)
    (D.firstStripBase k) (D.firstStripBase_regular k).1 (D.firstStripBase_regular k).2).2
    q w hb (a4_norm_normal_le_one z h2 h3 (D.stripRadius_lt k))
  rwa [show euc2ProdToEuc4 (q, w) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at hreg

theorem secondStripMap_regular (k : D.κ) (z : Euc4)
    (h0 : |z 0| < D.stripRadius k) (h1 : |z 1| < 1 + D.stripRadius k)
    (h2 : |z 2| < D.stripRadius k) (h3 : |z 3| < D.stripRadius k) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (D.secondStripMap k z) ∘ D.secondStripMap k) z) := by
  have hd : D.stripRadius k ≤ D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
  let q := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  have hq0 : |(stage3ArcAffine (D.stripY k false) true q) 0| ≤ 1 / 4 + D.stripMargin k false := by
    change |z 1 / 4| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [D.stripRadius_pos k]
  have hq1 : |(stage3ArcAffine (D.stripY k false) true q) 1 - D.stripY k false| ≤
      D.stripMargin k false := by
    change |D.stripY k false + z 0 - D.stripY k false| ≤ _
    rw [add_sub_cancel_left]; exact h0.le.trans hd
  have hb : ‖D.secondStripBase k q‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (D.stripRect k false _ hq0 hq1).1).le
  have hreg := (stage3_disc_strip_regular (A.F (D.pair k).secondDisc) (A.F_bij (D.pair k).secondDisc)
    (D.secondStripBase k) (D.secondStripBase_regular k).1 (D.secondStripBase_regular k).2).2
    q w hb (a4_norm_normal_le_one z h2 h3 (D.stripRadius_lt k))
  rwa [show euc2ProdToEuc4 (q, w) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at hreg

private lemma firstStripMap_on_arc (k : D.κ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    D.firstStripMap k (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) =
      D.sideArc k true (stripClock s hs) := by
  let x := D.sideParam k true (stripClock s hs)
  have hbase : D.firstStripBase k (WithLp.toLp 2 ![s, (0 : ℝ)]) = x.1 := by
    change D.stripMap k true (stage3ArcAffine (D.stripY k true) false _) =
      D.stripMap k true (stripLine (D.stripY k true) (stripClock s hs))
    congr 1
    exact a4_stripClock_affine (D.stripY k true) false s hs
  have hz : (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![s, (0 : ℝ)], 0) := by
    ext j; fin_cases j <;> rfl
  unfold firstStripMap stage3StripBaseLift
  rw [hz, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hbase]
  exact (A.F (D.pair k).firstDisc).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma secondStripMap_on_arc (k : D.κ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    D.secondStripMap k (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]) =
      D.sideArc k false (stripClock s hs) := by
  let x := D.sideParam k false (stripClock s hs)
  have hbase : D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), s]) = x.1 := by
    change D.stripMap k false (stage3ArcAffine (D.stripY k false) true _) =
      D.stripMap k false (stripLine (D.stripY k false) (stripClock s hs))
    congr 1
    exact a4_stripClock_affine (D.stripY k false) true s hs
  have hz : (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0] : Euc4) =
      euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), s], 0) := by
    ext j; fin_cases j <;> rfl
  unfold secondStripMap stage3StripBaseLift
  rw [hz, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hbase]
  exact (A.F (D.pair k).secondDisc).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma orientedFirstStripMap_on_arc (k : D.κ) (b : Bool) (s : ℝ) :
    D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) =
      D.firstStripMap k (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) := by
  unfold orientedFirstStripMap
  rw [Function.comp_apply, a4_stripFlip_apply]
  congr 1
  cases b <;> ext j <;> fin_cases j <;> simp

private lemma stripClock_inj {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (heq : stripClock s hs = stripClock t ht) : s = t := by
  have hv := congrArg Subtype.val heq
  change (s + 1) / 2 = (t + 1) / 2 at hv
  linarith

private lemma firstStripBase_endpoint (k : D.κ) (s : Bool) :
    D.firstStripBase k (Stage3MixedWhitneyArcs.stripDiscEndpoint s) =
      ((D.pair k).firstPoint s : Euc 2) := by
  unfold firstStripBase
  simp only [Function.comp_apply]
  have h : stage3ArcAffine (D.stripY k true) false (Stage3MixedWhitneyArcs.stripDiscEndpoint s) =
      WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), D.stripY k true] := by
    cases s <;> ext j <;> fin_cases j <;>
      norm_num [Stage3MixedWhitneyArcs.stripDiscEndpoint, stage3ArcAffine]
  rw [h]
  cases s
  · exact D.stripLo k true
  · exact D.stripHi k true

private lemma secondStripBase_endpoint (k : D.κ) (s : Bool) :
    D.secondStripBase k (Stage3MixedWhitneyArcs.stripSphereEndpoint s) =
      ((D.pair k).secondPoint s : Euc 2) := by
  unfold secondStripBase
  simp only [Function.comp_apply]
  have h : stage3ArcAffine (D.stripY k false) true (Stage3MixedWhitneyArcs.stripSphereEndpoint s) =
      WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), D.stripY k false] := by
    cases s <;> ext j <;> fin_cases j <;>
      norm_num [Stage3MixedWhitneyArcs.stripSphereEndpoint, stage3ArcAffine]
  rw [h]
  cases s
  · exact D.stripLo k false
  · exact D.stripHi k false

theorem exists_normalized_disc_strip_signs_A4 (k : D.κ) :
    ∃ b : Bool, ∀ s : Bool,
      manifoldTransverseSign4D P.orient
        (fun p : Euc 2 => D.orientedFirstStripMap k b (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]))
        (fun q : Euc 2 => D.secondStripMap k (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0]))
        (Stage3MixedWhitneyArcs.stripDiscEndpoint s)
        (Stage3MixedWhitneyArcs.stripSphereEndpoint s) = signToInt s := by
  obtain ⟨ε₁, hε₁, h1⟩ := stage3_const_sign_of_regular_plane_map (D.firstStripBase k)
    (D.firstStripBase_regular k).1 (D.firstStripBase_regular k).2
  obtain ⟨ε₂, hε₂, h2⟩ := stage3_const_sign_of_regular_plane_map (D.secondStripBase k)
    (D.secondStripBase_regular k).1 (D.secondStripBase_regular k).2
  let ε : ℤ := ε₁ * ε₂
  have hε : ε = 1 ∨ ε = -1 := by
    rcases hε₁ with h | h <;> rcases hε₂ with h' | h' <;> simp [ε, h, h']
  let b : Bool := decide (ε = -1)
  have hflip : (if b then (-1 : ℤ) else 1) * ε = 1 := by
    rcases hε with h | h <;> simp [b, h]
  refine ⟨b, fun s => ?_⟩
  let F₁ := discCoreMap4D (A.F (D.pair k).firstDisc)
  let F₂ := discCoreMap4D (A.F (D.pair k).secondDisc)
  let p := Stage3MixedWhitneyArcs.stripDiscEndpoint s
  let q := Stage3MixedWhitneyArcs.stripSphereEndpoint s
  have hF₁sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ F₁ :=
    (A.F (D.pair k).firstDisc).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hF₂sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ F₂ :=
    (A.F (D.pair k).secondDisc).contMDiff_extMap.comp
      (euc4ProdCLE.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hc1 : (fun u : Euc 2 => D.firstStripMap k (WithLp.toLp 2 ![u 0, u 1, (0 : ℝ), 0])) =
      F₁ ∘ D.firstStripBase k := by
    funext u; unfold firstStripMap stage3StripBaseLift
    rw [a4_modelCore_decomp, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hc2 : (fun u : Euc 2 => D.secondStripMap k (WithLp.toLp 2 ![u 0, u 1, (0 : ℝ), 0])) =
      F₂ ∘ D.secondStripBase k := by
    funext u; unfold secondStripMap stage3StripBaseLift
    rw [a4_modelCore_decomp, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hor : (fun u : Euc 2 => D.orientedFirstStripMap k b (WithLp.toLp 2 ![u 0, u 1, (0 : ℝ), 0])) =
      (F₁ ∘ D.firstStripBase k) ∘ flipEuc2CLE b := by
    funext u; unfold orientedFirstStripMap stage3StripBaseLift
    rw [a4_modelCore_decomp, Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← a4_modelCore_decomp, ← hc1]
    rfl
  have hfix : flipEuc2CLE b p = p := by
    ext j; cases b <;> cases s <;> fin_cases j <;>
      simp [p, Stage3MixedWhitneyArcs.stripDiscEndpoint, flipEuc2CLE, flipEuc2]
  have h1sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (F₁ ∘ D.firstStripBase k) :=
    hF₁sm.comp (D.firstStripBase_regular k).1.contMDiff
  rw [hor, hc2]
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (a4_chart_diff_2d h1sm _)
    (flipEuc2CLE b).differentiableAt
    (by rw [(flipEuc2CLE b).hasFDerivAt.fderiv]; exact det_ne_zero_of_bijective_euc2 (flipEuc2CLE b).bijective),
    a4_flip_sign, hfix]
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (a4_chart_diff_2d hF₁sm _)
    ((D.firstStripBase_regular k).1.differentiable (by simp) p)
    (det_ne_zero_of_bijective_euc2 ((D.firstStripBase_regular k).2 p)), h1]
  have hImgEq : F₁ (D.firstStripBase k p) = (F₂ ∘ D.secondStripBase k) q := by
    change F₁ (D.firstStripBase k p) = F₂ (D.secondStripBase k q)
    rw [D.firstStripBase_endpoint k s, D.secondStripBase_endpoint k s]
    dsimp only [F₁, F₂]
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact (D.pair k).same_image s
  rw [← manifoldTransverseSign4D_swap P.orient hImgEq]
  rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (a4_chart_diff_2d hF₂sm _)
    ((D.secondStripBase_regular k).1.differentiable (by simp) q)
    (det_ne_zero_of_bijective_euc2 ((D.secondStripBase_regular k).2 q)), h2]
  have hImgEq' : F₂ (D.secondStripBase k q) = F₁ (D.firstStripBase k p) := hImgEq.symm
  rw [← manifoldTransverseSign4D_swap P.orient hImgEq']
  rw [D.firstStripBase_endpoint k s, D.secondStripBase_endpoint k s]
  have hsig : manifoldTransverseSign4D P.orient F₁ F₂
      ((D.pair k).firstPoint s).1 ((D.pair k).secondPoint s).1 = signToInt s := (D.pair k).signed s
  rw [hsig]
  have hmul : (if b then (-1 : ℤ) else 1) * (ε₁ * (ε₂ * signToInt s)) =
      ((if b then (-1 : ℤ) else 1) * ε) * signToInt s := by dsimp only [ε]; ring
  rw [hmul, hflip, one_mul]

/-- Smooth embedded oriented Whitney collar chart on the actual disc–disc strips inside `interior N`. -/
theorem exists_oriented_controlled_collar_on_disc_strips_A4 (k : D.κ) {N : Set M}
    (hIN : D.image k ⊆ interior N) :
    ∃ (b : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) := by
  obtain ⟨b, hs⟩ := D.exists_normalized_disc_strip_signs_A4 k
  have hbij_flip : ∀ q, Function.Bijective (fderiv ℝ (flipEuc2 b) q) := fun q => by
    change Function.Bijective (fderiv ℝ (flipEuc2CLE b : Euc 2 → Euc 2) q)
    rw [(flipEuc2CLE b).hasFDerivAt.fderiv]; exact (flipEuc2CLE b).bijective
  have hOrReg : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.orientedFirstStripMap k b) ∧
      ∀ z : Euc4, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D.firstStripMap k (stage3StripBaseLift (flipEuc2 b) z)) ∘
            D.firstStripMap k) (stage3StripBaseLift (flipEuc2 b) z)) →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D.orientedFirstStripMap k b z) ∘ D.orientedFirstStripMap k b) z) :=
    stage3_strip_regular_of_base_change (D.firstStripMap k) (D.firstStripMap_smooth k)
      (flipEuc2 b) (flipEuc2_contDiff b) hbij_flip
  have hneg : D.orientedFirstStripMap k b (WithLp.toLp 2 ![(-1 : ℝ), 0, 0, 0]) =
      D.secondStripMap k (WithLp.toLp 2 ![(0 : ℝ), -1, 0, 0]) := by
    rw [D.orientedFirstStripMap_on_arc, D.firstStripMap_on_arc k (-1) (by norm_num),
      D.secondStripMap_on_arc k (-1) (by norm_num)]
    have hc : stripClock (-1 : ℝ) (by norm_num) = endParam false := by
      apply Subtype.ext; norm_num [stripClock, endParam]
    rw [hc]; exact D.sideArc_endpoint_eq k false
  have hpos : D.orientedFirstStripMap k b (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) =
      D.secondStripMap k (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) := by
    rw [D.orientedFirstStripMap_on_arc, D.firstStripMap_on_arc k 1 (by norm_num),
      D.secondStripMap_on_arc k 1 (by norm_num)]
    have hc : stripClock (1 : ℝ) (by norm_num) = endParam true := by
      apply Subtype.ext; norm_num [stripClock, endParam]
    rw [hc]; exact D.sideArc_endpoint_eq k true
  have hinj1 : Set.InjOn (fun s : ℝ => D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]))
      (Set.Icc (-1) 1) := by
    intro s hs' t ht' heq
    dsimp only at heq
    rw [D.orientedFirstStripMap_on_arc, D.orientedFirstStripMap_on_arc,
      D.firstStripMap_on_arc k s hs', D.firstStripMap_on_arc k t ht'] at heq
    rcases (D.sideArc_hit heq).2 with ⟨_, hst⟩ | ⟨hbf, _⟩
    · exact stripClock_inj hs' ht' hst
    · cases hbf
  have hinj2 : Set.InjOn (fun s : ℝ => D.secondStripMap k (WithLp.toLp 2 ![(0 : ℝ), s, 0, 0]))
      (Set.Icc (-1) 1) := by
    intro s hs' t ht' heq
    dsimp only at heq
    rw [D.secondStripMap_on_arc k s hs', D.secondStripMap_on_arc k t ht'] at heq
    rcases (D.sideArc_hit heq).2 with ⟨_, hst⟩ | ⟨hbf, _⟩
    · exact stripClock_inj hs' ht' hst
    · cases hbf
  have hmeet : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]) =
        D.secondStripMap k (WithLp.toLp 2 ![(0 : ℝ), t, 0, 0]) →
      (s = -1 ∧ t = -1) ∨ (s = 1 ∧ t = 1) := by
    intro s hs' t ht' heq
    rw [D.orientedFirstStripMap_on_arc, D.firstStripMap_on_arc k s hs',
      D.secondStripMap_on_arc k t ht'] at heq
    rcases (D.sideArc_hit heq).2 with ⟨hbf, _⟩ | ⟨_, e, hse, hte⟩
    · cases hbf
    · cases e
      · left
        have h1 : (s + 1) / 2 = 0 := congrArg Subtype.val hse
        have h2 : (t + 1) / 2 = 0 := congrArg Subtype.val hte
        exact ⟨by linarith, by linarith⟩
      · right
        have h1 : (s + 1) / 2 = 1 := congrArg Subtype.val hse
        have h2 : (t + 1) / 2 = 1 := congrArg Subtype.val hte
        exact ⟨by linarith, by linarith⟩
  obtain ⟨ρ, Φ, hρ, hρlt, hsm, hΦinj, hbij, hN, hF, hG⟩ :=
    exists_whitney_circle_collar_chart_4d P.orient isOpen_interior
      (D.stripRadius_pos k) (D.stripRadius_lt k)
      hOrReg.1.contMDiffOn (D.secondStripMap_smooth k).contMDiffOn
      (fun z h0 h1 h2 h3 => hOrReg.2 z (D.firstStripMap_regular k _
        (by rwa [a4_stripFlip_abs]) (by rwa [a4_stripFlip_abs])
        (by rwa [a4_stripFlip_abs]) (by rwa [a4_stripFlip_abs])))
      (fun z h0 h1 h2 h3 => D.secondStripMap_regular k z h0 h1 h2 h3)
      hneg hpos hinj1 hinj2 hmeet
      (fun s hs' => hIN (Or.inl ⟨stripClock s hs',
        ((D.orientedFirstStripMap_on_arc k b s).trans (D.firstStripMap_on_arc k s hs')).symm⟩))
      (fun s hs' => hIN (Or.inr ⟨stripClock s hs', (D.secondStripMap_on_arc k s hs').symm⟩))
      (by simpa [Stage3MixedWhitneyArcs.stripDiscEndpoint,
        Stage3MixedWhitneyArcs.stripSphereEndpoint, signToInt] using hs true)
      (by simpa [Stage3MixedWhitneyArcs.stripDiscEndpoint,
        Stage3MixedWhitneyArcs.stripSphereEndpoint, signToInt] using hs false)
  exact ⟨b, ρ, Φ, hρ, by linarith [D.stripRadius_lt k], hsm, hΦinj, hbij, hN, hF, hG⟩

/-- Framed immersed Whitney disc on the oriented disc–disc collar chart at scale `δW`,
generic with respect to arbitrary finite smooth surface, point, and curve probes. -/
theorem exists_oriented_framedWhitneyDisc_on_disc_strips_A4 (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map))
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (b : Bool) (ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) := by
  obtain ⟨b, ρ, Φ, hρ, hρlt, hsm, hinj, hbij, hN, hF, hG⟩ :=
    D.exists_oriented_controlled_collar_on_disc_strips_A4 k hIN
  obtain ⟨W, hsurf, hpts, hcurves⟩ :=
    stage3_framedWhitneyDisc_from_prepared_collar P δW hgeom hNsmall hNavoid
      hρ hρlt hsm hinj hbij (hN.trans interior_subset) hsurf_sm hP_fin hKc_cpt hcurve_sm
  exact ⟨b, ρ, Φ, W, hρ, hρlt, hsm, hinj, hbij, hN, hF, hG, hsurf, hpts, hcurves⟩

end Stage3DiscWhitneyArcs_A4

/-- **Complete Disc–Disc Oriented Collar & Controlled Framed Whitney Disc Family**:
At the exact adopted piece-scale radii of `P1AWhitneyCompletionHyp_piece`
(`p1aPieceInputRadius η_fill` and `p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)`),
constructs for every disc–disc and self double-point pair `k : D.κ`:
- pairwise-disjoint compact neighborhoods `N k` avoiding `K ∪ (⋃ bdy) ∪ (⋃ G_core)`,
- smooth embedded oriented collar charts `Φ_col k` inside `interior (N k)` matching both disc strips,
- locally finite framed Whitney discs `W k : FramedWhitneyDiscOnCollar4D` controlled at
  `p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)`. -/
theorem exists_stage3_disc_framedWhitney_family_A4
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ (D : Stage3DiscWhitneyArcs_A4 A) (N : D.κ → Set M)
      (b : D.κ → Bool) (ρ_c : D.κ → ℝ) (Φ_col : D.κ → Euc4 → M)
      (W : ∀ k : D.κ, FramedWhitneyDiscOnCollar4D r
        (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
        (K ∪ ⋃ i, Set.range (P.boundary i).map) (ρ_c k) (Φ_col k)),
      (∀ k, IsCompact (N k)) ∧
      (∀ k, D.image k ⊆ interior (N k)) ∧
      (∀ k, Disjoint (N k) ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core)) ∧
      Pairwise (Disjoint on N) ∧ LocallyFinite N ∧
      (∀ k, 0 < ρ_c k ∧ ρ_c k < 1 / 4) ∧
      (∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col k)
        (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, Set.InjOn (Φ_col k) (Metric.thickening (ρ_c k) parabLensBdry4D)) ∧
      (∀ k, ∀ z ∈ Metric.thickening (ρ_c k) parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col k z) ∘ Φ_col k) z)) ∧
      (∀ k, Φ_col k '' Metric.thickening (ρ_c k) parabLensBdry4D ⊆ interior (N k)) ∧
      (∀ (k : D.κ) (s t : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k (b k) (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ (k : D.κ) (t s : ℝ), |s| ≤ 1 + ρ_c k / 4 → |t| < ρ_c k / 4 →
        Φ_col k (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) := fun k => by
    obtain ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG, _, _, _⟩ :=
      D.exists_oriented_framedWhitneyDisc_on_disc_strips_A4 k δW hgeom (hIN k) (hNsmall k)
        ((hNavoid k).mono_right Set.subset_union_left)
        (B := 0) (surf := Fin.elim0) (fun j => j.elim0)
        (P_pts := ∅) Set.finite_empty
        (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => c.elim0) (fun c => c.elim0)
    exact ⟨b, ρ, Φ, W, hρ0, hρ1, hsm, hinj, hbij, hsub, hF, hG⟩
  choose b ρ Φ W hρ0 hρ1 hsm hinj hbij hsub hF hG using hW_ex
  have hW_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := N) (W := fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
      hNlf (fun k => ?_) δW (fun k => (W k).small)
    have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
      refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
      simp [parabSheetF]
    have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
      refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
        by simp [parabSheetF], by simp [parabSheetF]⟩
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (ρ k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ0 k) _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈
        Metric.thickening (W k).r_W parabLens4D :=
      Metric.self_subset_thickening (W k).hrW_pos _ hz1
    have hEq : (W k).Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      (W k).eq_parabSheetF 0 0 (by norm_num; linarith [(W k).hrtop_pos])
        (by norm_num; linarith [(W k).hrtop_pos])
    refine ⟨Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
      interior_subset (hsub k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  exact ⟨D, N, b, ρ, Φ, W, hNcpt, hIN, hNavoid, hNpw, hNlf, fun k => ⟨hρ0 k, hρ1 k⟩,
    hsm, hinj, hbij, hsub, hF, hG, hW_lf⟩

end DiscWhitneyFamily

#print axioms exists_stage3_disc_whitney_pairs_inj_A4
#print axioms exists_stage3_disc_whitney_arcs_A4
#print axioms Stage3DiscWhitneyArcs_A4.exists_control_neighborhoods_A4
#print axioms Stage3DiscWhitneyArcs_A4.exists_oriented_controlled_collar_on_disc_strips_A4
#print axioms Stage3DiscWhitneyArcs_A4.exists_oriented_framedWhitneyDisc_on_disc_strips_A4
#print axioms exists_stage3_disc_framedWhitney_family_A4

end Poincare4DModern.Core
