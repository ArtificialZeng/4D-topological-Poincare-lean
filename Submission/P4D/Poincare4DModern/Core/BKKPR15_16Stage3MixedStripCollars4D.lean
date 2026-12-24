import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3StripGeometry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyCircleControl4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The regular strip maps of the selected mixed Whitney arcs. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-- The affine coordinate changes used to put the selected strips in the
parabolic Whitney model, with the disc arc on axis 0 and sphere arc on axis 1. -/
def stage3ArcAffine (y : ℝ) (swap : Bool) (q : Euc 2) : Euc 2 :=
  if swap then WithLp.toLp 2 ![q 1 / 4, y + q 0]
  else WithLp.toLp 2 ![q 0 / 4, y + q 1]

private def stage3ArcAffineInv (y : ℝ) (swap : Bool) (q : Euc 2) : Euc 2 :=
  if swap then WithLp.toLp 2 ![q 1 - y, 4 * q 0]
  else WithLp.toLp 2 ![4 * q 0, q 1 - y]

private theorem stage3ArcAffine_regular (y : ℝ) (swap : Bool) :
    ContDiff ℝ ∞ (stage3ArcAffine y swap) ∧
      ∀ q, Function.Bijective (fderiv ℝ (stage3ArcAffine y swap) q) := by
  have hφ : ContDiff ℝ ∞ (stage3ArcAffine y swap) := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 0 / 4,y + q 1] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const (4 : ℝ)
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 / 4,y + q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.div_const (4 : ℝ)
      · exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hψ : ContDiff ℝ ∞ (stage3ArcAffineInv y swap) := by
    cases swap
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![4 * q 0,q 1 - y] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (contDiff_const (c := (4 : ℝ))).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
    · change ContDiff ℝ ∞ (fun q : Euc 2 => (WithLp.toLp 2 ![q 1 - y,4 * q 0] : Euc 2))
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const
      · exact (contDiff_const (c := (4 : ℝ))).mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  refine ⟨hφ, fun q => ?_⟩
  have hcomp : stage3ArcAffineInv y swap ∘ stage3ArcAffine y swap = id := by
    funext q
    cases swap <;> ext i <;> fin_cases i <;> simp [stage3ArcAffine, stage3ArcAffineInv] <;> ring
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

private lemma stage3_smul_map_bijective {R : ℝ} (hR : R ≠ 0)
    {f : Euc 2 → Euc 2} (hf : ContDiff ℝ ∞ f)
    (hb : ∀ q, Function.Bijective (fderiv ℝ f q)) :
    ∀ q, Function.Bijective (fderiv ℝ (fun q => R • f q) q) := by
  intro q
  change Function.Bijective (fderiv ℝ (R • f) q)
  rw [((hf.differentiable (by simp) q).hasFDerivAt.const_smul R).fderiv]
  refine ⟨?_, ?_⟩
  · intro x y heq
    change R • (fderiv ℝ f q) x = R • (fderiv ℝ f q) y at heq
    apply (hb q).1
    have hh := congrArg (fun a : Euc 2 => R⁻¹ • a) heq
    simpa [smul_smul, inv_mul_cancel₀ hR] using hh
  · intro y
    obtain ⟨x,hx⟩ := (hb q).2 (R⁻¹ • y)
    refine ⟨x, ?_⟩
    change R • (fderiv ℝ f q) x = y
    rw [hx, smul_smul, mul_inv_cancel₀ hR, one_smul]

section SelectedStrips

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

def discStripBase (k : D.κ) : Euc 2 → Euc 2 :=
  D.discMap k ∘ stage3ArcAffine (D.discY k) false

def sphereStripBase (k : D.κ) (q : Euc 2) : Euc 2 :=
  D.sphereRadius k • D.sphereMap k (stage3ArcAffine (D.sphereY k) true q)

theorem discStripBase_regular (k : D.κ) :
    ContDiff ℝ ∞ (D.discStripBase k) ∧
      ∀ q, Function.Bijective (fderiv ℝ (D.discStripBase k) q) := by
  have hA := stage3ArcAffine_regular (D.discY k) false
  refine ⟨(D.discSmooth k).comp hA.1, ?_⟩
  intro q
  unfold discStripBase
  rw [fderiv_comp q ((D.discSmooth k).differentiable (by simp) _)
    (hA.1.differentiable (by simp) q)]
  exact (stage3_strip_base_diffeo_regular (D.discMap k) (D.discSmooth k)
    (D.discInverseSmooth k) _).comp (hA.2 q)

theorem sphereStripBase_regular (k : D.κ) :
    ContDiff ℝ ∞ (D.sphereStripBase k) ∧
      ∀ q, Function.Bijective (fderiv ℝ (D.sphereStripBase k) q) := by
  have hA := stage3ArcAffine_regular (D.sphereY k) true
  let f : Euc 2 → Euc 2 := D.sphereMap k ∘ stage3ArcAffine (D.sphereY k) true
  have hf : ContDiff ℝ ∞ f := (D.sphereSmooth k).comp hA.1
  have hb : ∀ q, Function.Bijective (fderiv ℝ f q) := by
    intro q
    dsimp only [f]
    rw [fderiv_comp q ((D.sphereSmooth k).differentiable (by simp) _)
      (hA.1.differentiable (by simp) q)]
    exact (stage3_strip_base_diffeo_regular (D.sphereMap k) (D.sphereSmooth k)
      (D.sphereInverseSmooth k) _).comp (hA.2 q)
  refine ⟨hf.const_smul (D.sphereRadius k), ?_⟩
  exact stage3_smul_map_bijective (D.sphereRadius_pos k).ne' hf hb

/-- The disc and sphere full-framing extensions restricted to the prepared
strip coordinates. -/
def discStripMap (k : D.κ) : Euc4 → M :=
  (S.F₁ (D.pair k).disc).extMap ∘ stage3StripBaseLift (D.discStripBase k)

def sphereStripMap (k : D.κ) (z : Euc4) : M :=
  (S.G₁ (D.pair k).sphere).extMap (sphereReflectTo (D.sphereNorth k)
    (sphereS2HemispherePlus (flipEuc2 false (D.sphereStripBase k (euc4ToEuc2Prod z).1))),
      (euc4ToEuc2Prod z).2)

def stripRadius (k : D.κ) : ℝ :=
  min (1 / 8) (min (D.discMargin k) (D.sphereMargin k))

theorem stripRadius_pos (k : D.κ) : 0 < D.stripRadius k :=
  lt_min (by norm_num) (lt_min (D.discMargin_pos k) (D.sphereMargin_pos k))

theorem stripRadius_lt (k : D.κ) : D.stripRadius k < 1 / 4 :=
  lt_of_le_of_lt (min_le_left _ _) (by norm_num)

private lemma norm_normal_le_one (z : Euc4) {d : ℝ}
    (h₁ : |z 2| < d) (h₂ : |z 3| < d) (hd : d < 1 / 4) :
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
  have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = |z 2| ^ 2 + |z 3| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rfl
  have h₁' : |z 2| < 1 / 4 := h₁.trans hd
  have h₂' : |z 3| < 1 / 4 := h₂.trans hd
  have ha : 0 ≤ |z 2| := abs_nonneg _
  have hb : 0 ≤ |z 3| := abs_nonneg _
  have hn : 0 ≤ ‖(euc4ToEuc2Prod z).2‖ := norm_nonneg _
  nlinarith

theorem discStripMap_smooth (k : D.κ) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.discStripMap k) :=
  (stage3_disc_strip_regular (S.F₁ (D.pair k).disc) (S.F₁_bij (D.pair k).disc)
    (D.discStripBase k) (D.discStripBase_regular k).1 (D.discStripBase_regular k).2).1

theorem sphereStripMap_smooth (k : D.κ) :
    ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.sphereStripMap k) :=
  (stage3_sphere_strip_regular (S.G₁ (D.pair k).sphere) (S.G₁_bij (D.pair k).sphere)
    (D.sphereNorth k) false (D.sphereStripBase k)
    (D.sphereStripBase_regular k).1 (D.sphereStripBase_regular k).2).1

theorem discStripMap_regular (k : D.κ) (z : Euc4)
    (h0 : |z 0| < 1 + D.stripRadius k) (h1 : |z 1| < D.stripRadius k)
    (h2 : |z 2| < D.stripRadius k) (h3 : |z 3| < D.stripRadius k) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (D.discStripMap k z) ∘ D.discStripMap k) z) := by
  have hd : D.stripRadius k ≤ D.discMargin k := (min_le_right _ _).trans (min_le_left _ _)
  let q := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  have hq0 : |(stage3ArcAffine (D.discY k) false q) 0| ≤ 1 / 4 + D.discMargin k := by
    change |z 0 / 4| ≤ _
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith [D.stripRadius_pos k]
  have hq1 : |(stage3ArcAffine (D.discY k) false q) 1 - D.discY k| ≤ D.discMargin k := by
    change |D.discY k + z 1 - D.discY k| ≤ _
    rw [add_sub_cancel_left]
    exact h1.le.trans hd
  have hb : ‖D.discStripBase k q‖ ≤ 1 :=
    (mem_ball_zero_iff.mp (D.discRect k _ hq0 hq1).1).le
  have hreg := (stage3_disc_strip_regular (S.F₁ (D.pair k).disc) (S.F₁_bij (D.pair k).disc)
    (D.discStripBase k) (D.discStripBase_regular k).1 (D.discStripBase_regular k).2).2
    q w hb (norm_normal_le_one z h2 h3 (D.stripRadius_lt k))
  rw [show euc2ProdToEuc4 (q,w) = z from euc2ProdToEuc4_euc4ToEuc2Prod z] at hreg
  exact hreg

theorem sphereStripMap_regular (k : D.κ) (z : Euc4)
    (h2 : |z 2| < D.stripRadius k) (h3 : |z 3| < D.stripRadius k) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 (D.sphereStripMap k z) ∘ D.sphereStripMap k) z) := by
  have hreg := (stage3_sphere_strip_regular (S.G₁ (D.pair k).sphere) (S.G₁_bij (D.pair k).sphere)
    (D.sphereNorth k) false (D.sphereStripBase k)
    (D.sphereStripBase_regular k).1 (D.sphereStripBase_regular k).2).2
    (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 (norm_normal_le_one z h2 h3 (D.stripRadius_lt k))
  rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hreg
  exact hreg

/-- Rescale the model Whitney parameter [-1,1] to the actual arc
parameter [0,1]. -/
def stripClock (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) : unitInterval :=
  ⟨(s + 1) / 2, by constructor <;> linarith [hs.1, hs.2]⟩

private lemma stripClock_affine_disc (y : ℝ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    stage3ArcAffine y false (WithLp.toLp 2 ![s,(0:ℝ)]) =
      stripLine y (stripClock s hs) := by
  ext j
  fin_cases j <;> simp [stage3ArcAffine, stripLine, stripClock] <;> ring

private lemma stripClock_affine_sphere (y : ℝ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    stage3ArcAffine y true (WithLp.toLp 2 ![(0:ℝ),s]) =
      stripLine y (stripClock s hs) := by
  ext j
  fin_cases j <;> simp [stage3ArcAffine, stripLine, stripClock] <;> ring

theorem discStripMap_on_arc (k : D.κ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]) =
      D.discArc k (stripClock s hs) := by
  let x := D.α k (stripClock s hs)
  have hbase : D.discStripBase k (WithLp.toLp 2 ![s,(0:ℝ)]) = x.1 := by
    change D.discMap k (stage3ArcAffine (D.discY k) false _) =
      D.discMap k (stripLine (D.discY k) (stripClock s hs))
    rw [stripClock_affine_disc]
  change (S.F₁ (D.pair k).disc).extMap
      (euc2ProdToEuc4 (D.discStripBase k (WithLp.toLp 2 ![s,(0:ℝ)]), (0:Euc 2))) =
    (S.F₁ (D.pair k).disc).core x
  rw [hbase]
  exact (S.F₁ (D.pair k).disc).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)

theorem sphereStripMap_on_arc (k : D.κ) (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),s,0,0]) =
      D.sphereArc k (stripClock s hs) := by
  let x := D.β k (stripClock s hs)
  have hbase : sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus
      (D.sphereStripBase k (WithLp.toLp 2 ![(0:ℝ),s]))) = x.1 := by
    change sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus
      (D.sphereRadius k • D.sphereMap k (stage3ArcAffine (D.sphereY k) true _))) =
      sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus
        (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) (stripClock s hs))))
    rw [stripClock_affine_sphere]
  have hz : (WithLp.toLp 2 ![(0:ℝ),s,0,0] : Euc4) =
      euc2ProdToEuc4 ((WithLp.toLp 2 ![(0:ℝ),s]),0) := by
    ext j; fin_cases j <;> rfl
  rw [hz]
  unfold sphereStripMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [show flipEuc2 false = id from by funext q; ext i; fin_cases i <;> simp [flipEuc2], id_eq]
  rw [hbase]
  exact (S.G₁ (D.pair k).sphere).extMap_eq x ⟨0, mem_closedBall_self zero_le_one⟩

lemma stripClock_inj {s t : ℝ} {hs : s ∈ Set.Icc (-1 : ℝ) 1}
    {ht : t ∈ Set.Icc (-1 : ℝ) 1}
    (h : stripClock s hs = stripClock t ht) : s = t := by
  have hh := congrArg Subtype.val h
  change (s + 1) / 2 = (t + 1) / 2 at hh
  linarith

lemma stripClock_end {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) {b : Bool}
    (h : stripClock s hs = endParam b) :
    s = if b then 1 else -1 := by
  have hh := congrArg Subtype.val h
  change (s + 1) / 2 = ((endParam b : unitInterval) : ℝ) at hh
  cases b <;> norm_num [endParam] at hh ⊢ <;> linarith

lemma discStripMap_inj_arc (k : D.κ) :
    Set.InjOn (fun s : ℝ => D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]))
      (Set.Icc (-1) 1) := by
  intro s hs t ht heq
  have hh : D.discArc k (stripClock s hs) = D.discArc k (stripClock t ht) := by
    rwa [← D.discStripMap_on_arc k s hs, ← D.discStripMap_on_arc k t ht]
  exact stripClock_inj (D.discArc_inj_global hh).2

lemma sphereStripMap_inj_arc (k : D.κ) :
    Set.InjOn (fun s : ℝ => D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),s,0,0]))
      (Set.Icc (-1) 1) := by
  intro s hs t ht heq
  have hh : D.sphereArc k (stripClock s hs) = D.sphereArc k (stripClock t ht) := by
    rwa [← D.sphereStripMap_on_arc k s hs, ← D.sphereStripMap_on_arc k t ht]
  exact stripClock_inj (D.sphereArc_inj_global hh).2

lemma stripMap_arcs_meet (k : D.κ) (s t : ℝ)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (heq : D.discStripMap k (WithLp.toLp 2 ![s,(0:ℝ),0,0]) =
      D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),t,0,0])) :
    (s = -1 ∧ t = -1) ∨ (s = 1 ∧ t = 1) := by
  rw [D.discStripMap_on_arc k s hs, D.sphereStripMap_on_arc k t ht] at heq
  obtain ⟨_, b, h1, h2⟩ := D.mixedArc_hit heq
  have hs' := stripClock_end hs h1
  have ht' := stripClock_end ht h2
  cases b
  · exact Or.inl ⟨hs', ht'⟩
  · exact Or.inr ⟨hs', ht'⟩

lemma stripMap_endpoint_eq (k : D.κ) (b : Bool) :
    D.discStripMap k (WithLp.toLp 2 ![(if b then 1 else -1 : ℝ),0,0,0]) =
      D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),(if b then 1 else -1 : ℝ),0,0]) := by
  cases b
  · have hs : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have he : stripClock (-1) hs = endParam false := by apply Subtype.ext; norm_num [stripClock, endParam]
    change D.discStripMap k (WithLp.toLp 2 ![(-1:ℝ),0,0,0]) = D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),-1,0,0])
    rw [D.discStripMap_on_arc k (-1) hs, D.sphereStripMap_on_arc k (-1) hs, he]
    exact D.endpoint_eq k false
  · have hs : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    have he : stripClock 1 hs = endParam true := by apply Subtype.ext; norm_num [stripClock, endParam]
    change D.discStripMap k (WithLp.toLp 2 ![(1:ℝ),0,0,0]) = D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),1,0,0])
    rw [D.discStripMap_on_arc k 1 hs, D.sphereStripMap_on_arc k 1 hs, he]
    exact D.endpoint_eq k true

/-- The sign requirement for the chosen pair is now a concrete coordinate
orientation assertion, rather than arbitrary existence of patch maps. All
smoothness, regularity, injectivity and endpoint arithmetic in the collar
construction is discharged by the actual chosen strips. -/
theorem exists_controlled_collar_on_strips (k : D.κ) {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hsign_pos : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.discStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun q : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),1]) = 1)
    (hsign_neg : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.discStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun q : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(-1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),-1]) = -1) :
    ∃ (ρ_c : ℝ) (Φ_col : Euc4 → M),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s,t])) = D.discStripMap k (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) := by
  obtain ⟨ρ, Φ, hρ, hρlt, hsm, hinj, hbij, hN, hF, hG⟩ :=
    exists_whitney_circle_collar_chart_4d P.orient isOpen_interior
      (D.stripRadius_pos k) (D.stripRadius_lt k)
      (D.discStripMap_smooth k).contMDiffOn (D.sphereStripMap_smooth k).contMDiffOn
      (D.discStripMap_regular k) (fun z _ _ h2 h3 => D.sphereStripMap_regular k z h2 h3)
      (D.stripMap_endpoint_eq k false) (D.stripMap_endpoint_eq k true)
      (D.discStripMap_inj_arc k) (D.sphereStripMap_inj_arc k) (fun s hs t ht => D.stripMap_arcs_meet k s t hs ht)
      (fun s hs => hIN (Or.inl ⟨stripClock s hs, (D.discStripMap_on_arc k s hs).symm⟩))
      (fun s hs => hIN (Or.inr ⟨stripClock s hs, (D.sphereStripMap_on_arc k s hs).symm⟩))
      hsign_pos hsign_neg
  exact ⟨ρ, Φ, hρ, by linarith [D.stripRadius_lt k], hsm, hinj, hbij, hN, hF, hG⟩


/-- Controlled Whitney filling of an actual selected pair, including the
specific two smooth boundary sheets. Here the input radii pay for the
collar, controlled one-connected filling, approximation and framing, not
merely for the original Stage2 discs. -/
theorem exists_framedWhitneyDisc_on_strips (k : D.κ) (δW : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ stage3WhitneyLoopRadius δW t)
    {N : Set M}
    (hIN : D.image k ⊆ interior N)
    (hNsmall : HasControlDiameter r (stage3WhitneyLoopRadius δW) N)
    (hNavoid : Disjoint N (K ∪ ⋃ i, Set.range (P.boundary i).map))
    (hsign_pos : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.discStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun q : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),1]) = 1)
    (hsign_neg : manifoldTransverseSign4D P.orient
      (fun p : Euc 2 => D.discStripMap k (WithLp.toLp 2 ![p 0,p 1,(0:ℝ),0]))
      (fun q : Euc 2 => D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]))
      (WithLp.toLp 2 ![(-1:ℝ),0]) (WithLp.toLp 2 ![(0:ℝ),-1]) = -1)
    {B : ℕ} {surf : Fin B → Euc 2 → M}
    (hsurf_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j))
    {P_pts : Set M} (hP_fin : P_pts.Finite)
    {C : ℕ} {K_c : Fin C → Set (Euc 1)} {curve : Fin C → Euc 1 → M}
    (hKc_cpt : ∀ c, IsCompact (K_c c))
    (hcurve_sm : ∀ c, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve c)) :
    ∃ (ρ_c : ℝ) (Φ_col : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW
        (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ_c Φ_col),
      0 < ρ_c ∧ ρ_c < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
      Φ_col '' Metric.thickening ρ_c parabLensBdry4D ⊆ interior N ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetF (WithLp.toLp 2 ![s,t])) = D.discStripMap k (WithLp.toLp 2 ![s,t,(0:ℝ),0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ_c / 4 → |t| < ρ_c / 4 →
        Φ_col (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) ∧
      (∀ (j : Fin B), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore (surf j) p y) ∧
      (∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4), W.wCore p ∉ P_pts) ∧
      (∀ (c : Fin C), ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) (1 - W.ε ^ 2 / 4),
        ∀ t ∈ K_c c, W.wCore p ≠ curve c t) := by
  obtain ⟨ρ, Φ, hρ, hρlt, hsm, hinj, hbij, hN, hF, hG⟩ :=
    D.exists_controlled_collar_on_strips k hIN hsign_pos hsign_neg
  obtain ⟨W, hsurf, hpts, hcurves⟩ :=
    stage3_framedWhitneyDisc_from_prepared_collar P δW hgeom hNsmall hNavoid
      hρ hρlt hsm hinj hbij (hN.trans interior_subset) hsurf_sm hP_fin hKc_cpt hcurve_sm
  exact ⟨ρ, Φ, W, hρ, hρlt, hsm, hinj, hbij, hN, hF, hG, hsurf, hpts, hcurves⟩


end Stage3MixedWhitneyArcs
end SelectedStrips

#print axioms Stage3MixedWhitneyArcs.discStripMap_regular
#print axioms Stage3MixedWhitneyArcs.sphereStripMap_regular
#print axioms Stage3MixedWhitneyArcs.exists_controlled_collar_on_strips
#print axioms Stage3MixedWhitneyArcs.exists_framedWhitneyDisc_on_strips
end Poincare4DModern.Core
