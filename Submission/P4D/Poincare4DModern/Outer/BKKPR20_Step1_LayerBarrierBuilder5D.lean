import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_PerRegionBarrier5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# N9/O2 — coupled height squeeze and barrier

The derivative of a smooth function cannot jump from 1/16 to 1 at the
edge of the inner slab. Instead use the same smooth cutoff for the
height correction and the barrier. The extra ascent term from differentiating
the correction pays for the derivative of the barrier, including the transition
where the height derivative is less than one. No cap-speed lower bound is used.

The resulting height is auxiliary for trajectory spread; the actual edited
Morse height need not be replaced (in particular its self-indexing is untouched).
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Smooth plateau cutoff, supported within the slab of radius 3Δ/2. -/
def layerSqueezeCutoff (Δ s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4) * Δ ^ 2))

private theorem cutoff_smooth (Δ : ℝ) : ContDiff ℝ ∞ (layerSqueezeCutoff Δ) := by
  unfold layerSqueezeCutoff
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem cutoff_range (Δ s : ℝ) : layerSqueezeCutoff Δ s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem cutoff_one {Δ s : ℝ} (hΔ : 0 < Δ) (hs : |s| ≤ Δ) :
    layerSqueezeCutoff Δ s = 1 := by
  unfold layerSqueezeCutoff
  rw [Real.smoothTransition.zero_of_nonpos, sub_zero]
  apply div_nonpos_of_nonpos_of_nonneg
  · have h := abs_le.mp hs
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (by linarith [h.1] : 0 ≤ Δ + s)]
  · positivity

private theorem cutoff_zero {Δ s : ℝ} (hΔ : 0 < Δ) (hs : (3 / 2 : ℝ) * Δ ≤ |s|) :
    layerSqueezeCutoff Δ s = 0 := by
  unfold layerSqueezeCutoff
  rw [Real.smoothTransition.one_of_one_le, sub_self]
  apply (le_div_iff₀ (by positivity)).2
  rw [one_mul]
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by positivity : 0 ≤ s + (3 / 2 : ℝ) * Δ)]
  · rw [abs_of_nonpos h] at hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ -s + (3 / 2 : ℝ) * Δ)]

private theorem cutoff_deriv_formula (Δ s : ℝ) :
    deriv (layerSqueezeCutoff Δ) s =
      -(deriv Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4) * Δ ^ 2)) *
        (2 * s / ((5 / 4) * Δ ^ 2))) := by
  let f : ℝ → ℝ := fun t => (t ^ 2 - Δ ^ 2) / ((5 / 4 : ℝ) * Δ ^ 2)
  have hf : HasDerivAt f (2 * s / ((5 / 4 : ℝ) * Δ ^ 2)) s := by
    unfold f
    have h := (((hasDerivAt_id s).pow 2).sub_const (Δ ^ 2)).div_const ((5 / 4 : ℝ) * Δ ^ 2)
    convert h using 1 <;> simp [id]
  have ht_sm : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have ht : DifferentiableAt ℝ Real.smoothTransition (f s) := ht_sm.differentiable (by simp) _
  have hd := (hasDerivAt_const s (1 : ℝ)).sub (ht.hasDerivAt.comp s hf)
  change deriv ((fun _ : ℝ => (1 : ℝ)) - Real.smoothTransition ∘ f) s = _
  rw [hd.deriv, zero_sub]

private theorem cutoff_deriv_zero {Δ s : ℝ} (hΔ : 0 < Δ) (hs : |s| ≤ Δ) :
    deriv (layerSqueezeCutoff Δ) s = 0 := by
  have hm : IsLocalMax (layerSqueezeCutoff Δ) s :=
    Filter.Eventually.of_forall fun t => by rw [cutoff_one hΔ hs]; exact (cutoff_range Δ t).2
  exact hm.deriv_eq_zero

private theorem cutoff_deriv_sign {Δ : ℝ} (hΔ : 0 < Δ) (s : ℝ) :
    -s * deriv (layerSqueezeCutoff Δ) s = |s| * |deriv (layerSqueezeCutoff Δ) s| := by
  have hcoef : 0 ≤ deriv Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4) * Δ ^ 2)) :=
    Real.smoothTransition.monotone.deriv_nonneg
  rw [cutoff_deriv_formula]
  rcases le_total 0 s with hs | hs
  · have hh : 0 ≤ deriv Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4) * Δ ^ 2)) *
        (2 * s / ((5 / 4) * Δ ^ 2)) := mul_nonneg hcoef (by positivity)
    rw [abs_of_nonneg hs, abs_of_nonpos (neg_nonpos.mpr hh)]
    ring
  · have hh : deriv Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4) * Δ ^ 2)) *
        (2 * s / ((5 / 4) * Δ ^ 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    rw [abs_of_nonpos hs, abs_of_nonneg (neg_nonneg.mpr hh)]

private theorem cutoff_deriv_budget {Δ : ℝ} (hΔ : 0 < Δ) (s : ℝ) :
    Δ * |deriv (layerSqueezeCutoff Δ) s| ≤ -s * deriv (layerSqueezeCutoff Δ) s := by
  rw [cutoff_deriv_sign hΔ]
  by_cases hs : |s| ≤ Δ
  · rw [cutoff_deriv_zero hΔ hs, abs_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (le_of_not_ge hs) (abs_nonneg _)

/-- A buffered squeeze, with its coupled derivative budget (rather than a
discontinuous derivative prescription on the edge of the inner slab). -/
theorem exists_smooth_heightSqueeze_1d {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ StrictMono ψ ∧
      (∀ s, (3 / 2 : ℝ) * Δ ≤ |s| → ψ s = s) ∧
      (∀ s, 0 < deriv ψ s) ∧
      (∀ s, |s| ≤ Δ → ψ s = s / 16) ∧
      (∀ s, |s| ≤ Δ → |ψ s| ≤ Δ / 8) ∧
      (∀ s, Δ / 4 * |deriv (layerSqueezeCutoff Δ) s| ≤ deriv ψ s) := by
  let ψ : ℝ → ℝ := fun s => s * (1 - (15 / 16 : ℝ) * layerSqueezeCutoff Δ s)
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_id.mul (contDiff_const.sub (contDiff_const.mul (cutoff_smooth Δ)))
  have hd (s : ℝ) : deriv ψ s = 1 - (15 / 16 : ℝ) * layerSqueezeCutoff Δ s -
      (15 / 16 : ℝ) * s * deriv (layerSqueezeCutoff Δ) s := by
    have hc := ((cutoff_smooth Δ).differentiable (by simp) s).hasDerivAt
    have h := (hasDerivAt_id s).mul ((hasDerivAt_const s (1 : ℝ)).sub (hc.const_mul (15 / 16 : ℝ)))
    rw [show deriv ψ s = _ from h.deriv]
    simp only [Pi.sub_apply, id_eq]
    ring
  have hb (s : ℝ) : 1 / 16 + (15 / 16 : ℝ) * (Δ * |deriv (layerSqueezeCutoff Δ) s|) ≤ deriv ψ s := by
    rw [hd]
    linarith [(cutoff_range Δ s).2, cutoff_deriv_budget hΔ s]
  have hpos (s : ℝ) : 0 < deriv ψ s := by
    have hnon := mul_nonneg hΔ.le (abs_nonneg (deriv (layerSqueezeCutoff Δ) s))
    linarith [hb s]
  refine ⟨ψ, hψ, strictMono_of_deriv_pos hpos, ?_, hpos, ?_, ?_, ?_⟩
  · intro s hs; simp [ψ, cutoff_zero hΔ hs]
  · intro s hs; dsimp [ψ]; rw [cutoff_one hΔ hs]; ring
  · intro s hs; dsimp [ψ]; rw [cutoff_one hΔ hs, show (1 - 15 / 16 * (1 : ℝ)) = 1 / 16 by norm_num, abs_mul]
    norm_num; linarith
  · intro s
    have hnon := mul_nonneg hΔ.le (abs_nonneg (deriv (layerSqueezeCutoff Δ) s))
    linarith [hb s]



section Manifold
local notation "Euc5" => Euc 5
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

local notation "Smooth" => ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞

private lemma lie_congr (Y : SmoothVectorField 5 M) {f g : M → ℝ} {x : M}
    (h : f =ᶠ[𝓝 x] g) : Y.lieDeriv f x = Y.lieDeriv g x := by
  unfold SmoothVectorField.lieDeriv
  rw [mfderivReal_congr_of_eventuallyEq h]

private lemma lie_const (Y : SmoothVectorField 5 M) (c : ℝ) (x : M) :
    Y.lieDeriv (fun _ => c) x = 0 := by
  unfold SmoothVectorField.lieDeriv mfderivReal
  rw [mfderiv_const]
  simp

private lemma lie_add (Y : SmoothVectorField 5 M) {f g : M → ℝ}
    (hf : Smooth f) (hg : Smooth g) (x : M) :
    Y.lieDeriv (f + g) x = Y.lieDeriv f x + Y.lieDeriv g x := by
  unfold SmoothVectorField.lieDeriv mfderivReal
  rw [mfderiv_add ((hf x).mdifferentiableAt (by simp)) ((hg x).mdifferentiableAt (by simp))]
  rfl

private lemma lie_mul (Y : SmoothVectorField 5 M) {f g : M → ℝ}
    (hf : Smooth f) (hg : Smooth g) (x : M) :
    Y.lieDeriv (f * g) x = f x * Y.lieDeriv g x + g x * Y.lieDeriv f x := by
  let m : M → ℝ := fun y => (1 - f y) * g y + f y * (0 : ℝ)
  have hm : Smooth m := ((contMDiff_const.sub hf).mul hg).add (hf.mul contMDiff_const)
  have hsum : m + f * g = g := by
    funext y; simp only [Pi.add_apply, Pi.mul_apply, m]; ring
  have hmder : Y.lieDeriv m x = -g x * Y.lieDeriv f x + (1 - f x) * Y.lieDeriv g x := by
    unfold SmoothVectorField.lieDeriv
    rw [mfderivReal_milnor_mod hg hf (contDiff_const (c := (0 : ℝ))) x (Y.toFun x)]
    simp
  have h := lie_add Y hm (hf.mul hg) x
  rw [hsum, hmder] at h
  linarith

private lemma lie_comp (Y : SmoothVectorField 5 M) {f : M → ℝ} {φ : ℝ → ℝ}
    (hf : Smooth f) (hφ : ContDiff ℝ ∞ φ) (x : M) :
    Y.lieDeriv (φ ∘ f) x = deriv φ (f x) * Y.lieDeriv f x := by
  have h := mfderivReal_milnor_mod hf (contMDiff_const (c := (1 : ℝ))) hφ x (Y.toFun x)
  have heq : (fun y : M => (1 - (1 : ℝ)) * f y + (1 : ℝ) * φ (f y)) = φ ∘ f := by
    funext y; simp
  rw [heq] at h
  change Y.lieDeriv (φ ∘ f) x = _ at h
  change _ = (φ (f x) - f x) * Y.lieDeriv (fun _ => 1) x +
    ((1 - 1) + 1 * deriv φ (f x)) * Y.lieDeriv f x at h
  simpa [lie_const] using h

private lemma lie_sub_const (Y : SmoothVectorField 5 M) {f : M → ℝ}
    (hf : Smooth f) (c : ℝ) (x : M) :
    Y.lieDeriv (fun y => f y - c) x = Y.lieDeriv f x := by
  have h := lie_comp Y hf (contDiff_id.sub (contDiff_const (c := c))) x
  simpa [Function.comp_def, deriv_sub_const] using h

/-- Local flow-box input: the horizontal coordinate cutoff is smooth, takes
values in [0,1], is one near the compact edit, and is invariant under the
edited field wherever it is used. The *product* with the vertical cutoff
has topological support in the box. These are explicit geometric conditions,
not conclusions of local finiteness or disjointness. -/
structure FlowBoxBarrierData5D {ι : Type*} {N : ℕ}
    (K W : ι → Set M) (F : M → ℝ) (Y : SmoothVectorField 5 M) (layer : ι → Fin N) where
  v : Fin N → ℝ
  Δ : ι → ℝ
  hΔ : ∀ i, 0 < Δ i
  χ : ι → M → ℝ
  hχ : ∀ i, Smooth (χ i)
  hχ_range : ∀ i x, χ i x ∈ Icc (0 : ℝ) 1
  hχ_one : ∀ i x, x ∈ K i → χ i =ᶠ[𝓝 x] fun _ => 1
  hheight : ∀ i x, x ∈ K i → |F x - v (layer i)| < Δ i
  hχ_inv : ∀ i x, x ∈ W i → Y.lieDeriv (χ i) x = 0
  hsupport : ∀ i, tsupport (fun x => χ i x * layerSqueezeCutoff (Δ i) (F x - v (layer i))) ⊆ W i

/-- Pointwise derivative budget derived from the shared cutoff. -/
private lemma coupled_budget {δ s c q q' L : ℝ} (hδ : 0 < δ)
    (hc : c ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hb : δ * |q'| ≤ -s * q') (hL : 0 ≤ L) :
    |(δ / 4) * c * q' * L| ≤
        (1 - (15 / 16) * c * q - (15 / 16) * s * c * q') * L ∧
    (1 / 16 : ℝ) * L ≤
        (1 - (15 / 16) * c * q - (15 / 16) * s * c * q') * L := by
  have hcq : c * q ≤ 1 := (mul_le_mul_of_nonneg_left hq.2 hc.1).trans (by simpa using hc.2)
  have hb' := mul_le_mul_of_nonneg_left hb hc.1
  have hnon := mul_nonneg hc.1 (mul_nonneg hδ.le (abs_nonneg q'))
  have h1 : (δ / 4) * c * |q'| ≤ 1 - (15 / 16) * c * q - (15 / 16) * s * c * q' := by
    nlinarith only [hcq, hb', hnon]
  have h2 : (1 / 16 : ℝ) ≤ 1 - (15 / 16) * c * q - (15 / 16) * s * c * q' := by
    nlinarith only [hcq, hb', hnon]
  refine ⟨?_, mul_le_mul_of_nonneg_right h2 hL⟩
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ / 4),
    abs_of_nonneg hc.1, abs_of_nonneg hL]
  exact mul_le_mul_of_nonneg_right h1 hL

/-- Build a certificate on a locally finite family, even with infinitely many
boxes in one layer. The original field and original edit supports are unchanged.
The auxiliary height has strict ascent at every original regular point.
At every support point its germ is the positive affine rescaling of F. -/
theorem exists_flowBox_squeezed_layerBarrierCertificate_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ} {Y : SmoothVectorField 5 M}
    {layer : ι → Fin N} (hF : Smooth F) (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W)) (hlf : LocallyFinite W)
    (hKW : ∀ i, K i ⊆ W i) (B : FlowBoxBarrierData5D K W F Y layer) :
    ∃ F_sq : M → ℝ, Smooth F_sq ∧ Nonempty (LayerBarrierCertificate5D K F_sq Y layer) ∧
      (∀ x, (∀ i, x ∉ W i) → F_sq =ᶠ[𝓝 x] F) ∧
      (∀ x, (1 / 16 : ℝ) * Y.lieDeriv F x ≤ Y.lieDeriv F_sq x) ∧
      (∀ i x, x ∈ K i → F_sq =ᶠ[𝓝 x] fun y => B.v (layer i) + (F y - B.v (layer i)) / 16) := by
  classical
  let s : ι → M → ℝ := fun i x => F x - B.v (layer i)
  let q : ι → M → ℝ := fun i => layerSqueezeCutoff (B.Δ i) ∘ s i
  let ρ : ι → M → ℝ := fun i => B.χ i * q i
  let term : ι → M → ℝ := fun i x => -(15 / 16 : ℝ) * (s i x * ρ i x)
  let g : ι → M → ℝ := fun i x => B.Δ i / 4 * ρ i x
  let Z : ι → Set M := fun i => tsupport (ρ i)
  have hzW : ∀ i, Z i ⊆ W i := B.hsupport
  have hZlf : LocallyFinite Z := hlf.subset hzW
  have hs : ∀ i, Smooth (s i) := fun _ => hF.sub contMDiff_const
  have hq : ∀ i, Smooth (q i) := fun i => (cutoff_smooth (B.Δ i)).contMDiff.comp (hs i)
  have hρ : ∀ i, Smooth (ρ i) := fun i => (B.hχ i).mul (hq i)
  have ht : ∀ i, Smooth (term i) := fun i => contMDiff_const.mul ((hs i).mul (hρ i))
  have hg : ∀ i, Smooth (g i) := fun i => contMDiff_const.mul (hρ i)
  have hterm0 : ∀ i x, x ∉ Z i → term i x = 0 := fun i x hx => by
    have hz : ρ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [term, hz]
  have hg0 : ∀ i x, x ∉ Z i → g i x = 0 := fun i x hx => by
    have hz : ρ i x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [g, hz]
  have htlf : LocallyFinite (fun i => support (term i)) :=
    hZlf.subset fun i x hx => by by_contra hn; exact hx (hterm0 i x hn)
  let Fs : M → ℝ := fun x => F x + ∑ᶠ i, term i x
  have hFs : Smooth Fs := hF.add (contMDiff_finsum ht htlf)
  have hZclosed : IsClosed (⋃ i, Z i) := hZlf.isClosed_iUnion fun _ => isClosed_closure
  have hout : ∀ x, (∀ i, x ∉ W i) → Fs =ᶠ[𝓝 x] F := by
    intro x hx
    have hn : x ∈ (⋃ i, Z i)ᶜ := by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun i hi => hx i (hzW i hi)
    filter_upwards [hZclosed.isOpen_compl.mem_nhds hn] with y hy
    have hzero : ∀ i, term i y = 0 := fun i => hterm0 i y (fun hi => hy (mem_iUnion.mpr ⟨i, hi⟩))
    simp [Fs, finsum_eq_zero_of_forall_eq_zero hzero]
  have hin : ∀ i x, x ∈ W i → Fs =ᶠ[𝓝 x] (F + term i) := by
    intro i x hx
    filter_upwards [(hW i).mem_nhds hx] with y hy
    have hzero : ∀ j ≠ i, term j y = 0 := fun j hji => hterm0 j y
      (fun hj => Set.disjoint_left.mp (hdisj hji) (hzW j hj) hy)
    simp only [Fs, Pi.add_apply, finsum_eq_single _ i hzero]
  have hgout : ∀ i x, x ∉ W i → Y.lieDeriv (g i) x = 0 := by
    intro i x hx
    have hn : x ∈ (Z i)ᶜ := fun h => hx (hzW i h)
    have hev : g i =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_closure : IsClosed (Z i)).isOpen_compl.mem_nhds hn] with y hy
      exact hg0 i y hy
    rw [lie_congr Y hev, lie_const]
  have hbudget : ∀ i x, x ∈ W i →
      |Y.lieDeriv (g i) x| ≤ Y.lieDeriv Fs x ∧
      (1 / 16 : ℝ) * Y.lieDeriv F x ≤ Y.lieDeriv Fs x := by
    intro i x hx
    have hsd : Y.lieDeriv (s i) x = Y.lieDeriv F x := lie_sub_const Y hF _ _
    have hqd : Y.lieDeriv (q i) x = deriv (layerSqueezeCutoff (B.Δ i)) (s i x) * Y.lieDeriv F x := by
      rw [lie_comp Y (hs i) (cutoff_smooth _) x, hsd]
    have hρd : Y.lieDeriv (ρ i) x = B.χ i x * (deriv (layerSqueezeCutoff (B.Δ i)) (s i x) * Y.lieDeriv F x) := by
      rw [lie_mul Y (B.hχ i) (hq i), B.hχ_inv i x hx, mul_zero, add_zero, hqd]
    have hgd : Y.lieDeriv (g i) x = B.Δ i / 4 * (B.χ i x * (deriv (layerSqueezeCutoff (B.Δ i)) (s i x) * Y.lieDeriv F x)) := by
      change Y.lieDeriv ((fun _ => B.Δ i / 4) * ρ i) x = _
      rw [lie_mul Y contMDiff_const (hρ i), lie_const, mul_zero, add_zero, hρd]
    have htd : Y.lieDeriv (term i) x =
        -(15 / 16 : ℝ) * (s i x * Y.lieDeriv (ρ i) x + ρ i x * Y.lieDeriv F x) := by
      change Y.lieDeriv ((fun _ => -(15 / 16 : ℝ)) * (s i * ρ i)) x = _
      rw [lie_mul Y contMDiff_const ((hs i).mul (hρ i)), lie_const, mul_zero, add_zero,
        lie_mul Y (hs i) (hρ i), hsd]
    have hfd : Y.lieDeriv Fs x =
        (1 - (15 / 16) * B.χ i x * q i x -
          (15 / 16) * s i x * B.χ i x * deriv (layerSqueezeCutoff (B.Δ i)) (s i x)) * Y.lieDeriv F x := by
      rw [lie_congr Y (hin i x hx), lie_add Y hF (ht i), htd, hρd]
      change _ + _ * (_ * (_ * (_ * _)) + (B.χ i x * q i x) * _) = _
      ring
    rw [hgd, hfd]
    dsimp only [q, Function.comp_apply]
    simpa only [mul_assoc] using coupled_budget (B.hΔ i) (B.hχ_range i x) (cutoff_range (B.Δ i) (s i x))
      (cutoff_deriv_budget (B.hΔ i) (s i x)) (hY x)
  have hder : ∀ x, (1 / 16 : ℝ) * Y.lieDeriv F x ≤ Y.lieDeriv Fs x := by
    intro x
    by_cases hx : ∃ i, x ∈ W i
    · obtain ⟨i, hi⟩ := hx; exact (hbudget i x hi).2
    · rw [lie_congr Y (hout x (not_exists.mp hx))]
      linarith [hY x]
  have hgerm : ∀ i x, x ∈ K i → Fs =ᶠ[𝓝 x] fun y => B.v (layer i) + (F y - B.v (layer i)) / 16 := by
    intro i x hx
    have hlocal : ∀ᶠ y in 𝓝 x, |s i y| < B.Δ i :=
      ((hs i).continuous.abs.continuousAt) (Iio_mem_nhds (B.hheight i x hx))
    filter_upwards [hin i x (hKW i hx), B.hχ_one i x hx, hlocal] with y hy hχy hsy
    simp only [Pi.add_apply, term, ρ, q, Function.comp_apply, Pi.mul_apply, hχy,
      cutoff_one (B.hΔ i) hsy.le, mul_one] at hy
    rw [hy]; dsimp [s]; ring
  refine ⟨Fs, hFs, ?_, hout, hder, hgerm⟩
  refine ⟨{
    v := B.v
    g := g
    ε := fun i => B.Δ i / 4
    hg := hg
    hε := fun i => div_pos (B.hΔ i) (by norm_num)
    hg_disj := ?_
    hg_K := ?_
    hg_deriv := ?_ }⟩
  · intro i j hij _ x
    by_cases hx : x ∈ W i
    · exact Or.inr (hg0 j x fun hz => Set.disjoint_left.mp (hdisj hij) hx (hzW j hz))
    · exact Or.inl (hg0 i x fun hz => hx (hzW i hz))
  · intro i x hx
    have hχx := (B.hχ_one i x hx).eq_of_nhds
    have hfx := (hgerm i x hx).eq_of_nhds
    refine ⟨?_, ?_⟩
    · simp [g, ρ, q, s, hχx, cutoff_one (B.hΔ i) (B.hheight i x hx).le]
    · rw [hfx, show B.v (layer i) + (F x - B.v (layer i)) / 16 - B.v (layer i) =
        (F x - B.v (layer i)) / 16 by ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 16)]
      linarith [B.hheight i x hx, B.hΔ i]
  · intro i x
    by_cases hx : x ∈ W i
    · exact (hbudget i x hx).1
    · rw [hgout i x hx, abs_zero]
      exact (mul_nonneg (by norm_num) (hY x)).trans (hder x)

/-- Positive affine germs preserve criticality and scale the Hessian.
The Hessian identity is stated in the actual preferred chart, so in particular
it preserves the positive and negative subspaces (and hence the Morse index). -/
private theorem affine_germ_critical_hessian {F G : M → ℝ} (hF : Smooth F)
    (hG : Smooth G) (x : M) {a b : ℝ} (ha : 0 < a)
    (hev : G =ᶠ[𝓝 x] fun y => a * F y + b) :
    (IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x) ∧
    fderiv ℝ (fderiv ℝ (localRep 5 G x)) (extChartAt (𝓘(ℝ, Euc5)) x x) =
      a • fderiv ℝ (fderiv ℝ (localRep 5 F x)) (extChartAt (𝓘(ℝ, Euc5)) x x) := by
  let e := chartAt Euc5 x
  let z := extChartAt (𝓘(ℝ, Euc5)) x x
  have hz : z ∈ e.target := e.map_source (mem_chart_source _ _)
  have hf : ContDiffOn ℝ ∞ (localRep 5 F x) e.target :=
    contDiffOn_comp_chart_symm le_rfl (IsManifold.subset_maximalAtlas (chart_mem_atlas _ _)) hF
  have hloc : localRep 5 G x =ᶠ[𝓝 z] fun y => a * localRep 5 F x y + b := by
    have he := continuousAt_extChartAt_symm (I := 𝓘(ℝ, Euc5)) x
    have hz' : (extChartAt (𝓘(ℝ, Euc5)) x).symm z = x :=
      (extChartAt (𝓘(ℝ, Euc5)) x).left_inv (mem_extChartAt_source x)
    exact he.eventually (hz'.symm ▸ hev)
  have hfd : fderiv ℝ (localRep 5 G x) =ᶠ[𝓝 z] fun y => a • fderiv ℝ (localRep 5 F x) y := by
    have hloc' : fderiv ℝ (localRep 5 G x) =ᶠ[𝓝 z]
        fderiv ℝ (fun y => a * localRep 5 F x y + b) := hloc.fderiv
    filter_upwards [hloc', e.open_target.mem_nhds hz] with y hy hy'
    have hd : DifferentiableAt ℝ (localRep 5 F x) y :=
      ((hf.contDiffAt (e.open_target.mem_nhds hy')).differentiableAt (by simp))
    rw [hy, fderiv_add_const, fderiv_const_mul hd]
  constructor
  · rw [isCriticalPt_iff_localRep (hG.mdifferentiable (by simp) x),
      isCriticalPt_iff_localRep (hF.mdifferentiable (by simp) x), hfd.eq_of_nhds, smul_eq_zero]
    change (a = 0 ∨ fderiv ℝ (localRep 5 F x) z = 0) ↔ fderiv ℝ (localRep 5 F x) z = 0
    simp [ha.ne']
  · have hd : DifferentiableAt ℝ (fderiv ℝ (localRep 5 F x)) z := by
      have h := hf.fderiv_of_isOpen e.open_target (m := 1) (by simp)
      exact (h.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
    rw [hfd.fderiv_eq, fderiv_fun_const_smul hd]

/-- If other critical points are outside the boxes, the squeeze also preserves
the entire critical set and Morse nondegeneracy. This covers trading supports
with new critical points; a regular point needs no germ hypothesis, since the
strict Lie derivative precludes a new critical point there. The positive Hessian
scaling records the unchanged index without requiring a choice of Morse chart. -/
theorem exists_morsePreserving_flowBox_squeezed_layerBarrierCertificate_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F : M → ℝ} {Y : SmoothVectorField 5 M}
    {layer : ι → Fin N} (hF : Smooth F) (hMorse : IsMorse 5 F)
    (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    (hYpos : ∀ x, ¬ IsCriticalPt 5 F x → 0 < Y.lieDeriv F x)
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W)) (hlf : LocallyFinite W)
    (hKW : ∀ i, K i ⊆ W i) (B : FlowBoxBarrierData5D K W F Y layer)
    (hcrit : ∀ x, IsCriticalPt 5 F x → (∀ i, x ∉ W i) ∨ ∃ i, x ∈ K i) :
    ∃ G : M → ℝ, Smooth G ∧ IsMorse 5 G ∧ Nonempty (LayerBarrierCertificate5D K G Y layer) ∧
      (∀ x, (∀ i, x ∉ W i) → G =ᶠ[𝓝 x] F) ∧
      (∀ x, IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x) ∧
      (∀ x, ¬ IsCriticalPt 5 G x → 0 < Y.lieDeriv G x) ∧
      (∀ x, IsCriticalPt 5 F x → ∃ a : ℝ, 0 < a ∧
        fderiv ℝ (fderiv ℝ (localRep 5 G x)) (extChartAt (𝓘(ℝ, Euc5)) x x) =
          a • fderiv ℝ (fderiv ℝ (localRep 5 F x)) (extChartAt (𝓘(ℝ, Euc5)) x x)) := by
  obtain ⟨G, hG, hC, hout, hd, hK⟩ :=
    exists_flowBox_squeezed_layerBarrierCertificate_5d hF hY hW hdisj hlf hKW B
  have hregular (x : M) (hx : ¬ IsCriticalPt 5 F x) : 0 < Y.lieDeriv G x :=
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 16) (hYpos x hx)).trans_le (hd x)
  have hgerm (x : M) (hx : IsCriticalPt 5 F x) : ∃ a b : ℝ, 0 < a ∧
      G =ᶠ[𝓝 x] fun y => a * F y + b := by
    rcases hcrit x hx with ho | ⟨i, hi⟩
    · refine ⟨1, 0, by norm_num, ?_⟩
      simpa using hout x ho
    · refine ⟨1 / 16, 15 / 16 * B.v (layer i), by norm_num, ?_⟩
      filter_upwards [hK i x hi] with y hy
      rw [hy]; ring
  have hcritical (x : M) : IsCriticalPt 5 G x ↔ IsCriticalPt 5 F x := by
    by_cases hx : IsCriticalPt 5 F x
    · obtain ⟨a, b, ha, he⟩ := hgerm x hx
      exact (affine_germ_critical_hessian hF hG x ha he).1
    · refine ⟨fun hg => ?_, fun h => (hx h).elim⟩
      have hz := (mfderivReal_eq_zero_iff 5 G x).2 hg
      have hp := hregular x hx
      unfold SmoothVectorField.lieDeriv at hp
      rw [hz, zero_apply] at hp
      exact (lt_irrefl _ hp).elim
  have hH (x : M) (hx : IsCriticalPt 5 F x) : ∃ a : ℝ, 0 < a ∧
      fderiv ℝ (fderiv ℝ (localRep 5 G x)) (extChartAt (𝓘(ℝ, Euc5)) x x) =
        a • fderiv ℝ (fderiv ℝ (localRep 5 F x)) (extChartAt (𝓘(ℝ, Euc5)) x x) := by
    obtain ⟨a, b, ha, he⟩ := hgerm x hx
    exact ⟨a, ha, (affine_germ_critical_hessian hF hG x ha he).2⟩
  refine ⟨G, hG, ?_, hC, hout, hcritical, fun x hx => hregular x (fun h => hx ((hcritical x).2 h)), hH⟩
  intro x _ hx
  have hnd := hMorse x (mem_univ _) ((hcritical x).1 hx)
  obtain ⟨a, ha, hEq⟩ := hH x ((hcritical x).1 hx)
  refine ⟨hx, ?_⟩
  rw [hEq]
  constructor
  · intro u v huv
    exact hnd.2.1 (smul_right_injective _ ha.ne' huv)
  · intro w
    obtain ⟨u, hu⟩ := hnd.2.2 (a⁻¹ • w)
    refine ⟨u, ?_⟩
    change a • fderiv ℝ (fderiv ℝ (localRep 5 F x)) (extChartAt (𝓘(ℝ, Euc5)) x x) u = w
    rw [hu, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

/-- The field spread is controlled by the auxiliary squeezed height, with no
new spread hypothesis. The edit support, not the height correction support,
is used for the radial diameter estimate. -/
theorem exists_uniform_spread_of_flowBox_edits_5d
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F r : M → ℝ} {X Y : SmoothVectorField 5 M}
    {layer : ι → Fin N} {R d : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d)
    (hF : Smooth F) (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W)) (hlf : LocallyFinite W)
    (hKW : ∀ i, K i ⊆ W i) (B : FlowBoxBarrierData5D K W F Y layer)
    (hK : ∀ i, IsClosed (K i))
    (hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |r y - r x| ≤ d)
    (hYX : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b) - r (γ a)| ≤ R) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b) - r (γ a)| ≤ (N + 1 : ℝ) * R + N * d := by
  obtain ⟨Fs, hFs, ⟨C⟩, _, _, _⟩ :=
    exists_flowBox_squeezed_layerBarrierCertificate_5d hF hY hW hdisj hlf hKW B
  intro a b hab γ hγ
  exact uniform_global_spread_of_height_barrier_layers layer hR hd hFs C hK hrK hYX hspread hab hγ

end Manifold

#print axioms layerSqueezeCutoff
#print axioms exists_smooth_heightSqueeze_1d
#print axioms FlowBoxBarrierData5D
#print axioms exists_flowBox_squeezed_layerBarrierCertificate_5d
#print axioms exists_morsePreserving_flowBox_squeezed_layerBarrierCertificate_5d
#print axioms exists_uniform_spread_of_flowBox_edits_5d
end Poincare4DModern.Outer
