import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CrossArcs4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The mixed intersection pairing together with simultaneous smooth parameter
strips on the original sheets. The ambient curves below are constructed from
these strips; only the Whitney disc and move geometry comes afterwards.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- A common chart on each parameter sheet, with a distinct horizontal strip
for each paired crossing. The charts indexed by two labels on the same sheet
are equal; the strip heights have strict separation. -/
structure Stage3MixedWhitneyArcs (S : Stage2BalancedDETData P δ) where
  κ : Type
  pair : κ → Stage3CrossWhitneyPair S
  covers : ∀ (i j : ι) (x : ClosedD2) (u : SphereS2),
    (S.F₁ i).core x = (S.G₁ j).core u →
    (i = j → (x, u) ≠ (S.diag_dual_pt i).1) →
    ∃ k s, ((pair k).disc, (pair k).discPoint s) = (i, x) ∧
      ((pair k).sphere, (pair k).spherePoint s) = (j, u)
  finiteDisc : ∀ i : ι, {k : κ | (pair k).disc = i}.Finite
  finiteSphere : ∀ i : ι, {k : κ | (pair k).sphere = i}.Finite
  discMap : κ → Euc 2 ≃ₜ Euc 2
  discY : κ → ℝ
  discMargin : κ → ℝ
  discMargin_pos : ∀ k, 0 < discMargin k
  discSmooth : ∀ k, ContDiff ℝ ∞ (discMap k)
  discInverseSmooth : ∀ k, ContDiff ℝ ∞ (discMap k).symm
  discMap_fix : ∀ k u, ‖u‖ ≥ 1 → discMap k u = u ∧ (discMap k).symm u = u
  discLo : ∀ k, discMap k (WithLp.toLp 2 ![-(1 / 4 : ℝ), discY k]) =
    ((pair k).discPoint false : Euc 2)
  discHi : ∀ k, discMap k (WithLp.toLp 2 ![(1 / 4 : ℝ), discY k]) =
    ((pair k).discPoint true : Euc 2)
  discRect : ∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + discMargin k →
    |u 1 - discY k| ≤ discMargin k →
    discMap k u ∈ OpenD2 ∧ discMap k u ∉ S.discCrossBad (pair k).disc
  discMap_same : ∀ k l, (pair k).disc = (pair l).disc → discMap k = discMap l
  discSep : ∀ k l, k ≠ l → (pair k).disc = (pair l).disc →
    2 * discMargin k < |discY k - discY l|
  sphereMap : κ → Euc 2 ≃ₜ Euc 2
  sphereNorth : κ → SphereS2
  sphereRadius : κ → ℝ
  sphereY : κ → ℝ
  sphereMargin : κ → ℝ
  sphereRadius_pos : ∀ k, 0 < sphereRadius k
  sphereMargin_pos : ∀ k, 0 < sphereMargin k
  sphereSmooth : ∀ k, ContDiff ℝ ∞ (sphereMap k)
  sphereInverseSmooth : ∀ k, ContDiff ℝ ∞ (sphereMap k).symm
  sphereMap_fix : ∀ k u, ‖u‖ ≥ 1 → sphereMap k u = u ∧ (sphereMap k).symm u = u
  sphereLo : ∀ k, sphereReflectTo (sphereNorth k) (sphereS2HemispherePlus
    (sphereRadius k • sphereMap k (WithLp.toLp 2 ![-(1 / 4 : ℝ), sphereY k]))) =
      ((pair k).spherePoint false).1
  sphereHi : ∀ k, sphereReflectTo (sphereNorth k) (sphereS2HemispherePlus
    (sphereRadius k • sphereMap k (WithLp.toLp 2 ![(1 / 4 : ℝ), sphereY k]))) =
      ((pair k).spherePoint true).1
  sphereRect : ∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + sphereMargin k →
    |u 1 - sphereY k| ≤ sphereMargin k →
    (⟨sphereReflectTo (sphereNorth k) (sphereS2HemispherePlus (sphereRadius k • sphereMap k u)),
      sphereReflectTo_mem_sphere (sphereNorth k) (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2)
      ∉ S.sphereCrossBad (pair k).sphere
  sphereMap_same : ∀ k l, (pair k).sphere = (pair l).sphere →
    sphereMap k = sphereMap l ∧ sphereNorth k = sphereNorth l ∧ sphereRadius k = sphereRadius l
  sphereSep : ∀ k l, k ≠ l → (pair k).sphere = (pair l).sphere →
    2 * sphereMargin k < |sphereY k - sphereY l|

/-- Transport the disjoint parameter strips on each sheet along its finite
fiber enumeration. All labels, including labels on different sheets, use the
same global mixed pairing. -/
theorem exists_stage3_mixed_whitney_arcs (S : Stage2BalancedDETData P δ) :
    Nonempty (Stage3MixedWhitneyArcs S) := by
  classical
  obtain ⟨κ, pair, hcover, hdi, hsi, hfd, hfs⟩ := exists_stage3_cross_whitney_pairs S
  choose mD eD ΨD yD dD hD using
    fun i => exists_stage3_cross_disc_arcs pair hdi i (hfd i)
  choose mG eG nG RG ΨG yG dG hG using
    fun i => exists_stage3_cross_sphere_arcs pair hsi i (hfs i)
  let idxD (k : κ) : Fin (mD (pair k).disc) :=
    (eD (pair k).disc).symm ⟨k, rfl⟩
  let idxG (k : κ) : Fin (mG (pair k).sphere) :=
    (eG (pair k).sphere).symm ⟨k, rfl⟩
  have heD (k : κ) : (eD (pair k).disc (idxD k)).1 = k := by
    simp [idxD]
  have heG (k : κ) : (eG (pair k).sphere (idxG k)).1 = k := by
    simp [idxG]
  refine ⟨{
    κ := κ
    pair := pair
    covers := hcover
    finiteDisc := hfd
    finiteSphere := hfs
    discMap := fun k => ΨD (pair k).disc
    discY := fun k => yD (pair k).disc (idxD k)
    discMargin := fun k => dD (pair k).disc
    discMargin_pos := fun k => (hD (pair k).disc).1
    discSmooth := fun k => (hD (pair k).disc).2.1
    discInverseSmooth := fun k => (hD (pair k).disc).2.2.1
    discMap_fix := fun k => (hD (pair k).disc).2.2.2.1
    discLo := fun k => by simpa only [heD k] using (hD (pair k).disc).2.2.2.2.1 (idxD k)
    discHi := fun k => by simpa only [heD k] using (hD (pair k).disc).2.2.2.2.2.1 (idxD k)
    discRect := fun k => (hD (pair k).disc).2.2.2.2.2.2.1 (idxD k)
    discMap_same := fun k l h => congrArg ΨD h
    discSep := ?_
    sphereMap := fun k => ΨG (pair k).sphere
    sphereNorth := fun k => nG (pair k).sphere
    sphereRadius := fun k => RG (pair k).sphere
    sphereY := fun k => yG (pair k).sphere (idxG k)
    sphereMargin := fun k => dG (pair k).sphere
    sphereRadius_pos := fun k => (hG (pair k).sphere).1
    sphereMargin_pos := fun k => (hG (pair k).sphere).2.1
    sphereSmooth := fun k => (hG (pair k).sphere).2.2.1
    sphereInverseSmooth := fun k => (hG (pair k).sphere).2.2.2.1
    sphereMap_fix := fun k => (hG (pair k).sphere).2.2.2.2.1
    sphereLo := fun k => by simpa only [heG k] using (hG (pair k).sphere).2.2.2.2.2.1 (idxG k)
    sphereHi := fun k => by simpa only [heG k] using (hG (pair k).sphere).2.2.2.2.2.2.1 (idxG k)
    sphereRect := fun k => (hG (pair k).sphere).2.2.2.2.2.2.2.1 (idxG k)
    sphereMap_same := fun k l h => ⟨congrArg ΨG h, congrArg nG h, congrArg RG h⟩
    sphereSep := ?_ }⟩
  · intro k l hkl hsame
    let i := (pair k).disc
    let a : Fin (mD i) := (eD i).symm ⟨k,rfl⟩
    let b : Fin (mD i) := (eD i).symm ⟨l,hsame.symm⟩
    have hab : a ≠ b := fun h => hkl (congrArg Subtype.val ((eD i).symm.injective h))
    have hs := (hD i).2.2.2.2.2.2.2 a b hab
    change 2 * dD i < |yD i a - yD (pair l).disc (idxD l)|
    have hb : yD (pair l).disc (idxD l) = yD i b := by
      have aux : ∀ j (h : (pair l).disc = j),
          yD (pair l).disc (idxD l) = yD j ((eD j).symm ⟨l,h⟩) := by
        intro j h
        subst j
        rfl
      exact aux i hsame.symm
    rw [hb]
    exact hs
  · intro k l hkl hsame
    let i := (pair k).sphere
    let a : Fin (mG i) := (eG i).symm ⟨k,rfl⟩
    let b : Fin (mG i) := (eG i).symm ⟨l,hsame.symm⟩
    have hab : a ≠ b := fun h => hkl (congrArg Subtype.val ((eG i).symm.injective h))
    have hs := (hG i).2.2.2.2.2.2.2.2 a b hab
    change 2 * dG i < |yG i a - yG (pair l).sphere (idxG l)|
    have hb : yG (pair l).sphere (idxG l) = yG i b := by
      have aux : ∀ j (h : (pair l).sphere = j),
          yG (pair l).sphere (idxG l) = yG j ((eG j).symm ⟨l,h⟩) := by
        intro j h
        subst j
        rfl
      exact aux i hsame.symm
    rw [hb]
    exact hs

namespace Stage3MixedWhitneyArcs

variable {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)

/-- The central arc parameter in the horizontal strip, traversed from left to right. -/
def stripLine (y : ℝ) (t : unitInterval) : Euc 2 :=
    WithLp.toLp 2 ![-(1/4 : ℝ) + (t : ℝ)/2,y]

lemma continuous_stripLine (y : ℝ) : Continuous (stripLine y) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 ![-(1/4 : ℝ) + t/2,y] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact contDiff_const.add (contDiff_id.div_const 2)
    · exact contDiff_const
  exact h.continuous.comp continuous_subtype_val

private lemma stripLine_bound (y : ℝ) (t : unitInterval) {d : ℝ} (hd : 0 < d) :
    |stripLine y t 0| ≤ 1/4 + d ∧ |stripLine y t 1 - y| ≤ d := by
  constructor
  · change |-(1/4 : ℝ) + (t : ℝ)/2| ≤ 1/4 + d
    rw [abs_le]
    constructor <;> linarith [t.2.1, t.2.2]
  · change |y-y| ≤ d
    simpa using hd.le

def α (k : D.κ) : C(unitInterval, ClosedD2) :=
  ⟨fun t => ⟨D.discMap k (stripLine (D.discY k) t),
      ball_subset_closedBall ((D.discRect k _ (stripLine_bound _ _ (D.discMargin_pos k)).1
        (stripLine_bound _ _ (D.discMargin_pos k)).2).1)⟩,
    ((D.discMap k).continuous.comp (continuous_stripLine _)).subtype_mk _⟩

set_option maxHeartbeats 800000 in
def β (k : D.κ) : C(unitInterval, SphereS2) := by
  let g : unitInterval → Euc 2 :=
    fun t => D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) t)
  have hconst : Continuous (fun _ : unitInterval => D.sphereRadius k) := continuous_const
  have hmap : Continuous (fun t : unitInterval => D.sphereMap k (stripLine (D.sphereY k) t)) :=
    (D.sphereMap k).continuous.comp (continuous_stripLine (D.sphereY k))
  have hg : Continuous g := hconst.smul hmap
  let f : unitInterval → Euc 3 := fun t =>
    sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus (g t))
  have hc : Continuous (sphereS2HemispherePlus : Euc 2 → Euc 3) :=
    contDiff_sphereS2HemispherePlus.continuous
  have hf : Continuous f :=
    (continuous_sphereReflectTo (D.sphereNorth k)).comp (hc.comp hg)
  have hm (t : unitInterval) : f t ∈ SphereS2 :=
    sphereReflectTo_mem_sphere (D.sphereNorth k) (sphereS2HemispherePlus_mem_sphere (g t))
  exact ⟨fun t => ⟨f t,hm t⟩, hf.subtype_mk hm⟩

theorem α_open (k : D.κ) (t : unitInterval) :
    (D.α k t : Euc 2) ∈ OpenD2 :=
  (D.discRect k _ (stripLine_bound _ _ (D.discMargin_pos k)).1
    (stripLine_bound _ _ (D.discMargin_pos k)).2).1

theorem α_avoid (k : D.κ) (t : unitInterval) :
    (D.α k t : Euc 2) ∉ S.discCrossBad (D.pair k).disc :=
  (D.discRect k _ (stripLine_bound _ _ (D.discMargin_pos k)).1
    (stripLine_bound _ _ (D.discMargin_pos k)).2).2

theorem β_avoid (k : D.κ) (t : unitInterval) :
    D.β k t ∉ S.sphereCrossBad (D.pair k).sphere :=
  D.sphereRect k (stripLine (D.sphereY k) t)
    (stripLine_bound (D.sphereY k) t (D.sphereMargin_pos k)).1
    (stripLine_bound (D.sphereY k) t (D.sphereMargin_pos k)).2

def endParam (s : Bool) : unitInterval := if s then 1 else 0

private lemma stripLine_zero (y : ℝ) : stripLine y 0 = WithLp.toLp 2 ![-(1/4 : ℝ),y] := by
  ext i; fin_cases i <;> simp [stripLine]

private lemma stripLine_one (y : ℝ) : stripLine y 1 = WithLp.toLp 2 ![(1/4 : ℝ),y] := by
  ext i; fin_cases i <;> norm_num [stripLine]

theorem α_end (k : D.κ) (s : Bool) : D.α k (endParam s) = (D.pair k).discPoint s := by
  apply Subtype.ext
  cases s
  · exact (congrArg (D.discMap k) (stripLine_zero (D.discY k))).trans (D.discLo k)
  · exact (congrArg (D.discMap k) (stripLine_one (D.discY k))).trans (D.discHi k)

theorem β_end (k : D.κ) (s : Bool) : D.β k (endParam s) = (D.pair k).spherePoint s := by
  apply Subtype.ext
  cases s
  · change sphereReflectTo (D.sphereNorth k)
      (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) 0))) =
      ((D.pair k).spherePoint false).1
    rw [stripLine_zero]; exact D.sphereLo k
  · change sphereReflectTo (D.sphereNorth k)
      (sphereS2HemispherePlus (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) 1))) =
      ((D.pair k).spherePoint true).1
    rw [stripLine_one]; exact D.sphereHi k

theorem α_tagged_inj {k l : D.κ} {s t : unitInterval}
    (hi : (D.pair k).disc = (D.pair l).disc) (h : D.α k s = D.α l t) :
    k = l ∧ s = t := by
  have hvec : stripLine (D.discY k) s = stripLine (D.discY l) t := by
    apply (D.discMap k).injective
    have hh := congrArg Subtype.val h
    change D.discMap k (stripLine (D.discY k) s) =
      D.discMap l (stripLine (D.discY l) t) at hh
    rwa [← D.discMap_same k l hi] at hh
  have hy : D.discY k = D.discY l := congrArg (fun u : Euc 2 => u 1) hvec
  have hk : k = l := by
    by_contra hkl
    have hs := D.discSep k l hkl hi
    rw [hy, sub_self, abs_zero] at hs
    linarith [D.discMargin_pos k]
  exact ⟨hk, Subtype.ext (by
    have hh := congrArg (fun u : Euc 2 => u 0) hvec
    change -(1/4 : ℝ) + (s : ℝ)/2 = -(1/4 : ℝ) + (t : ℝ)/2 at hh
    linarith)⟩

theorem β_tagged_inj {k l : D.κ} {s t : unitInterval}
    (hi : (D.pair k).sphere = (D.pair l).sphere) (h : D.β k s = D.β l t) :
    k = l ∧ s = t := by
  obtain ⟨hMap, hNorth, hRadius⟩ := D.sphereMap_same k l hi
  have hh := congrArg Subtype.val h
  change sphereReflectTo (D.sphereNorth k) (sphereS2HemispherePlus
        (D.sphereRadius k • D.sphereMap k (stripLine (D.sphereY k) s))) =
    sphereReflectTo (D.sphereNorth l) (sphereS2HemispherePlus
        (D.sphereRadius l • D.sphereMap l (stripLine (D.sphereY l) t))) at hh
  rw [← hMap, ← hNorth, ← hRadius] at hh
  have hc := congrArg (sphereReflectTo (D.sphereNorth k)) hh
  rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at hc
  have hsm := sphereS2HemispherePlus_injective hc
  have hvec : stripLine (D.sphereY k) s = stripLine (D.sphereY l) t := by
    apply (D.sphereMap k).injective
    have h' := congrArg (fun u : Euc 2 => (D.sphereRadius k)⁻¹ • u) hsm
    simpa only [smul_smul, inv_mul_cancel₀ (D.sphereRadius_pos k).ne', one_smul] using h'
  have hy : D.sphereY k = D.sphereY l := congrArg (fun u : Euc 2 => u 1) hvec
  have hk : k = l := by
    by_contra hkl
    have hs := D.sphereSep k l hkl hi
    rw [hy, sub_self, abs_zero] at hs
    linarith [D.sphereMargin_pos k]
  exact ⟨hk, Subtype.ext (by
    have h' := congrArg (fun u : Euc 2 => u 0) hvec
    change -(1/4 : ℝ) + (s : ℝ)/2 = -(1/4 : ℝ) + (t : ℝ)/2 at h'
    linarith)⟩

/-- Actual ambient disc arc. -/
def discArc (k : D.κ) : C(unitInterval, M) := (S.F₁ (D.pair k).disc).core.comp (D.α k)

/-- Actual ambient sphere arc. -/
def sphereArc (k : D.κ) : C(unitInterval, M) := (S.G₁ (D.pair k).sphere).core.comp (D.β k)

theorem discArc_core_hit {k : D.κ} {s : unitInterval} {j : ι} {x : ClosedD2}
    (h : D.discArc k s = (S.F₁ j).core x) :
    ((D.pair k).disc, D.α k s) = (j,x) := by
  by_contra hne
  apply D.α_avoid k s
  exact Or.inl ⟨D.α k s, ⟨j,x,hne,h⟩, rfl⟩

theorem sphereArc_core_hit {k : D.κ} {s : unitInterval} {j : ι} {x : SphereS2}
    (h : D.sphereArc k s = (S.G₁ j).core x) :
    ((D.pair k).sphere, D.β k s) = (j,x) := by
  by_contra hne
  exact D.β_avoid k s (Or.inl ⟨j,x,hne,h⟩)

theorem discArc_inj_global {k l : D.κ} {s t : unitInterval}
    (h : D.discArc k s = D.discArc l t) : k = l ∧ s = t := by
  have hh := D.discArc_core_hit (j := (D.pair l).disc) (x := D.α l t) h
  exact D.α_tagged_inj (congrArg Prod.fst hh) (congrArg Prod.snd hh)

theorem sphereArc_inj_global {k l : D.κ} {s t : unitInterval}
    (h : D.sphereArc k s = D.sphereArc l t) : k = l ∧ s = t := by
  have hh := D.sphereArc_core_hit (j := (D.pair l).sphere) (x := D.β l t) h
  exact D.β_tagged_inj (congrArg Prod.fst hh) (congrArg Prod.snd hh)

/-- A point of a disc arc meets a sphere core only at one of its own paired
endpoints, and on precisely the source sphere of that pair. -/
theorem discArc_sphereCore_hit {k : D.κ} {s : unitInterval} {j : ι} {u : SphereS2}
    (h : D.discArc k s = (S.G₁ j).core u) :
    ∃ b : Bool, s = endParam b ∧ ((D.pair k).sphere,(D.pair k).spherePoint b) = (j,u) := by
  obtain ⟨m,b,hd,hg⟩ := D.covers (D.pair k).disc j (D.α k s) u h
    (fun _ heq => D.α_avoid k s (Or.inr (Set.mem_singleton_iff.mpr
      (congrArg (fun z : ClosedD2 × SphereS2 => (z.1 : Euc 2)) heq))))
  have hd' : ((D.pair m).disc,D.α m (endParam b)) = ((D.pair k).disc,D.α k s) := by
    rw [D.α_end]; exact hd
  obtain ⟨hmk,hs⟩ := D.α_tagged_inj (congrArg Prod.fst hd') (congrArg Prod.snd hd')
  exact ⟨b,hs.symm,hmk ▸ hg⟩

/-- The analogous endpoint-only statement for a sphere arc against any disc
core. -/
theorem sphereArc_discCore_hit {k : D.κ} {s : unitInterval} {j : ι} {u : ClosedD2}
    (h : D.sphereArc k s = (S.F₁ j).core u) :
    ∃ b : Bool, s = endParam b ∧ ((D.pair k).disc,(D.pair k).discPoint b) = (j,u) := by
  obtain ⟨m,b,hd,hg⟩ := D.covers j (D.pair k).sphere u (D.β k s) h.symm
    (fun hij heq => D.β_avoid k s (Or.inr (Set.mem_singleton_iff.mpr (by
      have hβ := congrArg Prod.snd heq
      rwa [hij] at hβ))))
  have hg' : ((D.pair m).sphere,D.β m (endParam b)) = ((D.pair k).sphere,D.β k s) := by
    rw [D.β_end]; exact hg
  obtain ⟨hmk,hs⟩ := D.β_tagged_inj (congrArg Prod.fst hg') (congrArg Prod.snd hg')
  exact ⟨b,hs.symm,hmk ▸ hd⟩

/-- Every mixed meeting of ambient arc images occurs at a common endpoint of
one and the same paired Whitney label. -/
theorem mixedArc_hit {k l : D.κ} {s t : unitInterval}
    (h : D.discArc k s = D.sphereArc l t) :
    k = l ∧ ∃ b : Bool, s = endParam b ∧ t = endParam b := by
  obtain ⟨m,b,hd,hg⟩ := D.covers (D.pair k).disc (D.pair l).sphere (D.α k s) (D.β l t)
    h (fun _ heq => D.α_avoid k s (Or.inr (Set.mem_singleton_iff.mpr
      (congrArg (fun z : ClosedD2 × SphereS2 => (z.1 : Euc 2)) heq))))
  have hd' : ((D.pair m).disc, D.α m (endParam b)) = ((D.pair k).disc, D.α k s) := by
    rw [D.α_end]; exact hd
  have hg' : ((D.pair m).sphere, D.β m (endParam b)) = ((D.pair l).sphere, D.β l t) := by
    rw [D.β_end]; exact hg
  obtain ⟨hmk,hs⟩ := D.α_tagged_inj (congrArg Prod.fst hd') (congrArg Prod.snd hd')
  obtain ⟨hml,ht⟩ := D.β_tagged_inj (congrArg Prod.fst hg') (congrArg Prod.snd hg')
  exact ⟨hmk.symm.trans hml, b, hs.symm, ht.symm⟩

theorem endpoint_eq (k : D.κ) (b : Bool) :
    D.discArc k (endParam b) = D.sphereArc k (endParam b) := by
  change (S.F₁ _).core (D.α k (endParam b)) = (S.G₁ _).core (D.β k (endParam b))
  rw [D.α_end,D.β_end]
  exact (D.pair k).same_image b

def image (k : D.κ) : Set M := Set.range (D.discArc k) ∪ Set.range (D.sphereArc k)

/-- Each paired Whitney boundary has two embedded arcs meeting exactly at their
common endpoints; distinct labels give disjoint entire ambient boundaries. -/
theorem image_pairwise_disjoint : Pairwise (fun k l => Disjoint (D.image k) (D.image l)) := by
  intro k l hne
  rw [Set.disjoint_left]
  intro x hk hl
  rcases hk with hk | hk <;> rcases hl with hl | hl
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht⟩ := hl
    exact hne (D.discArc_inj_global ht.symm).1
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht⟩ := hl
    exact hne (D.mixedArc_hit ht.symm).1
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht⟩ := hl
    exact hne (D.mixedArc_hit ht).1.symm
  · obtain ⟨s, rfl⟩ := hk
    obtain ⟨t, ht⟩ := hl
    exact hne (D.sphereArc_inj_global ht.symm).1

theorem isCompact_image (k : D.κ) : IsCompact (D.image k) :=
  (isCompact_range (D.discArc k).continuous).union (isCompact_range (D.sphereArc k).continuous)

lemma discArc_sub (k : D.κ) : Set.range (D.discArc k) ⊆ Set.range (S.F₁ (D.pair k).disc).framing := by
  rintro _ ⟨t, rfl⟩
  exact (S.F₁ (D.pair k).disc).range_core_subset ⟨D.α k t,rfl⟩

lemma sphereArc_sub (k : D.κ) : Set.range (D.sphereArc k) ⊆ Set.range (S.G₁ (D.pair k).sphere).framing := by
  rintro _ ⟨t, rfl⟩
  exact (S.G₁ (D.pair k).sphere).range_core_subset ⟨D.β k t,rfl⟩

/-- The Whitney boundary avoids K and every prescribed attaching region. -/
theorem image_disjoint_obstacle (k : D.κ) :
    Disjoint (D.image k) (K ∪ ⋃ i, Set.range (P.boundary i).map) := by
  apply Disjoint.union_left
  · apply Disjoint.union_right
    · exact (S.F₁ (D.pair k).disc).disjoint_K.mono_left (D.discArc_sub k)
    · rw [Set.disjoint_iUnion_right]
      intro i
      by_cases hi : (D.pair k).disc = i
      · subst i
        refine (S.F₁_int_disj_bdy (D.pair k).disc).mono_left ?_
        rintro _ ⟨t,rfl⟩
        exact ⟨(D.α k t,⟨0,mem_closedBall_self zero_le_one⟩),
          ⟨D.α_open k t, mem_ball_self zero_lt_one⟩, rfl⟩
      · exact (S.F₁_disj_bdy_ne _ _ hi).mono_left (D.discArc_sub k)
  · apply Disjoint.union_right
    · exact (S.G₁ (D.pair k).sphere).disjoint_K.mono_left (D.sphereArc_sub k)
    · rw [Set.disjoint_iUnion_right]
      exact fun i => (S.G₁_disj_bdy _ i).mono_left (D.sphereArc_sub k)

/-- Compact ambient boundaries have local finiteness by the finite fibers
over each locally finite original sheet. -/
theorem locallyFinite_image : LocallyFinite D.image := by
  intro x
  obtain ⟨U,hU,hfin⟩ := S.FG_lf x
  refine ⟨U,hU,?_⟩
  refine (hfin.biUnion (fun i _ => (D.finiteDisc i).union (D.finiteSphere i))).subset ?_
  rintro k ⟨z,hz,hzU⟩
  rcases hz with hz | hz
  · exact mem_biUnion ⟨z,Or.inl (D.discArc_sub k hz),hzU⟩ (Or.inl rfl)
  · exact mem_biUnion ⟨z,Or.inr (D.sphereArc_sub k hz),hzU⟩ (Or.inr rfl)

/-- The curve is controlled by a two-link chain through one of its endpoints. -/
theorem image_small (ρ : ControlRadius)
    (hδ : ∀ t, δ t ≤ chainControlRadius ρ 2 (by omega) t) (k : D.κ) :
    HasControlDiameter r ρ (D.image k) := by
  let p := D.discArc k (endParam false)
  have hpD : p ∈ Set.range (S.F₁ (D.pair k).disc).framing :=
    D.discArc_sub k ⟨endParam false,rfl⟩
  have hpG : p ∈ Set.range (S.G₁ (D.pair k).sphere).framing :=
    D.sphereArc_sub k ⟨endParam false,(D.endpoint_eq k false).symm⟩
  have hhop : ∀ x ∈ D.image k, dist (r x) (r p) < δ (r x) ∧ dist (r p) (r x) < δ (r p) := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨S.F₁_small _ _ (D.discArc_sub k hx) _ hpD,
        S.F₁_small _ _ hpD _ (D.discArc_sub k hx)⟩
    · exact ⟨S.G₁_small _ _ (D.sphereArc_sub k hx) _ hpG,
        S.G₁_small _ _ hpG _ (D.sphereArc_sub k hx)⟩
  refine hasControlDiameter_of_chain (N := 2) (by omega) fun x hx y hy => ?_
  refine ⟨![x,p,y],rfl,rfl,?_⟩
  intro i
  fin_cases i
  · exact lt_of_lt_of_le (hhop x hx).1 (hδ (r x))
  · exact lt_of_lt_of_le (hhop y hy).2 (hδ (r p))

/-- The exact closed Whitney path, obtained by splicing the two arcs. -/
def loop (k : D.κ) : C(BoundaryS1,M) :=
  whitneyLoop (D.discArc k) (D.sphereArc k) (D.endpoint_eq k false) (D.endpoint_eq k true)

theorem range_loop_subset (k : D.κ) : Set.range (D.loop k) ⊆ D.image k :=
  range_whitneyLoop_subset _ _ _ _

/-- Fill every paired Whitney boundary in the correct open complement.
The two independent radius inequalities are essential: the arc union is
controlled by a two-link chain, and the input's loop-filling scale has
its own two-link chain loss. -/
theorem exists_controlled_fill (ρ : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ chainControlRadius ρ 2 (by omega) t)
    (hδ : ∀ t, δ t ≤ chainControlRadius (chainControlRadius ρ 2 (by omega)) 2 (by omega) t)
    (k : D.κ) :
    ∃ F : C(ClosedD2,M),
      (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = D.loop k z) ∧
      Disjoint (Set.range F) (K ∪ ⋃ i, Set.range (P.boundary i).map) ∧
      HasControlDiameter r ρ (Set.range F) := by
  let B : Set M := K ∪ ⋃ i, Set.range (P.boundary i).map
  have hω : Disjoint (Set.range (D.loop k)) B :=
    (D.image_disjoint_obstacle k).mono_left (D.range_loop_subset k)
  let γ : C(BoundaryS1,{y : M // y ∉ B}) :=
    ⟨fun z => ⟨D.loop k z, Set.disjoint_left.mp hω ⟨z,rfl⟩⟩,
      (D.loop k).continuous.subtype_mk _⟩
  have hsmall : HasControlDiameter (fun x : {y : M // y ∉ B} => r x.1)
      (chainControlRadius ρ 2 (by omega)) (Set.range γ) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact D.image_small (chainControlRadius ρ 2 (by omega)) hδ k
      _ (D.range_loop_subset k ⟨x,rfl⟩) _ (D.range_loop_subset k ⟨y,rfl⟩)
  obtain ⟨F,hF,hFsmall⟩ := P.one_connected_compl_all ρ hgeom γ hsmall
  refine ⟨⟨fun z => (F z).1, continuous_subtype_val.comp F.continuous⟩,?_, ?_, ?_⟩
  · exact fun z => congrArg Subtype.val (hF z)
  · rw [Set.disjoint_left]
    rintro _ ⟨z,rfl⟩ hb
    exact (F z).2 hb
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact hFsmall _ ⟨x,rfl⟩ _ ⟨y,rfl⟩

end Stage3MixedWhitneyArcs

#print axioms exists_stage3_mixed_whitney_arcs
#print axioms Stage3MixedWhitneyArcs.mixedArc_hit
#print axioms Stage3MixedWhitneyArcs.image_pairwise_disjoint
#print axioms Stage3MixedWhitneyArcs.locallyFinite_image
#print axioms Stage3MixedWhitneyArcs.image_small
#print axioms Stage3MixedWhitneyArcs.exists_controlled_fill

end Poincare4DModern.Core
