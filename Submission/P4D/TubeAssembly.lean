/-
Copyright (c) 2026 DeepSeek proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Lashof (Aarhus 1970), printed p. 309: simultaneous isotopy on disjoint tubes

Lashof, *The immersion approach to triangulation and smoothing*, Aarhus 1970,
printed pages 307--309, constructs a countable family of pairwise disjoint locally flat
escape rays with pairwise disjoint normal tubes and then writes (p. 309):

> Since only a finite number of tubes meet any compact set, the topology of the union of
> the tubes in `M` is that of a disjoint union. Hence we may simultaneously perform the
> isotopy on all the tubes at once.

This file isolates exactly that inference.  The hypotheses are the *conclusions of the
per-tube construction* (a closed tube, a disc inside it, and a push isotopy of the ambient
space which is the identity outside the tube and moves the disc off itself); the conclusion
is the single global isotopy of the original ambient space which omits all discs.  No
isotopy and no locally-flat-ray conclusion is stored as a structure field.

The hypotheses deliberately do **not** include properness of any ray: properness is needed
to *produce* the tubes (Lashof p. 307, step 6, and p. 308, step 7), and it is not used in
this assembly.  Local finiteness of the tube family is used essentially, in
`exists_isOpen_meets_at_most_one`.

## Main results

* `exists_isOpen_meets_at_most_one` : near every point a locally finite pairwise disjoint
  family of closed sets has at most one member.
* `exists_simultaneous_isotopy` : the p. 309 assembly.
-/

noncomputable section
open Set Topology Function Filter Module
open scoped Topology InnerProductSpace

namespace LashofTubeAssembly

variable {M : Type*} [TopologicalSpace M]

/-- **Local finiteness is what makes the tubes disjoint near a point.**
If `T` is a locally finite, pairwise disjoint family of *closed* subsets of `M`, then every
point has an open neighbourhood meeting at most one member of the family.

The closedness is used because `x` may fail to lie in a tube `T i` that still meets every
neighbourhood of `x`; closedness upgrades `x ∉ T i` to a whole neighbourhood on which the
point is absent.  Local finiteness reduces the infinitely many tubes to finitely many, so
that a single neighbourhood can avoid all of them. -/
theorem exists_isOpen_meets_at_most_one
    {ι : Type*} {T : ι → Set M}
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ i j, (U ∩ T i).Nonempty → (U ∩ T j).Nonempty → i = j := by
  classical
  obtain ⟨t, hxt, htfin⟩ := hlf x
  -- the finite set of tubes meeting the raw neighbourhood `t`
  let S : Set ι := {i | (T i ∩ t).Nonempty}
  have hSfin : S.Finite := htfin
  -- discard the (at most one) tube that actually contains `x`
  let Sx : Set ι := S \ {i | x ∈ T i}
  have hSxfin : Sx.Finite := hSfin.subset fun _ hi => hi.1
  -- the union of the discarded tubes is closed and omits `x`
  have hclosedU : IsClosed (⋃ i ∈ Sx, T i) :=
    hSxfin.isClosed_biUnion (f := T) fun i _ => hclosed i
  have hxnot : x ∉ ⋃ i ∈ Sx, T i := by
    rw [mem_iUnion₂]
    rintro ⟨i, hiSx, hxi⟩
    exact hiSx.2 hxi
  refine ⟨interior t ∩ (⋃ i ∈ Sx, T i)ᶜ, ?_, ⟨?_, hxnot⟩, ?_⟩
  · exact isOpen_interior.inter hclosedU.isOpen_compl
  · exact mem_interior_iff_mem_nhds.mpr hxt
  · intro i j hi hj
    -- any tube meeting the neighbourhood meets `t`, and cannot be a discarded one
    have hmem : ∀ k, (interior t ∩ (⋃ i ∈ Sx, T i)ᶜ ∩ T k).Nonempty → x ∈ T k := by
      rintro k ⟨y, ⟨hyt, hyU⟩, hyT⟩
      by_contra hxk
      have hkS : k ∈ S := ⟨y, hyT, interior_subset hyt⟩
      exact hyU (mem_iUnion₂.mpr ⟨k, ⟨hkS, hxk⟩, hyT⟩)
    have hxi : x ∈ T i := hmem i hi
    have hxj : x ∈ T j := hmem j hj
    by_contra hne
    have hboth : x ∈ T i ∩ T j := ⟨hxi, hxj⟩
    rw [disjoint_iff_inter_eq_empty.mp (hdisj i j hne)] at hboth
    exact hboth

/-- **Lashof p. 309: the simultaneous push isotopy.**

Let `T` be a locally finite family of pairwise disjoint closed tubes in the original
ambient space `M`.  For each tube `i` let `F i t : M → M` be a push isotopy which is an
open embedding at every time, is the identity at time `0` and outside `T i`, maps `T i`
into itself, and whose time-one image misses a prescribed disc `D i ⊆ T i` placed in the
tube.

Then the per-tube isotopies can be performed simultaneously: there is one isotopy `Ψ` of
`M`, through open embeddings, starting at the identity, whose time-one image misses the
union of all discs.

This is a *consumption* theorem: it does not produce the tubes or the per-tube pushes.
It uses local finiteness of `T` exactly as the source does, to know that near any point of
`M` only one tube is present, so the patched map is locally one of the given maps. -/
theorem exists_simultaneous_isotopy
    {ι : Type*} (T D : ι → Set M) (F : ι → unitInterval → M → M)
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T)
    (hDsub : ∀ i, D i ⊆ T i)
    (hFcont : ∀ i, Continuous (Function.uncurry (F i)))
    (hFemb : ∀ i t, IsOpenEmbedding (F i t))
    (hFzero : ∀ i, F i 0 = id)
    (hFout : ∀ i t, ∀ x, x ∉ T i → F i t x = x)
    (hFmap : ∀ (i : ι) (t : unitInterval) {x : M}, x ∈ T i → F i t x ∈ T i)
    (hDmiss : ∀ i, Disjoint (range (F i 1)) (D i)) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, D i) := by
  classical
  -- the patched map: inside the unique tube containing the point use its own push,
  -- outside every tube stay put
  let Ψf : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ T i then F (Classical.choose h) p.1 p.2 else p.2
  have hΨpos : ∀ (p : unitInterval × M) (h : ∃ i, p.2 ∈ T i),
      Ψf p = F (Classical.choose h) p.1 p.2 := by
    intro p h
    simp only [Ψf]
    exact dif_pos h
  have hΨneg : ∀ (p : unitInterval × M) (h : ¬ ∃ i, p.2 ∈ T i), Ψf p = p.2 := by
    intro p h
    simp only [Ψf]
    exact dif_neg h
  -- the index selected by `Classical.choose` is the actual tube index
  have hΨval : ∀ (p : unitInterval × M) (i : ι), p.2 ∈ T i → Ψf p = F i p.1 p.2 := by
    intro p i hi
    have h : ∃ j, p.2 ∈ T j := ⟨i, hi⟩
    have hchoose : Classical.choose h = i := by
      by_contra hne
      have h1 : p.2 ∈ T (Classical.choose h) := Classical.choose_spec h
      have hboth : p.2 ∈ T (Classical.choose h) ∩ T i := ⟨h1, hi⟩
      rw [disjoint_iff_inter_eq_empty.mp (hdisj (Classical.choose h) i hne)] at hboth
      exact hboth
    rw [hΨpos p h, hchoose]
  -- local description: near every point the patch is one single given map
  have hlocal : ∀ x : M, ∃ (U : Set M) (g : unitInterval → M → M),
      IsOpen U ∧ x ∈ U ∧ Continuous (Function.uncurry g) ∧
        (∀ t, IsOpenMap (g t)) ∧ ∀ (t : unitInterval) (y : M), y ∈ U → Ψf (t, y) = g t y := by
    intro x
    obtain ⟨U, hUopen, hxU, huniq⟩ := exists_isOpen_meets_at_most_one hclosed hdisj hlf x
    by_cases hex : ∃ i, (U ∩ T i).Nonempty
    · obtain ⟨i, hi⟩ := hex
      refine ⟨U, F i, hUopen, hxU, hFcont i, fun t => (hFemb i t).isOpenMap, ?_⟩
      intro t y hy
      by_cases hyT : y ∈ T i
      · exact hΨval (t, y) i hyT
      · have hnot : ¬ ∃ j, y ∈ T j := by
          rintro ⟨j, hj⟩
          obtain ⟨z, hzU, hzTi⟩ := hi
          exact hyT (huniq j i ⟨y, hy, hj⟩ ⟨z, hzU, hzTi⟩ ▸ hj)
        rw [hΨneg (t, y) hnot]
        exact (hFout i t y hyT).symm
    · refine ⟨U, fun _ => id, hUopen, hxU, ?_, fun _ => IsOpenMap.id, ?_⟩
      · have huncurry : Function.uncurry (fun _ : unitInterval => (id : M → M)) =
            fun p : unitInterval × M => p.2 := by
          funext p
          rfl
        rw [huncurry]
        exact continuous_snd
      · intro t y hy
        have hnot : ¬ ∃ j, y ∈ T j := fun ⟨j, hj⟩ => hex ⟨j, ⟨y, hy, hj⟩⟩
        rw [hΨneg (t, y) hnot]
        rfl
  -- continuity
  have hcont : Continuous Ψf := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨U, g, hUopen, hxU, hgcont, -, hEq⟩ := hlocal x
    have hcongr : Function.uncurry g =ᶠ[𝓝 (t, x)] Ψf := by
      filter_upwards [prod_mem_nhds univ_mem (hUopen.mem_nhds hxU)] with p hp
      simpa only [Function.uncurry, Prod.eta] using (hEq p.1 p.2 hp.2).symm
    exact (hgcont.continuousAt).congr hcongr
  -- injectivity at each time
  have hinj : ∀ t, Injective fun x => Ψf (t, x) := by
    intro t x y hxy
    change Ψf (t, x) = Ψf (t, y) at hxy
    by_cases hx : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := hx
      have hxval : Ψf (t, x) = F i t x := hΨval (t, x) i hi
      have hmemi : F i t x ∈ T i := hFmap i t hi
      by_cases hy : ∃ j, y ∈ T j
      · obtain ⟨j, hj⟩ := hy
        have hyval : Ψf (t, y) = F j t y := hΨval (t, y) j hj
        have hmemj : F j t y ∈ T j := hFmap j t hj
        have hmemTj : F i t x ∈ T j := by
          have h1 : Ψf (t, y) ∈ T j := hyval.symm ▸ hmemj
          have h2 : Ψf (t, x) ∈ T j :=
            Eq.mp (congrArg (fun z => z ∈ T j) hxy.symm) h1
          exact hxval ▸ h2
        have hij : i = j := by
          by_contra hne
          have hboth : F i t x ∈ T i ∩ T j := ⟨hmemi, hmemTj⟩
          rw [disjoint_iff_inter_eq_empty.mp (hdisj i j hne)] at hboth
          exact hboth
        subst hij
        have heq : F i t x = F i t y := hxval.symm.trans (hxy.trans hyval)
        exact (hFemb i t).injective heq
      · have hyval : Ψf (t, y) = y := hΨneg (t, y) hy
        have hxy' : F i t x = y := hxval.symm.trans (hxy.trans hyval)
        exact absurd ⟨i, hxy' ▸ hmemi⟩ hy
    · have hxval : Ψf (t, x) = x := hΨneg (t, x) hx
      by_cases hy : ∃ j, y ∈ T j
      · obtain ⟨j, hj⟩ := hy
        have hyval : Ψf (t, y) = F j t y := hΨval (t, y) j hj
        have hmemj : F j t y ∈ T j := hFmap j t hj
        have hxy' : F j t y = x := hyval.symm.trans (hxy.symm.trans hxval)
        exact absurd ⟨j, hxy' ▸ hmemj⟩ hx
      · have hyval : Ψf (t, y) = y := hΨneg (t, y) hy
        change Ψf (t, x) = Ψf (t, y) at hxy
        rw [hxval, hyval] at hxy
        exact hxy
  -- openness at each time, from the local description
  have hopenmap : ∀ t, IsOpenMap fun x => Ψf (t, x) := by
    intro t V hV
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxV, rfl⟩
    obtain ⟨U, g, hUopen, hxU, -, hgopen, hEq⟩ := hlocal x
    have hxUV : x ∈ U ∩ V := ⟨hxU, hxV⟩
    refine ⟨g t '' (U ∩ V), ?_, hgopen t (U ∩ V) (hUopen.inter hV), ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz.2, by change Ψf (t, z) = g t z; exact hEq t z hz.1⟩
    · have hxval : (fun x => Ψf (t, x)) x = g t x := hEq t x hxU
      rw [hxval]
      exact mem_image_of_mem (g t) hxUV
  -- packaging
  have hisoe : ∀ t, IsOpenEmbedding fun x => Ψf (t, x) := by
    intro t
    exact IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.comp (continuous_const.prodMk continuous_id)) (hinj t) (hopenmap t)
  have hzero : ∀ x, Ψf (0, x) = x := by
    intro x
    by_cases h : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := h
      rw [hΨval (0, x) i hi]
      exact congrFun (hFzero i) x
    · exact hΨneg (0, x) h
  -- the discs are missed simultaneously
  have hmiss : Disjoint (range fun x => Ψf (1, x)) (⋃ i, D i) := by
    rw [disjoint_left]
    rintro y ⟨x, rfl⟩ hy
    obtain ⟨i, hyDi⟩ := mem_iUnion.mp hy
    have hyTi : Ψf (1, x) ∈ T i := hDsub i hyDi
    by_cases hx : ∃ j, x ∈ T j
    · obtain ⟨j, hj⟩ := hx
      have hxval : Ψf (1, x) = F j 1 x := hΨval (1, x) j hj
      have hmemj : F j 1 x ∈ T j := hFmap j 1 hj
      have hmemTi : F j 1 x ∈ T i := hxval ▸ hyTi
      have hji : j = i := by
        by_contra hne
        have hboth : F j 1 x ∈ T j ∩ T i := ⟨hmemj, hmemTi⟩
        rw [disjoint_iff_inter_eq_empty.mp (hdisj j i hne)] at hboth
        exact hboth
      have hDi' : F j 1 x ∈ D i := hxval ▸ hyDi
      have hDj : F j 1 x ∈ D j := by simpa only [hji.symm] using hDi'
      exact (disjoint_left.mp (hDmiss j)) (mem_range_self x) hDj
    · have hxval : Ψf (1, x) = x := hΨneg (1, x) hx
      exact hx ⟨i, hxval ▸ hyTi⟩
  exact ⟨⟨Ψf, hcont⟩, hzero, hisoe, hmiss⟩

end LashofTubeAssembly


/-! ## The p. 309 model push: compressing the axial coordinate

The tube is `H^m = [0,∞) × ℝ^{m-1}`.  The per-tube isotopy of Lashof p. 309 is the
one-dimensional compression which is the identity on a collar of the boundary
`{s ≤ ε}` and at time `1` maps the whole tube into the smaller half-space
`{s < 2ε}`.  The prescribed disc lives at axial coordinate `1`, hence is omitted once
`2ε < 3/4`.  The image is a smaller half-space (a proper subset homeomorphic to `H^m`),
not a compactly supported perturbation: a compactly supported self-embedding of a
connected noncompact manifold is surjective. -/

namespace LashofTubeAssembly

section ModelPush

/-- The prescribed disc in the model half-space, centred at axial coordinate `1`. -/
def modelDisc (k : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) :=
  {p | (p.1 - 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}

/-- Compression profile.  For `s ≤ ε` it is the identity; for `s > ε` it is the Möbius
profile `(1-t)s + 2tε - tε²/s`, strictly increasing in `s` for `t ∈ [0,1]` and bounded
above by `2ε` at `t = 1`. -/
noncomputable def pushφ (ε t s : ℝ) : ℝ :=
  if s ≤ ε then s else ((1 - t) * s ^ 2 + 2 * t * ε * s - t * ε ^ 2) / s

lemma pushφ_of_le {ε t s : ℝ} (hs : s ≤ ε) : pushφ ε t s = s := by
  simp only [pushφ, if_pos hs]

lemma pushφ_of_gt {ε t s : ℝ} (hs : ε < s) (hs0 : s ≠ 0) :
    pushφ ε t s = (1 - t) * s + 2 * t * ε - t * ε ^ 2 / s := by
  have hnot : ¬ s ≤ ε := not_le.mpr hs
  simp only [pushφ, if_neg hnot]
  field_simp

lemma pushφ_zero {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : pushφ ε 0 s = s := by
  by_cases hs : s ≤ ε
  · rw [pushφ_of_le hs]
  · have hgt : ε < s := not_le.mp hs
    have hs0 : s ≠ 0 := ne_of_gt (lt_of_le_of_lt hε hgt)
    rw [pushφ_of_gt hgt hs0]
    ring

lemma pushφ_strictMono {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (pushφ ε t) := by
  intro a b hab
  have ht : 0 ≤ 1 - t := by linarith
  rcases le_or_gt b ε with hb | hb
  · rw [pushφ_of_le (le_of_lt (hab.trans_le hb)), pushφ_of_le hb]
    exact hab
  · have hbpos : 0 < b := hε.trans hb
    rcases le_or_gt a ε with ha | ha
    · rw [pushφ_of_le ha, pushφ_of_gt hb hbpos.ne']
      have hdiff : 0 < (1 - t) * b + 2 * t * ε - t * ε ^ 2 / b - ε := by
        have hidentity : (1 - t) * b + 2 * t * ε - t * ε ^ 2 / b - ε
            = (b - ε) * ((1 - t) + t * ε / b) := by
          field_simp
          ring
        rw [hidentity]
        have h1 : 0 ≤ (1 - t) + t * ε / b := by
          have h2 : 0 ≤ t * ε / b := by positivity
          linarith
        have hne : (1 - t) + t * ε / b ≠ 0 := by
          intro hzero
          have h2 : 0 ≤ t * ε / b := by positivity
          have h3 : 1 - t = 0 := by linarith
          have ht1 : t = 1 := by linarith
          have h4 : 0 < t * ε / b := by
            rw [ht1]
            positivity
          linarith
        exact mul_pos (sub_pos.mpr hb) (lt_of_le_of_ne h1 (Ne.symm hne))
      linarith
    · have hapos : 0 < a := hε.trans ha
      rw [pushφ_of_gt ha hapos.ne', pushφ_of_gt hb hbpos.ne']
      have hdiff : 0 < ((1 - t) * b + 2 * t * ε - t * ε ^ 2 / b)
          - ((1 - t) * a + 2 * t * ε - t * ε ^ 2 / a) := by
        have hidentity : ((1 - t) * b + 2 * t * ε - t * ε ^ 2 / b)
            - ((1 - t) * a + 2 * t * ε - t * ε ^ 2 / a)
            = (b - a) * ((1 - t) + t * ε ^ 2 / (a * b)) := by
          field_simp
          ring
        rw [hidentity]
        have h2 : 0 < (1 - t) + t * ε ^ 2 / (a * b) := by
          rcases eq_or_lt_of_le ht0 with rfl | htpos
          · norm_num
          · have hpos : 0 < t * ε ^ 2 / (a * b) := by positivity
            linarith
        exact mul_pos (sub_pos.mpr hab) h2
      linarith

lemma pushφ_nonneg {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pushφ ε t s := by
  rcases le_or_gt s ε with hse | hse
  · rw [pushφ_of_le hse]
    exact hs
  · have hspos : 0 < s := hε.trans hse
    rw [pushφ_of_gt hse hspos.ne']
    have hεs : ε ≤ s := le_of_lt hse
    have h2 : t * ε ^ 2 / s ≤ t * ε := by
      rw [div_le_iff₀ hspos]
      have hfac : 0 ≤ t * ε * (s - ε) :=
        mul_nonneg (mul_nonneg ht0 hε.le) (sub_nonneg.mpr hεs)
      nlinarith
    have h1 : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) hs
    nlinarith

lemma pushφ_pos {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {s : ℝ} (hs : 0 < s) : 0 < pushφ ε t s := by
  rcases le_or_gt s ε with hse | hse
  · rw [pushφ_of_le hse]
    exact hs
  · have hspos : 0 < s := hε.trans hse
    rw [pushφ_of_gt hse hspos.ne']
    by_cases ht : t = 0
    · subst ht
      simpa using hs
    · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) hs.le
      have h2 : t * ε ^ 2 / s < t * ε := by
        rw [div_lt_iff₀ hspos]
        have hfac : 0 < t * ε * (s - ε) :=
          mul_pos (mul_pos htpos hε) (sub_pos.mpr hse)
        nlinarith
      have htε : 0 < t * ε := mul_pos htpos hε
      nlinarith

lemma pushφ_one_lt {ε : ℝ} (hε : 0 < ε) (s : ℝ) : pushφ ε 1 s < 2 * ε := by
  rcases le_or_gt s ε with hse | hse
  · rw [pushφ_of_le hse]
    linarith
  · have hspos : 0 < s := hε.trans hse
    have hrewrite : pushφ ε 1 s = 2 * ε - ε ^ 2 / s := by
      rw [pushφ_of_gt hse hspos.ne']
      ring
    rw [hrewrite]
    have hpos : 0 < ε ^ 2 / s := by positivity
    linarith

lemma continuous_pushφ {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => pushφ ε p.1 p.2) := by
  have hnum : Continuous (fun p : ℝ × ℝ =>
      (1 - p.1) * p.2 ^ 2 + 2 * p.1 * ε * p.2 - p.1 * ε ^ 2) := by fun_prop
  have hdiv : ContinuousOn (fun p : ℝ × ℝ =>
      ((1 - p.1) * p.2 ^ 2 + 2 * p.1 * ε * p.2 - p.1 * ε ^ 2) / p.2) {p | ε ≤ p.2} :=
    hnum.continuousOn.div continuous_snd.continuousOn
      (fun p hp => ne_of_gt (hε.trans_le hp))
  have h : Continuous (fun p : ℝ × ℝ =>
      if p.2 ≤ ε then p.2 else
        ((1 - p.1) * p.2 ^ 2 + 2 * p.1 * ε * p.2 - p.1 * ε ^ 2) / p.2) := by
    refine continuous_if_le (f := fun p : ℝ × ℝ => p.2) (g := fun _ => ε)
      continuous_snd continuous_const continuous_snd.continuousOn hdiv ?_
    intro p hp
    rw [hp]
    field_simp
    ring
  simpa only [pushφ] using h

/-- A continuous strictly monotone real function is an open map. -/
lemma isOpenMap_of_strictMono {f : ℝ → ℝ} (hmono : StrictMono f) (hcont : Continuous f) :
    IsOpenMap f := by
  intro V hV
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x, hxV, rfl⟩
  obtain ⟨l, u, hmem, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset).mp (hV.mem_nhds hxV)
  obtain ⟨hlx, hxu⟩ := hmem
  have hmonoOn : StrictMonoOn f (Set.Icc l u) := fun _ _ _ _ h => hmono h
  have himg : f '' Set.Ioo l u = Set.Ioo (f l) (f u) :=
    hcont.continuousOn.image_Ioo_of_strictMonoOn (le_of_lt (hlx.trans hxu)) hmonoOn
  refine ⟨Set.Ioo (f l) (f u), ?_, isOpen_Ioo, ?_⟩
  · rw [← himg]
    exact image_mono hsub
  · rw [← himg]
    exact mem_image_of_mem f ⟨hlx, hxu⟩

lemma isOpenEmbedding_pushφ {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOpenEmbedding (pushφ ε t) := by
  have hcont : Continuous (pushφ ε t) := by
    have h := continuous_pushφ hε
    exact h.comp (continuous_const.prodMk continuous_id)
  have hmono := pushφ_strictMono hε ht0 ht1
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hmono.injective
    (isOpenMap_of_strictMono hmono hcont)

lemma modelDisc_first_ge {k : ℕ} {q : ℝ × EuclideanSpace ℝ (Fin k)} (hq : q ∈ modelDisc k) :
    (7 / 8 : ℝ) ≤ q.1 := by
  have h : (q.1 - 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    have h' := hq
    simp only [modelDisc, mem_setOf_eq] at h'
    nlinarith [sq_nonneg ‖q.2‖]
  nlinarith [sq_nonneg (q.1 - 1 + 1 / 8), h]

/-- **Lashof p. 309, the model push.**  An isotopy of `ℝ × ℝ^k`, through open embeddings,
fixed on the collar `{p | p.1 ≤ 1/4}`, whose time-one image misses the model disc. -/
theorem exists_halfspace_push (k : ℕ) :
    ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)),
      Continuous (Function.uncurry Φ) ∧ Φ 0 = id ∧
      (∀ t, IsOpenEmbedding (Φ t)) ∧
      (∀ t p, p.1 ≤ 1 / 4 → Φ t p = p) ∧
      Disjoint (range (Φ 1)) (modelDisc k) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun t p => (pushφ (1 / 4) (t : ℝ) p.1, p.2), ?_, ?_, ?_, ?_, ?_⟩
  · -- joint continuity
    apply Continuous.prodMk
    · have h0 : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      have h1 : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          p.2.1) := continuous_fst.comp continuous_snd
      have hpair : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          ((p.1 : ℝ), p.2.1)) := h0.prodMk h1
      exact (continuous_pushφ hε).comp hpair
    · exact continuous_snd.comp continuous_snd
  · -- time zero is the identity
    funext p
    change (pushφ (1 / 4) (0 : ℝ) p.1, p.2) = p
    rw [pushφ_zero hε.le]
  · -- each time is an open embedding
    intro t
    exact IsOpenEmbedding.prodMap
      (isOpenEmbedding_pushφ hε t.2.1 t.2.2) IsOpenEmbedding.id
  · -- fixed on the collar
    intro t p hp
    change (pushφ (1 / 4) (t : ℝ) p.1, p.2) = p
    rw [pushφ_of_le hp]
  · -- the time-one image misses the disc
    rw [Set.disjoint_left]
    intro q hqmem hqdisc
    obtain ⟨p, rfl⟩ := hqmem
    have h1 : pushφ (1 / 4) (1 : ℝ) p.1 < 2 * (1 / 4) := pushφ_one_lt hε p.1
    have h2 : (7 / 8 : ℝ) ≤ pushφ (1 / 4) (1 : ℝ) p.1 := by
      have h := modelDisc_first_ge hqdisc
      simpa using h
    norm_num at h1 h2
    linarith

/-- The concrete axial compression with the exact hypotheses used by the conjugation:
joint continuity, time-zero identity, slice open embeddings, the `< 1/4` fixed collar,
preservation of the half-space, strict preservation of its interior, and time-one omission
of the genuine disc. -/
theorem exists_halfspace_push_strict (k : ℕ) :
    ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)),
      Continuous (Function.uncurry Φ) ∧ Φ 0 = id ∧
      (∀ t, IsOpenEmbedding (Φ t)) ∧
      (∀ t p, p.1 < 1 / 4 → Φ t p = p) ∧
      (∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1) ∧
      (∀ t p, 0 < p.1 → 0 < (Φ t p).1) ∧
      Disjoint (range (Φ 1)) (modelDisc k) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun t p => (pushφ (1 / 4) (t : ℝ) p.1, p.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Continuous.prodMk
    · have h0 : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
      have h1 : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          p.2.1) := continuous_fst.comp continuous_snd
      have hpair : Continuous (fun p : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
          ((p.1 : ℝ), p.2.1)) := h0.prodMk h1
      exact (continuous_pushφ hε).comp hpair
    · exact continuous_snd.comp continuous_snd
  · funext p
    change (pushφ (1 / 4) (0 : ℝ) p.1, p.2) = p
    rw [pushφ_zero hε.le]
  · intro t
    exact IsOpenEmbedding.prodMap
      (isOpenEmbedding_pushφ hε t.2.1 t.2.2) IsOpenEmbedding.id
  · intro t p hp
    change (pushφ (1 / 4) (t : ℝ) p.1, p.2) = p
    rw [pushφ_of_le hp.le]
  · intro t p hp
    exact pushφ_nonneg hε t.2.1 t.2.2 hp
  · intro t p hp
    exact pushφ_pos hε t.2.1 t.2.2 hp
  · rw [Set.disjoint_left]
    intro q hqmem hqdisc
    obtain ⟨p, rfl⟩ := hqmem
    have h1 : pushφ (1 / 4) (1 : ℝ) p.1 < 2 * (1 / 4) := pushφ_one_lt hε p.1
    have h2 : (7 / 8 : ℝ) ≤ pushφ (1 / 4) (1 : ℝ) p.1 := by
      have h := modelDisc_first_ge hqdisc
      simpa using h
    norm_num at h1 h2
    linarith

end ModelPush

/-- **Compiled non-vacuous Euclidean instance of the p. 309 consumer.**
In `ℝ × ℝ^k` (a genuine `(k+1)`-manifold), with one tube equal to the whole space and the
genuine closed disc `modelDisc k`, the model push and the assembly produce an isotopy through
open embeddings whose time-one image misses the disc.  This is a real omission, not an empty
index or empty disc; the single-tube choice does not exercise the local-finiteness patching,
which is the subject of `exists_simultaneous_isotopy`. -/
theorem euclidean_omission_instance (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (modelDisc k) := by
  obtain ⟨Φ, hcont, hzero, hemb, _hfix, hmiss⟩ := exists_halfspace_push k
  have hinst := exists_simultaneous_isotopy
    (fun _ : Unit => (univ : Set (ℝ × EuclideanSpace ℝ (Fin k))))
    (fun _ : Unit => modelDisc k)
    (fun _ : Unit => Φ)
    (fun _ => isClosed_univ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (locallyFinite_of_finite _)
    (fun _ => subset_univ _)
    (fun _ => hcont)
    (fun _ t => hemb t)
    (fun _ => hzero)
    (fun _ _ x hx => absurd (mem_univ x) hx)
    (fun _ _ _ _ => mem_univ _)
    (fun _ => hmiss)
  simpa using hinst

/-! ## A two-tube Euclidean instance

Two disjoint closed half-space tubes in `ℝ × ℝ^k`, one pointing left and one pointing
right, each with its own compression push and its own prescribed disc.  This exercises
`exists_isOpen_meets_at_most_one` and the simultaneous patching with two nontrivial
per-tube isotopies. -/

section TwoTube

/-- Compression of the left tube `{s ≤ 0}`, pushing towards `-∞`. -/
noncomputable def pushLeft (ε t s : ℝ) : ℝ :=
  if s ≤ 0 then -pushφ ε t (-s) else s

/-- Compression of the right tube `{1 ≤ s}`, pushing towards `+∞`. -/
noncomputable def pushRight (ε t s : ℝ) : ℝ :=
  if 1 ≤ s then 1 + pushφ ε t (s - 1) else s

lemma pushLeft_zero {ε t : ℝ} (hε : 0 ≤ ε) : pushLeft ε t 0 = 0 := by
  simp only [pushLeft, if_pos le_rfl, neg_zero]
  rw [pushφ_of_le hε, neg_zero]

lemma pushLeft_of_pos {ε t s : ℝ} (hs : 0 < s) : pushLeft ε t s = s := by
  simp only [pushLeft, if_neg (not_le.mpr hs)]

lemma pushLeft_of_neg {ε t s : ℝ} (hs : s < 0) :
    pushLeft ε t s = -pushφ ε t (-s) := by
  simp only [pushLeft, if_pos (le_of_lt hs)]

lemma pushRight_one {ε t : ℝ} (hε : 0 ≤ ε) : pushRight ε t 1 = 1 := by
  simp only [pushRight, if_pos le_rfl, sub_self]
  rw [pushφ_of_le hε]
  ring

lemma pushRight_of_lt_one {ε t s : ℝ} (hs : s < 1) : pushRight ε t s = s := by
  simp only [pushRight, if_neg (not_le.mpr hs)]

lemma pushRight_of_gt_one {ε t s : ℝ} (hs : 1 < s) :
    pushRight ε t s = 1 + pushφ ε t (s - 1) := by
  simp only [pushRight, if_pos (le_of_lt hs)]

lemma continuous_pushLeft {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => pushLeft ε p.1 p.2) := by
  have hbranch : Continuous (fun p : ℝ × ℝ => -pushφ ε p.1 (-p.2)) := by
    have h : Continuous (fun p : ℝ × ℝ => pushφ ε p.1 (-p.2)) :=
      (continuous_pushφ hε).comp (continuous_fst.prodMk continuous_snd.neg)
    exact h.neg
  have h : Continuous (fun p : ℝ × ℝ =>
      if p.2 ≤ 0 then -pushφ ε p.1 (-p.2) else p.2) := by
    refine continuous_if_le (f := fun p : ℝ × ℝ => p.2) (g := fun _ => (0 : ℝ))
      continuous_snd continuous_const ?_ continuous_snd.continuousOn ?_
    · exact hbranch.continuousOn
    · intro p hp
      rw [hp, neg_zero, pushφ_of_le hε.le, neg_zero]
  simpa only [pushLeft] using h

lemma continuous_pushRight {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun p : ℝ × ℝ => pushRight ε p.1 p.2) := by
  have hbranch : Continuous (fun p : ℝ × ℝ => 1 + pushφ ε p.1 (p.2 - 1)) := by
    have h : Continuous (fun p : ℝ × ℝ => pushφ ε p.1 (p.2 - 1)) :=
      (continuous_pushφ hε).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))
    exact continuous_const.add h
  have h : Continuous (fun p : ℝ × ℝ =>
      if 1 ≤ p.2 then 1 + pushφ ε p.1 (p.2 - 1) else p.2) := by
    refine continuous_if_le (f := fun _ : ℝ × ℝ => (1 : ℝ)) (g := fun p : ℝ × ℝ => p.2)
      continuous_const continuous_snd hbranch.continuousOn continuous_snd.continuousOn ?_
    intro p hp
    rw [hp]
    simp [pushφ_of_le hε.le]
  simpa only [pushRight] using h

lemma pushLeft_strictMono {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (pushLeft ε t) := by
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · rcases lt_or_eq_of_le hb with hb' | rfl
    · have ha : a < 0 := hab.trans hb'
      rw [pushLeft_of_neg ha, pushLeft_of_neg hb']
      have hmono : pushφ ε t (-b) < pushφ ε t (-a) :=
        pushφ_strictMono hε ht0 ht1 (by linarith)
      linarith
    · have ha : a < 0 := hab
      rw [pushLeft_of_neg ha, pushLeft_zero hε.le]
      have h0 : pushφ ε t 0 = 0 := pushφ_of_le hε.le
      have hmono : pushφ ε t 0 < pushφ ε t (-a) :=
        pushφ_strictMono hε ht0 ht1 (by linarith)
      rw [h0] at hmono
      linarith
  · rcases le_or_gt a 0 with ha | ha
    · rcases lt_or_eq_of_le ha with ha' | rfl
      · rw [pushLeft_of_neg ha', pushLeft_of_pos hb]
        have hnonneg : 0 ≤ pushφ ε t (-a) :=
          pushφ_nonneg hε ht0 ht1 (by linarith)
        have hle : -pushφ ε t (-a) ≤ 0 := by linarith
        exact lt_of_le_of_lt hle hb
      · rw [pushLeft_zero hε.le, pushLeft_of_pos hb]
        exact hb
    · rw [pushLeft_of_pos ha, pushLeft_of_pos hb]
      exact hab

lemma pushRight_strictMono {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono (pushRight ε t) := by
  intro a b hab
  rcases le_or_gt b 1 with hb | hb
  · rcases lt_or_eq_of_le hb with hb' | rfl
    · have ha : a < 1 := hab.trans hb'
      rw [pushRight_of_lt_one ha, pushRight_of_lt_one hb']
      exact hab
    · have ha : a < 1 := hab
      rw [pushRight_of_lt_one ha, pushRight_one hε.le]
      exact ha
  · rcases le_or_gt a 1 with ha | ha
    · rcases lt_or_eq_of_le ha with ha' | rfl
      · rw [pushRight_of_lt_one ha', pushRight_of_gt_one hb]
        have hnonneg : 0 ≤ pushφ ε t (b - 1) :=
          pushφ_nonneg hε ht0 ht1 (by linarith)
        linarith
      · rw [pushRight_one hε.le, pushRight_of_gt_one hb]
        have hmono := pushφ_strictMono hε ht0 ht1 (show (0:ℝ) < b - 1 by linarith)
        have h0 : pushφ ε t 0 = 0 := pushφ_of_le hε.le
        have hpos : 0 < pushφ ε t (b - 1) := by
          simpa [h0] using hmono
        linarith
    · rw [pushRight_of_gt_one ha, pushRight_of_gt_one hb]
      have := pushφ_strictMono hε ht0 ht1 (show a - 1 < b - 1 by linarith)
      linarith

lemma isOpenEmbedding_pushLeft {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOpenEmbedding (pushLeft ε t) := by
  have hcont : Continuous (pushLeft ε t) := by
    have h := continuous_pushLeft hε
    exact h.comp (continuous_const.prodMk continuous_id)
  have hmono := pushLeft_strictMono hε ht0 ht1
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hmono.injective
    (isOpenMap_of_strictMono hmono hcont)

lemma isOpenEmbedding_pushRight {ε t : ℝ} (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsOpenEmbedding (pushRight ε t) := by
  have hcont : Continuous (pushRight ε t) := by
    have h := continuous_pushRight hε
    exact h.comp (continuous_const.prodMk continuous_id)
  have hmono := pushRight_strictMono hε ht0 ht1
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hmono.injective
    (isOpenMap_of_strictMono hmono hcont)

lemma pushLeft_zero_time {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : pushLeft ε 0 s = s := by
  rcases le_or_gt s 0 with hs | hs
  · rcases lt_or_eq_of_le hs with hs' | rfl
    · rw [pushLeft_of_neg hs', pushφ_zero hε, neg_neg]
    · rw [pushLeft_zero hε]
  · exact pushLeft_of_pos hs

lemma pushRight_zero_time {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) : pushRight ε 0 s = s := by
  rcases le_or_gt s 1 with hs | hs
  · rcases lt_or_eq_of_le hs with hs' | rfl
    · rw [pushRight_of_lt_one hs']
    · rw [pushRight_one hε]
  · rw [pushRight_of_gt_one hs, pushφ_zero hε]
    ring

lemma pushLeft_fixed {ε : ℝ} (hε : 0 < ε) (t : ℝ) {s : ℝ} (hs : -ε ≤ s) :
    pushLeft ε t s = s := by
  rcases le_or_gt s 0 with h | h
  · rcases lt_or_eq_of_le h with h' | rfl
    · rw [pushLeft_of_neg h', pushφ_of_le (by linarith)]
      ring
    · rw [pushLeft_zero hε.le]
  · exact pushLeft_of_pos h

lemma pushRight_fixed {ε : ℝ} (hε : 0 < ε) (t : ℝ) {s : ℝ} (hs : s ≤ 1 + ε) :
    pushRight ε t s = s := by
  rcases le_or_gt s 1 with h | h
  · rcases lt_or_eq_of_le h with h' | rfl
    · rw [pushRight_of_lt_one h']
    · rw [pushRight_one hε.le]
  · rw [pushRight_of_gt_one h, pushφ_of_le (by linarith)]
    ring

lemma pushLeft_map {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {s : ℝ} (hs : s ≤ 0) : pushLeft ε t s ≤ 0 := by
  rcases lt_or_eq_of_le hs with h' | rfl
  · rw [pushLeft_of_neg h']
    exact neg_nonpos.mpr (pushφ_nonneg hε ht0 ht1 (by linarith))
  · rw [pushLeft_zero hε.le]

lemma pushRight_map {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {s : ℝ} (hs : 1 ≤ s) : 1 ≤ pushRight ε t s := by
  rcases lt_or_eq_of_le hs with h' | rfl
  · rw [pushRight_of_gt_one h']
    have := pushφ_nonneg hε ht0 ht1 (show (0:ℝ) ≤ s - 1 by linarith)
    linarith
  · rw [pushRight_one hε.le]

lemma pushLeft_one_gt {ε : ℝ} (hε : 0 < ε) (s : ℝ) : -2 * ε < pushLeft ε 1 s := by
  rcases le_or_gt s 0 with hs | hs
  · rcases lt_or_eq_of_le hs with hs' | rfl
    · rw [pushLeft_of_neg hs']
      have := pushφ_one_lt (ε := ε) hε (-s)
      linarith
    · rw [pushLeft_zero hε.le]
      linarith
  · rw [pushLeft_of_pos hs]
    linarith

lemma pushRight_one_lt {ε : ℝ} (hε : 0 < ε) (s : ℝ) : pushRight ε 1 s < 1 + 2 * ε := by
  rcases le_or_gt s 1 with hs | hs
  · rcases lt_or_eq_of_le hs with hs' | rfl
    · rw [pushRight_of_lt_one hs']
      linarith
    · rw [pushRight_one hε.le]
      linarith
  · rw [pushRight_of_gt_one hs]
    have := pushφ_one_lt (ε := ε) hε (s - 1)
    linarith

end TwoTube

/-! ## Two-tube assembly

Top-level pattern-matching data for the two-tube instance, so that the `Bool` cases reduce
definitionally (a `let`-bound `Bool.rec` does not). -/

def Ttwo (k : ℕ) : Bool → Set (ℝ × EuclideanSpace ℝ (Fin k))
  | false => {p | 1 ≤ p.1}
  | true => {p | p.1 ≤ 0}

def Dtwo (k : ℕ) : Bool → Set (ℝ × EuclideanSpace ℝ (Fin k))
  | false => {p | (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}
  | true => {p | (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}

noncomputable def Ftwo (k : ℕ) :
    Bool → unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
      (ℝ × EuclideanSpace ℝ (Fin k))
  | false => fun (t : unitInterval) (p : ℝ × EuclideanSpace ℝ (Fin k)) =>
      (pushRight (1 / 4) (t : ℝ) p.1, p.2)
  | true => fun (t : unitInterval) (p : ℝ × EuclideanSpace ℝ (Fin k)) =>
      (pushLeft (1 / 4) (t : ℝ) p.1, p.2)

@[simp] lemma Ttwo_false (k : ℕ) : Ttwo k false = {p | 1 ≤ p.1} := rfl
@[simp] lemma Ttwo_true (k : ℕ) : Ttwo k true = {p | p.1 ≤ 0} := rfl
@[simp] lemma Dtwo_false (k : ℕ) :
    Dtwo k false = {p | (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := rfl
@[simp] lemma Dtwo_true (k : ℕ) :
    Dtwo k true = {p | (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := rfl
lemma Ftwo_false (k : ℕ) :
    Ftwo k false = fun (t : unitInterval) (p : ℝ × EuclideanSpace ℝ (Fin k)) =>
      (pushRight (1 / 4) (t : ℝ) p.1, p.2) := rfl
lemma Ftwo_true (k : ℕ) :
    Ftwo k true = fun (t : unitInterval) (p : ℝ × EuclideanSpace ℝ (Fin k)) =>
      (pushLeft (1 / 4) (t : ℝ) p.1, p.2) := rfl

theorem exists_two_tube_euclidean_omission (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        ({p : ℝ × EuclideanSpace ℝ (Fin k) |
            (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} ∪
         {p : ℝ × EuclideanSpace ℝ (Fin k) |
            (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}) := by
  have hε : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨Ψ, h0, hemb, hmiss⟩ := exists_simultaneous_isotopy (Ttwo k) (Dtwo k) (Ftwo k)
    (by
      intro b
      cases b
      · rw [Ttwo_false]; exact isClosed_Ici.preimage continuous_fst
      · rw [Ttwo_true]; exact isClosed_Iic.preimage continuous_fst)
    (by
      intro b1 b2 hne
      cases b1 <;> cases b2
      · exact absurd rfl hne
      · rw [Ttwo_false, Ttwo_true, Set.disjoint_left]
        intro p hp1 hp2
        simp only [Set.mem_setOf_eq] at hp1 hp2
        linarith
      · rw [Ttwo_true, Ttwo_false, Set.disjoint_left]
        intro p hp1 hp2
        simp only [Set.mem_setOf_eq] at hp1 hp2
        linarith
      · exact absurd rfl hne)
    (locallyFinite_of_finite _)
    (by
      intro b
      cases b
      · rw [Dtwo_false, Ttwo_false]
        intro p hp
        simp only [Set.mem_setOf_eq] at hp ⊢
        nlinarith [sq_nonneg ‖p.2‖]
      · rw [Dtwo_true, Ttwo_true]
        intro p hp
        simp only [Set.mem_setOf_eq] at hp ⊢
        nlinarith [sq_nonneg ‖p.2‖])
    (by
      intro b
      cases b
      · rw [Ftwo_false]
        change Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
            (pushRight (1 / 4) (q.1 : ℝ) q.2.1, q.2.2))
        apply Continuous.prodMk
        · have h0 : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
              (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
          have h1 : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
              q.2.1) := continuous_fst.comp continuous_snd
          exact (continuous_pushRight hε).comp (h0.prodMk h1)
        · exact continuous_snd.comp continuous_snd
      · rw [Ftwo_true]
        change Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
            (pushLeft (1 / 4) (q.1 : ℝ) q.2.1, q.2.2))
        apply Continuous.prodMk
        · have h0 : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
              (q.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
          have h1 : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
              q.2.1) := continuous_fst.comp continuous_snd
          exact (continuous_pushLeft hε).comp (h0.prodMk h1)
        · exact continuous_snd.comp continuous_snd)
    (by
      intro b t
      cases b
      · rw [Ftwo_false]
        exact IsOpenEmbedding.prodMap
          (isOpenEmbedding_pushRight hε t.property.left t.property.right) IsOpenEmbedding.id
      · rw [Ftwo_true]
        exact IsOpenEmbedding.prodMap
          (isOpenEmbedding_pushLeft hε t.property.left t.property.right) IsOpenEmbedding.id)
    (by
      intro b
      cases b
      · rw [Ftwo_false]
        funext p
        change (pushRight (1 / 4) (0 : ℝ) p.1, p.2) = p
        rw [pushRight_zero_time hε.le]
      · rw [Ftwo_true]
        funext p
        change (pushLeft (1 / 4) (0 : ℝ) p.1, p.2) = p
        rw [pushLeft_zero_time hε.le])
    (by
      intro b t p hp
      cases b
      · rw [Ttwo_false] at hp
        rw [Ftwo_false]
        simp only [Set.mem_setOf_eq] at hp
        change (pushRight (1 / 4) (t : ℝ) p.1, p.2) = p
        rw [pushRight_of_lt_one (by linarith)]
      · rw [Ttwo_true] at hp
        rw [Ftwo_true]
        simp only [Set.mem_setOf_eq] at hp
        change (pushLeft (1 / 4) (t : ℝ) p.1, p.2) = p
        rw [pushLeft_of_pos (by linarith)])
    (by
      intro b t p hp
      cases b
      · rw [Ttwo_false] at hp
        rw [Ftwo_false]
        simp only [Set.mem_setOf_eq] at hp
        change 1 ≤ pushRight (1 / 4) (t : ℝ) p.1
        exact pushRight_map hε t.property.left t.property.right hp
      · rw [Ttwo_true] at hp
        rw [Ftwo_true]
        simp only [Set.mem_setOf_eq] at hp
        change pushLeft (1 / 4) (t : ℝ) p.1 ≤ 0
        exact pushLeft_map hε t.property.left t.property.right hp)
    (by
      intro b
      cases b
      · rw [Ftwo_false, Dtwo_false, Set.disjoint_left]
        rintro q ⟨p, rfl⟩ hq
        simp only [Set.mem_setOf_eq] at hq
        have h1 : pushRight (1 / 4) 1 p.1 < 1 + 2 * (1 / 4 : ℝ) := pushRight_one_lt hε p.1
        norm_num at h1
        have h2 : (1 / 4 : ℝ) < (pushRight (1 / 4) 1 p.1 - 2) ^ 2 := by
          have hlt : pushRight (1 / 4) 1 p.1 - 2 < -(1 / 2) := by linarith
          nlinarith [sq_nonneg (pushRight (1 / 4) 1 p.1 - 2 + 1 / 2)]
        have hq' : (pushRight (1 / 4) (1 : ℝ) p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          simpa using hq
        nlinarith [h2, hq', sq_nonneg ‖p.2‖]
      · rw [Ftwo_true, Dtwo_true, Set.disjoint_left]
        rintro q ⟨p, rfl⟩ hq
        simp only [Set.mem_setOf_eq] at hq
        have h1 : -2 * (1 / 4 : ℝ) < pushLeft (1 / 4) 1 p.1 := pushLeft_one_gt hε p.1
        norm_num at h1
        have h2 : (1 / 4 : ℝ) < (pushLeft (1 / 4) 1 p.1 + 1) ^ 2 := by
          have hlt : (1 / 2 : ℝ) < pushLeft (1 / 4) 1 p.1 + 1 := by linarith
          nlinarith [sq_nonneg (pushLeft (1 / 4) 1 p.1 + 1 - 1 / 2)]
        have hq' : (pushLeft (1 / 4) (1 : ℝ) p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          simpa using hq
        nlinarith [h2, hq', sq_nonneg ‖p.2‖])
  have hunion : (⋃ b : Bool, Dtwo k b) = Dtwo k true ∪ Dtwo k false := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨b, hb⟩
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (h | h)
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
  rw [hunion, Dtwo_true, Dtwo_false] at hmiss
  exact ⟨Ψ, h0, hemb, hmiss⟩

/-! ## Pasting a tube push to the identity

The topological core of the conjugation (TARGET §2.3): a continuous map on a closed tube
which fixes the tube's frontier pointwise can be pasted to the identity outside the tube. -/

section Pasting

/-- If `g` is continuous on a closed set `T` and fixes `frontier T` pointwise, then the map
which equals `g` on `T` and the identity outside `T` is continuous. -/
theorem continuous_of_closed_pasting
    {X : Type*} [TopologicalSpace X]
    {T : Set X} (hT : IsClosed T)
    (g : T → X) (hg : Continuous g)
    (hfix : ∀ x : T, (x : X) ∈ frontier T → g x = (x : X))
    (f : X → X)
    (hfT : ∀ (x : X) (hx : x ∈ T), f x = g ⟨x, hx⟩)
    (hfout : ∀ x : X, x ∉ T → f x = x) :
    Continuous f := by
  rw [← continuousOn_univ]
  have h1 : ContinuousOn f T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hgf : T.domRestrict f = g := by
      funext x
      exact hfT (x : X) x.2
    rw [hgf]
    exact hg
  have h2 : ContinuousOn f ((interior T)ᶜ) := by
    have hid : ContinuousOn (fun x : X => x) ((interior T)ᶜ) := continuous_id.continuousOn
    refine ContinuousOn.congr (f := fun x : X => x) hid ?_
    intro x hx
    by_cases hxT : x ∈ T
    · have hxfront : x ∈ frontier T := by
        change x ∈ closure T \ interior T
        rw [hT.closure_eq]
        exact ⟨hxT, hx⟩
      simpa using (hfT x hxT).trans (hfix ⟨x, hxT⟩ hxfront)
    · exact hfout x hxT
  have h2c : IsClosed ((interior T)ᶜ) := isOpen_interior.isClosed_compl
  have hunion : ContinuousOn f (T ∪ (interior T)ᶜ) :=
    h1.union_of_isClosed h2 hT h2c
  have hcover : T ∪ (interior T)ᶜ = (univ : Set X) := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases h : x ∈ interior T
    · exact Or.inl (interior_subset h)
    · exact Or.inr h
  rw [hcover] at hunion
  exact hunion

end Pasting

end LashofTubeAssembly

namespace LashofTubeAssembly

/-! ## Conjugation of the model push to a tube

Given a tube `T` with a homeomorphism `e : T ≃ₜ H` to the half-space model, the model push
is conjugated to a self-map of the ambient space which is the identity outside `T`.  This
section defines that map and proves the pointwise properties. -/

section Conjugation

/-- The closed half-space model `H^k = {p : ℝ × ℝ^k | 0 ≤ p.1}`. -/
def HalfSpace (k : ℕ) : Set (ℝ × EuclideanSpace ℝ (Fin k)) := {p | 0 ≤ p.1}

/-- The conjugated tube push: inside `T` apply the model push through `e`, outside `T` stay
put. -/
noncomputable def tubePush
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (t : unitInterval) (x : M) : M := by
  classical
  exact if hx : x ∈ T then
    ((e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩ : T) : M)
  else x

lemma tubePush_of_mem
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (t : unitInterval) {x : M} (hx : x ∈ T) :
    tubePush e Φ hΦmap t x =
      ((e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩ : T) : M) := by
  simp only [tubePush, dif_pos hx]

lemma tubePush_of_not_mem
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (t : unitInterval) {x : M} (hx : x ∉ T) :
    tubePush e Φ hΦmap t x = x := by
  simp only [tubePush, dif_neg hx]

lemma tubePush_mapsTo
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (t : unitInterval) :
    MapsTo (tubePush e Φ hΦmap t) T T := by
  intro x hx
  rw [tubePush_of_mem e Φ hΦmap t hx]
  exact (e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩).2

lemma tubePush_zero
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦ0 : Φ 0 = id) :
    tubePush e Φ hΦmap 0 = id := by
  funext x
  by_cases hx : x ∈ T
  · rw [tubePush_of_mem e Φ hΦmap 0 hx]
    have hpt : (⟨Φ 0 (e ⟨x, hx⟩), hΦmap 0 (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩ : ↥(HalfSpace k))
        = e ⟨x, hx⟩ := by
      apply Subtype.ext
      exact congrFun hΦ0 (e ⟨x, hx⟩)
    rw [hpt, e.symm_apply_apply]
    rfl
  · rw [tubePush_of_not_mem e Φ hΦmap 0 hx]
    rfl

lemma tubePush_disc
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T D : Set M} (hD : D ⊆ T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k)
    (hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)) :
    Disjoint (range (tubePush e Φ hΦmap 1)) D := by
  rw [Set.disjoint_left]
  rintro y ⟨x, rfl⟩ hyD
  by_cases hx : x ∈ T
  · let P : ↥(HalfSpace k) :=
      ⟨Φ 1 (e ⟨x, hx⟩), hΦmap 1 (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩
    have hval : tubePush e Φ hΦmap 1 x = ((e.symm P : T) : M) := by
      rw [tubePush_of_mem e Φ hΦmap 1 hx]
    have hyT : tubePush e Φ hΦmap 1 x ∈ T := tubePush_mapsTo e Φ hΦmap 1 hx
    have hyT' : ((e.symm P : T) : M) ∈ T := (e.symm P).2
    have hmemD : (⟨tubePush e Φ hΦmap 1 x, hyT⟩ : T) ∈ Subtype.val ⁻¹' D := hyD
    have hmodel : ((e ⟨tubePush e Φ hΦmap 1 x, hyT⟩ : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k := by
      rw [← hdisc]
      exact ⟨e ⟨tubePush e Φ hΦmap 1 x, hyT⟩,
        ⟨⟨tubePush e Φ hΦmap 1 x, hyT⟩, hmemD, rfl⟩, rfl⟩
    have heq : ((e ⟨tubePush e Φ hΦmap 1 x, hyT⟩ : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)) = Φ 1 (e ⟨x, hx⟩) := by
      have hsub : (⟨tubePush e Φ hΦmap 1 x, hyT⟩ : T) =
          ⟨((e.symm P : T) : M), hyT'⟩ := Subtype.ext hval
      rw [hsub]
      have hsub2 : (⟨((e.symm P : T) : M), hyT'⟩ : T) = e.symm P := Subtype.ext rfl
      rw [hsub2]
      exact congrArg Subtype.val (e.apply_symm_apply P)
    rw [heq] at hmodel
    exact (Set.disjoint_left.mp hΦdisc) ⟨e ⟨x, hx⟩, rfl⟩ hmodel
  · rw [tubePush_of_not_mem e Φ hΦmap 1 hx] at hyD
    exact hx (hD hyD)

lemma tubePush_e_val
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (t : unitInterval) {x : M} (hx : x ∈ T) :
    ((e ⟨tubePush e Φ hΦmap t x, tubePush_mapsTo e Φ hΦmap t hx⟩ : ↥(HalfSpace k)) :
      ℝ × EuclideanSpace ℝ (Fin k)) = Φ t (e ⟨x, hx⟩) := by
  let P : ↥(HalfSpace k) :=
    ⟨Φ t (e ⟨x, hx⟩), hΦmap t (e ⟨x, hx⟩) (e ⟨x, hx⟩).2⟩
  have hval : tubePush e Φ hΦmap t x = ((e.symm P : T) : M) := by
    rw [tubePush_of_mem e Φ hΦmap t hx]
  have hyT : tubePush e Φ hΦmap t x ∈ T := tubePush_mapsTo e Φ hΦmap t hx
  have hsub : (⟨tubePush e Φ hΦmap t x, hyT⟩ : T) =
      ⟨((e.symm P : T) : M), (e.symm P).2⟩ := Subtype.ext hval
  rw [hsub]
  have hsub2 : (⟨((e.symm P : T) : M), (e.symm P).2⟩ : T) = e.symm P := Subtype.ext rfl
  rw [hsub2]
  exact congrArg Subtype.val (e.apply_symm_apply P)

lemma tubePush_injective
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦinj : ∀ t, Function.Injective (Φ t))
    (t : unitInterval) :
    Function.Injective (tubePush e Φ hΦmap t) := by
  intro x y hxy
  by_cases hx : x ∈ T
  · by_cases hy : y ∈ T
    · have hpx : tubePush e Φ hΦmap t x ∈ T := tubePush_mapsTo e Φ hΦmap t hx
      have hpy : tubePush e Φ hΦmap t y ∈ T := tubePush_mapsTo e Φ hΦmap t hy
      have hvalx : ((e ⟨tubePush e Φ hΦmap t x, hpx⟩ : ↥(HalfSpace k)) :
          ℝ × EuclideanSpace ℝ (Fin k)) = Φ t (e ⟨x, hx⟩) :=
        tubePush_e_val e Φ hΦmap t hx
      have hvaly : ((e ⟨tubePush e Φ hΦmap t y, hpy⟩ : ↥(HalfSpace k)) :
          ℝ × EuclideanSpace ℝ (Fin k)) = Φ t (e ⟨y, hy⟩) :=
        tubePush_e_val e Φ hΦmap t hy
      have hsub : (⟨tubePush e Φ hΦmap t x, hpx⟩ : T) =
          ⟨tubePush e Φ hΦmap t y, hpy⟩ := Subtype.ext hxy
      have hPeq : Φ t (e ⟨x, hx⟩) = Φ t (e ⟨y, hy⟩) := by
        rw [← hvalx, ← hvaly, hsub]
      have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext (hΦinj t hPeq)
      exact congrArg Subtype.val (e.injective heq)
    · rw [tubePush_of_not_mem e Φ hΦmap t hy] at hxy
      exfalso
      exact hy (hxy ▸ tubePush_mapsTo e Φ hΦmap t hx)
  · by_cases hy : y ∈ T
    · rw [tubePush_of_not_mem e Φ hΦmap t hx] at hxy
      exfalso
      exact hx (hxy.symm ▸ tubePush_mapsTo e Φ hΦmap t hy)
    · rw [tubePush_of_not_mem e Φ hΦmap t hx,
          tubePush_of_not_mem e Φ hΦmap t hy] at hxy
      exact hxy

lemma tubePush_continuous
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (hT : IsClosed T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p)
    (hfixfront : ∀ y : T, (y : M) ∈ frontier T →
      ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4) :
    Continuous (Function.uncurry (tubePush e Φ hΦmap)) := by
  classical
  let F : unitInterval × M → M := Function.uncurry (tubePush e Φ hΦmap)
  have h1 : ContinuousOn F {q : unitInterval × M | q.2 ∈ T} := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun q : {q : unitInterval × M // q.2 ∈ T} => F q.1)
    have hL : Continuous (fun q : {q : unitInterval × M // q.2 ∈ T} =>
        (q.1.1, (⟨q.1.2, q.2⟩ : T))) := by
      apply Continuous.prodMk
      · exact continuous_fst.comp continuous_subtype_val
      · exact (continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.2)
    have hK : Continuous (fun p : unitInterval × T =>
        ((e.symm ⟨Φ p.1 (e p.2), hΦmap p.1 (e p.2) (e p.2).2⟩ : T) : M)) := by
      have h1' : Continuous (fun p : unitInterval × T =>
          (p.1, ((e p.2 : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)))) :=
        continuous_fst.prodMk
          ((continuous_subtype_val.comp e.continuous).comp continuous_snd)
      have h2' : Continuous (fun p : unitInterval × T => Φ p.1 (e p.2)) :=
        hΦcont.comp h1'
      have h3' : Continuous (fun p : unitInterval × T =>
          (⟨Φ p.1 (e p.2), hΦmap p.1 (e p.2) (e p.2).2⟩ : ↥(HalfSpace k))) :=
        h2'.subtype_mk _
      have h4' : Continuous (fun p : unitInterval × T =>
          e.symm ⟨Φ p.1 (e p.2), hΦmap p.1 (e p.2) (e p.2).2⟩) :=
        e.symm.continuous.comp h3'
      exact continuous_subtype_val.comp h4'
    have hfun : (fun q : {q : unitInterval × M // q.2 ∈ T} => F q.1) =
        (fun q : {q : unitInterval × M // q.2 ∈ T} =>
          ((e.symm ⟨Φ q.1.1 (e ⟨q.1.2, q.2⟩),
            hΦmap q.1.1 (e ⟨q.1.2, q.2⟩) (e ⟨q.1.2, q.2⟩).2⟩ : T) : M)) := by
      funext q
      rw [show F q.1 = tubePush e Φ hΦmap q.1.1 q.1.2 from rfl,
        tubePush_of_mem e Φ hΦmap q.1.1 q.2]
    rw [hfun]
    exact hK.comp hL
  have h2 : ContinuousOn F {q : unitInterval × M | q.2 ∉ interior T} := by
    have hid : ContinuousOn (fun q : unitInterval × M => q.2)
        {q : unitInterval × M | q.2 ∉ interior T} := continuous_snd.continuousOn
    refine ContinuousOn.congr hid ?_
    intro q hq
    show F q = q.2
    rw [show F q = tubePush e Φ hΦmap q.1 q.2 from rfl]
    by_cases hqT : q.2 ∈ T
    · have hfront : q.2 ∈ frontier T := by
        change q.2 ∈ closure T \ interior T
        rw [hT.closure_eq]
        exact ⟨hqT, hq⟩
      have hmem : ((e ⟨q.2, hqT⟩ : ↥(HalfSpace k)) :
          ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4 :=
        hfixfront ⟨q.2, hqT⟩ hfront
      have hfix := hΦfix q.1 (e ⟨q.2, hqT⟩) hmem
      rw [tubePush_of_mem e Φ hΦmap q.1 hqT]
      have hP : (⟨Φ q.1 (e ⟨q.2, hqT⟩),
          hΦmap q.1 (e ⟨q.2, hqT⟩) (e ⟨q.2, hqT⟩).2⟩ : ↥(HalfSpace k)) = e ⟨q.2, hqT⟩ :=
        Subtype.ext hfix
      rw [hP, e.symm_apply_apply]
    · rw [tubePush_of_not_mem e Φ hΦmap q.1 hqT]
  have hclosed1 : IsClosed {q : unitInterval × M | q.2 ∈ T} :=
    hT.preimage continuous_snd
  have hclosed2 : IsClosed {q : unitInterval × M | q.2 ∉ interior T} :=
    isOpen_interior.isClosed_compl.preimage continuous_snd
  have hunion : ContinuousOn F
      ({q : unitInterval × M | q.2 ∈ T} ∪ {q : unitInterval × M | q.2 ∉ interior T}) :=
    h1.union_of_isClosed h2 hclosed1 hclosed2
  have hcover : ({q : unitInterval × M | q.2 ∈ T} ∪
      {q : unitInterval × M | q.2 ∉ interior T}) = univ := by
    ext q
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    by_cases h : q.2 ∈ interior T
    · exact Or.inl (interior_subset h)
    · exact Or.inr h
  rw [hcover] at hunion
  exact continuousOn_univ.mp hunion

/-- Interior/boundary matching for the tube homeomorphism: a point of the tube is in the
ambient interior exactly when its image in the half-space has positive first coordinate. -/
def InteriorMatching
    {M : Type*} [TopologicalSpace M] {k : ℕ} {T : Set M}
    (e : T ≃ₜ ↥(HalfSpace k)) : Prop :=
  ∀ y : T, (y : M) ∈ interior T ↔ ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 > 0

lemma tubePush_mapsTo_interior
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1)
    (hint : InteriorMatching e) (t : unitInterval) :
    MapsTo (tubePush e Φ hΦmap t) (interior T) (interior T) := by
  intro x hx
  have hxT : x ∈ T := interior_subset hx
  rw [tubePush_of_mem e Φ hΦmap t hxT]
  let P : ↥(HalfSpace k) :=
    ⟨Φ t (e ⟨x, hxT⟩), hΦmap t (e ⟨x, hxT⟩) (e ⟨x, hxT⟩).2⟩
  apply (hint (e.symm P)).mpr
  have hP : (e (e.symm P) : ↥(HalfSpace k)) = P := e.apply_symm_apply P
  rw [hP]
  exact hΦint t (e ⟨x, hxT⟩) ((hint ⟨x, hxT⟩).mp hx)

lemma tubePush_eventuallyEq_id_of_frontier
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (hT : IsClosed T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p)
    (hfixfront : ∀ y : T, (y : M) ∈ frontier T →
      ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)
    (t : unitInterval) {x : M} (hx : x ∈ frontier T) :
    ∀ᶠ y in 𝓝 x, tubePush e Φ hΦmap t y = y := by
  have hxT : x ∈ T := by
    have h := hx
    change x ∈ closure T \ interior T at h
    rw [hT.closure_eq] at h
    exact h.1
  have hA : IsOpen {p : ↥(HalfSpace k) |
      ((p : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)} := by
    have hcont : Continuous (fun p : ↥(HalfSpace k) =>
        ((p : ℝ × EuclideanSpace ℝ (Fin k)).1)) :=
      continuous_fst.comp continuous_subtype_val
    exact isOpen_lt hcont continuous_const
  have hS : IsOpen (e ⁻¹' {p : ↥(HalfSpace k) |
      ((p : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)} : Set T) := hA.preimage e.continuous
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hS
  have hxW : x ∈ W := by
    have h1 : (⟨x, hxT⟩ : T) ∈ Subtype.val ⁻¹' W := by
      rw [hWU]
      exact hfixfront ⟨x, hxT⟩ hx
    exact h1
  refine eventually_of_mem (hW.mem_nhds hxW) ?_
  intro y hyW
  by_cases hyT : y ∈ T
  · have hyA : ((e ⟨y, hyT⟩ : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4 := by
      have h1 : (⟨y, hyT⟩ : T) ∈ Subtype.val ⁻¹' W := hyW
      rw [hWU] at h1
      exact h1
    have hfix := hΦfix t (e ⟨y, hyT⟩) hyA
    rw [tubePush_of_mem e Φ hΦmap t hyT]
    have hP : (⟨Φ t (e ⟨y, hyT⟩),
        hΦmap t (e ⟨y, hyT⟩) (e ⟨y, hyT⟩).2⟩ : ↥(HalfSpace k)) = e ⟨y, hyT⟩ :=
      Subtype.ext hfix
    rw [hP, e.symm_apply_apply]
  · rw [tubePush_of_not_mem e Φ hΦmap t hyT]

/-- If `A` is open in the subspace `T` and is contained in an open set `O ⊆ T`, then the
ambient coercion of `A` is open in the ambient space. -/
lemma isOpen_subtypeVal_image_of_subset_open
    {M : Type*} [TopologicalSpace M] {T O : Set M} (hO : IsOpen O) (hOT : O ⊆ T)
    {A : Set T} (hA : IsOpen A) (hsub : A ⊆ Subtype.val ⁻¹' O) :
    IsOpen (Subtype.val '' A) := by
  obtain ⟨W, hW, hWU⟩ := isOpen_induced_iff.mp hA
  have himg : Subtype.val '' A = W ∩ O := by
    ext x
    constructor
    · rintro ⟨y, hyA, rfl⟩
      have hyW : (y : M) ∈ W := by
        have h : y ∈ Subtype.val ⁻¹' W := hWU.symm ▸ hyA
        exact h
      exact ⟨hyW, hsub hyA⟩
    · rintro ⟨hxW, hxO⟩
      have hxA : (⟨x, hOT hxO⟩ : T) ∈ A := by
        have h : (⟨x, hOT hxO⟩ : T) ∈ Subtype.val ⁻¹' W := hxW
        rwa [hWU] at h
      exact ⟨⟨x, hOT hxO⟩, hxA, rfl⟩
  rw [himg]
  exact hW.inter hO

/-- The `e`-image of an open subset of the tube, coerced to the ambient product, is open:
it is contained in the ambient-open set `{p | 0 < p.1}` (by `InteriorMatching`). -/
lemma isOpen_image_e_of_isOpen
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (hint : InteriorMatching e)
    {S : Set M} (hS : IsOpen S) (hSint : S ⊆ interior T) :
    IsOpen (Subtype.val '' (e '' (Subtype.val ⁻¹' S))) := by
  have hpre : IsOpen (Subtype.val ⁻¹' S : Set T) := hS.preimage continuous_subtype_val
  have heimg : IsOpen (e '' (Subtype.val ⁻¹' S)) := e.isOpenMap _ hpre
  have hO : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  refine isOpen_subtypeVal_image_of_subset_open (T := HalfSpace k)
    (O := {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1}) hO
    (fun p hp => show (0 : ℝ) ≤ p.1 from le_of_lt hp) heimg ?_
  rintro p ⟨y, hyS, rfl⟩
  exact (hint y).mp (hSint hyS)

/-- The conjugated push is an open map when restricted to `interior T`. This is the interior
half of the open-embedding proof for `tubePush`. -/
lemma isOpen_tubePush_image_interior
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦemb : ∀ t, IsOpenEmbedding (Φ t))
    (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1)
    (hint : InteriorMatching e) (t : unitInterval) :
    ∀ U : Set M, IsOpen U → IsOpen (tubePush e Φ hΦmap t '' (U ∩ interior T)) := by
  intro U hU
  let S : Set M := U ∩ interior T
  have hSopen : IsOpen S := hU.inter isOpen_interior
  have hSint : S ⊆ interior T := fun x hx => hx.2
  have hST : S ⊆ T := fun x hx => interior_subset (hSint hx)
  let W : Set ↥(HalfSpace k) := e '' (Subtype.val ⁻¹' S)
  have hWopen : IsOpen W := e.isOpenMap _ (hSopen.preimage continuous_subtype_val)
  let E : Set (ℝ × EuclideanSpace ℝ (Fin k)) := Subtype.val '' W
  have hEopen : IsOpen E := isOpen_image_e_of_isOpen e hint hSopen hSint
  let B : Set (ℝ × EuclideanSpace ℝ (Fin k)) := Φ t '' E
  have hBopen : IsOpen B := (hΦemb t).isOpenMap E hEopen
  have hBpos : B ⊆ {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1} := by
    rintro p ⟨q, hq, rfl⟩
    rcases hq with ⟨p', hp', rfl⟩
    rcases hp' with ⟨y, hyS, rfl⟩
    exact hΦint t _ ((hint y).mp (hSint hyS))
  let C : Set T := e.symm '' (Subtype.val ⁻¹' B)
  have hCopen : IsOpen C :=
    e.symm.isOpenMap _ (hBopen.preimage continuous_subtype_val)
  have hCsub : C ⊆ Subtype.val ⁻¹' interior T := by
    rintro w ⟨q, hq, rfl⟩
    exact (hint (e.symm q)).mpr (by
      have h : (e (e.symm q) : ↥(HalfSpace k)) = q := e.apply_symm_apply q
      rw [h]
      exact hBpos hq)
  have hDopen : IsOpen (Subtype.val '' C) :=
    isOpen_subtypeVal_image_of_subset_open (T := T) isOpen_interior interior_subset hCopen hCsub
  -- the interior map as a composition T -> H -> H -> T
  let fH : ↥(HalfSpace k) → ↥(HalfSpace k) := fun p => ⟨Φ t p, hΦmap t p p.2⟩
  let G : T → T := fun y => e.symm (fH (e y))
  have hWB : Subtype.val ⁻¹' B = fH '' W := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨x, hxE, hxΦ⟩
      rcases hxE with ⟨p', hp'W, rfl⟩
      rcases hp'W with ⟨y, hyS, rfl⟩
      exact ⟨e y, ⟨y, hyS, rfl⟩, by
        apply Subtype.ext
        exact hxΦ⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : ℝ × EuclideanSpace ℝ (Fin k)), ⟨w, hw, rfl⟩, rfl⟩
  have hC_eq : C = G '' (Subtype.val ⁻¹' S) := by
    have hC' : C = e.symm '' (fH '' W) := by
      rw [show C = e.symm '' (Subtype.val ⁻¹' B) from rfl, hWB]
    rw [hC']
    rw [← Set.image_comp, ← Set.image_comp]
    rfl
  have hF_eq : tubePush e Φ hΦmap t '' S = Subtype.val '' (G '' (Subtype.val ⁻¹' S)) := by
    ext z
    constructor
    · rintro ⟨x, hxS, rfl⟩
      refine ⟨G ⟨x, interior_subset (hSint hxS)⟩,
        ⟨⟨x, interior_subset (hSint hxS)⟩, hxS, rfl⟩, ?_⟩
      rw [tubePush_of_mem e Φ hΦmap t (interior_subset (hSint hxS))]
    · rintro ⟨y, hyG, rfl⟩
      rcases hyG with ⟨y', hy'S, rfl⟩
      refine ⟨(y' : M), hy'S, ?_⟩
      rw [tubePush_of_mem e Φ hΦmap t (interior_subset (hSint hy'S))]
  have hfinal : Subtype.val '' C = tubePush e Φ hΦmap t '' S := by
    rw [hC_eq, hF_eq]
  rwa [hfinal] at hDopen

/-- The conjugated push is an open embedding of the ambient space at each time. -/
theorem tubePush_isOpenEmbedding
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (hT : IsClosed T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p)
    (hfixfront : ∀ y : T, (y : M) ∈ frontier T →
      ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)
    (hΦemb : ∀ t, IsOpenEmbedding (Φ t))
    (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1)
    (hint : InteriorMatching e) (t : unitInterval) :
    IsOpenEmbedding (tubePush e Φ hΦmap t) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (tubePush_continuous hT e Φ hΦcont hΦmap hΦfix hfixfront).comp
      (continuous_const.prodMk continuous_id)
  · exact tubePush_injective e Φ hΦmap (fun s => (hΦemb s).injective) t
  · intro U hU
    rw [isOpen_iff_forall_mem_open]
    rintro y ⟨x, hxU, rfl⟩
    by_cases hxInt : x ∈ interior T
    · have hIm := isOpen_tubePush_image_interior e Φ hΦmap hΦemb hΦint hint t U hU
      have hyIm : tubePush e Φ hΦmap t x ∈
          tubePush e Φ hΦmap t '' (U ∩ interior T) := ⟨x, ⟨hxU, hxInt⟩, rfl⟩
      obtain ⟨W, hWsub, hWopen, hWy⟩ := isOpen_iff_forall_mem_open.mp hIm _ hyIm
      exact ⟨W, fun z hz => Set.image_mono Set.inter_subset_left (hWsub hz), hWopen, hWy⟩
    · by_cases hxT : x ∈ T
      · have hfront : x ∈ frontier T := by
          change x ∈ closure T \ interior T
          rw [hT.closure_eq]
          exact ⟨hxT, hxInt⟩
        have hev := tubePush_eventuallyEq_id_of_frontier hT e Φ hΦmap hΦfix hfixfront t hfront
        obtain ⟨W, hWmem, hW⟩ := eventually_iff_exists_mem.mp hev
        obtain ⟨O, hOsub, hOopen, hxO⟩ := mem_nhds_iff.mp hWmem
        refine ⟨O ∩ U, ?_, hOopen.inter hU, ?_⟩
        · rintro z ⟨hzO, hzU⟩
          exact ⟨z, hzU, hW z (hOsub hzO)⟩
        · refine ⟨?_, ?_⟩
          · rw [hW x (hOsub hxO)]; exact hxO
          · rw [hW x (hOsub hxO)]; exact hxU
      · refine ⟨(Tᶜ : Set M) ∩ U, ?_, hT.isOpen_compl.inter hU, ?_⟩
        · rintro z ⟨hzT, hzU⟩
          exact ⟨z, hzU, tubePush_of_not_mem e Φ hΦmap t hzT⟩
        · refine ⟨?_, ?_⟩
          · rw [tubePush_of_not_mem e Φ hΦmap t hxT]; exact hxT
          · rw [tubePush_of_not_mem e Φ hΦmap t hxT]; exact hxU

/-- **The conjugation step of Lashof p. 309.** Given a closed tube `T` with a homeomorphism
`e` to the half-space model, a disc `D ⊆ T` matching `modelDisc`, interior/boundary matching,
and a model push fixing a neighbourhood of the boundary and compressing `H` into itself, the
conjugated push is a self-map of the ambient space with exactly the hypotheses consumed by
`exists_simultaneous_isotopy`. -/
theorem exists_tube_push_of_model_push
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T D : Set M} (hT : IsClosed T) (hD : D ⊆ T)
    (e : T ≃ₜ ↥(HalfSpace k))
    (hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k)
    (hint : InteriorMatching e)
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p)
    (hfixfront : ∀ y : T, (y : M) ∈ frontier T →
      ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)
    (hΦemb : ∀ t, IsOpenEmbedding (Φ t))
    (hΦ0 : Φ 0 = id)
    (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1)
    (hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)) :
    ∃ F : unitInterval → M → M,
      Continuous (Function.uncurry F) ∧
      (∀ t, IsOpenEmbedding (F t)) ∧
      F 0 = id ∧
      (∀ t x, x ∉ T → F t x = x) ∧
      (∀ t {x}, x ∈ T → F t x ∈ T) ∧
      Disjoint (range (F 1)) D := by
  refine ⟨tubePush e Φ hΦmap,
    tubePush_continuous hT e Φ hΦcont hΦmap hΦfix hfixfront,
    fun t => tubePush_isOpenEmbedding hT e Φ hΦcont hΦmap hΦfix hfixfront hΦemb hΦint hint t,
    tubePush_zero e Φ hΦmap hΦ0, ?_, ?_,
    tubePush_disc hD e Φ hΦmap hdisc hΦdisc⟩
  · intro t x hx
    exact tubePush_of_not_mem e Φ hΦmap t hx
  · intro t x hx
    exact tubePush_mapsTo e Φ hΦmap t hx

/-- The geometric datum produced by Lashof's p. 308 step 7: a locally finite, pairwise
disjoint family of closed tubes, each with a prescribed disc and a half-space tube coordinate
matching the disc, the interior, and the boundary collar. This is the **only** missing input
to the p. 309 assembly. -/
structure TubeFamilyData (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  /-- the closed tubes -/
  T : ι → Set M
  /-- the prescribed compact discs -/
  D : ι → Set M
  hclosed : ∀ i, IsClosed (T i)
  hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hlf : LocallyFinite T
  hDsub : ∀ i, D i ⊆ T i
  /-- the tube coordinates to the half-space model -/
  e : ∀ i, T i ≃ₜ ↥(HalfSpace k)
  hdisc : ∀ i, e i '' (Subtype.val ⁻¹' D i) = modelDisc k
  hint : ∀ i, InteriorMatching (e i)
  hfront : ∀ i, ∀ y : T i, (y : M) ∈ frontier (T i) →
    ((e i y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4

/-- **Full p. 309 reduction.** Given Lashof's p. 308 tube datum and a model push with the
standard properties (concretely supplied by `exists_halfspace_push_strict`), there is a
global isotopy through open embeddings whose time-one image misses the union of the
prescribed discs. -/
theorem lashof_p309_reduction
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (data : TubeFamilyData M k ι)
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p)
    (hΦemb : ∀ t, IsOpenEmbedding (Φ t))
    (hΦ0 : Φ 0 = id)
    (hΦint : ∀ t p, 0 < p.1 → 0 < (Φ t p).1)
    (hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, data.D i) := by
  have hper : ∀ i, ∃ F : unitInterval → M → M,
      Continuous (Function.uncurry F) ∧
      (∀ t, IsOpenEmbedding (F t)) ∧
      F 0 = id ∧
      (∀ t x, x ∉ data.T i → F t x = x) ∧
      (∀ t {x}, x ∈ data.T i → F t x ∈ data.T i) ∧
      Disjoint (range (F 1)) (data.D i) :=
    fun i => exists_tube_push_of_model_push (data.hclosed i) (data.hDsub i) (data.e i)
      (data.hdisc i) (data.hint i) Φ hΦcont hΦmap hΦfix (data.hfront i)
      hΦemb hΦ0 hΦint hΦdisc
  choose F hF using hper
  exact exists_simultaneous_isotopy data.T data.D F data.hclosed data.hdisj data.hlf data.hDsub
    (fun i => (hF i).1) (fun i t => (hF i).2.1 t) (fun i => (hF i).2.2.1)
    (fun i t x hx => (hF i).2.2.2.1 t x hx)
    (fun i t x hx => (hF i).2.2.2.2.1 t hx)
    (fun i => (hF i).2.2.2.2.2)

/-- The interior of the closed negative half-space `{p | p.1 ≤ 0}` is `{p | p.1 < 0}`. -/
lemma interior_slab (k : ℕ) :
    interior {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} =
      {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 < 0} := by
  have h : {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} =
      Prod.fst ⁻¹' (Iic (0 : ℝ)) := rfl
  rw [h, ← IsOpenMap.preimage_interior_eq_interior_preimage (f := Prod.fst)
    isOpenMap_fst continuous_fst (Iic (0 : ℝ)), interior_Iic]
  rfl

/-- Flipping the first coordinate identifies the closed negative half-space with the closed
positive half-space. -/
noncomputable def flipLeftHalfSpace (k : ℕ) :
    ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} ≃ₜ ↥(HalfSpace k) where
  toFun p := ⟨(-p.1.1, p.1.2), by
    show (0 : ℝ) ≤ -p.1.1
    exact neg_nonneg.mpr p.2⟩
  invFun q := ⟨(-q.1.1, q.1.2), by
    show -q.1.1 ≤ 0
    exact neg_nonpos.mpr q.2⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    have h1 : Continuous (fun p : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} =>
        (p : ℝ × EuclideanSpace ℝ (Fin k)).1) :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun p : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} =>
        (p : ℝ × EuclideanSpace ℝ (Fin k)).2) :=
      continuous_snd.comp continuous_subtype_val
    exact Continuous.subtype_mk (h1.neg.prodMk h2)
      (fun p => show (0 : ℝ) ≤ -p.1.1 from neg_nonneg.mpr p.2)
  continuous_invFun := by
    have h1 : Continuous (fun q : ↥(HalfSpace k) =>
        (q : ℝ × EuclideanSpace ℝ (Fin k)).1) :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun q : ↥(HalfSpace k) =>
        (q : ℝ × EuclideanSpace ℝ (Fin k)).2) :=
      continuous_snd.comp continuous_subtype_val
    exact Continuous.subtype_mk (h1.neg.prodMk h2)
      (fun q => show -q.1.1 ≤ 0 from neg_nonpos.mpr q.2)

/-- **A compiled inhabitant of `TubeFamilyData`.**  In `ℝ × ℝ^k`, one closed slab tube
`{p | p.1 ≤ 0}` with the flipping half-space coordinate `(s,x) ↦ (-s,x)` and the genuine
closed disc `(p.1+1)² + ‖p.2‖² ≤ 1/64` centred at `(-1,0)`. -/
noncomputable def slabTubeData (k : ℕ) :
    TubeFamilyData (ℝ × EuclideanSpace ℝ (Fin k)) k Unit where
  T := fun _ => {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0}
  D := fun _ => {p : ℝ × EuclideanSpace ℝ (Fin k) |
    (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}
  hclosed := by
    intro _
    exact isClosed_le continuous_fst continuous_const
  hdisj := by
    intro i j h
    exact absurd (Subsingleton.elim i j) h
  hlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  hDsub := by
    intro _ p hp
    by_contra h
    have hp0 : 0 < p.1 := lt_of_not_ge h
    have hp' : (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 64 := by
      have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
      rw [h64] at hp
      exact hp
    have h1 : 1 < (p.1 + 1) ^ 2 := by nlinarith
    have h2 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
    nlinarith [hp', h1, h2]
  e := fun _ => flipLeftHalfSpace k
  hdisc := by
    intro _
    ext z
    constructor
    · rintro ⟨q, ⟨y, hpD, hqy⟩, hqz⟩
      rw [← hqz, ← hqy]
      change (((-y.1.1) - 1) ^ 2 + ‖y.1.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2)
      have hneg : ((-y.1.1) - 1) = -(y.1.1 + 1) := by ring
      rw [hneg, neg_sq]
      exact hpD
    · intro hz
      have hz1 : (7 / 8 : ℝ) ≤ z.1 := modelDisc_first_ge hz
      let y : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} :=
        ⟨(-z.1, z.2), by show -z.1 ≤ 0; linarith⟩
      refine ⟨flipLeftHalfSpace k y, ?_, ?_⟩
      · refine ⟨y, ?_, rfl⟩
        change ((-z.1) + 1) ^ 2 + ‖z.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
        have hneg : ((-z.1) + 1) = -(z.1 - 1) := by ring
        rw [hneg, neg_sq]
        exact hz
      · rw [show (flipLeftHalfSpace k y : ℝ × EuclideanSpace ℝ (Fin k)) = (-(-z.1), z.2) from rfl]
        simp
  hint := by
    intro _
    intro p
    rw [interior_slab k]
    change (p.1.1 < 0) ↔ ((0 : ℝ) < -p.1.1)
    constructor <;> intro h <;> linarith
  hfront := by
    intro _ y hy
    have hy' : (y : ℝ × EuclideanSpace ℝ (Fin k)) ∈
        frontier {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} := hy
    rw [frontier, (isClosed_le continuous_fst continuous_const).closure_eq, interior_slab k] at hy'
    have hy0 : (y : ℝ × EuclideanSpace ℝ (Fin k)).1 = 0 :=
      le_antisymm hy'.1 (le_of_not_gt hy'.2)
    change (-(y : ℝ × EuclideanSpace ℝ (Fin k)).1) < 1 / 4
    rw [hy0]
    norm_num

/-- **Compiled non-vacuous p. 309 instance from `TubeFamilyData`.**  The slab tube datum and
the strict model push yield the global isotopy omitting the genuine disc. -/
theorem slab_p309_instance (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        {p : ℝ × EuclideanSpace ℝ (Fin k) |
          (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := by
  obtain ⟨Φ, hcont, hzero, hemb, hfix, hmap, hint, hdisc⟩ := exists_halfspace_push_strict k
  obtain ⟨Ψ, h0, hemb', hmiss⟩ :=
    lashof_p309_reduction (slabTubeData k) Φ hcont hmap hfix hemb hzero hint hdisc
  have hunion : (⋃ i : Unit, (slabTubeData k).D i) =
      {p : ℝ × EuclideanSpace ℝ (Fin k) |
        (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := by
    ext p
    simp [slabTubeData]
  rw [hunion] at hmiss
  exact ⟨Ψ, h0, hemb', hmiss⟩

/-- The interior of the closed right half-space `{p | 1 ≤ p.1}` is `{p | 1 < p.1}`. -/
lemma interior_right_slab (k : ℕ) :
    interior {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} =
      {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 < p.1} := by
  have h : {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} =
      Prod.fst ⁻¹' (Ici (1 : ℝ)) := rfl
  rw [h, ← IsOpenMap.preimage_interior_eq_interior_preimage (f := Prod.fst)
    isOpenMap_fst continuous_fst (Ici (1 : ℝ)), interior_Ici]
  rfl

/-- Shifting the first coordinate identifies the closed right half-space `{p | 1 ≤ p.1}`
with the closed positive half-space. -/
noncomputable def shiftRightHalfSpace (k : ℕ) :
    ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} ≃ₜ ↥(HalfSpace k) where
  toFun p := ⟨(p.1.1 - 1, p.1.2), by
    have hp : (1 : ℝ) ≤ p.1.1 := p.2
    show (0 : ℝ) ≤ p.1.1 - 1
    linarith⟩
  invFun q := ⟨(q.1.1 + 1, q.1.2), by
    have hq : (0 : ℝ) ≤ q.1.1 := q.2
    show (1 : ℝ) ≤ q.1.1 + 1
    linarith⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv q := by
    apply Subtype.ext
    simp
  continuous_toFun := by
    have h1 : Continuous (fun p : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} =>
        (p : ℝ × EuclideanSpace ℝ (Fin k)).1) :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun p : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} =>
        (p : ℝ × EuclideanSpace ℝ (Fin k)).2) :=
      continuous_snd.comp continuous_subtype_val
    exact Continuous.subtype_mk ((h1.sub continuous_const).prodMk h2)
      (fun p => by
        have hp : (1 : ℝ) ≤ p.1.1 := p.2
        show (0 : ℝ) ≤ p.1.1 - 1
        linarith)
  continuous_invFun := by
    have h1 : Continuous (fun q : ↥(HalfSpace k) =>
        (q : ℝ × EuclideanSpace ℝ (Fin k)).1) :=
      continuous_fst.comp continuous_subtype_val
    have h2 : Continuous (fun q : ↥(HalfSpace k) =>
        (q : ℝ × EuclideanSpace ℝ (Fin k)).2) :=
      continuous_snd.comp continuous_subtype_val
    exact Continuous.subtype_mk ((h1.add continuous_const).prodMk h2)
      (fun q => by
        have hq : (0 : ℝ) ≤ q.1.1 := q.2
        show (1 : ℝ) ≤ q.1.1 + 1
        linarith)

/-- **A compiled two-tube inhabitant of `TubeFamilyData`.**  In `ℝ × ℝ^k`, the disjoint closed
tubes `{p.1 ≤ 0}` and `{p.1 ≥ 1}`, with the flipping and shifted half-space coordinates and
the genuine discs `(p.1+1)² + ‖p.2‖² ≤ 1/64` and `(p.1-2)² + ‖p.2‖² ≤ 1/64`. -/
noncomputable def twoSlabTubeData (k : ℕ) :
    TubeFamilyData (ℝ × EuclideanSpace ℝ (Fin k)) k Bool where
  T := fun b => match b with
    | false => {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0}
    | true => {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1}
  D := fun b => match b with
    | false => {p : ℝ × EuclideanSpace ℝ (Fin k) |
        (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}
    | true => {p : ℝ × EuclideanSpace ℝ (Fin k) |
        (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}
  hclosed := by
    intro b
    cases b
    · exact isClosed_le continuous_fst continuous_const
    · exact isClosed_le continuous_const continuous_fst
  hdisj := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hxi hxj
      have hxi' : x.1 ≤ 0 := hxi
      have hxj' : 1 ≤ x.1 := hxj
      linarith
    · rw [Set.disjoint_left]
      intro x hxi hxj
      have hxi' : 1 ≤ x.1 := hxi
      have hxj' : x.1 ≤ 0 := hxj
      linarith
    · exact absurd rfl hij
  hlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  hDsub := by
    intro b p hp
    cases b
    · by_contra h
      have hp0 : 0 < p.1 := lt_of_not_ge h
      have hp' : (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 64 := by
        have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
        rw [h64] at hp
        exact hp
      have h1 : 1 < (p.1 + 1) ^ 2 := by nlinarith
      have h2 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
      nlinarith [hp', h1, h2]
    · by_contra h
      have hp1 : p.1 < 1 := lt_of_not_ge h
      have hp' : (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ 1 / 64 := by
        have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
        rw [h64] at hp
        exact hp
      have h1 : 1 < (p.1 - 2) ^ 2 := by nlinarith
      have h2 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
      nlinarith [hp', h1, h2]
  e := fun b => match b with
    | false => flipLeftHalfSpace k
    | true => shiftRightHalfSpace k
  hdisc := by
    intro b
    cases b
    · ext z
      constructor
      · rintro ⟨q, ⟨y, hpD, hqy⟩, hqz⟩
        rw [← hqz, ← hqy]
        change (((-y.1.1) - 1) ^ 2 + ‖y.1.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2)
        have hneg : ((-y.1.1) - 1) = -(y.1.1 + 1) := by ring
        rw [hneg, neg_sq]
        exact hpD
      · intro hz
        have hz1 : (7 / 8 : ℝ) ≤ z.1 := modelDisc_first_ge hz
        let y : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} :=
          ⟨(-z.1, z.2), by show -z.1 ≤ 0; linarith⟩
        refine ⟨flipLeftHalfSpace k y, ?_, ?_⟩
        · refine ⟨y, ?_, rfl⟩
          change ((-z.1) + 1) ^ 2 + ‖z.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
          have hneg : ((-z.1) + 1) = -(z.1 - 1) := by ring
          rw [hneg, neg_sq]
          exact hz
        · rw [show (flipLeftHalfSpace k y : ℝ × EuclideanSpace ℝ (Fin k)) = (-(-z.1), z.2) from rfl]
          simp
    · ext z
      constructor
      · rintro ⟨q, ⟨y, hpD, hqy⟩, hqz⟩
        rw [← hqz, ← hqy]
        change (((y.1.1 - 1) - 1) ^ 2 + ‖y.1.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2)
        have hsub : y.1.1 - 1 - 1 = y.1.1 - 2 := by ring
        rw [hsub]
        exact hpD
      · intro hz
        have hz1 : (7 / 8 : ℝ) ≤ z.1 := modelDisc_first_ge hz
        let y : ↥{p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} :=
          ⟨(z.1 + 1, z.2), by show 1 ≤ z.1 + 1; linarith⟩
        refine ⟨shiftRightHalfSpace k y, ?_, ?_⟩
        · refine ⟨y, ?_, rfl⟩
          change ((z.1 + 1) - 2) ^ 2 + ‖z.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
          have hsub : (z.1 + 1) - 2 = z.1 - 1 := by ring
          rw [hsub]
          exact hz
        · rw [show (shiftRightHalfSpace k y : ℝ × EuclideanSpace ℝ (Fin k)) = ((z.1 + 1) - 1, z.2) from rfl]
          simp
  hint := by
    intro b
    cases b
    · intro p
      rw [interior_slab k]
      change (p.1.1 < 0) ↔ ((0 : ℝ) < -p.1.1)
      constructor <;> intro h <;> linarith
    · intro p
      rw [interior_right_slab k]
      change (1 < p.1.1) ↔ ((0 : ℝ) < p.1.1 - 1)
      constructor <;> intro h <;> linarith
  hfront := by
    intro b y hy
    cases b
    · have hy' : (y : ℝ × EuclideanSpace ℝ (Fin k)) ∈
          frontier {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} := hy
      rw [frontier, (isClosed_le continuous_fst continuous_const).closure_eq,
        interior_slab k] at hy'
      have hy0 : (y : ℝ × EuclideanSpace ℝ (Fin k)).1 = 0 :=
        le_antisymm hy'.1 (le_of_not_gt hy'.2)
      change (-(y : ℝ × EuclideanSpace ℝ (Fin k)).1) < 1 / 4
      rw [hy0]
      norm_num
    · have hy' : (y : ℝ × EuclideanSpace ℝ (Fin k)) ∈
          frontier {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} := hy
      rw [frontier, (isClosed_le continuous_const continuous_fst).closure_eq,
        interior_right_slab k] at hy'
      have hy1 : (y : ℝ × EuclideanSpace ℝ (Fin k)).1 = 1 :=
        le_antisymm (le_of_not_gt hy'.2) hy'.1
      change (y : ℝ × EuclideanSpace ℝ (Fin k)).1 - 1 < 1 / 4
      rw [hy1]
      norm_num

/-- **Compiled two-tube p. 309 instance.**  The two-tube slab datum and the strict model push
yield a global isotopy through open embeddings whose time-one image misses the union of the
two genuine discs. -/
theorem twoSlab_p309_instance (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (({p : ℝ × EuclideanSpace ℝ (Fin k) |
            (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}) ∪
         {p : ℝ × EuclideanSpace ℝ (Fin k) |
            (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}) := by
  obtain ⟨Φ, hcont, hzero, hemb, hfix, hmap, hint, hdisc⟩ := exists_halfspace_push_strict k
  obtain ⟨Ψ, h0, hemb', hmiss⟩ :=
    lashof_p309_reduction (twoSlabTubeData k) Φ hcont hmap hfix hemb hzero hint hdisc
  have hunion : (⋃ i : Bool, (twoSlabTubeData k).D i) =
      (({p : ℝ × EuclideanSpace ℝ (Fin k) |
          (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}) ∪
       {p : ℝ × EuclideanSpace ℝ (Fin k) |
          (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}) := by
    ext p
    simp [twoSlabTubeData]
  rw [hunion] at hmiss
  exact ⟨Ψ, h0, hemb', hmiss⟩

/-- A homeomorphism restricts to a homeomorphism of the image of a set. -/
noncomputable def homeomorphImageSubtype
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (c : M ≃ₜ N) (T : Set M) : ↥(c '' T) ≃ₜ ↥T :=
  c.symm.subtype (by
    intro y
    constructor
    · rintro ⟨x, hxT, rfl⟩
      simpa using hxT
    · intro hy
      exact ⟨c.symm y, hy, c.apply_symm_apply y⟩)

/-- Transporting the basic closed/disjoint/locally-finite/disc-containment data along a
homeomorphism. -/
theorem tubeFamilyBasicTransport
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {ι : Type*} (c : M ≃ₜ N) (T D : ι → Set M)
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T)
    (hDsub : ∀ i, D i ⊆ T i) :
    (∀ i, IsClosed (c '' T i)) ∧
    (∀ i j, i ≠ j → Disjoint (c '' T i) (c '' T j)) ∧
    LocallyFinite (fun i => c '' T i) ∧
    (∀ i, c '' D i ⊆ c '' T i) := by
  refine ⟨fun i => c.isClosedMap _ (hclosed i), ?_, ?_, fun i => Set.image_mono (hDsub i)⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨x, hxi, hxy⟩ ⟨x', hxj, hx'y⟩
    have hxx' : x = x' := c.injective (hxy.trans hx'y.symm)
    subst hxx'
    exact (Set.disjoint_left.mp (hdisj i j hij)) hxi hxj
  · intro y
    obtain ⟨U, hUmem, hUfin⟩ := hlf (c.symm y)
    refine ⟨c '' U, ?_, ?_⟩
    · -- c '' U ∈ 𝓝 y
      have h : c '' U ∈ 𝓝 (c (c.symm y)) := c.isOpenMap.image_mem_nhds hUmem
      simpa [c.apply_symm_apply y] using h
    · -- finiteness transfers
      have hset : {i | (c '' T i ∩ c '' U).Nonempty} = {i | (T i ∩ U).Nonempty} := by
        ext i
        simp only [Set.mem_setOf_eq]
        have himg : c '' (T i ∩ U) = c '' T i ∩ c '' U := Set.image_inter c.injective
        rw [← himg]
        exact Set.image_nonempty
      rw [hset]
      exact hUfin

/-- **Homeomorphism invariance of the tube datum.**  Transporting a `TubeFamilyData` along a
homeomorphism produces a `TubeFamilyData` on the target, with the same discs (image-wise) and
the conjugated tube coordinates. -/
noncomputable def TubeFamilyData.mapHomeomorph
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {k : ℕ} {ι : Type*} (data : TubeFamilyData M k ι) (c : M ≃ₜ N) :
    TubeFamilyData N k ι where
  T := fun i => c '' data.T i
  D := fun i => c '' data.D i
  hclosed := (tubeFamilyBasicTransport c data.T data.D data.hclosed data.hdisj data.hlf
    data.hDsub).1
  hdisj := (tubeFamilyBasicTransport c data.T data.D data.hclosed data.hdisj data.hlf
    data.hDsub).2.1
  hlf := (tubeFamilyBasicTransport c data.T data.D data.hclosed data.hdisj data.hlf
    data.hDsub).2.2.1
  hDsub := (tubeFamilyBasicTransport c data.T data.D data.hclosed data.hdisj data.hlf
    data.hDsub).2.2.2
  e := fun i => (homeomorphImageSubtype c (data.T i)).trans (data.e i)
  hdisc := by
    intro i
    have hset : ((fun y : ↥(c '' data.T i) =>
        ((homeomorphImageSubtype c (data.T i)).trans (data.e i)) y) ''
          (Subtype.val ⁻¹' (c '' data.D i))) =
        ((fun x : ↥(data.T i) => data.e i x) '' (Subtype.val ⁻¹' (data.D i))) := by
      ext q
      constructor
      · rintro ⟨w, hw, rfl⟩
        rcases hw with ⟨x, hxD, hxw⟩
        refine ⟨⟨x, data.hDsub i hxD⟩, hxD, ?_⟩
        have hsub : (homeomorphImageSubtype c (data.T i)) w = ⟨x, data.hDsub i hxD⟩ := by
          apply Subtype.ext
          show c.symm (w : N) = x
          rw [← hxw, c.symm_apply_apply]
        change data.e i ⟨x, data.hDsub i hxD⟩ =
          data.e i ((homeomorphImageSubtype c (data.T i)) w)
        rw [hsub]
      · rintro ⟨x, hxD, rfl⟩
        refine ⟨⟨c x, ⟨x, data.hDsub i hxD, rfl⟩⟩, ⟨x, hxD, rfl⟩, ?_⟩
        change data.e i ((homeomorphImageSubtype c (data.T i))
          ⟨c x, ⟨x, data.hDsub i hxD, rfl⟩⟩) = data.e i x
        congr 1
        apply Subtype.ext
        show c.symm (c x) = x
        exact c.symm_apply_apply x
    rw [hset]
    exact data.hdisc i
  hint := by
    intro i y
    have hInt : interior (c '' data.T i) = c '' interior (data.T i) :=
      (c.image_interior (data.T i)).symm
    have hmem : (y : N) ∈ interior (c '' data.T i) ↔
        (c.symm (y : N)) ∈ interior (data.T i) := by
      rw [hInt]
      constructor
      · rintro ⟨z, hz, hzy⟩
        rwa [← hzy, c.symm_apply_apply]
      · intro hz
        exact ⟨c.symm y, hz, c.apply_symm_apply y⟩
    rw [hmem]
    let z : ↥(data.T i) := ⟨c.symm (y : N), by
      rcases y.2 with ⟨x, hxT, hxy⟩
      rw [← hxy, c.symm_apply_apply]
      exact hxT⟩
    have hzval : ((homeomorphImageSubtype c (data.T i)) y) = z := by
      apply Subtype.ext
      rfl
    change (c.symm (y : N) ∈ interior (data.T i)) ↔
      (((data.e i ((homeomorphImageSubtype c (data.T i)) y) : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1 > 0)
    rw [hzval]
    exact data.hint i z
  hfront := by
    intro i y hy
    have hFront : frontier (c '' data.T i) = c '' frontier (data.T i) :=
      (c.image_frontier (data.T i)).symm
    rw [hFront] at hy
    rcases hy with ⟨z, hz, hzy⟩
    have hzT : z ∈ data.T i := by
      have hcl : z ∈ closure (data.T i) := frontier_subset_closure hz
      rwa [(data.hclosed i).closure_eq] at hcl
    let z' : ↥(data.T i) := ⟨z, hzT⟩
    have hyval : ((homeomorphImageSubtype c (data.T i)) y : M) = z := by
      show c.symm (y : N) = z
      rw [← hzy, c.symm_apply_apply]
    change (((data.e i ((homeomorphImageSubtype c (data.T i)) y) : ↥(HalfSpace k)) :
      ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)
    rw [show ((homeomorphImageSubtype c (data.T i)) y) = z' from Subtype.ext hyval]
    exact data.hfront i z' hz

/-- **Local finiteness from an exhaustion.**  If the n-th tube avoids the n-th member of a
compact exhaustion `K` (`K n ⊆ interior (K (n+1))`, covering), then the tube family is
locally finite: a point in `K N` has the neighbourhood `interior (K (N+1))`, which meets only
the first `N+1` tubes.  This is the mechanism by which Lashof p. 308's inductive construction
obtains local finiteness (choose the n-th ray outside `K n`); the remaining geometric input is
the existence of the tubes themselves. -/
lemma locallyFinite_of_avoids_exhaustion
    {M : Type*} [TopologicalSpace M] {T K : ℕ → Set M}
    (hKcov : ∀ x : M, ∃ n, x ∈ K n)
    (hKint : ∀ n, K n ⊆ interior (K (n + 1)))
    (hT : ∀ n, Disjoint (T n) (K n)) :
    LocallyFinite T := by
  intro x
  obtain ⟨N, hxN⟩ := hKcov x
  refine ⟨interior (K (N + 1)), isOpen_interior.mem_nhds (hKint N hxN), ?_⟩
  have hmono : ∀ m, K m ⊆ K (m + 1) := fun m => (hKint m).trans interior_subset
  have hKmono : ∀ {m n : ℕ}, m ≤ n → K m ⊆ K n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact subset_rfl
    | succ k _ ih => exact ih.trans (hmono k)
  apply Set.Finite.subset (Set.finite_lt_nat (N + 1))
  intro n hn
  by_contra hlt
  have hge : N + 1 ≤ n := Nat.le_of_not_lt hlt
  obtain ⟨y, hyT, hyU⟩ := hn
  have hyK : y ∈ K n := hKmono hge (interior_subset hyU)
  exact (Set.disjoint_left.mp (hT n)) hyT hyK

/-- Adding one more tube preserves local finiteness (the inductive bookkeeping of the p. 308
construction). -/
lemma locallyFinite_option_insert
    {M : Type*} [TopologicalSpace M] {ι : Type*} {f : ι → Set M}
    (hlf : LocallyFinite f) (s : Set M) :
    LocallyFinite (fun i : Option ι => match i with | none => s | some j => f j) := by
  intro x
  obtain ⟨U, hU, hfin⟩ := hlf x
  refine ⟨U, hU, ?_⟩
  have hfin' : ({none} ∪ Option.some '' {i : ι | (f i ∩ U).Nonempty}).Finite :=
    (hfin.image some).insert none
  apply Set.Finite.subset hfin'
  intro i hi
  cases i with
  | none => exact Set.mem_union_left _ (Set.mem_singleton none)
  | some j =>
    have hj : (f j ∩ U).Nonempty := hi
    exact Set.mem_union_right _ ⟨j, hj, rfl⟩

/-- Adding one more tube disjoint from all previous ones preserves pairwise disjointness. -/
lemma pairwiseDisjoint_option_insert
    {M : Type*} [TopologicalSpace M] {ι : Type*} {f : ι → Set M}
    (hdisj : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    {s : Set M} (hs : ∀ i, Disjoint s (f i)) :
    ∀ i j : Option ι, i ≠ j →
      Disjoint (match i with | none => s | some k => f k)
        (match j with | none => s | some k => f k) := by
  intro i j hij
  rcases i with _ | i <;> rcases j with _ | j
  · exact absurd rfl hij
  · exact hs j
  · exact (hs i).symm
  · exact hdisj i j (fun h => hij (congrArg some h))

/-- **The inductive step of the p. 308 construction at the datum level.**  Given a tube datum
and one more tube with its own coordinate, disc, interior and collar data, disjoint from the
family, the enlarged family is again a tube datum.  The only remaining geometric obligation is
the existence of that one new tube at each stage. -/
noncomputable def TubeFamilyData.insert
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (data : TubeFamilyData M k ι)
    (T₀ D₀ : Set M) (hclosed₀ : IsClosed T₀) (hDsub₀ : D₀ ⊆ T₀)
    (e₀ : T₀ ≃ₜ ↥(HalfSpace k))
    (hdisc₀ : e₀ '' (Subtype.val ⁻¹' D₀) = modelDisc k)
    (hint₀ : InteriorMatching e₀)
    (hfront₀ : ∀ y : T₀, (y : M) ∈ frontier T₀ →
      ((e₀ y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4)
    (hdisj₀ : ∀ i, Disjoint T₀ (data.T i)) :
    TubeFamilyData M k (Option ι) where
  T := fun i => match i with | none => T₀ | some j => data.T j
  D := fun i => match i with | none => D₀ | some j => data.D j
  hclosed := by
    intro i
    cases i with
    | none => exact hclosed₀
    | some j => exact data.hclosed j
  hdisj := by
    intro i j hij
    exact pairwiseDisjoint_option_insert (f := data.T) data.hdisj hdisj₀ i j hij
  hlf := locallyFinite_option_insert data.hlf T₀
  hDsub := by
    intro i
    cases i with
    | none => exact hDsub₀
    | some j => exact data.hDsub j
  e := fun i => match i with | none => e₀ | some j => data.e j
  hdisc := by
    intro i
    cases i with
    | none => exact hdisc₀
    | some j => exact data.hdisc j
  hint := by
    intro i
    cases i with
    | none => exact hint₀
    | some j => exact data.hint j
  hfront := by
    intro i
    cases i with
    | none => exact hfront₀
    | some j => exact data.hfront j

/-- The empty tube datum (the base case of the p. 308 induction). -/
noncomputable def TubeFamilyData.empty (M : Type*) [TopologicalSpace M] (k : ℕ) :
    TubeFamilyData M k Empty where
  T := fun i => nomatch i
  D := fun i => nomatch i
  hclosed := fun i => nomatch i
  hdisj := fun i => nomatch i
  hlf := by
    intro _
    exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩
  hDsub := fun i => nomatch i
  e := fun i => nomatch i
  hdisc := fun i => nomatch i
  hint := fun i => nomatch i
  hfront := fun i => nomatch i

/-- **Refined local-finiteness criterion matching Lashof p. 308.**  Each tube consists of a
head `H n` (the prescribed disc) together with a tail avoiding the exhaustion set `K n`;
if the heads are locally finite and `K` is a covering exhaustion, then the tubes are locally
finite.  This does not require the whole tube to avoid `K n` (impossible for a tube starting at
a point of `K n`). -/
lemma locallyFinite_of_heads_and_tails
    {M : Type*} [TopologicalSpace M] {T H K : ℕ → Set M}
    (hT : ∀ n, T n ⊆ H n ∪ (K n)ᶜ)
    (hheads : LocallyFinite H)
    (hKcov : ∀ x : M, ∃ n, x ∈ K n)
    (hKint : ∀ n, K n ⊆ interior (K (n + 1))) :
    LocallyFinite T := by
  intro x
  obtain ⟨V, hVmem, hVfin⟩ := hheads x
  obtain ⟨N, hxN⟩ := hKcov x
  refine ⟨V ∩ interior (K (N + 1)), Filter.inter_mem hVmem (isOpen_interior.mem_nhds (hKint N hxN)), ?_⟩
  have hmono : ∀ m, K m ⊆ K (m + 1) := fun m => (hKint m).trans interior_subset
  have hKmono : ∀ {m n : ℕ}, m ≤ n → K m ⊆ K n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact subset_rfl
    | succ k _ ih => exact ih.trans (hmono k)
  have hfin : ({n : ℕ | n < N + 1} ∪ {n : ℕ | (H n ∩ V).Nonempty}).Finite :=
    (Set.finite_lt_nat (N + 1)).union hVfin
  apply Set.Finite.subset hfin
  intro n hn
  by_contra hmem
  rw [Set.mem_union, not_or] at hmem
  obtain ⟨hge, hHM⟩ := hmem
  have hge' : N + 1 ≤ n := Nat.le_of_not_lt hge
  obtain ⟨y, hyT, hyV, hyK⟩ := hn
  have hyKn : y ∈ K n := hKmono hge' (interior_subset hyK)
  have hy : y ∈ H n ∪ (K n)ᶜ := hT n hyT
  rcases hy with hyH | hyKc
  · exact hHM ⟨y, hyH, hyV⟩
  · exact hyKc hyKn

/-- A ball lying in a slab, when its centre plus radius stays below the slab boundary. -/
theorem ball_subset_slab {k : ℕ} {p : ℝ × EuclideanSpace ℝ (Fin k)} {ρ c : ℝ}
    (h : p.1 + ρ ≤ c) : Metric.ball p ρ ⊆ {x : ℝ × EuclideanSpace ℝ (Fin k) | x.1 ≤ c} := by
  intro x hx
  have hxdist : dist x p < ρ := Metric.mem_ball.mp hx
  have hcoord : dist x.1 p.1 ≤ dist x p := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hlt : x.1 < p.1 + ρ := by
    have habs : |x.1 - p.1| < ρ := lt_of_le_of_lt (by simpa [Real.dist_eq] using hcoord) hxdist
    rw [abs_lt] at habs
    linarith [habs.2]
  show x.1 ≤ c
  linarith

/-- A slab avoids an obstacle that lies strictly beyond its boundary. -/
theorem slab_disjoint_of_subset {k : ℕ} {K : Set (ℝ × EuclideanSpace ℝ (Fin k))} {c : ℝ}
    (h : ∀ x ∈ K, c < x.1) : Disjoint {x : ℝ × EuclideanSpace ℝ (Fin k) | x.1 ≤ c} K := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact absurd (h x hx2) (not_lt.mpr hx1)

section EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Separating functional for a compact obstacle.**  If `p` is outside the closed convex
hull of a nonempty set `K`, there is a unit normal `n` and `d > 0` with
`d ≤ ⟪x - p, n⟫` for every `x ∈ K`.  Proof: take the nearest point `q` of the closed convex
hull and use the variational inequality.  (If `p` is *inside* the convex hull, no such
half-space exists; the hypothesis is sharp.) -/
theorem exists_separating_functional
    {K : Set E} (hKne : K.Nonempty) {p : E} (hp : p ∉ closedConvexHull ℝ K) :
    ∃ n : E, ‖n‖ = 1 ∧ ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, d ≤ ⟪x - p, n⟫_ℝ := by
  have hCne : (closedConvexHull ℝ K).Nonempty := hKne.mono ((closedConvexHull ℝ).le_closure K)
  have hCconv : Convex ℝ (closedConvexHull ℝ K) := convex_closedConvexHull
  have hCclosed : IsClosed (closedConvexHull ℝ K) := isClosed_closedConvexHull
  obtain ⟨q, hqC, hqmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hCne hCclosed.isComplete hCconv p
  have hpq : p ≠ q := fun h => hp (h ▸ hqC)
  have hdpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hqp : (0 : ℝ) < ‖q - p‖ := by rw [norm_sub_rev]; exact hdpos
  refine ⟨(‖q - p‖)⁻¹ • (q - p), ?_, ‖q - p‖ / 2, by linarith, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hqp.ne']
  · intro x hx
    have hxC : x ∈ closedConvexHull ℝ K := (closedConvexHull ℝ).le_closure K hx
    have hvar : ⟪p - q, x - q⟫_ℝ ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hCconv hqC).mp hqmin x hxC
    have hinner : ⟪x - p, q - p⟫_ℝ = ⟪x - q, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
      rw [show x - p = (x - q) + (q - p) by abel]
      rw [inner_add_left, real_inner_self_eq_norm_sq]
    have hnonneg : 0 ≤ ⟪x - q, q - p⟫_ℝ := by
      rw [real_inner_comm] at hvar
      rw [show q - p = -(p - q) by abel, inner_neg_right]
      linarith
    have hnormpos : 0 < ‖q - p‖ := by rwa [norm_sub_rev]
    have hdecomp : ⟪x - p, (‖q - p‖)⁻¹ • (q - p)⟫_ℝ =
        (‖q - p‖)⁻¹ * ⟪x - p, q - p⟫_ℝ := by
      rw [inner_smul_right]
    have hsplit : (‖q - p‖)⁻¹ * (⟪x - q, q - p⟫_ℝ + ‖q - p‖ ^ 2) =
        (‖q - p‖)⁻¹ * ⟪x - q, q - p⟫_ℝ + ‖q - p‖ := by
      rw [mul_add]
      congr 1
      have hne : ‖q - p‖ ≠ 0 := hnormpos.ne'
      field_simp
    rw [hdecomp, hinner, hsplit]
    have h1 : 0 ≤ (‖q - p‖)⁻¹ * ⟪x - q, q - p⟫_ℝ :=
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hnonneg
    linarith

omit [CompleteSpace E] in
/-- A ball is contained in a half-space bounded by a unit normal. -/
theorem halfspace_contains_ball {p n : E} (hn : ‖n‖ = 1) {r : ℝ} :
    Metric.ball p r ⊆ {x : E | ⟪x - p, n⟫_ℝ ≤ r} := by
  intro x hx
  have hdist : ‖x - p‖ < r := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hx
  calc ⟪x - p, n⟫_ℝ ≤ ‖x - p‖ * ‖n‖ := real_inner_le_norm _ _
    _ = ‖x - p‖ := by rw [hn, mul_one]
    _ ≤ r := le_of_lt hdist

omit [CompleteSpace E] in
/-- A ball is disjoint from an obstacle lying strictly beyond a half-space boundary. -/
theorem halfspace_disjoint_obstacle {K : Set E} {p n : E} {d r : ℝ} (hn : ‖n‖ = 1)
    (hr : r < d) (hK : ∀ x ∈ K, d ≤ ⟪x - p, n⟫_ℝ) :
    Disjoint (Metric.ball p r) K := by
  rw [Set.disjoint_left]
  intro x hxball hxK
  have hdist : ‖x - p‖ < r := by
    rw [← dist_eq_norm]
    exact Metric.mem_ball.mp hxball
  have hle : ⟪x - p, n⟫_ℝ ≤ ‖x - p‖ := by
    calc ⟪x - p, n⟫_ℝ ≤ ‖x - p‖ * ‖n‖ := real_inner_le_norm _ _
      _ = ‖x - p‖ := by rw [hn, mul_one]
  linarith [hK x hxK]

/-- **Euclidean compact-obstacle tube, set geometry.**  If `p` is outside the closed convex
hull of a nonempty `K`, there is a unit normal `n` and radius `r > 0` such that the closed
half-space `{⟪x - p, n⟫ ≤ r}` contains the ball around `p` of radius `r` and is disjoint from
`K`.  The half-space is the tube `T`; the missing ingredient for the full `TubeFamilyData`
entry is only its homeomorphism to `H^k`. -/
theorem exists_halfspace_tube_avoiding
    {K : Set E} (hKne : K.Nonempty) {p : E} (hp : p ∉ closedConvexHull ℝ K) :
    ∃ n : E, ‖n‖ = 1 ∧ ∃ r : ℝ, 0 < r ∧
      Metric.ball p r ⊆ {x : E | ⟪x - p, n⟫_ℝ ≤ r} ∧
      Disjoint (Metric.ball p r) K := by
  obtain ⟨n, hn, d, hd, hK⟩ := exists_separating_functional hKne hp
  refine ⟨n, hn, d / 2, by linarith, halfspace_contains_ball hn, ?_⟩
  exact halfspace_disjoint_obstacle hn (by linarith) hK

/-- **Orthogonal decomposition along a unit vector.**  Every vector splits as
`x = ⟪n, x⟫ • n + (x - ⟪n, x⟫ • n)` with the second summand orthogonal to `n`; this is a
homeomorphism `E ≃ₜ ℝ × (ℝ ∙ n)ᗮ` (not an isometry, because the product carries the sup
norm).  It is the first half of the half-space coordinate needed for L1. -/
noncomputable def orthonormalSplitHomeomorph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : E} (hn : ‖n‖ = 1) :
    E ≃ₜ ℝ × ((ℝ ∙ n)ᗮ : Submodule ℝ E) where
  toFun x := (⟪n, x⟫_ℝ, ⟨x - ⟪n, x⟫_ℝ • n, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring⟩)
  invFun q := (q.2 : E) + q.1 • n
  left_inv x := by
    simp only
    abel
  right_inv q := by
    have hq : ⟪n, (q.2 : E)⟫_ℝ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp q.2.2
    have hinner : ⟪n, (q.2 : E) + q.1 • n⟫_ℝ = q.1 := by
      rw [inner_add_right, hq, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring
    apply Prod.ext
    · exact hinner
    · apply Subtype.ext
      change ((q.2 : E) + q.1 • n) - ⟪n, (q.2 : E) + q.1 • n⟫_ℝ • n = (q.2 : E)
      rw [hinner]
      abel
  continuous_toFun := by
    have h1 : Continuous (fun x : E => ⟪n, x⟫_ℝ) :=
      continuous_inner.comp (continuous_const.prodMk continuous_id)
    refine Continuous.prodMk h1 ?_
    exact Continuous.subtype_mk (continuous_id.sub (h1.smul continuous_const)) (fun x => by
      change x - ⟪n, x⟫_ℝ • n ∈ (ℝ ∙ n)ᗮ
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      ring)
  continuous_invFun := by
    apply Continuous.add
    · exact continuous_subtype_val.comp continuous_snd
    · exact continuous_fst.smul continuous_const

/-- The orthogonal complement of a unit vector in a `(k+1)`-dimensional real inner product
space is homeomorphic to `ℝ^k` (via a linear equivalence of equal finrank and the
finite-dimensional linear homeomorphism). -/
noncomputable def orthComplementHomeomorph
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} {k : ℕ} (hn : ‖n‖ = 1) (hk : finrank ℝ E = k + 1) :
    ((ℝ ∙ n)ᗮ : Submodule ℝ E) ≃ₜ EuclideanSpace ℝ (Fin k) := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  have hspan : finrank ℝ (ℝ ∙ n) = 1 := finrank_span_singleton hn0
  have horth : finrank ℝ ((ℝ ∙ n)ᗮ) = k := by
    have h := (ℝ ∙ n).finrank_add_finrank_orthogonal
    omega
  let e : ((ℝ ∙ n)ᗮ : Submodule ℝ E) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [horth, finrank_euclideanSpace_fin])
  exact e.toContinuousLinearEquiv.toHomeomorph

/-- The ambient half-space coordinate: translate by `-p`, split along `n`, identify the
orthogonal complement with `ℝ^k`, and flip the first coordinate by `r`.  It sends the
half-space `{x | ⟪x - p, n⟫ ≤ r}` onto the closed positive half-space. -/
noncomputable def halfspaceCoordinateAmbient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    E ≃ₜ ℝ × EuclideanSpace ℝ (Fin k) :=
  (Homeomorph.addRight (-p)).trans
    ((orthonormalSplitHomeomorph hn).trans
      ((Homeomorph.prodCongr (Homeomorph.refl ℝ) (orthComplementHomeomorph hn hk)).trans
        (Homeomorph.prodCongr
          ((Homeomorph.neg ℝ).trans (Homeomorph.addRight r))
          (Homeomorph.refl (EuclideanSpace ℝ (Fin k))))))

/-- The first coordinate of the ambient half-space coordinate is `r - ⟪x - p, n⟫`. -/
theorem halfspaceCoordinateAmbient_fst
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) (x : E) :
    ((halfspaceCoordinateAmbient hn hk p r) x).1 = r - ⟪x - p, n⟫_ℝ := by
  simp [halfspaceCoordinateAmbient, Homeomorph.trans_apply, Homeomorph.addRight]
  rw [show ((orthonormalSplitHomeomorph hn) (x + -p)).1 = ⟪n, x + -p⟫_ℝ from rfl,
    real_inner_comm]
  simp only [sub_eq_add_neg]
  ring

/-- Membership in the closed positive half-space under the ambient coordinate. -/
theorem halfspaceCoordinateAmbient_mem
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) (x : E) :
    ⟪x - p, n⟫_ℝ ≤ r ↔ ((halfspaceCoordinateAmbient hn hk p r) x) ∈ HalfSpace k := by
  change ⟪x - p, n⟫_ℝ ≤ r ↔ (0 : ℝ) ≤ ((halfspaceCoordinateAmbient hn hk p r) x).1
  rw [halfspaceCoordinateAmbient_fst hn hk p r x]
  constructor <;> intro h <;> linarith

/-- **The half-space tube coordinate.**  The half-space `{x | ⟪x - p, n⟫ ≤ r}` is
homeomorphic to the model half-space `H^k` by the ambient coordinate restricted. -/
noncomputable def halfspaceCoordinate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    ↥{x : E | ⟪x - p, n⟫_ℝ ≤ r} ≃ₜ ↥(HalfSpace k) :=
  (halfspaceCoordinateAmbient hn hk p r).subtype
    (fun x => halfspaceCoordinateAmbient_mem hn hk p r x)

/-- The interior of the closed positive half-space is the open positive half-space. -/
lemma interior_halfSpace (k : ℕ) :
    interior (HalfSpace k) = {p : ℝ × EuclideanSpace ℝ (Fin k) | 0 < p.1} := by
  have h : HalfSpace k = Prod.fst ⁻¹' (Ici (0 : ℝ)) := rfl
  rw [h, ← IsOpenMap.preimage_interior_eq_interior_preimage (f := Prod.fst)
    isOpenMap_fst continuous_fst (Ici (0 : ℝ)), interior_Ici]
  rfl

/-- The frontier of the closed positive half-space is the hyperplane `{p.1 = 0}`. -/
lemma frontier_halfSpace (k : ℕ) :
    frontier (HalfSpace k) = {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 = 0} := by
  have hclosed : IsClosed (HalfSpace k) :=
    isClosed_le continuous_const continuous_fst
  rw [frontier, hclosed.closure_eq, interior_halfSpace]
  ext p
  constructor
  · rintro ⟨h0, hlt⟩
    have h0' : (0 : ℝ) ≤ p.1 := h0
    exact le_antisymm (le_of_not_gt hlt) h0'
  · intro hp
    refine ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ p.1
      rw [hp]
    · change ¬ (0 : ℝ) < p.1
      rw [hp]
      exact lt_irrefl 0

/-- The closed half-space `{x | ⟪x - p, n⟫ ≤ r}` is the preimage of the model half-space
under the ambient coordinate. -/
theorem tube_eq_preimage_halfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    {x : E | ⟪x - p, n⟫_ℝ ≤ r} =
      (halfspaceCoordinateAmbient hn hk p r) ⁻¹' HalfSpace k := by
  ext x
  exact halfspaceCoordinateAmbient_mem hn hk p r x

/-- Interior of the tube, transferred from the model half-space. -/
theorem interior_tube
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    interior {x : E | ⟪x - p, n⟫_ℝ ≤ r} =
      {x : E | 0 < ((halfspaceCoordinateAmbient hn hk p r) x).1} := by
  rw [tube_eq_preimage_halfSpace hn hk p r,
    ← (halfspaceCoordinateAmbient hn hk p r).preimage_interior, interior_halfSpace]
  rfl

/-- Frontier of the tube, transferred from the model half-space. -/
theorem frontier_tube
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    frontier {x : E | ⟪x - p, n⟫_ℝ ≤ r} =
      {x : E | ((halfspaceCoordinateAmbient hn hk p r) x).1 = 0} := by
  rw [tube_eq_preimage_halfSpace hn hk p r,
    ← (halfspaceCoordinateAmbient hn hk p r).preimage_frontier, frontier_halfSpace]
  rfl

/-- **L1 assembled: the Euclidean compact-obstacle tube datum.**  For a unit vector `n`, a
point `p`, a real `r`, the half-space tube `{⟪x - p, n⟫ ≤ r}` with the half-space coordinate
and the disc defined as the preimage of `modelDisc` is a single-tube `TubeFamilyData`.  (The
obstacle avoidance is the separate set-geometry lemma.) -/
noncomputable def singleTubeData
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    TubeFamilyData E k Unit where
  T := fun _ => {x : E | ⟪x - p, n⟫_ℝ ≤ r}
  D := fun _ => (halfspaceCoordinateAmbient hn hk p r) ⁻¹' modelDisc k
  hclosed := by
    intro _
    have hcont : Continuous (fun x : E => ⟪x - p, n⟫_ℝ) :=
      continuous_inner.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    exact isClosed_le hcont continuous_const
  hdisj := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  hlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  hDsub := by
    intro _ x hx
    rw [tube_eq_preimage_halfSpace hn hk p r]
    show (halfspaceCoordinateAmbient hn hk p r) x ∈ HalfSpace k
    have h1 : (0 : ℝ) ≤ ((halfspaceCoordinateAmbient hn hk p r) x).1 := by
      have := modelDisc_first_ge hx
      linarith
    exact h1
  e := fun _ => halfspaceCoordinate hn hk p r
  hdisc := by
    intro _
    ext m
    constructor
    · rintro ⟨q, ⟨y, hyD, hyq⟩, hqm⟩
      rw [← hqm, ← hyq]
      exact hyD
    · intro hm
      have hmH : m ∈ HalfSpace k := by
        have h1 := modelDisc_first_ge hm
        show (0 : ℝ) ≤ m.1
        linarith
      let y : ↥{x : E | ⟪x - p, n⟫_ℝ ≤ r} :=
        ⟨(halfspaceCoordinateAmbient hn hk p r).symm m, by
          rw [tube_eq_preimage_halfSpace hn hk p r]
          show (halfspaceCoordinateAmbient hn hk p r)
              ((halfspaceCoordinateAmbient hn hk p r).symm m) ∈ HalfSpace k
          rw [(halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m]
          exact hmH⟩
      refine ⟨halfspaceCoordinate hn hk p r y, ⟨y, ?_, rfl⟩, ?_⟩
      · show (halfspaceCoordinateAmbient hn hk p r) (y : E) ∈ modelDisc k
        change (halfspaceCoordinateAmbient hn hk p r)
          ((halfspaceCoordinateAmbient hn hk p r).symm m) ∈ modelDisc k
        rw [(halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m]
        exact hm
      · change ((halfspaceCoordinateAmbient hn hk p r)
          ((halfspaceCoordinateAmbient hn hk p r).symm m)) = m
        exact (halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m
  hint := by
    intro _
    intro y
    rw [interior_tube hn hk p r]
    change 0 < ((halfspaceCoordinateAmbient hn hk p r) (y : E)).1 ↔
      0 < (((halfspaceCoordinate hn hk p r) y : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1
    rfl
  hfront := by
    intro _ y hy
    rw [frontier_tube hn hk p r] at hy
    have h0 : (((halfspaceCoordinate hn hk p r) y : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1 = 0 := by
      change ((halfspaceCoordinateAmbient hn hk p r) (y : E)).1 = 0
      exact hy
    rw [h0]
    norm_num

/-- A closed half-space tube avoids an obstacle lying strictly beyond its boundary. -/
theorem tube_disjoint_obstacle
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {p n : E} {d r : ℝ}
    (hr : r < d) (hK : ∀ x ∈ K, d ≤ ⟪x - p, n⟫_ℝ) :
    Disjoint {x : E | ⟪x - p, n⟫_ℝ ≤ r} K := by
  rw [Set.disjoint_left]
  intro x hxT hxK
  exact absurd (hK x hxK) (not_le.mpr (lt_of_le_of_lt hxT hr))

/-- **L1 complete: a single-tube `TubeFamilyData` avoiding a compact obstacle.**  For a point
`p` outside the closed convex hull of a nonempty set `K` in a `(k+1)`-dimensional real inner
product space, there is a half-space tube datum whose tube avoids `K`. -/
theorem exists_singleTubeData_avoiding
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] {k : ℕ} (hk : finrank ℝ E = k + 1)
    {K : Set E} (hKne : K.Nonempty) {p : E} (hp : p ∉ closedConvexHull ℝ K) :
    ∃ (n : E) (hn : ‖n‖ = 1) (r : ℝ), 0 < r ∧
      Disjoint ((singleTubeData hn hk p r).T ()) K := by
  obtain ⟨n, hn, d, hd, hK⟩ := exists_separating_functional hKne hp
  exact ⟨n, hn, d / 2, by linarith, tube_disjoint_obstacle (by linarith) hK⟩

/-- **Expansion of a pairwise disjoint locally finite closed family to locally finite open
corridors** (in a paracompact space).  This is the topological half of the p. 308 tube local
finiteness: put each tube inside its corridor, and the tube family is locally finite by
`LocallyFinite.subset`.  It is derived from Mathlib's paracompact `precise_refinement` applied
to the open cover `u i = M \ ⋃_{j ≠ i} S j` (which is a cover exactly because the family is
pairwise disjoint). -/
theorem exists_locallyFinite_open_superset
    {M : Type*} [TopologicalSpace M] [ParacompactSpace M]
    {ι : Type*} (S : ι → Set M)
    (hclosed : ∀ i, IsClosed (S i)) (hlf : LocallyFinite S)
    (hdisj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) :
    ∃ U : ι → Set M, (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧ LocallyFinite U := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun i => (hι.false i).elim, ?_, ?_, ?_⟩
    · intro i; exact (hι.false i).elim
    · intro i; exact (hι.false i).elim
    · intro x
      exact ⟨univ, Filter.univ_mem, Set.toFinite _⟩
  · let u : ι → Set M := fun i => (⋃ j ∈ {j | j ≠ i}, S j)ᶜ
    have hu_closed : ∀ i, IsClosed (⋃ j ∈ {j | j ≠ i}, S j) := by
      intro i
      have hsub : LocallyFinite (fun j : {j : ι // j ≠ i} => S j) :=
        hlf.comp_injective Subtype.val_injective
      have := hsub.isClosed_iUnion (fun j => hclosed j)
      simpa [iUnion_subtype] using this
    have hu_open : ∀ i, IsOpen (u i) := fun i => (hu_closed i).isOpen_compl
    have hu_cover : ⋃ i, u i = univ := by
      apply eq_univ_of_forall
      intro x
      by_cases hx : ∃ i, x ∈ S i
      · obtain ⟨i, hxi⟩ := hx
        have hxnot : ∀ j, j ≠ i → x ∉ S j := fun j hj =>
          (Set.disjoint_left.mp (hdisj i j (Ne.symm hj))) hxi
        have hmem : x ∈ u i := by
          simp only [u, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_setOf_eq, exists_prop,
            not_exists, not_and]
          exact fun j hj => hxnot j hj
        exact mem_iUnion.mpr ⟨i, hmem⟩
      · push_neg at hx
        exact mem_iUnion.mpr ⟨Classical.arbitrary ι, by simp [u, hx]⟩
    obtain ⟨U, hUopen, hUcover, hUlf, hUsub⟩ := precise_refinement u hu_open hu_cover
    refine ⟨U, hUopen, ?_, hUlf⟩
    intro i x hxS
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hUcover ▸ mem_univ x)
    have hki : k = i := by
      by_contra hne
      have hxIn : x ∈ ⋃ j ∈ {j | j ≠ k}, S j :=
        mem_iUnion₂.mpr ⟨i, by simp [Ne.symm hne], hxS⟩
      exact (hUsub k hxk) hxIn
    rwa [hki] at hxk

/-- **Per-tube chart contract.**  A closed tube in a manifold, a prescribed disc, a half-space
coordinate and the three matching properties.  This is exactly the per-tube output a p. 308
producer must supply; the packaging into `TubeFamilyData` is then generic
(`TubeChart.toTubeFamilyData`). -/
structure TubeChart (M : Type*) [TopologicalSpace M] (k : ℕ) where
  /-- the closed tube -/
  T : Set M
  /-- the prescribed disc -/
  D : Set M
  hclosed : IsClosed T
  hDsub : D ⊆ T
  /-- the half-space coordinate -/
  e : ↥T ≃ₜ ↥(HalfSpace k)
  hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k
  hint : InteriorMatching e
  hfront : ∀ y : ↥T, (y : M) ∈ frontier T →
    ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)).1 < 1 / 4

/-- The single-tube `TubeFamilyData` assembled from a `TubeChart`. -/
noncomputable def TubeChart.toTubeFamilyData
    {M : Type*} [TopologicalSpace M] {k : ℕ} (C : TubeChart M k) :
    TubeFamilyData M k Unit where
  T := fun _ => C.T
  D := fun _ => C.D
  hclosed := fun _ => C.hclosed
  hdisj := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  hlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩
  hDsub := fun _ => C.hDsub
  e := fun _ => C.e
  hdisc := fun _ => C.hdisc
  hint := fun _ => C.hint
  hfront := fun _ y hy => C.hfront y hy

/-- The Euclidean compact-obstacle tube as a `TubeChart`. -/
noncomputable def singleTubeChart
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    TubeChart E k where
  T := (singleTubeData hn hk p r).T ()
  D := (singleTubeData hn hk p r).D ()
  hclosed := (singleTubeData hn hk p r).hclosed ()
  hDsub := (singleTubeData hn hk p r).hDsub ()
  e := (singleTubeData hn hk p r).e ()
  hdisc := (singleTubeData hn hk p r).hdisc ()
  hint := (singleTubeData hn hk p r).hint ()
  hfront := (singleTubeData hn hk p r).hfront ()

/-- **End-to-end p. 309 theorem from per-tube charts.**  Given a χ-indexed family of
`TubeChart`s that is pairwise disjoint and locally finite, the simultaneous isotopy of p. 309
exists: a continuous isotopy through open embeddings, starting at the identity, whose time-one
image misses the union of the prescribed discs.  The model push is the compiled strict
half-space push.  The only remaining geometric input is therefore the production of such a
chart family (disjointness and local finiteness included). -/
theorem lashof_p309_from_tube_charts
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (charts : ι → TubeChart M k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (charts i).T (charts j).T)
    (hlf : LocallyFinite fun i => (charts i).T) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (charts i).D) := by
  let data : TubeFamilyData M k ι :=
    { T := fun i => (charts i).T
      D := fun i => (charts i).D
      hclosed := fun i => (charts i).hclosed
      hdisj := hdisj
      hlf := hlf
      hDsub := fun i => (charts i).hDsub
      e := fun i => (charts i).e
      hdisc := fun i => (charts i).hdisc
      hint := fun i => (charts i).hint
      hfront := fun i => (charts i).hfront }
  obtain ⟨Φ, hcont, h0, hemb, hfix, hmap, hint, hdisc⟩ := exists_halfspace_push_strict k
  exact lashof_p309_reduction data Φ hcont hmap hfix hemb h0 hint hdisc

/-- **Concrete Euclidean instance of the end-to-end theorem.**  For the L1 half-space tube
through `p` with normal `n`, the p. 309 simultaneous isotopy exists and omits the tube's
prescribed disc.  This exhibits the whole chain on a real geometric instance. -/
theorem euclidean_p309_instance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    ∃ Ψ : C(unitInterval × E, E),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (singleTubeChart hn hk p r).D := by
  have h := lashof_p309_from_tube_charts (fun _ : Unit => singleTubeChart hn hk p r)
    (by
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij)
    (by
      intro x
      exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩)
  simpa [iUnion_const] using h

/-- **Chart-to-coordinate bridge (L4-c′ constructive step).**  If a chart
`φ : ↥U ≃ₜ ℝ × ℝ^k` on an open set `U ⊆ M` maps the tube `T ⊆ U` exactly onto the closed
half-space, then `T` carries the half-space coordinate.  This is how a producer with a
locally flat chart obtains `TubeChart.e`; the remaining producer input is the locally flat
chart itself. -/
noncomputable def halfspaceCoordinateOfChart
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T) :
    ↥T ≃ₜ ↥(HalfSpace k) := by
  let f : ↥T → ↥(HalfSpace k) := fun x => ⟨φ ⟨x.1, hTU x.2⟩, hT x⟩
  let g : ↥(HalfSpace k) → ↥T := fun y =>
    ⟨((φ.symm (y : ℝ × EuclideanSpace ℝ (Fin k)) : ↥U) : M),
      hcov (φ.symm (y : ℝ × EuclideanSpace ℝ (Fin k))) (by
        rw [φ.apply_symm_apply]
        exact y.2)⟩
  have hf : Continuous f := by
    fun_prop
  have hg : Continuous g := by
    fun_prop
  have hleft : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    change ((φ.symm (φ ⟨x.1, hTU x.2⟩) : ↥U) : M) = x.1
    rw [show φ.symm (φ ⟨x.1, hTU x.2⟩) = ⟨x.1, hTU x.2⟩ from
      φ.symm_apply_apply ⟨x.1, hTU x.2⟩]
  have hright : Function.RightInverse g f := by
    intro y
    apply Subtype.ext
    change φ ⟨(g y).1, hTU (g y).2⟩ = (y : ℝ × EuclideanSpace ℝ (Fin k))
    rw [show (⟨(g y).1, hTU (g y).2⟩ : ↥U) = φ.symm (y : ℝ × EuclideanSpace ℝ (Fin k)) from
      Subtype.ext rfl]
    exact φ.apply_symm_apply _
  exact ⟨⟨f, g, hleft, hright⟩, hf, hg⟩

/-- **Interior of a chart half-space tube.**  For a chart `φ` on an open `U` and a tube `T`
that is exactly the half-space preimage, a point of `T` is interior iff its chart coordinate
has positive first component. -/
theorem mem_interior_of_chart_iff
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T) (y : ↥T) :
    (y : M) ∈ interior T ↔
      0 < ((halfspaceCoordinateOfChart φ hTU hT hcov y : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1 := by
  constructor
  · intro hy
    obtain ⟨V, hVT, hVopen, hyV⟩ := mem_interior.mp hy
    have hV'open : IsOpen {u : ↥U | (u : M) ∈ V} :=
      hVopen.preimage continuous_subtype_val
    have hyV' : (⟨y.1, hTU y.2⟩ : ↥U) ∈ {u : ↥U | (u : M) ∈ V} := hyV
    have hWopen : IsOpen (φ '' {u : ↥U | (u : M) ∈ V}) := φ.isOpenMap _ hV'open
    have hyW : φ ⟨y.1, hTU y.2⟩ ∈ φ '' {u : ↥U | (u : M) ∈ V} :=
      ⟨⟨y.1, hTU y.2⟩, hyV', rfl⟩
    have hWH : φ '' {u : ↥U | (u : M) ∈ V} ⊆ HalfSpace k := by
      rintro w ⟨u, huV, rfl⟩
      have huT : (u : M) ∈ T := hVT huV
      have hφ : φ u ∈ HalfSpace k := by
        have := hT ⟨u.1, huT⟩
        rwa [show (⟨u.1, hTU huT⟩ : ↥U) = u from Subtype.ext rfl] at this
      exact hφ
    have hinter : φ ⟨y.1, hTU y.2⟩ ∈ interior (HalfSpace k) :=
      mem_interior.mpr ⟨_, hWH, hWopen, hyW⟩
    rw [interior_halfSpace] at hinter
    exact hinter
  · intro hy
    have hφint : φ ⟨y.1, hTU y.2⟩ ∈ interior (HalfSpace k) := by
      rw [interior_halfSpace]
      exact hy
    obtain ⟨W, hWH, hWopen, hyW⟩ := mem_interior.mp hφint
    have hV'open : IsOpen (φ.symm '' W) := φ.symm.isOpenMap _ hWopen
    have hyV' : (⟨y.1, hTU y.2⟩ : ↥U) ∈ φ.symm '' W :=
      ⟨φ ⟨y.1, hTU y.2⟩, hyW, φ.symm_apply_apply _⟩
    obtain ⟨O, hOopen, hOV'⟩ := isOpen_induced_iff.mp hV'open
    refine mem_interior.mpr ⟨O ∩ U, ?_, hOopen.inter hU, ?_⟩
    · intro z hz
      obtain ⟨hzO, hzU⟩ := hz
      have hzV' : (⟨z, hzU⟩ : ↥U) ∈ φ.symm '' W := by
        rw [← hOV']
        exact hzO
      obtain ⟨w, hwW, hwφ⟩ := hzV'
      have hφz : φ ⟨z, hzU⟩ = w := by
        rw [← hwφ, φ.apply_symm_apply]
      have : φ ⟨z, hzU⟩ ∈ HalfSpace k := by rw [hφz]; exact hWH hwW
      exact hcov ⟨z, hzU⟩ this
    · exact ⟨by rw [← hOV'] at hyV'; exact hyV', hTU y.2⟩

/-- **A full `TubeChart` from a local chart.**  A producer supplies a chart
`φ : ↥U ≃ₜ ℝ × ℝ^k` on an open set `U`, a closed tube `T ⊆ U` that is exactly the half-space
preimage, a disc `D ⊆ T` whose chart image is `modelDisc`, and the disc-matching proof.  The
interior matching and the boundary collar are then **automatic**
(`mem_interior_of_chart_iff`), because the chart identifies the tube with the half-space. -/
noncomputable def TubeChart.ofChart
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U) (hTclosed : IsClosed T)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T)
    (D : Set M) (hDsub : D ⊆ T)
    (hdisc : (halfspaceCoordinateOfChart φ hTU hT hcov) '' (Subtype.val ⁻¹' D) = modelDisc k) :
    TubeChart M k where
  T := T
  D := D
  hclosed := hTclosed
  hDsub := hDsub
  e := halfspaceCoordinateOfChart φ hTU hT hcov
  hdisc := hdisc
  hint := fun y => mem_interior_of_chart_iff hU φ hTU hT hcov y
  hfront := by
    intro y hy
    have hyT : (y : M) ∈ T := by
      have h1 : (y : M) ∈ closure T := (Set.mem_sdiff _).mp hy |>.1
      rwa [hTclosed.closure_eq] at h1
    have hnotint : (y : M) ∉ interior T := (Set.mem_sdiff _).mp hy |>.2
    have hnot : ¬ (0 : ℝ) <
        ((halfspaceCoordinateOfChart φ hTU hT hcov y : ↥(HalfSpace k)) :
          ℝ × EuclideanSpace ℝ (Fin k)).1 := by
      intro hpos
      exact hnotint ((mem_interior_of_chart_iff hU φ hTU hT hcov y).mpr hpos)
    have hge : (0 : ℝ) ≤
        ((halfspaceCoordinateOfChart φ hTU hT hcov y : ↥(HalfSpace k)) :
          ℝ × EuclideanSpace ℝ (Fin k)).1 := hT ⟨y.1, hyT⟩
    have hz : ((halfspaceCoordinateOfChart φ hTU hT hcov y : ↥(HalfSpace k)) :
        ℝ × EuclideanSpace ℝ (Fin k)).1 = 0 :=
      le_antisymm (le_of_not_gt hnot) hge
    rw [hz]
    norm_num

/-- **The remaining producer contract, as a first-class object.**  A family of per-tube
charts that is pairwise disjoint and locally finite.  This is exactly the input of
`lashof_p309_from_tube_charts`, so a producer (for example one built from locally flat
charts) can target this structure directly. -/
structure TubeChartProducer (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  chart : ι → TubeChart M k
  hdisj : ∀ i j, i ≠ j → Disjoint (chart i).T (chart j).T
  hlf : LocallyFinite fun i => (chart i).T

/-- The end-to-end p. 309 isotopy from a `TubeChartProducer`. -/
theorem TubeChartProducer.toGlobalIsotopy
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (P : TubeChartProducer M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, (P.chart i).D) :=
  lashof_p309_from_tube_charts P.chart P.hdisj P.hlf

/-- The Euclidean L1 tube as a `TubeChartProducer` (non-vacuity of the producer contract). -/
noncomputable def euclideanTubeChartProducer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    TubeChartProducer E k Unit where
  chart := fun _ => singleTubeChart hn hk p r
  hdisj := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  hlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩

/-- **Chart-level producer data.**  Exactly what a locally flat / general-position construction
supplies: for each tube, an open chart domain `U i`, a chart `φ i : ↥(U i) ≃ₜ ℝ × ℝ^k`, a
closed tube `T i ⊆ U i` that is the half-space preimage, a disc `D i ⊆ T i` with the disc
matching, and the family-level disjointness and local finiteness.  Nothing about the interior
matching or the boundary collar is asked: those are automatic (`TubeChart.ofChart`). -/
structure ChartFamilyData (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  U : ι → Set M
  hUopen : ∀ i, IsOpen (U i)
  φ : ∀ i, ↥(U i) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))
  T : ι → Set M
  hTU : ∀ i, T i ⊆ U i
  hTclosed : ∀ i, IsClosed (T i)
  hT : ∀ i, ∀ x : ↥(T i), φ i ⟨x.1, hTU i x.2⟩ ∈ HalfSpace k
  hcov : ∀ i, ∀ y : ↥(U i), φ i y ∈ HalfSpace k → (y : M) ∈ T i
  D : ι → Set M
  hDsub : ∀ i, D i ⊆ T i
  hdisc : ∀ i, (halfspaceCoordinateOfChart (φ i) (hTU i) (hT i) (hcov i)) ''
    (Subtype.val ⁻¹' D i) = modelDisc k
  hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hUlf : LocallyFinite U

/-- Chart-level producer data yields a `TubeChartProducer` (and hence, by
`TubeChartProducer.toGlobalIsotopy`, the p. 309 isotopy). -/
noncomputable def ChartFamilyData.toProducer
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*} (F : ChartFamilyData M k ι) :
    TubeChartProducer M k ι where
  chart i :=
    TubeChart.ofChart (F.hUopen i) (F.φ i) (F.hTU i) (F.hTclosed i) (F.hT i) (F.hcov i)
      (F.D i) (F.hDsub i) (F.hdisc i)
  hdisj := F.hdisj
  hlf := F.hUlf.subset F.hTU

/-- The Euclidean L1 tube as chart-level producer data (non-vacuity of `ChartFamilyData`). -/
noncomputable def euclideanChartFamilyData
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    ChartFamilyData E k Unit := by
  let φ : ↥(Set.univ : Set E) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
    (Homeomorph.Set.univ E).trans (halfspaceCoordinateAmbient hn hk p r)
  let T : Set E := {x : E | ⟪x - p, n⟫_ℝ ≤ r}
  have hTU : T ⊆ Set.univ := fun _ _ => Set.mem_univ _
  have hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k := by
    intro x
    change (halfspaceCoordinateAmbient hn hk p r) x.1 ∈ HalfSpace k
    exact (halfspaceCoordinateAmbient_mem hn hk p r x.1).mp x.2
  have hcov : ∀ y : ↥(Set.univ : Set E), φ y ∈ HalfSpace k → (y : E) ∈ T := by
    intro y hy
    change (halfspaceCoordinateAmbient hn hk p r) y.1 ∈ HalfSpace k at hy
    exact (halfspaceCoordinateAmbient_mem hn hk p r y.1).mpr hy
  let e := halfspaceCoordinateOfChart φ hTU hT hcov
  have hTclosed : IsClosed T := by
    have hcont : Continuous (fun x : E => ⟪x - p, n⟫_ℝ) :=
      continuous_inner.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    exact isClosed_le hcont continuous_const
  refine
    { U := fun _ => Set.univ
      hUopen := fun _ => isOpen_univ
      φ := fun _ => φ
      T := fun _ => T
      hTU := fun _ => hTU
      hTclosed := fun _ => hTclosed
      hT := fun _ => hT
      hcov := fun _ => hcov
      D := fun _ => (halfspaceCoordinateAmbient hn hk p r) ⁻¹' modelDisc k
      hDsub := ?_
      hdisc := ?_
      hdisj := ?_
      hUlf := ?_ }
  · intro _ x hx
    have h1 : (0 : ℝ) ≤ ((halfspaceCoordinateAmbient hn hk p r) x).1 := by
      have := modelDisc_first_ge hx
      linarith
    exact (halfspaceCoordinateAmbient_mem hn hk p r x).mpr h1
  · intro _
    ext m
    constructor
    · rintro ⟨q, ⟨y, hyD, hyq⟩, hqm⟩
      rw [← hqm, ← hyq]
      change ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
      change (halfspaceCoordinateAmbient hn hk p r) y.1 ∈ modelDisc k
      exact hyD
    · intro hm
      have hmH : (halfspaceCoordinateAmbient hn hk p r).symm m ∈ T := by
        have h1 : (0 : ℝ) ≤ m.1 := by
          have := modelDisc_first_ge hm
          linarith
        exact (halfspaceCoordinateAmbient_mem hn hk p r _).mpr (by
          rw [(halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m]
          exact h1)
      let y : ↥T := ⟨(halfspaceCoordinateAmbient hn hk p r).symm m, hmH⟩
      refine ⟨e y, ⟨y, ?_, rfl⟩, ?_⟩
      · change (halfspaceCoordinateAmbient hn hk p r) y.1 ∈ modelDisc k
        change (halfspaceCoordinateAmbient hn hk p r)
          ((halfspaceCoordinateAmbient hn hk p r).symm m) ∈ modelDisc k
        rw [(halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m]
        exact hm
      · change ((e y : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) = m
        change ((halfspaceCoordinateAmbient hn hk p r) y.1) = m
        change ((halfspaceCoordinateAmbient hn hk p r)
          ((halfspaceCoordinateAmbient hn hk p r).symm m)) = m
        exact (halfspaceCoordinateAmbient hn hk p r).apply_symm_apply m
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩

/-- The p. 309 isotopy obtained through the **chart-level** path from the Euclidean L1 data:
`ChartFamilyData → TubeChartProducer → toGlobalIsotopy`. -/
theorem euclidean_p309_via_chartFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    ∃ Ψ : C(unitInterval × E, E),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (⋃ i, (euclideanChartFamilyData hn hk p r).D i) :=
  (euclideanChartFamilyData hn hk p r).toProducer.toGlobalIsotopy

def flipSlabChart (k : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
  Homeomorph.prodCongr (Homeomorph.neg ℝ) (Homeomorph.refl (EuclideanSpace ℝ (Fin k)))

def shiftSlabChart (k : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
  Homeomorph.prodCongr (Homeomorph.addRight (-1 : ℝ)) (Homeomorph.refl (EuclideanSpace ℝ (Fin k)))

@[simp] lemma flipSlabChart_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    flipSlabChart k p = (-p.1, p.2) := rfl
@[simp] lemma flipSlabChart_symm_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (flipSlabChart k).symm p = (-p.1, p.2) := rfl
@[simp] lemma shiftSlabChart_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    shiftSlabChart k p = (p.1 - 1, p.2) := rfl
@[simp] lemma shiftSlabChart_symm_apply (k : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    (shiftSlabChart k).symm p = (p.1 + 1, p.2) := by
  ext <;> simp [shiftSlabChart, Homeomorph.prodCongr, Homeomorph.addRight]

def twoSlabChartPhi (k : ℕ) : Bool → (↥(Set.univ : Set (ℝ × EuclideanSpace ℝ (Fin k))) ≃ₜ
    (ℝ × EuclideanSpace ℝ (Fin k))) := fun b => match b with
  | false => (Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (flipSlabChart k)
  | true => (Homeomorph.Set.univ (ℝ × EuclideanSpace ℝ (Fin k))).trans (shiftSlabChart k)

def twoSlabChartT (k : ℕ) : Bool → Set (ℝ × EuclideanSpace ℝ (Fin k)) := fun b => match b with
  | false => {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0}
  | true => {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1}

def twoSlabChartD (k : ℕ) : Bool → Set (ℝ × EuclideanSpace ℝ (Fin k)) := fun b => match b with
  | false => {p : ℝ × EuclideanSpace ℝ (Fin k) | (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}
  | true => {p : ℝ × EuclideanSpace ℝ (Fin k) | (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2}

lemma twoSlabChartT_false (k : ℕ) :
    twoSlabChartT k false = {p : ℝ × EuclideanSpace ℝ (Fin k) | p.1 ≤ 0} := rfl
lemma twoSlabChartT_true (k : ℕ) :
    twoSlabChartT k true = {p : ℝ × EuclideanSpace ℝ (Fin k) | 1 ≤ p.1} := rfl
lemma twoSlabChartD_false (k : ℕ) :
    twoSlabChartD k false =
      {p : ℝ × EuclideanSpace ℝ (Fin k) | (p.1 + 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := rfl
lemma twoSlabChartD_true (k : ℕ) :
    twoSlabChartD k true =
      {p : ℝ × EuclideanSpace ℝ (Fin k) | (p.1 - 2) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2} := rfl

def twoSlabChartPhi_apply_false (k : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    twoSlabChartPhi k false ⟨x, Set.mem_univ x⟩ = (-x.1, x.2) := rfl
def twoSlabChartPhi_apply_true (k : ℕ) (x : ℝ × EuclideanSpace ℝ (Fin k)) :
    twoSlabChartPhi k true ⟨x, Set.mem_univ x⟩ = (x.1 - 1, x.2) := rfl

/-- The two-slab family (disjoint half-space tubes `{s ≤ 0}` and `{s ≥ 1}`) as chart-level
producer data: a **two-tube** non-vacuous inhabitant of `ChartFamilyData`, with the family
disjointness and (finite-index) local finiteness proved. -/
noncomputable def twoSlabChartFamilyData (k : ℕ) :
    ChartFamilyData (ℝ × EuclideanSpace ℝ (Fin k)) k Bool where
  U := fun _ => Set.univ
  hUopen := fun _ => isOpen_univ
  φ := twoSlabChartPhi k
  T := twoSlabChartT k
  hTU := fun _ => Set.subset_univ _
  hTclosed := by
    intro b
    cases b
    · exact isClosed_le continuous_fst continuous_const
    · exact isClosed_le continuous_const continuous_fst
  hT := by
    intro b x
    cases b
    · show (0 : ℝ) ≤ (-x.1.1)
      have hx0 : (x.1).1 ≤ 0 := by simpa only [twoSlabChartT, Set.mem_setOf_eq] using x.2
      exact neg_nonneg.mpr hx0
    · show (0 : ℝ) ≤ (x.1.1 - 1)
      have hx1 : (1 : ℝ) ≤ (x.1).1 := by simpa only [twoSlabChartT, Set.mem_setOf_eq] using x.2
      linarith
  hcov := by
    intro b y hy
    cases b
    · show y.1.1 ≤ 0
      have : (0 : ℝ) ≤ (-y.1.1) := hy
      linarith
    · show 1 ≤ y.1.1
      have : (0 : ℝ) ≤ (y.1.1 - 1) := hy
      linarith
  D := twoSlabChartD k
  hDsub := by
    intro b x hx
    cases b
    · show x.1 ≤ 0
      by_contra h
      have hx0 : 0 < x.1 := lt_of_not_ge h
      have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
      have hxraw : (x.1 + 1) ^ 2 + ‖x.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        simpa only [twoSlabChartD, Set.mem_setOf_eq] using hx
      have hx' : (x.1 + 1) ^ 2 + ‖x.2‖ ^ 2 ≤ 1 / 64 := by
        rw [h64] at hxraw; exact hxraw
      have h1 : 1 < (x.1 + 1) ^ 2 := by nlinarith
      have h2 : 0 ≤ ‖x.2‖ ^ 2 := sq_nonneg _
      nlinarith [hx', h1, h2]
    · show 1 ≤ x.1
      by_contra h
      have hx1 : x.1 < 1 := lt_of_not_ge h
      have h64 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
      have hxraw : (x.1 - 2) ^ 2 + ‖x.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        simpa only [twoSlabChartD, Set.mem_setOf_eq] using hx
      have hx' : (x.1 - 2) ^ 2 + ‖x.2‖ ^ 2 ≤ 1 / 64 := by
        rw [h64] at hxraw; exact hxraw
      have h1 : 1 < (x.1 - 2) ^ 2 := by nlinarith
      have h2 : 0 ≤ ‖x.2‖ ^ 2 := sq_nonneg _
      nlinarith [hx', h1, h2]
  hdisc := by
    intro b
    cases b
    · ext m
      constructor
      · rintro ⟨q, ⟨y, hyD, hyq⟩, hqm⟩
        rw [← hqm, ← hyq]
        change ((-y.1.1 - 1) ^ 2 + ‖y.1.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2)
        have hsq : (-y.1.1 - 1) ^ 2 = (y.1.1 + 1) ^ 2 := by ring
        rw [hsq]
        exact hyD
      · intro hm
        have hmH : (0 : ℝ) ≤ m.1 := by
          have := modelDisc_first_ge hm
          linarith
        let y : ↥(twoSlabChartT k false) := ⟨(-m.1, m.2), by
          show (-m.1) ≤ 0
          linarith⟩
        refine ⟨halfspaceCoordinateOfChart _ _ _ _ y, ⟨y, ?_, rfl⟩, ?_⟩
        · change ((-m.1) + 1) ^ 2 + ‖m.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
          have hsq : (-m.1 + 1) ^ 2 = (m.1 - 1) ^ 2 := by ring
          rw [hsq]
          exact hm
        · change (-(-m.1), m.2) = m
          simp
    · ext m
      constructor
      · rintro ⟨q, ⟨y, hyD, hyq⟩, hqm⟩
        rw [← hqm, ← hyq]
        change ((y.1.1 - 1) - 1) ^ 2 + ‖y.1.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
        have hsq : ((y.1.1 - 1) - 1) ^ 2 = (y.1.1 - 2) ^ 2 := by ring
        rw [hsq]
        exact hyD
      · intro hm
        have hmH : (0 : ℝ) ≤ m.1 := by
          have := modelDisc_first_ge hm
          linarith
        let y : ↥(twoSlabChartT k true) := ⟨(m.1 + 1, m.2), by
          show 1 ≤ m.1 + 1
          linarith⟩
        refine ⟨halfspaceCoordinateOfChart _ _ _ _ y, ⟨y, ?_, rfl⟩, ?_⟩
        · change ((m.1 + 1) - 2) ^ 2 + ‖m.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
          have hsq : ((m.1 + 1) - 2) ^ 2 = (m.1 - 1) ^ 2 := by ring
          rw [hsq]
          exact hm
        · change ((m.1 + 1) - 1, m.2) = m
          simp
  hdisj := by
    intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Set.disjoint_left]
      intro x hxi hxj
      have h1 : x.1 ≤ 0 := hxi
      have h2 : 1 ≤ x.1 := hxj
      linarith
    · rw [Set.disjoint_left]
      intro x hxi hxj
      have h1 : 1 ≤ x.1 := hxi
      have h2 : x.1 ≤ 0 := hxj
      linarith
    · exact absurd rfl hij
  hUlf := by
    intro x
    exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩

/-- The p. 309 isotopy for the **two-tube** Euclidean family, through the chart-level path. -/
theorem twoSlab_p309_via_chartFamily (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x))
        (⋃ i, (twoSlabChartFamilyData k).D i) :=
  (twoSlabChartFamilyData k).toProducer.toGlobalIsotopy

/-- Computation rule for the chart-to-coordinate bridge: the coordinate is the chart,
restricted to the tube. -/
@[simp] theorem halfspaceCoordinateOfChart_apply
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T) (x : ↥T) :
    halfspaceCoordinateOfChart φ hTU hT hcov x = ⟨φ ⟨x.1, hTU x.2⟩, hT x⟩ := rfl

/-- Projection rules for `TubeChart.ofChart`: the tube, the disc and the coordinate are
exactly the supplied data. -/
@[simp] theorem TubeChart.ofChart_T
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U) (hTclosed : IsClosed T)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T)
    (D : Set M) (hDsub : D ⊆ T)
    (hdisc : (halfspaceCoordinateOfChart φ hTU hT hcov) '' (Subtype.val ⁻¹' D) = modelDisc k) :
    (TubeChart.ofChart hU φ hTU hTclosed hT hcov D hDsub hdisc).T = T := rfl

@[simp] theorem TubeChart.ofChart_D
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U) (hTclosed : IsClosed T)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T)
    (D : Set M) (hDsub : D ⊆ T)
    (hdisc : (halfspaceCoordinateOfChart φ hTU hT hcov) '' (Subtype.val ⁻¹' D) = modelDisc k) :
    (TubeChart.ofChart hU φ hTU hTclosed hT hcov D hDsub hdisc).D = D := rfl

@[simp] theorem TubeChart.ofChart_e
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {U : Set M} (hU : IsOpen U) (φ : ↥U ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)))
    {T : Set M} (hTU : T ⊆ U) (hTclosed : IsClosed T)
    (hT : ∀ x : ↥T, φ ⟨x.1, hTU x.2⟩ ∈ HalfSpace k)
    (hcov : ∀ y : ↥U, φ y ∈ HalfSpace k → (y : M) ∈ T)
    (D : Set M) (hDsub : D ⊆ T)
    (hdisc : (halfspaceCoordinateOfChart φ hTU hT hcov) '' (Subtype.val ⁻¹' D) = modelDisc k) :
    (TubeChart.ofChart hU φ hTU hTclosed hT hcov D hDsub hdisc).e =
      halfspaceCoordinateOfChart φ hTU hT hcov := rfl

/-- Computation rule for `ChartFamilyData.toProducer`: the `i`-th chart is the chart built
from the `i`-th chart-level data. -/
@[simp] theorem ChartFamilyData.toProducer_chart
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*} (F : ChartFamilyData M k ι) (i : ι) :
    (F.toProducer.chart i).T = F.T i := rfl

/-! ### The bump push (ambient-isotopy strengthening)

The axial compression used by `exists_halfspace_push_strict` is injective but not onto the
half-space.  The bump push below is compactly supported in `[1/4, 2]`, fixes `[0, 1/4]`,
equals `-t/3` on the disc interval `[7/8, 9/8]`, and (for `0 ≤ t ≤ 1`) is strictly increasing
on `[0, ∞)` with slopes `1 - 8/15` and `1 + 8/21` on the tapers, so each slice is a
homeomorphism of the half-space. -/

/-- Left taper clamp: `0` below `1/4`, `1` above `7/8`, linear in between. -/
noncomputable def bumpL (s : ℝ) : ℝ := max 0 (min ((s - 1/4) / (5 / 8)) 1)

/-- Right taper clamp: `1` below `9/8`, `0` above `2`, linear in between. -/
noncomputable def bumpR (s : ℝ) : ℝ := max 0 (min ((2 - s) / (7 / 8)) 1)

/-- The bump profile: `-t/3` on `[7/8, 9/8]`, linear tapers, zero outside `(1/4, 2)`. -/
noncomputable def bumpφ (t s : ℝ) : ℝ := -(t / 3) * bumpL s * bumpR s

lemma continuous_bumpL : Continuous bumpL := by
  unfold bumpL
  fun_prop

lemma continuous_bumpR : Continuous bumpR := by
  unfold bumpR
  fun_prop

lemma bumpL_of_le_quarter {s : ℝ} (hs : s ≤ 1 / 4) : bumpL s = 0 := by
  have h1 : (s - 1 / 4) / (5 / 8 : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> norm_num <;> linarith
  have h2 : (s - 1 / 4) / (5 / 8 : ℝ) ≤ 1 := by linarith
  unfold bumpL
  rw [min_eq_left h2, max_eq_left h1]

lemma bumpL_of_seven_eighths_le {s : ℝ} (hs : 7 / 8 ≤ s) : bumpL s = 1 := by
  have h1 : (1 : ℝ) ≤ (s - 1 / 4) / (5 / 8) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 8)]
    linarith
  unfold bumpL
  rw [min_eq_right h1, max_eq_right zero_le_one]

lemma bumpR_of_le_nine_eighths {s : ℝ} (hs : s ≤ 9 / 8) : bumpR s = 1 := by
  have h1 : (1 : ℝ) ≤ (2 - s) / (7 / 8) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)]
    linarith
  unfold bumpR
  rw [min_eq_right h1, max_eq_right zero_le_one]

lemma bumpR_of_two_le {s : ℝ} (hs : 2 ≤ s) : bumpR s = 0 := by
  have h1 : (2 - s) / (7 / 8 : ℝ) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg <;> norm_num <;> linarith
  have h2 : (2 - s) / (7 / 8 : ℝ) ≤ 1 := by linarith
  unfold bumpR
  rw [min_eq_left h2, max_eq_left h1]

lemma bumpL_mem (s : ℝ) : 0 ≤ bumpL s ∧ bumpL s ≤ 1 := by
  unfold bumpL
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_right _ _)

lemma bumpR_mem (s : ℝ) : 0 ≤ bumpR s ∧ bumpR s ≤ 1 := by
  unfold bumpR
  constructor
  · exact le_max_left 0 _
  · exact max_le (by norm_num) (min_le_right _ _)

theorem continuous_bumpφ : Continuous (Function.uncurry bumpφ) := by
  unfold bumpφ
  have h1 : Continuous (fun p : ℝ × ℝ => p.1 / 3) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ => bumpL p.2) := continuous_bumpL.comp continuous_snd
  have h3 : Continuous (fun p : ℝ × ℝ => bumpR p.2) := continuous_bumpR.comp continuous_snd
  exact (h1.neg.mul h2).mul h3

lemma bumpφ_of_le_quarter {t s : ℝ} (hs : s ≤ 1 / 4) : bumpφ t s = 0 := by
  unfold bumpφ
  rw [bumpL_of_le_quarter hs]
  ring

lemma bumpφ_of_two_le {t s : ℝ} (hs : 2 ≤ s) : bumpφ t s = 0 := by
  unfold bumpφ
  rw [bumpR_of_two_le hs]
  ring

lemma bumpφ_of_plateau {t s : ℝ} (h1 : 7 / 8 ≤ s) (h2 : s ≤ 9 / 8) :
    bumpφ t s = -(t / 3) := by
  unfold bumpφ
  rw [bumpL_of_seven_eighths_le h1, bumpR_of_le_nine_eighths h2]
  ring

lemma bumpφ_nonpos {t s : ℝ} (ht : 0 ≤ t) : bumpφ t s ≤ 0 := by
  unfold bumpφ
  have hL := bumpL_mem s
  have hR := bumpR_mem s
  have h1 : 0 ≤ (t / 3) := by positivity
  have h2 : 0 ≤ bumpL s * bumpR s := mul_nonneg hL.1 hR.1
  nlinarith [mul_nonneg h1 h2]

lemma bumpφ_ge_neg_third {t s : ℝ} (ht : 0 ≤ t) : -(t / 3) ≤ bumpφ t s := by
  unfold bumpφ
  have hL := bumpL_mem s
  have hR := bumpR_mem s
  have h1 : 0 ≤ (t / 3) := by positivity
  have h2 : bumpL s * bumpR s ≤ 1 := by nlinarith [hL.1, hL.2, hR.1, hR.2]
  nlinarith [mul_le_mul_of_nonpos_left h2 (show -(t / 3) ≤ 0 by linarith)]

/-- The bump push on the half-space: shift the first coordinate by `bumpφ t`. -/
noncomputable def bumpPush (k : ℕ) (t : ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) : ℝ × EuclideanSpace ℝ (Fin k) :=
  (p.1 + bumpφ t p.1, p.2)

theorem continuous_bumpPush (k : ℕ) :
    Continuous (Function.uncurry (bumpPush k)) := by
  unfold Function.uncurry bumpPush
  apply Continuous.prodMk
  · exact (continuous_snd.fst).add
      (continuous_bumpφ.comp (continuous_fst.prodMk continuous_snd.fst))
  · exact continuous_snd.snd

lemma bumpPush_fixes_collar {k : ℕ} {t : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin k)}
    (hp : p.1 ≤ 1 / 4) : bumpPush k t p = p := by
  unfold bumpPush
  rw [bumpφ_of_le_quarter hp, add_zero]

lemma bumpPush_zero_eq_id (k : ℕ) : bumpPush k 0 = id := by
  funext p
  unfold bumpPush bumpφ
  simp

/-- At `t = 1` the bump push moves the model disc off itself. -/
theorem disjoint_bumpPush_modelDisc (k : ℕ) :
    Disjoint (bumpPush k 1 '' modelDisc k) (modelDisc k) := by
  rw [Set.disjoint_left]
  intro q hq1 hq2
  obtain ⟨p, hp, rfl⟩ := hq1
  have hp_ineq : (p.1 - 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hp
  have hp_ge : (7 / 8 : ℝ) ≤ p.1 := modelDisc_first_ge hp
  have hp_le : p.1 ≤ 9 / 8 := by
    have h2 : 0 ≤ ‖p.2‖ ^ 2 := sq_nonneg _
    have h : (p.1 - 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith [hp_ineq, h2]
    have h3 : |p.1 - 1| ≤ 1 / 8 := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((p.1 - 1) ^ 2) ≤ Real.sqrt ((1 / 8 : ℝ) ^ 2) := Real.sqrt_le_sqrt h
        _ = 1 / 8 := by rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith [abs_le.1 h3]
  have hplateau : bumpφ 1 p.1 = -(1 / 3) := by
    have h := bumpφ_of_plateau (t := 1) hp_ge hp_le
    simpa using h
  have hq1' : (bumpPush k 1 p).1 = p.1 - 1 / 3 := by
    show p.1 + bumpφ 1 p.1 = p.1 - 1 / 3
    rw [hplateau]
    ring
  have hq2' : ((bumpPush k 1 p).1 - 1) ^ 2 + ‖(bumpPush k 1 p).2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := hq2
  rw [hq1'] at hq2'
  have hq2'' : (p.1 - 1 / 3 - 1) ^ 2 + ‖p.2‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    simpa [bumpPush] using hq2'
  have hle : (p.1 - 1 / 3 - 1) ≤ -(5 / 24) := by linarith
  have hsq : (1 / 64 : ℝ) ≤ (p.1 - 1 / 3 - 1) ^ 2 := by
    have h2 := sq_nonneg (p.1 - 1 / 3 - 1 + 5 / 24)
    nlinarith [hle, h2]
  have h3 : (1 / 8 : ℝ) ^ 2 = 1 / 64 := by norm_num
  rw [h3] at hq2''
  nlinarith [hq2'', hsq, sq_nonneg ‖p.2‖]

lemma bumpL_of_mem {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 7 / 8) :
    bumpL s = (s - 1 / 4) / (5 / 8) := by
  have h0 : (0 : ℝ) ≤ (s - 1 / 4) / (5 / 8) := by
    apply div_nonneg <;> norm_num <;> linarith
  have h3 : (s - 1 / 4) / (5 / 8 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5 / 8)]
    linarith
  unfold bumpL
  rw [min_eq_left h3, max_eq_right h0]

lemma bumpR_of_mem {s : ℝ} (h1 : 9 / 8 ≤ s) (h2 : s ≤ 2) :
    bumpR s = (2 - s) / (7 / 8) := by
  have h0 : (0 : ℝ) ≤ (2 - s) / (7 / 8) := by
    apply div_nonneg <;> norm_num <;> linarith
  have h3 : (2 - s) / (7 / 8 : ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 7 / 8)]
    linarith
  unfold bumpR
  rw [min_eq_left h3, max_eq_right h0]

lemma bumpφ_of_mem_left {t s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 7 / 8) :
    bumpφ t s = -(t / 3) * ((s - 1 / 4) / (5 / 8)) := by
  unfold bumpφ
  rw [bumpL_of_mem h1 h2, bumpR_of_le_nine_eighths (by linarith)]
  ring

lemma bumpφ_of_mem_right {t s : ℝ} (h1 : 9 / 8 ≤ s) (h2 : s ≤ 2) :
    bumpφ t s = -(t / 3) * ((2 - s) / (7 / 8)) := by
  unfold bumpφ
  rw [bumpL_of_seven_eighths_le (by linarith), bumpR_of_mem h1 h2]
  ring

/-- The bump push preserves the closed half-space for `0 ≤ t ≤ 1`. -/
theorem bumpPush_mapsTo_halfSpace {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : 0 ≤ p.1) :
    0 ≤ (bumpPush k t p).1 := by
  have hval : (bumpPush k t p).1 = p.1 + bumpφ t p.1 := rfl
  rw [hval]
  by_cases h1 : p.1 ≤ 1 / 4
  · rw [bumpφ_of_le_quarter h1]; linarith
  · push_neg at h1
    by_cases h2 : p.1 ≤ 7 / 8
    · rw [bumpφ_of_mem_left h1.le h2]
      have hb : -(t / 3) * ((p.1 - 1 / 4) / (5 / 8)) ≥ -(8 / 15) * (p.1 - 1 / 4) := by
        have h3 : (t / 3) * ((p.1 - 1 / 4) / (5 / 8)) ≤ (1 / 3) * ((p.1 - 1 / 4) / (5 / 8)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        have h4 : (1 / 3) * ((p.1 - 1 / 4) / (5 / 8)) = (8 / 15) * (p.1 - 1 / 4) := by ring
        linarith [h3, h4]
      nlinarith [hb, h1.le]
    · push_neg at h2
      by_cases h3 : p.1 ≤ 9 / 8
      · rw [bumpφ_of_plateau h2.le h3]
        linarith
      · push_neg at h3
        by_cases h4 : p.1 ≤ 2
        · rw [bumpφ_of_mem_right h3.le h4]
          have hb : -(t / 3) * ((2 - p.1) / (7 / 8)) ≥ -(8 / 21) * (2 - p.1) := by
            have h5 : (t / 3) * ((2 - p.1) / (7 / 8)) ≤ (1 / 3) * ((2 - p.1) / (7 / 8)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith
            have h6 : (1 / 3) * ((2 - p.1) / (7 / 8)) = (8 / 21) * (2 - p.1) := by ring
            linarith [h5, h6]
          nlinarith [hb, h3.le]
        · push_neg at h4
          rw [bumpφ_of_two_le h4.le]
          linarith

/-- The bump push preserves the open half-space for `0 ≤ t ≤ 1`. -/
theorem bumpPush_mapsTo_interior {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {p : ℝ × EuclideanSpace ℝ (Fin k)} (hp : 0 < p.1) :
    0 < (bumpPush k t p).1 := by
  have hval : (bumpPush k t p).1 = p.1 + bumpφ t p.1 := rfl
  rw [hval]
  by_cases h1 : p.1 ≤ 1 / 4
  · rw [bumpφ_of_le_quarter h1]; linarith
  · push_neg at h1
    by_cases h2 : p.1 ≤ 7 / 8
    · rw [bumpφ_of_mem_left h1.le h2]
      have hb : -(t / 3) * ((p.1 - 1 / 4) / (5 / 8)) ≥ -(8 / 15) * (p.1 - 1 / 4) := by
        have h3 : (t / 3) * ((p.1 - 1 / 4) / (5 / 8)) ≤ (1 / 3) * ((p.1 - 1 / 4) / (5 / 8)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        have h4 : (1 / 3) * ((p.1 - 1 / 4) / (5 / 8)) = (8 / 15) * (p.1 - 1 / 4) := by ring
        linarith [h3, h4]
      nlinarith [hb, h1.le]
    · push_neg at h2
      by_cases h3 : p.1 ≤ 9 / 8
      · rw [bumpφ_of_plateau h2.le h3]
        linarith
      · push_neg at h3
        by_cases h4 : p.1 ≤ 2
        · rw [bumpφ_of_mem_right h3.le h4]
          have hb : -(t / 3) * ((2 - p.1) / (7 / 8)) ≥ -(8 / 21) * (2 - p.1) := by
            have h5 : (t / 3) * ((2 - p.1) / (7 / 8)) ≤ (1 / 3) * ((2 - p.1) / (7 / 8)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith
            have h6 : (1 / 3) * ((2 - p.1) / (7 / 8)) = (8 / 21) * (2 - p.1) := by ring
            linarith [h5, h6]
          nlinarith [hb, h3.le]
        · push_neg at h4
          rw [bumpφ_of_two_le h4.le]
          linarith

/-- The product profile `bumpL * bumpR`: `(8/5)(s-1/4)` on the left taper, `1` on the
plateau, `(8/7)(2-s)` on the right taper, and `0` outside. -/
noncomputable def bumpP (s : ℝ) : ℝ := bumpL s * bumpR s

lemma bumpP_of_le_quarter {s : ℝ} (hs : s ≤ 1 / 4) : bumpP s = 0 := by
  unfold bumpP
  rw [bumpL_of_le_quarter hs]
  ring

lemma bumpP_of_mem_left {s : ℝ} (h1 : 1 / 4 ≤ s) (h2 : s ≤ 7 / 8) :
    bumpP s = (8 / 5) * (s - 1 / 4) := by
  unfold bumpP
  rw [bumpL_of_mem h1 h2, bumpR_of_le_nine_eighths (by linarith)]
  field_simp

lemma bumpP_of_plateau {s : ℝ} (h1 : 7 / 8 ≤ s) (h2 : s ≤ 9 / 8) : bumpP s = 1 := by
  unfold bumpP
  rw [bumpL_of_seven_eighths_le h1, bumpR_of_le_nine_eighths h2]
  ring

lemma bumpP_of_mem_right {s : ℝ} (h1 : 9 / 8 ≤ s) (h2 : s ≤ 2) :
    bumpP s = (8 / 7) * (2 - s) := by
  unfold bumpP
  rw [bumpL_of_seven_eighths_le (by linarith), bumpR_of_mem h1 h2]
  field_simp

lemma bumpP_of_two_le {s : ℝ} (hs : 2 ≤ s) : bumpP s = 0 := by
  unfold bumpP
  rw [bumpR_of_two_le hs]
  ring

/-- The one-sided increase bound for `bumpP`: `P s' - P s ≤ (8/5)(s' - s)` for `s ≤ s'`. -/
theorem bumpP_sub_le {s s' : ℝ} (hs : s ≤ s') :
    bumpP s' - bumpP s ≤ (8 / 5) * (s' - s) := by
  by_cases hA : s' ≤ 1 / 4
  · rw [bumpP_of_le_quarter hA, bumpP_of_le_quarter (le_trans hs hA)]
    nlinarith
  · push_neg at hA
    by_cases hB : s' ≤ 7 / 8
    · rw [bumpP_of_mem_left hA.le hB]
      by_cases hsA : s ≤ 1 / 4
      · rw [bumpP_of_le_quarter hsA]
        nlinarith
      · push_neg at hsA
        rw [bumpP_of_mem_left hsA.le (le_trans hs hB)]
        nlinarith
    · push_neg at hB
      by_cases hC : s' ≤ 9 / 8
      · rw [bumpP_of_plateau hB.le hC]
        by_cases hsB : s ≤ 7 / 8
        · by_cases hsA : s ≤ 1 / 4
          · rw [bumpP_of_le_quarter hsA]
            nlinarith
          · push_neg at hsA
            rw [bumpP_of_mem_left hsA.le hsB]
            nlinarith
        · push_neg at hsB
          rw [bumpP_of_plateau hsB.le (le_trans hs hC)]
          nlinarith
      · push_neg at hC
        by_cases hD : s' ≤ 2
        · rw [bumpP_of_mem_right hC.le hD]
          by_cases hsC : s ≤ 9 / 8
          · by_cases hsB : s ≤ 7 / 8
            · by_cases hsA : s ≤ 1 / 4
              · rw [bumpP_of_le_quarter hsA]
                nlinarith
              · push_neg at hsA
                rw [bumpP_of_mem_left hsA.le hsB]
                nlinarith
            · push_neg at hsB
              rw [bumpP_of_plateau hsB.le hsC]
              nlinarith
          · push_neg at hsC
            rw [bumpP_of_mem_right hsC.le (le_trans hs hD)]
            nlinarith
        · push_neg at hD
          rw [bumpP_of_two_le hD.le]
          by_cases hsD : s ≤ 2
          · have hnonneg : 0 ≤ bumpP s := by
              unfold bumpP
              exact mul_nonneg (bumpL_mem s).1 (bumpR_mem s).1
            nlinarith
          · push_neg at hsD
            rw [bumpP_of_two_le (le_of_lt hsD)]
            nlinarith

/-- Strict monotonicity of the bump push slice `s ↦ s + bumpφ t s` for `0 ≤ t ≤ 1`. -/
theorem bumpF_lt {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {s s' : ℝ} (hs : s ≤ s')
    (hlt : s < s') :
    s + bumpφ t s < s' + bumpφ t s' := by
  have hP := bumpP_sub_le hs
  have hdiff : bumpφ t s' - bumpφ t s = -(t / 3) * (bumpP s' - bumpP s) := by
    unfold bumpφ bumpP
    ring
  have hbound : (t / 3) * (bumpP s' - bumpP s) ≤ (8 / 15) * (s' - s) := by
    have h1 : (0 : ℝ) ≤ t / 3 := by positivity
    have h2 : (t / 3) * (bumpP s' - bumpP s) ≤ (t / 3) * ((8 / 5) * (s' - s)) :=
      mul_le_mul_of_nonneg_left hP h1
    have h3 : (t / 3) * ((8 / 5) * (s' - s)) ≤ (8 / 15) * (s' - s) := by
      have h4 : (0 : ℝ) ≤ s' - s := sub_nonneg.mpr hs
      nlinarith [ht1, h4]
    exact h2.trans h3
  have hpos : (0 : ℝ) < s' - s := sub_pos.mpr hlt
  have hmain : (0 : ℝ) < (s' - s) - (t / 3) * (bumpP s' - bumpP s) := by
    nlinarith [hbound, hpos]
  nlinarith [hmain, hdiff]

/-- Strict monotonicity of the bump push slice (all of `ℝ`). -/
theorem bumpF_strictMono {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono fun s => s + bumpφ t s :=
  fun _ _ h => bumpF_lt ht0 ht1 h.le h

/-- The bump push slice is surjective onto `ℝ` for `0 ≤ t ≤ 1` (IVT on `[1/4, 2]`). -/
theorem bumpF_surjective {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Function.Surjective fun s => s + bumpφ t s := by
  intro u
  by_cases h1 : u ≤ 1 / 4
  · refine ⟨u, ?_⟩
    show u + bumpφ t u = u
    rw [show bumpφ t u = 0 from bumpφ_of_le_quarter h1]
    ring
  · push_neg at h1
    by_cases h2 : 2 ≤ u
    · refine ⟨u, ?_⟩
      show u + bumpφ t u = u
      rw [show bumpφ t u = 0 from bumpφ_of_two_le h2]
      ring
    · push_neg at h2
      have hcont : ContinuousOn (fun s => s + bumpφ t s) (Set.Icc (1 / 4) 2) := by
        apply Continuous.continuousOn
        exact continuous_id.add
          (continuous_bumpφ.comp (continuous_const.prodMk continuous_id))
      have hmem : u ∈ Set.Icc ((fun s => s + bumpφ t s) (1 / 4))
          ((fun s => s + bumpφ t s) 2) := by
        constructor
        · show (1 / 4 : ℝ) + bumpφ t (1 / 4) ≤ u
          have h : (1 / 4 : ℝ) + bumpφ t (1 / 4) = 1 / 4 := by
            rw [bumpφ_of_le_quarter le_rfl]; ring
          rw [h]
          exact h1.le
        · show u ≤ (2 : ℝ) + bumpφ t 2
          have h : (2 : ℝ) + bumpφ t 2 = 2 := by
            rw [bumpφ_of_two_le le_rfl]; ring
          rw [h]
          exact h2.le
      obtain ⟨s, -, hfs⟩ := intermediate_value_Icc (by norm_num) hcont hmem
      exact ⟨s, hfs⟩

/-- The bump push slice is bijective on `ℝ` for `0 ≤ t ≤ 1`. -/
theorem bumpF_bijective {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Function.Bijective fun s => s + bumpφ t s :=
  ⟨(bumpF_strictMono ht0 ht1).injective, bumpF_surjective ht0 ht1⟩

/-- The bump push is bijective on the ambient product for `0 ≤ t ≤ 1`. -/
theorem bumpPush_bijective {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Function.Bijective (bumpPush k t) := by
  constructor
  · intro p q h
    have h1 : p.1 + bumpφ t p.1 = q.1 + bumpφ t q.1 := congrArg Prod.fst h
    have h2 : p.2 = q.2 := by
      have := congrArg (fun r => r.2) h
      simpa [bumpPush] using this
    have h3 : p.1 = q.1 := (bumpF_strictMono ht0 ht1).injective h1
    exact Prod.ext h3 h2
  · intro q
    obtain ⟨s, hs⟩ := bumpF_surjective ht0 ht1 q.1
    exact ⟨(s, q.2), Prod.ext hs rfl⟩

/-- The bump push preserves the half-space exactly (for `0 ≤ t ≤ 1`). -/
theorem bumpPush_mem_halfSpace_iff {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    bumpPush k t p ∈ HalfSpace k ↔ p ∈ HalfSpace k := by
  constructor
  · intro h
    by_contra hp
    have hp' : ¬ (0 : ℝ) ≤ p.1 := hp
    have hp2 : p.1 < 0 := not_le.mp hp'
    have hquarter : p.1 ≤ 1 / 4 := by linarith
    have hval : (bumpPush k t p).1 = p.1 := by
      show p.1 + bumpφ t p.1 = p.1
      rw [show bumpφ t p.1 = 0 from bumpφ_of_le_quarter hquarter]
      ring
    have hcoord : (0 : ℝ) ≤ (bumpPush k t p).1 := h
    have hnonneg : (0 : ℝ) ≤ p.1 := by
      rw [hval] at hcoord
      exact hcoord
    linarith
  · exact bumpPush_mapsTo_halfSpace ht0 ht1

/-- The bump push slice, as a homeomorphism of `ℝ` (strictly monotone and surjective). -/
noncomputable def bumpFHomeomorph {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ℝ ≃ₜ ℝ :=
  ((bumpF_strictMono ht0 ht1).orderIsoOfSurjective
    (fun s => s + bumpφ t s) (bumpF_surjective ht0 ht1)).toHomeomorph

lemma bumpFHomeomorph_apply {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : ℝ) :
    bumpFHomeomorph ht0 ht1 s = s + bumpφ t s := rfl

/-- The bump push, as a homeomorphism of the ambient product. -/
noncomputable def bumpPushHomeomorph (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ℝ × EuclideanSpace ℝ (Fin k)) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k)) :=
  Homeomorph.prodCongr (bumpFHomeomorph ht0 ht1)
    (Homeomorph.refl (EuclideanSpace ℝ (Fin k)))

lemma bumpPushHomeomorph_apply (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : ℝ × EuclideanSpace ℝ (Fin k)) :
    bumpPushHomeomorph k ht0 ht1 p = bumpPush k t p := rfl

/-- The bump push, as a homeomorphism of the half-space. -/
noncomputable def bumpPushHalfSpaceHomeomorph (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ↥(HalfSpace k) ≃ₜ ↥(HalfSpace k) :=
  (bumpPushHomeomorph k ht0 ht1).subtype
    (fun p => (bumpPush_mem_halfSpace_iff ht0 ht1 p).symm)

lemma bumpPushHalfSpaceHomeomorph_apply (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (p : ↥(HalfSpace k)) :
    ((bumpPushHalfSpaceHomeomorph k ht0 ht1 p : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k))
      = bumpPush k t (p : ℝ × EuclideanSpace ℝ (Fin k)) := rfl

/-- **Chart-level geometric output of a p. 308 producer.**  Per tube: an open chart domain, a
chart onto the half-space, a closed tube that is the half-space preimage, plus the family
disjointness and the local finiteness of the chart domains.  The discs are not stored: they are
the coordinate preimage of `modelDisc` (definitionally correct for `ChartFamilyData`).  Interior
matching and boundary collar are automatic downstream. -/
structure FlatChartFamily (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  U : ι → Set M
  hUopen : ∀ i, IsOpen (U i)
  φ : ∀ i, ↥(U i) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))
  T : ι → Set M
  hTU : ∀ i, T i ⊆ U i
  hTclosed : ∀ i, IsClosed (T i)
  hT : ∀ i, ∀ x : ↥(T i), φ i ⟨x.1, hTU i x.2⟩ ∈ HalfSpace k
  hcov : ∀ i, ∀ y : ↥(U i), φ i y ∈ HalfSpace k → (y : M) ∈ T i
  hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hUlf : LocallyFinite U

/-- The model disc lies in the closed half-space. -/
lemma modelDisc_subset_halfSpace (k : ℕ) : modelDisc k ⊆ HalfSpace k := by
  intro p hp
  have h := modelDisc_first_ge hp
  show (0 : ℝ) ≤ p.1
  linarith

/-- Chart-level geometric data yields `ChartFamilyData` (and hence, by
`ChartFamilyData.toProducer` and `TubeChartProducer.toGlobalIsotopy`, the p. 309 isotopy). -/
noncomputable def FlatChartFamily.toChartFamilyData
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*} (F : FlatChartFamily M k ι) :
    ChartFamilyData M k ι where
  U := F.U
  hUopen := F.hUopen
  φ := F.φ
  T := F.T
  hTU := F.hTU
  hTclosed := F.hTclosed
  hT := F.hT
  hcov := F.hcov
  D := fun i => {x : M | ∃ hx : x ∈ F.T i,
    ((halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)) ⟨x, hx⟩ :
      ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k}
  hDsub := by
    intro i x hx
    obtain ⟨hxT, -⟩ := hx
    exact hxT
  hdisc := by
    intro i
    ext m
    constructor
    · rintro ⟨q, ⟨y, hyD, hyq⟩, hqm⟩
      have hyD' : ∃ hx : (y : M) ∈ F.T i,
          ((halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)) ⟨y.1, hx⟩ :
            ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k := hyD
      obtain ⟨hyT, hy⟩ := hyD'
      rw [← hqm, ← hyq]
      change ((halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)) y :
        ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
      have hsub : y = ⟨y.1, hyT⟩ := Subtype.ext rfl
      rw [hsub]
      exact hy
    · intro hm
      have hmH : m ∈ HalfSpace k := modelDisc_subset_halfSpace k hm
      let y : ↥(F.T i) :=
        (halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)).symm ⟨m, hmH⟩
      have hyval : y = (halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)).symm
          ⟨m, hmH⟩ := Subtype.ext rfl
      refine ⟨(halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)) y,
        ⟨y, ?_, rfl⟩, ?_⟩
      · refine ⟨y.2, ?_⟩
        change ((halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i))
          ⟨y.1, y.2⟩ : ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k
        have hsub : (⟨y.1, y.2⟩ : ↥(F.T i)) = y := Subtype.ext rfl
        rw [hsub, hyval, Homeomorph.apply_symm_apply]
        exact hm
      · change ((halfspaceCoordinateOfChart (F.φ i) (F.hTU i) (F.hT i) (F.hcov i)) y :
          ℝ × EuclideanSpace ℝ (Fin k)) = m
        rw [hyval, Homeomorph.apply_symm_apply]
  hdisj := F.hdisj
  hUlf := F.hUlf

/-- End-to-end p. 309 from chart-level geometric output. -/
theorem FlatChartFamily.toGlobalIsotopy
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*} (F : FlatChartFamily M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
      Disjoint (range fun x => Ψ (1, x)) (⋃ i, F.toChartFamilyData.D i) :=
  F.toChartFamilyData.toProducer.toGlobalIsotopy

/-- The Euclidean L1 tube as chart-level geometric output (non-vacuity of `FlatChartFamily`,
inherited from `euclideanChartFamilyData`). -/
noncomputable def euclideanFlatChartFamily
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    FlatChartFamily E k Unit where
  U := (euclideanChartFamilyData hn hk p r).U
  hUopen := (euclideanChartFamilyData hn hk p r).hUopen
  φ := (euclideanChartFamilyData hn hk p r).φ
  T := (euclideanChartFamilyData hn hk p r).T
  hTU := (euclideanChartFamilyData hn hk p r).hTU
  hTclosed := (euclideanChartFamilyData hn hk p r).hTclosed
  hT := (euclideanChartFamilyData hn hk p r).hT
  hcov := (euclideanChartFamilyData hn hk p r).hcov
  hdisj := (euclideanChartFamilyData hn hk p r).hdisj
  hUlf := (euclideanChartFamilyData hn hk p r).hUlf

/-- The two-slab family as chart-level geometric output (non-vacuity of `FlatChartFamily` with
more than one tube, inherited from `twoSlabChartFamilyData`). -/
noncomputable def twoSlabFlatChartFamily (k : ℕ) :
    FlatChartFamily (ℝ × EuclideanSpace ℝ (Fin k)) k Bool where
  U := (twoSlabChartFamilyData k).U
  hUopen := (twoSlabChartFamilyData k).hUopen
  φ := (twoSlabChartFamilyData k).φ
  T := (twoSlabChartFamilyData k).T
  hTU := (twoSlabChartFamilyData k).hTU
  hTclosed := (twoSlabChartFamilyData k).hTclosed
  hT := (twoSlabChartFamilyData k).hT
  hcov := (twoSlabChartFamilyData k).hcov
  hdisj := (twoSlabChartFamilyData k).hdisj
  hUlf := (twoSlabChartFamilyData k).hUlf

/-- **The bump-push model family, packaged.**  A model push `Φ` of the ambient product with:
joint continuity, `Φ 0 = id`, bijective (hence open-embedding) slices, the collar
`p.1 < 1/4` fixed, the closed and open half-spaces preserved exactly, and the time-one image
of the model disc disjoint from the model disc.  This is an **alternative** model push: its
slices are homeomorphisms (unlike the axial compression), so it cannot satisfy the
push-off conclusion of `lashof_p309_reduction`; it is a self-contained disc-displacement
lemma. -/
theorem exists_halfspace_homeomorph_push (k : ℕ) :
    ∃ Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
        (ℝ × EuclideanSpace ℝ (Fin k)),
      Continuous (Function.uncurry Φ) ∧ Φ 0 = id ∧
      (∀ t, Function.Bijective (Φ t)) ∧
      (∀ t, IsOpenEmbedding (Φ t)) ∧
      (∀ t p, p.1 < 1 / 4 → Φ t p = p) ∧
      (∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1) ∧
      (∀ t p, 0 < p.1 → 0 < (Φ t p).1) ∧
      (∀ t p, Φ t p ∈ HalfSpace k ↔ p ∈ HalfSpace k) ∧
      Disjoint (Φ 1 '' modelDisc k) (modelDisc k) := by
  refine ⟨fun t p => bumpPush k (t : ℝ) p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- joint continuity
    have hg : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
        ((q.1 : ℝ), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact continuous_bumpPush k |>.comp hg
  · -- Φ 0 = id
    funext p
    show bumpPush k ((0 : unitInterval) : ℝ) p = p
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
    exact congrFun (bumpPush_zero_eq_id k) p
  · -- bijective
    intro t
    exact bumpPush_bijective t.2.1 t.2.2
  · -- open embedding
    intro t
    have hEq : bumpPush k (t : ℝ) = bumpPushHomeomorph k t.2.1 t.2.2 := by
      funext p
      exact (bumpPushHomeomorph_apply k t.2.1 t.2.2 p).symm
    show IsOpenEmbedding (bumpPush k (t : ℝ))
    rw [hEq]
    exact (bumpPushHomeomorph k t.2.1 t.2.2).isOpenEmbedding
  · -- collar
    intro t p hp
    exact bumpPush_fixes_collar (le_of_lt hp)
  · -- closed half-space
    intro t p hp
    exact bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp
  · -- open half-space
    intro t p hp
    exact bumpPush_mapsTo_interior t.2.1 t.2.2 hp
  · -- exact half-space
    intro t p
    exact bumpPush_mem_halfSpace_iff t.2.1 t.2.2 p
  · -- disc displacement
    have h1 : ((1 : unitInterval) : ℝ) = 1 := rfl
    have hfun : (fun p : ℝ × EuclideanSpace ℝ (Fin k) =>
        bumpPush k ((1 : unitInterval) : ℝ) p) = bumpPush k 1 := by
      rw [h1]
    show Disjoint ((fun p : ℝ × EuclideanSpace ℝ (Fin k) =>
        bumpPush k ((1 : unitInterval) : ℝ) p) '' modelDisc k) (modelDisc k)
    rw [hfun]
    exact disjoint_bumpPush_modelDisc k

/-- The per-tube push is bijective whenever the model push is bijective and preserves the
half-space exactly (with the same interface as `tubePush`). -/
theorem tubePush_bijective
    {M : Type*} [TopologicalSpace M] {k : ℕ}
    {T : Set M} (e : T ≃ₜ ↥(HalfSpace k))
    (Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) → (ℝ × EuclideanSpace ℝ (Fin k)))
    (hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1)
    (hΦbij : ∀ t, Function.Bijective (Φ t))
    (hΦH : ∀ t p, Φ t p ∈ HalfSpace k ↔ p ∈ HalfSpace k) (t : unitInterval) :
    Function.Bijective (tubePush e Φ hΦmap t) := by
  constructor
  · -- injective
    intro x y hxy
    by_cases hx : x ∈ T
    · by_cases hy : y ∈ T
      · rw [tubePush_of_mem e Φ hΦmap t hx, tubePush_of_mem e Φ hΦmap t hy] at hxy
        have h2 : (⟨Φ t (e ⟨x, hx⟩), hΦmap t _ (e ⟨x, hx⟩).2⟩ : ↥(HalfSpace k)) =
            ⟨Φ t (e ⟨y, hy⟩), hΦmap t _ (e ⟨y, hy⟩).2⟩ := by
          have h1 : (e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t _ (e ⟨x, hx⟩).2⟩ : T) =
              e.symm ⟨Φ t (e ⟨y, hy⟩), hΦmap t _ (e ⟨y, hy⟩).2⟩ := Subtype.ext hxy
          calc (⟨Φ t (e ⟨x, hx⟩), hΦmap t _ (e ⟨x, hx⟩).2⟩ : ↥(HalfSpace k))
              = e (e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t _ (e ⟨x, hx⟩).2⟩) :=
                (e.apply_symm_apply _).symm
            _ = e (e.symm ⟨Φ t (e ⟨y, hy⟩), hΦmap t _ (e ⟨y, hy⟩).2⟩) := congrArg e h1
            _ = ⟨Φ t (e ⟨y, hy⟩), hΦmap t _ (e ⟨y, hy⟩).2⟩ := e.apply_symm_apply _
        have h3 : Φ t (e ⟨x, hx⟩) = Φ t (e ⟨y, hy⟩) := congrArg Subtype.val h2
        have h4 : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Subtype.ext ((hΦbij t).1 h3)
        have h5 : (⟨x, hx⟩ : T) = ⟨y, hy⟩ := e.injective h4
        exact congrArg Subtype.val h5
      · rw [tubePush_of_mem e Φ hΦmap t hx, tubePush_of_not_mem e Φ hΦmap t hy] at hxy
        have hyT : y ∈ T := by
          rw [← hxy]
          exact (e.symm ⟨Φ t (e ⟨x, hx⟩), hΦmap t _ (e ⟨x, hx⟩).2⟩).2
        exact absurd hyT hy
    · by_cases hy : y ∈ T
      · rw [tubePush_of_not_mem e Φ hΦmap t hx, tubePush_of_mem e Φ hΦmap t hy] at hxy
        have hxT : x ∈ T := by
          rw [hxy]
          exact (e.symm ⟨Φ t (e ⟨y, hy⟩), hΦmap t _ (e ⟨y, hy⟩).2⟩).2
        exact absurd hxT hx
      · rw [tubePush_of_not_mem e Φ hΦmap t hx, tubePush_of_not_mem e Φ hΦmap t hy] at hxy
        exact hxy
  · -- surjective
    intro y
    by_cases hy : y ∈ T
    · have hyH : ((e ⟨y, hy⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) ∈
          HalfSpace k := (e ⟨y, hy⟩).2
      obtain ⟨zH, hzH⟩ := (hΦbij t).2 (e ⟨y, hy⟩)
      have hzHmem : zH ∈ HalfSpace k := by
        rw [← hΦH t zH, hzH]
        exact hyH
      let x : T := e.symm ⟨zH, hzHmem⟩
      refine ⟨x, ?_⟩
      rw [tubePush_of_mem e Φ hΦmap t x.2]
      have hpt : (⟨Φ t (e ⟨x.1, x.2⟩), hΦmap t _ (e ⟨x.1, x.2⟩).2⟩ : ↥(HalfSpace k)) =
          e ⟨y, hy⟩ := by
        have hxeq : e ⟨x.1, x.2⟩ = ⟨zH, hzHmem⟩ := by
          change e (e.symm ⟨zH, hzHmem⟩) = ⟨zH, hzHmem⟩
          exact e.apply_symm_apply _
        rw [hxeq]
        exact Subtype.ext hzH
      rw [hpt, e.symm_apply_apply]
    · exact ⟨y, tubePush_of_not_mem e Φ hΦmap t hy⟩

/-- **Ambient-isotopy companion.**  If each tube push is bijective (rather than only an open
embedding) and moves the tube's disc off itself, the simultaneous patched isotopy is a family
of bijections and its time-one image of the union of discs is disjoint from the union.  This
is the "isotopy through homeomorphisms moving the discs off themselves" form; the
range-omission form of `lashof_p309_reduction` is different (see §4b of the handoff). -/
theorem exists_simultaneous_homeomorphism_isotopy
    {M : Type*} [TopologicalSpace M] {ι : Type*}
    (T D : ι → Set M) (F : ι → unitInterval → M → M)
    (hclosed : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hlf : LocallyFinite T)
    (hDsub : ∀ i, D i ⊆ T i)
    (hFcont : ∀ i, Continuous (Function.uncurry (F i)))
    (hFbij : ∀ i t, Function.Bijective (F i t))
    (hFzero : ∀ i, F i 0 = id)
    (hFout : ∀ i t, ∀ x, x ∉ T i → F i t x = x)
    (hFmap : ∀ (i : ι) (t : unitInterval) {x : M}, x ∈ T i → F i t x ∈ T i)
    (hDmiss : ∀ i, Disjoint (F i 1 '' D i) (D i)) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, D i)) (⋃ i, D i) := by
  classical
  let Ψf : unitInterval × M → M := fun p =>
    if h : ∃ i, p.2 ∈ T i then F (Classical.choose h) p.1 p.2 else p.2
  have hΨpos : ∀ (p : unitInterval × M) (h : ∃ i, p.2 ∈ T i),
      Ψf p = F (Classical.choose h) p.1 p.2 := by
    intro p h
    simp only [Ψf]
    exact dif_pos h
  have hΨneg : ∀ (p : unitInterval × M) (h : ¬ ∃ i, p.2 ∈ T i), Ψf p = p.2 := by
    intro p h
    simp only [Ψf]
    exact dif_neg h
  have hΨval : ∀ (p : unitInterval × M) (i : ι), p.2 ∈ T i → Ψf p = F i p.1 p.2 := by
    intro p i hi
    have h : ∃ j, p.2 ∈ T j := ⟨i, hi⟩
    have hchoose : Classical.choose h = i := by
      by_contra hne
      have h1 : p.2 ∈ T (Classical.choose h) := Classical.choose_spec h
      have hboth : p.2 ∈ T (Classical.choose h) ∩ T i := ⟨h1, hi⟩
      rw [disjoint_iff_inter_eq_empty.mp (hdisj (Classical.choose h) i hne)] at hboth
      exact hboth
    rw [hΨpos p h, hchoose]
  have hlocal : ∀ x : M, ∃ (U : Set M) (g : unitInterval → M → M),
      IsOpen U ∧ x ∈ U ∧ Continuous (Function.uncurry g) ∧
        ∀ (t : unitInterval) (y : M), y ∈ U → Ψf (t, y) = g t y := by
    intro x
    obtain ⟨U, hUopen, hxU, huniq⟩ := exists_isOpen_meets_at_most_one hclosed hdisj hlf x
    by_cases hex : ∃ i, (U ∩ T i).Nonempty
    · obtain ⟨i, hi⟩ := hex
      refine ⟨U, F i, hUopen, hxU, hFcont i, ?_⟩
      intro t y hy
      by_cases hyT : y ∈ T i
      · exact hΨval (t, y) i hyT
      · have hnot : ¬ ∃ j, y ∈ T j := by
          rintro ⟨j, hj⟩
          obtain ⟨z, hzU, hzTi⟩ := hi
          exact hyT (huniq j i ⟨y, hy, hj⟩ ⟨z, hzU, hzTi⟩ ▸ hj)
        rw [hΨneg (t, y) hnot]
        exact (hFout i t y hyT).symm
    · refine ⟨U, fun _ => id, hUopen, hxU, ?_, ?_⟩
      · have huncurry : Function.uncurry (fun _ : unitInterval => (id : M → M)) =
            fun p : unitInterval × M => p.2 := by
          funext p
          rfl
        rw [huncurry]
        exact continuous_snd
      · intro t y hy
        have hnot : ¬ ∃ j, y ∈ T j := fun ⟨j, hj⟩ => hex ⟨j, ⟨y, hy, hj⟩⟩
        rw [hΨneg (t, y) hnot]
        rfl
  have hcont : Continuous Ψf := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨U, g, hUopen, hxU, hgcont, hEq⟩ := hlocal x
    have hcongr : Function.uncurry g =ᶠ[𝓝 (t, x)] Ψf := by
      filter_upwards [prod_mem_nhds univ_mem (hUopen.mem_nhds hxU)] with p hp
      simpa only [Function.uncurry, Prod.eta] using (hEq p.1 p.2 hp.2).symm
    exact (hgcont.continuousAt).congr hcongr
  have hzero : ∀ x, Ψf (0, x) = x := by
    intro x
    by_cases hx : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := hx
      rw [hΨval (0, x) i hi]
      exact congrFun (hFzero i) x
    · exact hΨneg (0, x) hx
  have hsurj : ∀ t, Surjective fun x => Ψf (t, x) := by
    intro t y
    by_cases hy : ∃ i, y ∈ T i
    · obtain ⟨i, hi⟩ := hy
      obtain ⟨x, hx⟩ := (hFbij i t).2 y
      have hxT : x ∈ T i := by
        by_contra hxnot
        rw [hFout i t x hxnot] at hx
        exact hxnot (hx.symm ▸ hi)
      exact ⟨x, by
        show Ψf (t, x) = y
        rw [hΨval (t, x) i hxT]
        exact hx⟩
    · exact ⟨y, hΨneg (t, y) hy⟩
  have hinj : ∀ t, Injective fun x => Ψf (t, x) := by
    intro t x y hxy
    by_cases hx : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := hx
      have hxval : Ψf (t, x) = F i t x := hΨval (t, x) i hi
      have hmemi : F i t x ∈ T i := hFmap i t hi
      by_cases hy : ∃ j, y ∈ T j
      · obtain ⟨j, hj⟩ := hy
        have hyval : Ψf (t, y) = F j t y := hΨval (t, y) j hj
        have hmemj : F j t y ∈ T j := hFmap j t hj
        have hmemTj : F i t x ∈ T j := by
          have h1 : Ψf (t, y) ∈ T j := hyval.symm ▸ hmemj
          have h2 : Ψf (t, x) ∈ T j :=
            Eq.mp (congrArg (fun z => z ∈ T j) hxy.symm) h1
          exact hxval ▸ h2
        have hij : i = j := by
          by_contra hne
          have hboth : F i t x ∈ T i ∩ T j := ⟨hmemi, hmemTj⟩
          rw [disjoint_iff_inter_eq_empty.mp (hdisj i j hne)] at hboth
          exact hboth
        subst hij
        have heq : F i t x = F i t y := hxval.symm.trans (hxy.trans hyval)
        exact (hFbij i t).1 heq
      · have hyval : Ψf (t, y) = y := hΨneg (t, y) hy
        have hxy' : F i t x = y := hxval.symm.trans (hxy.trans hyval)
        exact absurd ⟨i, hxy' ▸ hmemi⟩ hy
    · have hxval : Ψf (t, x) = x := hΨneg (t, x) hx
      by_cases hy : ∃ j, y ∈ T j
      · obtain ⟨j, hj⟩ := hy
        have hyval : Ψf (t, y) = F j t y := hΨval (t, y) j hj
        have hmemj : F j t y ∈ T j := hFmap j t hj
        have hxy' : F j t y = x := hyval.symm.trans (hxy.symm.trans hxval)
        exact absurd ⟨j, hxy' ▸ hmemj⟩ hx
      · have hyval : Ψf (t, y) = y := hΨneg (t, y) hy
        change Ψf (t, x) = Ψf (t, y) at hxy
        rw [hxval, hyval] at hxy
        exact hxy
  have hdisplace : Disjoint ((fun x => Ψf (1, x)) '' (⋃ i, D i)) (⋃ i, D i) := by
    rw [Set.disjoint_left]
    rintro z ⟨x, hxU, rfl⟩ hzU
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
    have hxD : x ∈ D i := hi
    have hxT : x ∈ T i := hDsub i hxD
    have hz : Ψf (1, x) = F i 1 x := hΨval (1, x) i hxT
    have hzT : Ψf (1, x) ∈ T i := hz ▸ hFmap i 1 hxT
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzU
    have hji : j = i := by
      by_contra hne
      have hboth : Ψf (1, x) ∈ T i ∩ T j := ⟨hzT, hDsub j hj⟩
      rw [disjoint_iff_inter_eq_empty.mp (hdisj i j (Ne.symm hne))] at hboth
      exact hboth
    have hDi : Ψf (1, x) ∈ D i := by
      rw [hji] at hj
      exact hj
    exact (Set.disjoint_left.mp (hDmiss i)) ⟨x, hxD, hz.symm⟩ hDi
  exact ⟨⟨Ψf, hcont⟩, hzero, fun t => ⟨hinj t, hsurj t⟩, hdisplace⟩


/-- A point of a prescribed disc, read in the tube coordinate, lands in the model disc. -/
lemma disc_mem_modelDisc_of_chart
    {M : Type*} [TopologicalSpace M] {k : ℕ} {T D : Set M}
    (e : T ≃ₜ ↥(HalfSpace k)) (hdisc : e '' (Subtype.val ⁻¹' D) = modelDisc k)
    {x : M} (hxT : x ∈ T) (hxD : x ∈ D) :
    ((e ⟨x, hxT⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k := by
  rw [← hdisc]
  exact ⟨e ⟨x, hxT⟩, ⟨⟨x, hxT⟩, hxD, rfl⟩, rfl⟩

/-- The bump push, conjugated by a tube coordinate, moves the prescribed disc off itself. -/
lemma tubePush_disc_disjoint_bump
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (data : TubeFamilyData M k ι) (i : ι) :
    Disjoint (tubePush (data.e i) (fun t p => bumpPush k (t : ℝ) p)
      (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 '' data.D i) (data.D i) := by
  classical
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨x, hxD, rfl⟩ := hz1
  have hxT : x ∈ data.T i := data.hDsub i hxD
  have hzT : tubePush (data.e i) (fun t p => bumpPush k (t : ℝ) p)
      (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 x ∈ data.T i :=
    tubePush_mapsTo (data.e i) _ _ 1 hxT
  have hxM : ((data.e i ⟨x, hxT⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) ∈
      modelDisc k :=
    disc_mem_modelDisc_of_chart (data.e i) (data.hdisc i) hxT hxD
  have hzM : ((data.e i ⟨tubePush (data.e i) (fun t p => bumpPush k (t : ℝ) p)
      (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 x, hzT⟩ :
        ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) ∈ modelDisc k :=
    disc_mem_modelDisc_of_chart (data.e i) (data.hdisc i) hzT hz2
  have heq : ((data.e i ⟨tubePush (data.e i) (fun t p => bumpPush k (t : ℝ) p)
      (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 x, hzT⟩ :
        ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) =
      bumpPush k ((1 : unitInterval) : ℝ)
        ((data.e i ⟨x, hxT⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)) := by
    have hsub : (⟨tubePush (data.e i) (fun t p => bumpPush k (t : ℝ) p)
        (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 x, hzT⟩ :
          ↥(data.T i)) =
        (data.e i).symm ⟨bumpPush k ((1 : unitInterval) : ℝ)
          ((data.e i ⟨x, hxT⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)),
          bumpPush_mapsTo_halfSpace (k := k) (t := ((1 : unitInterval) : ℝ))
            (p := ((data.e i ⟨x, hxT⟩ : ↥(HalfSpace k)) : ℝ × EuclideanSpace ℝ (Fin k)))
            (by norm_num) (by norm_num) (data.e i ⟨x, hxT⟩).2⟩ := by
      apply Subtype.ext
      exact tubePush_of_mem (data.e i) (fun t p => bumpPush k (t : ℝ) p)
        (fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp) 1 hxT
    rw [hsub, Homeomorph.apply_symm_apply]
  rw [heq] at hzM
  rw [show ((1 : unitInterval) : ℝ) = 1 from rfl] at hzM
  exact Set.disjoint_left.mp (disjoint_bumpPush_modelDisc k) ⟨_, hxM, rfl⟩ hzM

/-- **End-to-end ambient-isotopy companion.**  A `TubeFamilyData` (the same data consumed by
the push-off theorem) yields an isotopy through **homeomorphisms** whose time-one image of the
union of discs is disjoint from the union, using the bump push as the model push.  This is the
companion to `lashof_p309_from_tube_charts`: that theorem gives the source's range-omission by
open embeddings; this one gives in-place displacement by bijections (the two conclusions are
different and cannot replace each other, see the handoff §4b). -/
theorem lashof_p309_homeomorphism_companion
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (data : TubeFamilyData M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, data.D i)) (⋃ i, data.D i) := by
  classical
  let Φ : unitInterval → (ℝ × EuclideanSpace ℝ (Fin k)) →
      (ℝ × EuclideanSpace ℝ (Fin k)) := fun t p => bumpPush k (t : ℝ) p
  have hΦcont : Continuous (Function.uncurry Φ) := by
    have hg : Continuous (fun q : unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)) =>
        ((q.1 : ℝ), q.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (continuous_bumpPush k).comp hg
  have hΦmap : ∀ t p, 0 ≤ p.1 → 0 ≤ (Φ t p).1 :=
    fun t p hp => bumpPush_mapsTo_halfSpace t.2.1 t.2.2 hp
  have hΦfix : ∀ t p, p.1 < 1 / 4 → Φ t p = p :=
    fun t p hp => bumpPush_fixes_collar (le_of_lt hp)
  have hΦbij : ∀ t, Function.Bijective (Φ t) :=
    fun t => bumpPush_bijective t.2.1 t.2.2
  have hΦH : ∀ t p, Φ t p ∈ HalfSpace k ↔ p ∈ HalfSpace k :=
    fun t p => bumpPush_mem_halfSpace_iff t.2.1 t.2.2 p
  have hΦ0 : Φ 0 = id := by
    funext p
    show bumpPush k ((0 : unitInterval) : ℝ) p = p
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl]
    exact congrFun (bumpPush_zero_eq_id k) p
  refine exists_simultaneous_homeomorphism_isotopy data.T data.D
    (fun i => tubePush (data.e i) Φ hΦmap) data.hclosed data.hdisj data.hlf data.hDsub ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact tubePush_continuous (data.hclosed i) (data.e i) Φ hΦcont hΦmap hΦfix (data.hfront i)
  · intro i t
    exact tubePush_bijective (data.e i) Φ hΦmap hΦbij hΦH t
  · intro i
    exact tubePush_zero (data.e i) Φ hΦmap hΦ0
  · intro i t x hx
    exact tubePush_of_not_mem (data.e i) Φ hΦmap t hx
  · intro i t x hx
    exact tubePush_mapsTo (data.e i) Φ hΦmap t hx
  · intro i
    exact tubePush_disc_disjoint_bump data i

/-- Non-vacuity of the companion on the single slab tube. -/
theorem slab_p309_homeomorphism_companion (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (slabTubeData k).D i))
        (⋃ i, (slabTubeData k).D i) :=
  lashof_p309_homeomorphism_companion (slabTubeData k)

/-- Non-vacuity of the companion on the two-slab family (two disjoint tubes). -/
theorem twoSlab_p309_homeomorphism_companion (k : ℕ) :
    ∃ Ψ : C(unitInterval × (ℝ × EuclideanSpace ℝ (Fin k)),
        ℝ × EuclideanSpace ℝ (Fin k)),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (twoSlabTubeData k).D i))
        (⋃ i, (twoSlabTubeData k).D i) :=
  lashof_p309_homeomorphism_companion (twoSlabTubeData k)

/-- **Ambient-isotopy companion at the chart interface.**  The same `TubeChart` family consumed
by `lashof_p309_from_tube_charts` also yields the homeomorphism-level isotopy whose time-one
image of the union of discs is disjoint from the union.  Consumers can use either conclusion
with the same chart data. -/
theorem lashof_p309_homeomorphism_companion_from_tube_charts
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (charts : ι → TubeChart M k)
    (hdisj : ∀ i j, i ≠ j → Disjoint (charts i).T (charts j).T)
    (hlf : LocallyFinite fun i => (charts i).T) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (charts i).D)) (⋃ i, (charts i).D) := by
  let data : TubeFamilyData M k ι :=
    { T := fun i => (charts i).T
      D := fun i => (charts i).D
      hclosed := fun i => (charts i).hclosed
      hdisj := hdisj
      hlf := hlf
      hDsub := fun i => (charts i).hDsub
      e := fun i => (charts i).e
      hdisc := fun i => (charts i).hdisc
      hint := fun i => (charts i).hint
      hfront := fun i => (charts i).hfront }
  exact lashof_p309_homeomorphism_companion data

/-- Non-vacuity of the chart-interface companion on the L1 Euclidean tube. -/
theorem euclidean_p309_homeomorphism_companion_instance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {n : E} (hn : ‖n‖ = 1) {k : ℕ} (hk : finrank ℝ E = k + 1) (p : E) (r : ℝ) :
    ∃ Ψ : C(unitInterval × E, E),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (singleTubeChart hn hk p r).D)
        (singleTubeChart hn hk p r).D := by
  have h := lashof_p309_homeomorphism_companion_from_tube_charts
    (fun _ : Unit => singleTubeChart hn hk p r)
    (by
      intro i j hij
      exact absurd (Subsingleton.elim i j) hij)
    (by
      intro x
      exact ⟨univ, Filter.univ_mem, Set.finite_univ.subset (Set.subset_univ _)⟩)
  simpa [iUnion_const] using h

/-- The producer's second consumer: the ambient-isotopy companion.  The same
`TubeChartProducer` that yields the push-off isotopy (`toGlobalIsotopy`) also yields the
homeomorphism-level isotopy with in-place disc displacement. -/
theorem TubeChartProducer.toHomeomorphismCompanion
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*}
    (P : TubeChartProducer M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) '' (⋃ i, (P.chart i).D)) (⋃ i, (P.chart i).D) :=
  lashof_p309_homeomorphism_companion_from_tube_charts P.chart P.hdisj P.hlf

/-- The thin chart-level geometric input's second consumer: the ambient-isotopy companion,
stated through the producer's charts. -/
theorem FlatChartFamily.toHomeomorphismCompanion
    {M : Type*} [TopologicalSpace M] {k : ℕ} {ι : Type*} (F : FlatChartFamily M k ι) :
    ∃ Ψ : C(unitInterval × M, M),
      (∀ x, Ψ (0, x) = x) ∧
      (∀ t, Function.Bijective fun x => Ψ (t, x)) ∧
      Disjoint ((fun x => Ψ (1, x)) ''
        (⋃ i, (F.toChartFamilyData.toProducer.chart i).D))
        (⋃ i, (F.toChartFamilyData.toProducer.chart i).D) :=
  F.toChartFamilyData.toProducer.toHomeomorphismCompanion

/-- The single slab disc is nonempty, so the companion's disjointness conclusion has content. -/
lemma slabTubeData_D_nonempty (k : ℕ) : ((slabTubeData k).D ()).Nonempty := by
  refine ⟨(-1, 0), ?_⟩
  show ((-1 : ℝ) + 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
  rw [norm_zero]
  norm_num

/-- The two-slab discs are nonempty (both of them). -/
lemma twoSlabTubeData_D_nonempty (k : ℕ) :
    ((twoSlabTubeData k).D false).Nonempty ∧ ((twoSlabTubeData k).D true).Nonempty := by
  constructor
  · refine ⟨(-1, 0), ?_⟩
    show ((-1 : ℝ) + 1) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
    rw [norm_zero]
    norm_num
  · refine ⟨(2, 0), ?_⟩
    show ((2 : ℝ) - 2) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin k))‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2
    rw [norm_zero]
    norm_num

end EuclideanGeometry

end Conjugation

end LashofTubeAssembly
