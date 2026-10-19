/-
Copyright (c) 2026 DeepSeek proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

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
open Set Topology Function Filter
open scoped Topology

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
          have h2 : Ψf (t, x) ∈ T j := hxy.symm ▸ h1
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
