/-
DS019 --- original end normalization.

Let `M` be the original compact metric ambient space, `u : E4 -> M` the original
open embedding, `P = {u 0}ᶜ` the original puncture with its inherited metric and
topology, and let `f : ι -> P` be an original injective locally finite singleton
family.  Assuming the two structures of the eventual original-puncture consumer,
`ChartedSpace E4 P` and `ContractibleSpace P`, we produce one homeomorphism
`H : P ≃ₜ P` with compactly supported displacement and actual Euclidean
coordinates `q : ι -> {0}ᶜ` of the *shifted* family `H ∘ f`, all lying in the
small end `‖q i‖ < R`, with finite positive-norm superlevels and with every
original center that was already in the end fixed.

The construction is the accepted composition:

* the finite bad set `{i | f i ∉ u '' ball 0 R}` comes from compactness of `M`
  and original local finiteness (DS013, actual verified source);
* the accepted original center compression moves exactly those finitely many
  centers into the open nonempty end (accepted L1 integration source);
* DS013 lifts the *same* shifted family `H ∘ f` to actual coordinates.

No homeomorphism, coordinate family, finite-badness, countability or infinity is
an input.  No puncture topology is introduced: everything uses the inherited
subtype metric/topology.  The calibration terminals at the end instantiate the
empty index, an arbitrary finite index, and a genuine two-center configuration
in the original chart with one center outside the small end; in the last case
the produced `H` really moves that bad center.
-/
import Submission.P4D.Port436
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

import Submission.P4D.EndCenterControl
import Submission.P4D.OriginalCenterCompression

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false

namespace OriginalEndNormalization

open Set Metric Topology

/-- The ambient Euclidean four-space used by the original open chart. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The original puncture, with the inherited metric and topology. -/
abbrev P {M : Type*} [TopologicalSpace M] (u : E4 → M) : Set M := {u 0}ᶜ

/-- The Euclidean puncture. -/
abbrev P0 : Set E4 := {0}ᶜ

/-- Local finiteness is preserved by a homeomorphism applied to the members of
the family.  This is the topological transfer used for the shifted singleton
family `H '' {f i} = {H (f i)}`; it uses the actual homeomorphism `H`. -/
private theorem locallyFinite_homeomorph_image
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} {g : ι → Set X} (hg : LocallyFinite g) (e : X ≃ₜ Y) :
    LocallyFinite fun i => e '' g i := by
  intro y
  obtain ⟨t, ht, hfin⟩ := hg (e.symm y)
  have hnhds : e '' t ∈ 𝓝 y := by
    simpa using e.isOpenMap.image_mem_nhds (x := e.symm y) ht
  refine ⟨e '' t, hnhds, hfin.subset ?_⟩
  rintro i ⟨z, hz, hzt⟩
  rcases hz with ⟨x, hx, rfl⟩
  rcases hzt with ⟨x', hx', hxx'⟩
  have hxx : x' = x := e.injective hxx'
  exact ⟨x, hx, hxx ▸ hx'⟩

/-- Terminal: normalize the original locally finite center family into actual
Euclidean coordinates of a compactly supported homeomorphism of the original
puncture, with all coordinates inside the small end of radius `R`. -/
theorem exists_end_normalization
    {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace E4 (P u)] [ContractibleSpace (P u)]
    {ι : Type*} (f : ι → P u)
    (hf : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set (P u))))
    (R : ℝ) (hR : 0 < R) :
    ∃ (H : P u ≃ₜ P u) (q : ι → P0),
      IsCompact (closure {x : P u | H x ≠ x}) ∧
      (∀ i, DSEndCenterControl.punctureMap u hu (q i) = H (f i)) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set P0)) ∧
      (∀ i, ‖(q i : E4)‖ < R) ∧
      (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (∀ i, ((f i : M) ∈ u '' ball (0 : E4) R) → H (f i) = f i) := by
  classical
  -- The open end inside the original puncture.
  let E : Set (P u) := {x | (x : M) ∈ u '' ball (0 : E4) R}
  have hEopen : IsOpen E := by
    have hball : IsOpen (u '' ball (0 : E4) R) := hu.isOpenMap _ isOpen_ball
    exact hball.preimage continuous_subtype_val
  -- The end is nonempty: a nonzero vector of norm < R, with no index used.
  have hEn : E.Nonempty := by
    let v : E4 := (R / 2) • DSEndCenterControl.e0
    have hvne : v ≠ 0 := by
      intro hv
      have hzero : ‖v‖ = 0 := by rw [hv, norm_zero]
      have hvnorm : ‖v‖ = R / 2 := by
        change ‖(R / 2) • DSEndCenterControl.e0‖ = R / 2
        rw [norm_smul, DSEndCenterControl.norm_e0, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rw [hvnorm] at hzero
      linarith
    have hvnorm : ‖v‖ = R / 2 := by
      change ‖(R / 2) • DSEndCenterControl.e0‖ = R / 2
      rw [norm_smul, DSEndCenterControl.norm_e0, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    refine ⟨⟨u v, ?_⟩, ?_⟩
    · intro h
      exact hvne (hu.isEmbedding.injective h)
    · exact ⟨v, by rw [mem_ball_zero_iff, hvnorm]; linarith, rfl⟩
  -- Only finitely many original centers are outside the end (compactness of M).
  have hbad : {i | f i ∉ E}.Finite := by
    have h := DSEndCenterControl.finite_bad_centers u hu f hLF R hR
    simpa [E] using h
  -- Accepted original center compression moves exactly the finite bad centers.
  obtain ⟨H, hHcompact, hHmove, hHfix⟩ :=
    OriginalCenterCompression.exists_original_center_compression
      (M := P u) f hf hLF E hEopen hEn hbad
  -- The shifted family `H ∘ f` is the family whose coordinates are lifted.
  let g : ι → P u := fun i => H (f i)
  have hginj : Function.Injective g := by
    intro i j h
    exact hf (H.injective h)
  have hgLF : LocallyFinite (fun i => ({g i} : Set (P u))) := by
    have h := locallyFinite_homeomorph_image
      (g := fun i => ({f i} : Set (P u))) hLF H
    simpa [g, Set.image_singleton] using h
  have hinside : ∀ i, (g i : M) ∈ u '' ball (0 : E4) R := by
    intro i
    exact hHmove i
  -- DS013 lifts the same shifted family to actual Euclidean coordinates.
  obtain ⟨q, hqmap, hqinj, hqLF, hqnorm, hqfin⟩ :=
    DSEndCenterControl.exists_lift_coordinates u hu g hginj hgLF R hR hinside
  refine ⟨H, q, hHcompact, ?_, hqinj, hqLF, hqnorm, hqfin, ?_⟩
  · intro i
    exact hqmap i
  · intro i hi
    exact hHfix i hi

/-- Empty original index: the same terminal instantiates with the empty family
and produces a compactly supported `H` together with the unique empty coordinate
family. -/
theorem calibration_empty_index
    {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace E4 (P u)] [ContractibleSpace (P u)] :
    ∃ (H : P u ≃ₜ P u) (q : Empty → P0),
      IsCompact (closure {x : P u | H x ≠ x}) ∧
      (∀ i, DSEndCenterControl.punctureMap u hu (q i) = H ((fun j : Empty => j.elim) i)) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set P0)) ∧
      (∀ i, ‖(q i : E4)‖ < 1) ∧
      (∀ ε : ℝ, 0 < ε → {i : Empty | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (∀ i, (((fun j : Empty => j.elim) i : M) ∈ u '' ball (0 : E4) 1) →
        H ((fun j : Empty => j.elim) i) = (fun j : Empty => j.elim) i) := by
  obtain ⟨H, q, hc, hmap, hinj, hLF, hnorm, hfin, hfix⟩ :=
    exists_end_normalization u hu (fun i : Empty => i.elim) (fun i => i.elim)
      (locallyFinite_of_finite _) 1 (by norm_num)
  exact ⟨H, q, hc, hmap, hinj, hLF, hnorm, hfin, fun i => i.elim⟩

/-- Arbitrary finite original index: local finiteness is automatic, so the same
terminal instantiates without any compactness or finiteness premise on `f`. -/
theorem calibration_finite_index
    {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace E4 (P u)] [ContractibleSpace (P u)]
    {ι : Type*} [Finite ι] (f : ι → P u)
    (hf : Function.Injective f) (R : ℝ) (hR : 0 < R) :
    ∃ (H : P u ≃ₜ P u) (q : ι → P0),
      IsCompact (closure {x : P u | H x ≠ x}) ∧
      (∀ i, DSEndCenterControl.punctureMap u hu (q i) = H (f i)) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set P0)) ∧
      (∀ i, ‖(q i : E4)‖ < R) ∧
      (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (∀ i, ((f i : M) ∈ u '' ball (0 : E4) R) → H (f i) = f i) :=
  exists_end_normalization u hu f hf (locallyFinite_of_finite _) R hR

/-- Genuine two-center calibration, parametric in the original chart `u`.

The original family is `f 0 = u ((1/2) e0)` and `f 1 = u (2 e0)`.  With `R = 1`
the first center lies in the small end and is fixed by the produced `H`, while
the second center is genuinely outside and is really moved.  The lifted
coordinates satisfy `q 0 = (1/2) e0` and `q 1 ≠ 2 e0`, and the shifted center
`H (f 1)` lies in the small end (so `‖q 1‖ < 1`). -/
theorem calibration_two_centers
    {M : Type*} [MetricSpace M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    [ChartedSpace E4 (P u)] [ContractibleSpace (P u)] :
    ∃ (f : Fin 2 → P u) (H : P u ≃ₜ P u) (q : Fin 2 → P0),
      Function.Injective f ∧
      LocallyFinite (fun i => ({f i} : Set (P u))) ∧
      ((f 0 : M) ∈ u '' ball (0 : E4) 1) ∧
      ((f 1 : M) ∉ u '' ball (0 : E4) 1) ∧
      IsCompact (closure {x : P u | H x ≠ x}) ∧
      (∀ i, DSEndCenterControl.punctureMap u hu (q i) = H (f i)) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set P0)) ∧
      (∀ i, ‖(q i : E4)‖ < 1) ∧
      (∀ ε : ℝ, 0 < ε → {i : Fin 2 | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (q 0 : E4) = (1 / 2 : ℝ) • DSEndCenterControl.e0 ∧
      (q 1 : E4) ≠ (2 : ℝ) • DSEndCenterControl.e0 ∧
      H (f 1) ≠ f 1 := by
  classical
  let c : Fin 2 → E4 := fun i =>
    if i = 0 then (1 / 2 : ℝ) • DSEndCenterControl.e0
    else (2 : ℝ) • DSEndCenterControl.e0
  have hc0 : c 0 = (1 / 2 : ℝ) • DSEndCenterControl.e0 := by simp [c]
  have hc1 : c 1 = (2 : ℝ) • DSEndCenterControl.e0 := by simp [c]
  have hc0n : ‖c 0‖ = 1 / 2 := by
    rw [hc0, DSEndCenterControl.norm_smul_e0]; norm_num
  have hc1n : ‖c 1‖ = 2 := by
    rw [hc1, DSEndCenterControl.norm_smul_e0]; norm_num
  have hcne0 : c 0 ≠ 0 := by
    rw [hc0]
    exact smul_ne_zero (by norm_num) DSEndCenterControl.e0_ne_zero
  have hcne1 : c 1 ≠ 0 := by
    rw [hc1]
    exact smul_ne_zero (by norm_num) DSEndCenterControl.e0_ne_zero
  have hcne : ∀ i, c i ≠ 0 := by
    intro i
    fin_cases i
    · exact hcne0
    · exact hcne1
  have hc0mem : c 0 ∈ P0 := by
    simp only [P0, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hcne 0
  have hc1mem : c 1 ∈ P0 := by
    simp only [P0, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact hcne 1
  have hc01 : c 0 ≠ c 1 := by
    intro h
    have hnorm : ‖c 0‖ = ‖c 1‖ := congrArg norm h
    rw [hc0n, hc1n] at hnorm
    norm_num at hnorm
  have hcinj : Function.Injective c := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd h hc01
    · exact absurd h.symm hc01
    · rfl
  let f : Fin 2 → P u := fun i => ⟨u (c i), fun h0 => hcne i (hu.isEmbedding.injective h0)⟩
  have hf : Function.Injective f := by
    intro i j h
    exact hcinj (hu.isEmbedding.injective (congrArg Subtype.val h))
  have hf0 : (f 0 : M) = u ((1 / 2 : ℝ) • DSEndCenterControl.e0) := by simp [f, c]
  have hf1 : (f 1 : M) = u ((2 : ℝ) • DSEndCenterControl.e0) := by simp [f, c]
  have hgood0 : (f 0 : M) ∈ u '' ball (0 : E4) 1 := by
    refine ⟨c 0, ?_, hf0⟩
    rw [mem_ball_zero_iff, hc0n]
    norm_num
  have hbad1 : (f 1 : M) ∉ u '' ball (0 : E4) 1 := by
    rintro ⟨y, hy, huy⟩
    have hy2 : y = (2 : ℝ) • DSEndCenterControl.e0 :=
      hu.isEmbedding.injective (by rw [huy, hf1])
    rw [mem_ball_zero_iff, hy2, DSEndCenterControl.norm_smul_e0] at hy
    norm_num at hy
  obtain ⟨H, q, hHcompact, hqmap, hqinj, hqLF, hqnorm, hqfin, hHfix⟩ :=
    exists_end_normalization u hu f hf (locallyFinite_of_finite _) 1 (by norm_num)
  -- The shifted bad center lies in the small end.
  have hH1in : (H (f 1) : M) ∈ u '' ball (0 : E4) 1 := by
    refine ⟨(q 1 : E4), ?_, ?_⟩
    · rw [mem_ball_zero_iff]
      exact hqnorm 1
    · have h := congrArg (fun z : P u => (z : M)) (hqmap 1)
      simpa [DSEndCenterControl.punctureMap_val] using h
  have hmoved : H (f 1) ≠ f 1 := by
    intro h
    exact hbad1 (h ▸ hH1in)
  have hq0 : (q 0 : E4) = (1 / 2 : ℝ) • DSEndCenterControl.e0 := by
    have hH0 : H (f 0) = f 0 := hHfix 0 hgood0
    have hsub : q 0 = ⟨c 0, hc0mem⟩ := by
      apply DSEndCenterControl.punctureMap_injective u hu
      rw [hqmap 0, hH0]
      exact Subtype.ext rfl
    calc
      (q 0 : E4) = c 0 := congrArg (fun z : P0 => (z : E4)) hsub
      _ = (1 / 2 : ℝ) • DSEndCenterControl.e0 := hc0
  have hq1 : (q 1 : E4) ≠ (2 : ℝ) • DSEndCenterControl.e0 := by
    intro hq1val
    have hq1c : (q 1 : E4) = c 1 := by rw [hq1val, hc1]
    have hsub : q 1 = ⟨c 1, hc1mem⟩ := Subtype.ext hq1c
    have : H (f 1) = f 1 := by
      rw [← hqmap 1, hsub]
      exact Subtype.ext rfl
    exact hmoved this
  exact ⟨f, H, q, hf, locallyFinite_of_finite _, hgood0, hbad1, hHcompact,
    hqmap, hqinj, hqLF, hqnorm, hqfin, hq0, hq1, hmoved⟩

end OriginalEndNormalization
