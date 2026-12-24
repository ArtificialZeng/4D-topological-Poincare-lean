import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Locally Finite Parallel Homeomorphism Pasting & 5D Handle Cancellation Models
(Freedman–Quinn §7.6–7.7, BKKPR §20.1, Milnor h-Cobordism Thm 5.4)

This module proves the global parallel pasting theorems required in Layer D (5D proper h-cobordism
over `[0, ∞)`), where infinitely many operations must be executed **simultaneously** on locally
finite, pairwise disjoint compact blocks:

1. **`paste_locallyFinite_homeomorphs`**: Given a locally finite, pairwise disjoint family of
   open-supported self-homeomorphisms `{h i : X ≃ₜ X}` (each fixing `(U i)ᶜ` where `U i ⊆ B i`
   and `{B i}` is locally finite and closed, or simply `{U i}` locally finite and pairwise
   disjoint!), their simultaneous parallel application is a global homeomorphism `H : X ≃ₜ X`
   with inverse equal to the simultaneous parallel application of `{(h i).symm}`!
   This directly powers:
   - simultaneous disjoint local topological Whitney moves on `M_{1/2}` (over `[0, ∞)`),
   - simultaneous disjoint bounded-spread handle slides in each round of `ControlledUnimodular`,
   - simultaneous disjoint local isotopies in noncompact 4- and 5-manifolds.
2. **`global_homeomorph_of_locallyFinite_block_replacements`**: Given a continuous map
   `π : W → Y` which is a homeomorphism outside a locally finite family of pairwise disjoint
   closed blocks `{K i}` with open interiors `{U i}` (`K i = closure (U i)` or `π '' (K i \ U i)`
   matching boundary) and local replacement homeomorphisms `e i : K i ≃ₜ π '' K i` agreeing with
   `π` on `K i \ U i`, constructs a global homeomorphism `W ≃ₜ Y`!
   Applied to `Y = M₀ × unitInterval`, this performs **simultaneous disjoint 2/3-handle
   cancellation over `[0, ∞)`** to produce `W ≃ₜ M₀ × unitInterval`!
3. **Explicit 5D Birth-Death Morse Function (`birthDeath5D`)**:
   For `c > 0`, `f_c(x₀, x₁, y, w₀, w₁) = -(x₀² + x₁²) + (y³ - 3 c y) + (w₀² + w₁²)` has
   exact critical points `(0, 0, ±√c, 0, 0)` (indices 2 and 3), while for `c < 0` it has
   ZERO critical points anywhere in `ℝ⁵` (strictly positive `∂/∂y ≥ -3 c > 0`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function

/-! ### Part 1: Simultaneous Parallel Pasting of Locally Finite Disjoint Homeomorphisms -/

section ParallelPasting

variable {X ι : Type*} [TopologicalSpace X]

/-- Pointwise evaluation of a disjoint family of self-homeomorphisms `{h i}` supported in `{U i}`. -/
def parallelApply (U : ι → Set X) (h : ι → (X ≃ₜ X)) (x : X) : X :=
  letI := Classical.dec (∃ i, x ∈ U i)
  if hx : ∃ i, x ∈ U i then h hx.choose x else x

lemma parallelApply_eq_of_mem {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    (hdisj : Pairwise (Disjoint on U)) {i : ι} {x : X} (hx : x ∈ U i) :
    parallelApply U h x = h i x := by
  classical
  have hex : ∃ j, x ∈ U j := ⟨i, hx⟩
  simp only [parallelApply, hex, ↓reduceDIte]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hex.choose_spec hx
  rw [heq]

lemma parallelApply_eq_self_of_not_mem {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    {x : X} (hx : ∀ i, x ∉ U i) :
    parallelApply U h x = x := by
  classical
  have hnot : ¬ ∃ i, x ∈ U i := by push Not; exact hx
  simp only [parallelApply, hnot, ↓reduceDIte]

lemma homeo_maps_support {U : Set X} {h : X ≃ₜ X}
    (hsupp : ∀ x, x ∉ U → h x = x) {x : X} :
    h x ∈ U ↔ x ∈ U := by
  constructor
  · intro hhx
    by_contra hx
    rw [hsupp x hx] at hhx
    exact hx hhx
  · intro hx
    by_contra hhx
    have hfix : h (h x) = h x := hsupp (h x) hhx
    have hxx : h x = x := h.injective hfix
    exact hhx (hxx.symm ▸ hx)

lemma homeo_symm_supp {U : Set X} {h : X ≃ₜ X}
    (hsupp : ∀ x, x ∉ U → h x = x) :
    ∀ x, x ∉ U → h.symm x = x := by
  intro x hx
  apply h.injective
  rw [h.apply_symm_apply, hsupp x hx]

/-- Continuity of `parallelApply` whenever `{U i}` is locally finite and `h i` fixes `(U i)ᶜ`!
Note: We do NOT even need `U i` to be open or closed — `LocallyFinite U` suffices because every
point `x` has an open neighborhood `V` meeting only FINITELY many `U i`, and on `V` the map
`parallelApply U h` equals the finite composition of `h i` over those finitely many `i`!! -/
theorem continuous_parallelApply {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    (hlf : LocallyFinite U)
    (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i x, x ∉ U i → h i x = x) :
    Continuous (parallelApply U h) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨V, hVnhds, hVfin⟩ := hlf x
  -- Enumerate the finitely many indices `F : Finset ι` whose `U i` meets `V`.
  let F : Finset ι := hVfin.toFinset
  -- On `V`, `parallelApply U h` agrees with the finite composition of `h i` for `i ∈ F`!
  let L : List ι := F.toList
  let compL : List ι → X → X := fun l y => l.foldr (fun i acc => h i acc) y
  have hcompL_cont : ∀ l : List ι, Continuous (compL l) := by
    intro l
    induction l with
    | nil => exact continuous_id
    | cons i t ih => exact (h i).continuous.comp ih
  have hcompL_eq : ∀ (l : List ι), l.Nodup → ∀ y : X,
      (∀ i, y ∈ U i → i ∈ l) →
      compL l y = parallelApply U h y := by
    intro l hnd y hy
    induction l with
    | nil =>
      simp only [compL, List.foldr_nil]
      exact (parallelApply_eq_self_of_not_mem fun i hi => by simpa using hy i hi).symm
    | cons i t ih =>
      simp only [compL, List.foldr_cons]
      have hnd_cons := List.nodup_cons.mp hnd
      by_cases hyi : y ∈ U i
      · -- `y ∈ U i`, so `y ∉ U j` for all `j ∈ t` (since `i ∉ t` and `U` pairwise disjoint!)
        have hnot_t : ∀ j ∈ t, y ∉ U j := fun j hj hyj =>
          hnd_cons.1 (by
            have heq : i = j := by
              by_contra hne
              exact Set.disjoint_left.mp (hdisj hne) hyi hyj
            rwa [heq])
        have hfold_fix : compL t y = y := by
          clear ih hy hnd hnd_cons
          induction t with
          | nil => rfl
          | cons j r ihr =>
            change h j (compL r y) = y
            rw [ihr (fun k hk => hnot_t k (List.mem_cons_of_mem j hk))]
            exact hsupp j y (hnot_t j (List.mem_cons_self ..))
        change h i (compL t y) = parallelApply U h y
        rw [hfold_fix, parallelApply_eq_of_mem hdisj hyi]
      · -- `y ∉ U i`, so every `j` with `y ∈ U j` lies in `t`!
        have hyt : ∀ j, y ∈ U j → j ∈ t := fun j hyj => by
          rcases List.mem_cons.mp (hy j hyj) with rfl | hjt
          · exact absurd hyj hyi
          · exact hjt
        change h i (compL t y) = parallelApply U h y
        rw [ih hnd_cons.2 hyt]
        -- Show `parallelApply U h y ∉ U i` so `h i` fixes it!
        have hnotU : parallelApply U h y ∉ U i := by
          by_cases hex : ∃ j, y ∈ U j
          · rcases hex with ⟨j, hyj⟩
            rw [parallelApply_eq_of_mem hdisj hyj]
            have hmemj : h j y ∈ U j := (homeo_maps_support (hsupp j)).mpr hyj
            have hij : j ≠ i := fun h => hyi (h ▸ hyj)
            exact fun hmemi => Set.disjoint_left.mp (hdisj hij) hmemj hmemi
          · push Not at hex
            rw [parallelApply_eq_self_of_not_mem hex]
            exact hyi
        exact hsupp i _ hnotU
  have hev : parallelApply U h =ᶠ[𝓝 x] compL L := by
    filter_upwards [hVnhds] with y hyV
    refine (hcompL_eq L (Finset.nodup_toList F) y ?_).symm
    intro i hyi
    rw [Finset.mem_toList]
    exact hVfin.mem_toFinset.mpr ⟨y, hyi, hyV⟩
  exact (hcompL_cont L).continuousAt.congr hev.symm

/-- **Simultaneous Parallel Pasting Theorem (`paste_locallyFinite_homeomorphs`)**:
Any locally finite, pairwise disjoint family of self-homeomorphisms `{h i : X ≃ₜ X}` supported
in `{U i}` pastes simultaneously to a global self-homeomorphism `H : X ≃ₜ X`! -/
def paste_locallyFinite_homeomorphs {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    (hlf : LocallyFinite U)
    (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i x, x ∉ U i → h i x = x) : X ≃ₜ X where
  toFun := parallelApply U h
  invFun := parallelApply U (fun i => (h i).symm)
  left_inv x := by
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxi⟩
      rw [parallelApply_eq_of_mem hdisj hxi]
      have hhxi : h i x ∈ U i := (homeo_maps_support (hsupp i)).mpr hxi
      rw [parallelApply_eq_of_mem hdisj hhxi, (h i).symm_apply_apply]
    · push Not at hex
      rw [parallelApply_eq_self_of_not_mem hex, parallelApply_eq_self_of_not_mem hex]
  right_inv x := by
    by_cases hex : ∃ i, x ∈ U i
    · rcases hex with ⟨i, hxi⟩
      rw [parallelApply_eq_of_mem hdisj hxi]
      have hsymm_supp := homeo_symm_supp (hsupp i)
      have hhxi : (h i).symm x ∈ U i := (homeo_maps_support hsymm_supp).mpr hxi
      rw [parallelApply_eq_of_mem hdisj hhxi, (h i).apply_symm_apply]
    · push Not at hex
      rw [parallelApply_eq_self_of_not_mem hex, parallelApply_eq_self_of_not_mem hex]
  continuous_toFun := continuous_parallelApply hlf hdisj hsupp
  continuous_invFun := continuous_parallelApply hlf hdisj (fun i => homeo_symm_supp (hsupp i))

lemma paste_locallyFinite_homeomorphs_apply_of_mem {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    (hlf : LocallyFinite U) (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i x, x ∉ U i → h i x = x) {i : ι} {x : X} (hx : x ∈ U i) :
    paste_locallyFinite_homeomorphs hlf hdisj hsupp x = h i x :=
  parallelApply_eq_of_mem hdisj hx

lemma paste_locallyFinite_homeomorphs_apply_of_not_mem {U : ι → Set X} {h : ι → (X ≃ₜ X)}
    (hlf : LocallyFinite U) (hdisj : Pairwise (Disjoint on U))
    (hsupp : ∀ i x, x ∉ U i → h i x = x) {x : X} (hx : ∀ i, x ∉ U i) :
    paste_locallyFinite_homeomorphs hlf hdisj hsupp x = x :=
  parallelApply_eq_self_of_not_mem hx

end ParallelPasting

/-! ### Part 2: Simultaneous Disjoint Cobordism-Block Replacement (`W ≃ₜ Y`) -/

section BlockReplacement

variable {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]

/-- **Simultaneous Locally Finite Block Replacement Theorem**:
Suppose `W` and `Y` are covered by an exterior complement together with locally finite,
pairwise disjoint families of closed blocks `{K i ⊆ W}` and `{L i ⊆ Y}` with open subsets
`U i ⊆ K i` and `V i ⊆ L i`, together with:
- an exterior homeomorphism `eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y)`, and
- for each `i`, a block homeomorphism `eBlock i : K i ≃ₜ L i` agreeing with `eOut` on `K i \ U i`
  (and mapping `U i` onto `V i`).
Then `eOut` and `{eBlock i}` paste simultaneously to a **global homeomorphism `W ≃ₜ Y`**!

Applied with `Y = M₀ × unitInterval`, this performs simultaneous disjoint 2/3-handle
cancellation across infinitely many blocks over `[0, ∞)`. -/
def paste_locallyFinite_block_homeomorph
    (K : ι → Set W) (U : ι → Set W)
    (L : ι → Set Y) (V : ι → Set Y)
    (hK_closed : ∀ i, IsClosed (K i)) (hL_closed : ∀ i, IsClosed (L i))
    (hU_open : ∀ i, IsOpen (U i)) (hV_open : ∀ i, IsOpen (V i))
    (hUK : ∀ i, U i ⊆ K i) (hVL : ∀ i, V i ⊆ L i)
    (hK_lf : LocallyFinite K) (hL_lf : LocallyFinite L)
    (hK_disj : Pairwise (Disjoint on K)) (hL_disj : Pairwise (Disjoint on L))
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y))
    (eBlock : ∀ i, K i ≃ₜ L i)
    (hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i)
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1) : W ≃ₜ Y := by
  classical
  let Wout : Set W := (⋃ i, U i)ᶜ
  let Yout : Set Y := (⋃ i, V i)ᶜ
  have hWout_closed : IsClosed Wout := (isOpen_iUnion hU_open).isClosed_compl
  have hYout_closed : IsClosed Yout := (isOpen_iUnion hV_open).isClosed_compl
  have hagree_inv : ∀ i (y : Y) (hyL : y ∈ L i) (hyOut : y ∈ Yout),
      ((eBlock i).symm ⟨y, hyL⟩).1 = (eOut.symm ⟨y, hyOut⟩).1 := by
    intro i y hyL hyOut
    set x := (eBlock i).symm ⟨y, hyL⟩
    have hxnotU : x.1 ∉ U i := by
      intro hxi
      have hyV : (eBlock i x).1 ∈ V i := (hmaps_UV i x).mp hxi
      have hyeq : (eBlock i x).1 = y := congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
      rw [hyeq] at hyV
      exact hyOut (mem_iUnion.mpr ⟨i, hyV⟩)
    have hxOut : x.1 ∈ Wout := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
      by_cases hij : j = i
      · exact hxnotU (hij ▸ hxj)
      · exact Set.disjoint_left.mp (hK_disj hij) (hUK j hxj) x.2
    have hval : (eOut ⟨x.1, hxOut⟩).1 = y := by
      rw [← hagree i x.1 x.2 hxOut]
      exact congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
    have hsub : eOut ⟨x.1, hxOut⟩ = ⟨y, hyOut⟩ := Subtype.ext hval
    have hinv := congrArg (fun p => (eOut.symm p).1) hsub
    simpa [eOut.symm_apply_apply] using hinv
  let fwd : W → Y := fun x =>
    if hx : ∃ i, x ∈ K i then (eBlock hx.choose ⟨x, hx.choose_spec⟩).1
    else (eOut ⟨x, fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      exact hx ⟨i, hUK i hi⟩⟩).1
  let bwd : Y → W := fun y =>
    if hy : ∃ i, y ∈ L i then ((eBlock hy.choose).symm ⟨y, hy.choose_spec⟩).1
    else (eOut.symm ⟨y, fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨i, hi⟩
      exact hy ⟨i, hVL i hi⟩⟩).1
  have hfwd_K : ∀ i (x : W) (hx : x ∈ K i), fwd x = (eBlock i ⟨x, hx⟩).1 := by
    intro i x hx
    have hex : ∃ j, x ∈ K j := ⟨i, hx⟩
    simp only [fwd, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hK_disj hne) hex.choose_spec hx
    subst heq; rfl
  have hfwd_out : ∀ (x : W) (hx : x ∈ Wout), fwd x = (eOut ⟨x, hx⟩).1 := by
    intro x hx
    by_cases hex : ∃ i, x ∈ K i
    · rcases hex with ⟨i, hxi⟩
      rw [hfwd_K i x hxi, hagree i x hxi hx]
    · simp only [fwd, hex, ↓reduceDIte]
  have hbwd_L : ∀ i (y : Y) (hy : y ∈ L i), bwd y = ((eBlock i).symm ⟨y, hy⟩).1 := by
    intro i y hy
    have hex : ∃ j, y ∈ L j := ⟨i, hy⟩
    simp only [bwd, hex, ↓reduceDIte]
    have heq : hex.choose = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hL_disj hne) hex.choose_spec hy
    subst heq; rfl
  have hbwd_out : ∀ (y : Y) (hy : y ∈ Yout), bwd y = (eOut.symm ⟨y, hy⟩).1 := by
    intro y hy
    by_cases hex : ∃ i, y ∈ L i
    · rcases hex with ⟨i, hyi⟩
      rw [hbwd_L i y hyi, hagree_inv i y hyi hy]
    · simp only [bwd, hex, ↓reduceDIte]
  have hfwd_cont : Continuous fwd := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨O, hOnhds, hOfin⟩ := hK_lf x
    -- `O` meets only finitely many closed sets `K i` (`i ∈ F`) plus `Wout`!
    let F : Finset ι := hOfin.toFinset
    -- `fwd` is continuous on the closed cover `{Wout} ∪ {K i | i ∈ F}` covering `O`!
    have hcov : O ⊆ Wout ∪ ⋃ i ∈ F, K i := by
      intro z hzO
      by_cases hU : z ∈ ⋃ i, U i
      · rcases mem_iUnion.mp hU with ⟨i, hzi⟩
        right
        exact mem_iUnion₂.mpr ⟨i, hOfin.mem_toFinset.mpr ⟨z, hUK i hzi, hzO⟩, hUK i hzi⟩
      · exact Or.inl hU
    have hcont_Wout : ContinuousOn fwd Wout := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : Wout => fwd z.1)
      have heq : (fun z : Wout => fwd z.1) = fun z => (eOut z).1 := by
        funext z; exact hfwd_out z.1 z.2
      rw [heq]
      exact continuous_subtype_val.comp eOut.continuous
    have hcont_K : ∀ i, ContinuousOn fwd (K i) := fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : K i => fwd z.1)
      have heq : (fun z : K i => fwd z.1) = fun z => (eBlock i z).1 := by
        funext z; exact hfwd_K i z.1 z.2
      rw [heq]
      exact continuous_subtype_val.comp (eBlock i).continuous
    have hcont_union : ContinuousOn fwd (Wout ∪ ⋃ i ∈ F, K i) := by
      refine hcont_Wout.union_of_isClosed ?_ hWout_closed
        (F.finite_toSet.isClosed_biUnion fun i _ => hK_closed i)
      induction F using Finset.induction_on with
      | empty => simp [continuousOn_empty]
      | insert a s _ ih =>
        have heq : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by simp
        rw [heq]
        exact (hcont_K a).union_of_isClosed ih (hK_closed a)
          (s.finite_toSet.isClosed_biUnion fun i _ => hK_closed i)
    exact hcont_union.continuousAt (Filter.mem_of_superset hOnhds hcov)
  have hbwd_cont : Continuous bwd := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨O, hOnhds, hOfin⟩ := hL_lf y
    let F : Finset ι := hOfin.toFinset
    have hcov : O ⊆ Yout ∪ ⋃ i ∈ F, L i := by
      intro z hzO
      by_cases hV : z ∈ ⋃ i, V i
      · rcases mem_iUnion.mp hV with ⟨i, hzi⟩
        right
        exact mem_iUnion₂.mpr ⟨i, hOfin.mem_toFinset.mpr ⟨z, hVL i hzi, hzO⟩, hVL i hzi⟩
      · exact Or.inl hV
    have hcont_Yout : ContinuousOn bwd Yout := by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : Yout => bwd z.1)
      have heq : (fun z : Yout => bwd z.1) = fun z => (eOut.symm z).1 := by
        funext z; exact hbwd_out z.1 z.2
      rw [heq]
      exact continuous_subtype_val.comp eOut.symm.continuous
    have hcont_L : ∀ i, ContinuousOn bwd (L i) := fun i => by
      rw [continuousOn_iff_continuous_domRestrict]
      change Continuous (fun z : L i => bwd z.1)
      have heq : (fun z : L i => bwd z.1) = fun z => ((eBlock i).symm z).1 := by
        funext z; exact hbwd_L i z.1 z.2
      rw [heq]
      exact continuous_subtype_val.comp (eBlock i).symm.continuous
    have hcont_union : ContinuousOn bwd (Yout ∪ ⋃ i ∈ F, L i) := by
      refine hcont_Yout.union_of_isClosed ?_ hYout_closed
        (F.finite_toSet.isClosed_biUnion fun i _ => hL_closed i)
      induction F using Finset.induction_on with
      | empty => simp [continuousOn_empty]
      | insert a s _ ih =>
        have heq : (⋃ i ∈ insert a s, L i) = L a ∪ ⋃ i ∈ s, L i := by simp
        rw [heq]
        exact (hcont_L a).union_of_isClosed ih (hL_closed a)
          (s.finite_toSet.isClosed_biUnion fun i _ => hL_closed i)
    exact hcont_union.continuousAt (Filter.mem_of_superset hOnhds hcov)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv x := by
        by_cases hex : ∃ i, x ∈ K i
        · rcases hex with ⟨i, hxK⟩
          rw [hfwd_K i x hxK, hbwd_L i _ (eBlock i ⟨x, hxK⟩).2]
          exact congrArg Subtype.val ((eBlock i).symm_apply_apply ⟨x, hxK⟩)
        · have hxOut : x ∈ Wout := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨i, hi⟩
            exact hex ⟨i, hUK i hi⟩
          rw [hfwd_out x hxOut, hbwd_out _ (eOut ⟨x, hxOut⟩).2]
          exact congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hxOut⟩)
      right_inv y := by
        by_cases hex : ∃ i, y ∈ L i
        · rcases hex with ⟨i, hyL⟩
          rw [hbwd_L i y hyL, hfwd_K i _ ((eBlock i).symm ⟨y, hyL⟩).2]
          exact congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
        · have hyOut : y ∈ Yout := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨i, hi⟩
            exact hex ⟨i, hVL i hi⟩
          rw [hbwd_out y hyOut, hfwd_out _ (eOut.symm ⟨y, hyOut⟩).2]
          exact congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hyOut⟩)
      continuous_toFun := hfwd_cont
      continuous_invFun := hbwd_cont }

end BlockReplacement

/-! ### Part 3: Explicit 5D Birth-Death Morse Cancellation Function (Index 2 / 3) -/

/-- Standard 5D birth-death Morse family `f_c(x₀, x₁, y, w₀, w₁) = -(x₀² + x₁²) + (y³ - 3cy) + (w₀² + w₁²)`.
- For `c > 0`: exactly two nondegenerate critical points `(0, 0, ±√c, 0, 0)` of Morse indices `2` and `3`.
- For `c < 0`: ZERO critical points anywhere in `ℝ⁵` (strictly monotone along the `y`-axis). -/
def birthDeath5D (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  -((x 0) ^ 2 + (x 1) ^ 2) + ((x 2) ^ 3 - 3 * c * (x 2)) + ((x 3) ^ 2 + (x 4) ^ 2)

/-- Explicit Fréchet derivative of `birthDeath5D c` at `x ∈ ℝ⁵`. -/
lemma hasFDerivAt_birthDeath5D (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    HasFDerivAt (birthDeath5D c)
      ((-2 * x 0) • (EuclideanSpace.proj (0 : Fin 5) : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) +
       (-2 * x 1) • EuclideanSpace.proj (1 : Fin 5) +
       (3 * (x 2) ^ 2 - 3 * c) • EuclideanSpace.proj (2 : Fin 5) +
       (2 * x 3) • EuclideanSpace.proj (3 : Fin 5) +
       (2 * x 4) • EuclideanSpace.proj (4 : Fin 5)) x := by
  let proj : Fin 5 → (EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ) := fun i =>
    EuclideanSpace.proj i
  have hproj : ∀ i : Fin 5, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => z i) (proj i) x :=
    fun i => (proj i).hasFDerivAt
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (z 0) ^ 2)
      ((2 * x 0) • proj 0) x := by
    simpa [pow_one] using (hproj 0).pow 2
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (z 1) ^ 2)
      ((2 * x 1) • proj 1) x := by
    simpa [pow_one] using (hproj 1).pow 2
  have h2a : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (z 2) ^ 3)
      ((3 * (x 2) ^ 2) • proj 2) x := by
    simpa using (hproj 2).pow 3
  have h2b : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (3 * c) * (z 2))
      ((3 * c) • proj 2) x := (hproj 2).const_mul (3 * c)
  have h3 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (z 3) ^ 2)
      ((2 * x 3) • proj 3) x := by
    simpa [pow_one] using (hproj 3).pow 2
  have h4 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 5) => (z 4) ^ 2)
      ((2 * x 4) • proj 4) x := by
    simpa [pow_one] using (hproj 4).pow 2
  have hcomb := (((h0.add h1).neg).add (h2a.sub h2b)).add (h3.add h4)
  convert hcomb using 1
  · ext v; simp [birthDeath5D]
  · ext v
    change (-2 * x 0) * v 0 + (-2 * x 1) * v 1 + (3 * (x 2) ^ 2 - 3 * c) * v 2 +
      (2 * x 3) * v 3 + (2 * x 4) * v 4 =
      -((2 * x 0) * v 0 + (2 * x 1) * v 1) + ((3 * (x 2) ^ 2) * v 2 - (3 * c) * v 2) +
      ((2 * x 3) * v 3 + (2 * x 4) * v 4)
    ring

/-- Complete classification of critical points of `birthDeath5D c` for ALL `c : ℝ`! -/
theorem birthDeath5D_critical_iff (c : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ (birthDeath5D c) x = 0 ↔
      x 0 = 0 ∧ x 1 = 0 ∧ (x 2) ^ 2 = c ∧ x 3 = 0 ∧ x 4 = 0 := by
  have hfd := (hasFDerivAt_birthDeath5D c x).fderiv
  rw [hfd]
  constructor
  · intro h0
    have e0 := congrArg (fun L => L (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) h0
    have e1 := congrArg (fun L => L (EuclideanSpace.single (1 : Fin 5) (1 : ℝ))) h0
    have e2 := congrArg (fun L => L (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))) h0
    have e3 := congrArg (fun L => L (EuclideanSpace.single (3 : Fin 5) (1 : ℝ))) h0
    have e4 := congrArg (fun L => L (EuclideanSpace.single (4 : Fin 5) (1 : ℝ))) h0
    simp at e0 e1 e2 e3 e4
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext v
    change (-2 * x 0) * v 0 + (-2 * x 1) * v 1 + (3 * (x 2) ^ 2 - 3 * c) * v 2 +
      (2 * x 3) * v 3 + (2 * x 4) * v 4 = 0
    rw [h0, h1, h2, h3, h4]
    ring

/-- For `c < 0`, the cancelled 5D Morse model `birthDeath5D c` has NO critical points anywhere! -/
theorem birthDeath5D_no_critical_of_neg {c : ℝ} (hc : c < 0) (x : EuclideanSpace ℝ (Fin 5)) :
    fderiv ℝ (birthDeath5D c) x ≠ 0 := by
  intro h
  rw [birthDeath5D_critical_iff] at h
  rcases h with ⟨_, _, hsq, _, _⟩
  nlinarith [sq_nonneg (x 2)]

end Poincare4DModern.Outer
