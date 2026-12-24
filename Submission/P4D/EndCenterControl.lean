/-
DS013 --- original end-center control.

For an original compact Hausdorff space `M`, an original open embedding
`u : E4 -> M` and an original injective locally finite singleton family
`f : ι -> ({u 0}ᶜ : Set M)`, we prove:

* the complement in the puncture of `u '' ball 0 r` is compact (`r > 0`);
* consequently only finitely many original centers lie outside `u '' ball 0 r`;
* if all original centers lie in `u '' ball 0 R`, they lift to actual
  coordinates `q : ι -> ({0}ᶜ : Set E4)` with `punctureMap u hu (q i) = f i`,
  with `q` injective and locally finite in the puncture of `E4`, with
  `‖q i‖ < R`, and with every positive norm superlevel finite.

The two-center calibration at the end is parametric in the original chart:
`f 0 = u ((1/2) e0)` and `f 1 = u (2 e0)`.  With `r = 1` the second original
center is a genuine bad center, and with `R = 3` both lie in the bounded end,
so the coordinate lifting terminal applies to both.

No properness of `u`, no manifold/PL/smooth/contraction structure and no
desired homeomorphism or tube family is used.  The puncture map below is a
local elementary definition from injectivity; it does not import the moving
root `PunctureClosedMargin` module.
-/
import Submission.P4D.Port436
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section

namespace DSEndCenterControl

open Set Metric Topology

/-- The ambient Euclidean four-space used by the original open chart. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The elementary puncture map induced by an injective open embedding.  This is
a local definition from injectivity, not the moving root puncture API. -/
def punctureMap {M : Type*} [TopologicalSpace M] (u : E4 → M)
    (hu : Topology.IsOpenEmbedding u) :
    ({0}ᶜ : Set E4) → ({u 0}ᶜ : Set M) :=
  fun x => ⟨u x, fun h => x.property (hu.isEmbedding.injective h)⟩

theorem punctureMap_val {M : Type*} [TopologicalSpace M] (u : E4 → M)
    (hu : Topology.IsOpenEmbedding u)
    (x : ({0}ᶜ : Set E4)) : (punctureMap u hu x : M) = u (x : E4) := rfl

theorem punctureMap_injective {M : Type*} [TopologicalSpace M] (u : E4 → M)
    (hu : Topology.IsOpenEmbedding u) :
    Function.Injective (punctureMap u hu) := by
  intro x y h
  apply Subtype.ext
  exact hu.isEmbedding.injective (congrArg Subtype.val h)

theorem punctureMap_continuous {M : Type*} [TopologicalSpace M] (u : E4 → M)
    (hu : Topology.IsOpenEmbedding u) :
    Continuous (punctureMap u hu) :=
  Continuous.subtype_mk (hu.continuous.comp continuous_subtype_val)
    (fun (x : ({0}ᶜ : Set E4)) (h : u (x : E4) = u 0) =>
      x.property (hu.isEmbedding.injective h))

/-- The complement in the puncture of the image of the open `r`-ball is compact.
The corresponding complement in the compact ambient space `M` is closed and
hence compact; the puncture inclusion is an embedding, so it transfers this
compactness back to the puncture. -/
theorem isCompact_complement_image_ball
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    (r : ℝ) (hr : 0 < r) :
    IsCompact {x : ({u 0}ᶜ : Set M) | (x : M) ∉ u '' ball 0 r} := by
  have hopen : IsOpen (u '' ball (0 : E4) r) :=
    hu.isOpenMap _ isOpen_ball
  have hclosed : IsClosed ((u '' ball (0 : E4) r)ᶜ : Set M) := hopen.isClosed_compl
  have hK : IsCompact ((u '' ball (0 : E4) r)ᶜ : Set M) := hclosed.isCompact
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  convert hK using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    have hy0 : y ≠ u 0 := by
      intro h
      apply hy
      rw [h]
      exact ⟨0, mem_ball_self hr, rfl⟩
    exact ⟨⟨y, hy0⟩, hy, rfl⟩

/-- Finiteness of the bad original centers outside the open end `u '' ball 0 r`.
The bad indices are exactly the indices whose singleton intersects the compact
puncture complement above; local finiteness of the original family then gives
finiteness. -/
theorem finite_bad_centers
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} (f : ι → ({u 0}ᶜ : Set M))
    (hLF : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))))
    (r : ℝ) (hr : 0 < r) :
    {i : ι | (f i : M) ∉ u '' ball 0 r}.Finite := by
  have hK : IsCompact {x : ({u 0}ᶜ : Set M) | (x : M) ∉ u '' ball 0 r} :=
    isCompact_complement_image_ball u hu r hr
  have hfin := hLF.finite_nonempty_inter_compact hK
  refine hfin.subset ?_
  intro i hi
  exact ⟨f i, Set.mem_inter (by simp) hi⟩

/-- The elementary annulus `{ε ≤ ‖x‖ ∧ ‖x‖ ≤ R}` in `E4` is compact. -/
theorem isCompact_annulus (ε R : ℝ) :
    IsCompact {x : E4 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ R} := by
  have hleft : IsClosed {x : E4 | ε ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  have hright : IsClosed {x : E4 | ‖x‖ ≤ R} :=
    isClosed_le continuous_norm continuous_const
  refine (isCompact_closedBall (0 : E4) R).of_isClosed_subset (hleft.inter hright) ?_
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact hx.2

/-- If every original center lies in the bounded end `u '' ball 0 R`, the
original centers lift to actual coordinates in the punctured Euclidean space.
The lift is obtained from the unique original preimage; injectivity and local
finiteness transfer from the original family, and positive norm superlevels are
finite by applying the compact/local-finiteness theorem to a compact annulus. -/
theorem exists_lift_coordinates
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u)
    {ι : Type*} (f : ι → ({u 0}ᶜ : Set M))
    (hinj : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))))
    (R : ℝ) (hR : 0 < R)
    (hinside : ∀ i, (f i : M) ∈ u '' ball 0 R) :
    ∃ q : ι → ({0}ᶜ : Set E4),
      (∀ i, punctureMap u hu (q i) = f i) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set ({0}ᶜ : Set E4))) ∧
      (∀ i, ‖(q i : E4)‖ < R) ∧
      (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite) := by
  choose x hx hxu using hinside
  have hxne : ∀ i, x i ≠ 0 := by
    intro i h
    have h0 : u (x i) = u (0 : E4) := by rw [h]
    have hval : (f i : M) = u 0 := by rw [← hxu i, h0]
    exact (f i).property hval
  let q : ι → ({0}ᶜ : Set E4) := fun i => ⟨x i, hxne i⟩
  have hqval : ∀ i, (q i : E4) = x i := fun i => rfl
  have hqmap : ∀ i, punctureMap u hu (q i) = f i := by
    intro i
    exact Subtype.ext (hxu i)
  have hqinj : Function.Injective q := by
    intro i j h
    apply hinj
    apply Subtype.ext
    have hval : u (x i) = u (x j) := by
      have := congrArg (fun z : ({0}ᶜ : Set E4) => u (z : E4)) h
      simpa [q] using this
    rw [← hxu i, hval, hxu j]
  have hqLF : LocallyFinite (fun i => ({q i} : Set ({0}ᶜ : Set E4))) := by
    have hcont : Continuous (punctureMap u hu) := punctureMap_continuous u hu
    have hpre := hLF.preimage_continuous hcont
    convert hpre using 1
    funext i
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      rw [hy, hqmap i]
    · intro hy
      exact punctureMap_injective u hu (hy.trans (hqmap i).symm)
  have hqnorm : ∀ i, ‖(q i : E4)‖ < R := by
    intro i
    have := hx i
    rw [mem_ball_zero_iff] at this
    simpa [hqval i] using this
  refine ⟨q, hqmap, hqinj, hqLF, hqnorm, ?_⟩
  intro ε hε
  have hAnn : IsCompact {x : E4 | ε ≤ ‖x‖ ∧ ‖x‖ ≤ R} := isCompact_annulus ε R
  have hAnn0 : IsCompact {x : ({0}ᶜ : Set E4) | (x : E4) ∈ {y : E4 | ε ≤ ‖y‖ ∧ ‖y‖ ≤ R}} := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    convert hAnn using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      have hy0 : y ≠ 0 := by
        intro h
        rw [h] at hy
        simp only [Set.mem_ofPred_eq, norm_zero] at hy
        linarith [hy.1]
      exact ⟨⟨y, hy0⟩, hy, rfl⟩
  have hfin := hqLF.finite_nonempty_inter_compact hAnn0
  refine hfin.subset ?_
  intro i hi
  have hi' : ε ≤ ‖(q i : E4)‖ := hi
  have hiR : ‖(q i : E4)‖ ≤ R := le_of_lt (hqnorm i)
  exact ⟨q i, by simp [hi', hiR]⟩

/-- The first standard basis vector of `E4`. -/
def e0 : E4 := EuclideanSpace.single (0 : Fin 4) 1

theorem norm_e0 : ‖e0‖ = 1 := by
  simp [e0, PiLp.norm_single]

theorem norm_smul_e0 (c : ℝ) : ‖c • e0‖ = |c| := by
  rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs]

theorem e0_ne_zero : e0 ≠ 0 := by
  intro h
  have := norm_e0
  rw [h] at this
  simp at this

/-- Two-center calibration, parametric in the original chart `u`.  The centers
`u ((1/2) e0)` and `u (2 e0)` are genuine points of the original puncture; with
`r = 1` the second one is a real bad center, and with `R = 3` both lie in the
bounded end.  The terminal produces their actual coordinates, which are forced
to be `(1/2) e0` and `2 e0` by injectivity of `u`. -/
theorem calibration_two_centers
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u) :
    ∃ (f : Fin 2 → ({u 0}ᶜ : Set M)) (q : Fin 2 → ({0}ᶜ : Set E4)),
      Function.Injective f ∧
      LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))) ∧
      {i : Fin 2 | (f i : M) ∉ u '' ball 0 1}.Finite ∧
      (1 : Fin 2) ∈ {i : Fin 2 | (f i : M) ∉ u '' ball 0 1} ∧
      (∀ i, (f i : M) ∈ u '' ball 0 3) ∧
      (∀ i, punctureMap u hu (q i) = f i) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set ({0}ᶜ : Set E4))) ∧
      (∀ i, ‖(q i : E4)‖ < 3) ∧
      (∀ ε : ℝ, 0 < ε → {i : Fin 2 | ε ≤ ‖(q i : E4)‖}.Finite) ∧
      (∀ i, (q i : E4) = if i = 0 then (1 / 2 : ℝ) • e0 else (2 : ℝ) • e0) := by
  have hhalf_ne : (1 / 2 : ℝ) • e0 ≠ 0 :=
    smul_ne_zero (by norm_num) e0_ne_zero
  have htwo_ne : (2 : ℝ) • e0 ≠ 0 :=
    smul_ne_zero (by norm_num) e0_ne_zero
  have hhalf_norm : ‖(1 / 2 : ℝ) • e0‖ = 1 / 2 := by
    rw [norm_smul_e0]
    norm_num
  have htwo_norm : ‖(2 : ℝ) • e0‖ = 2 := by
    rw [norm_smul_e0]
    norm_num
  let c : Fin 2 → E4 := fun i => if i = 0 then (1 / 2 : ℝ) • e0 else (2 : ℝ) • e0
  have hc0 : c 0 = (1 / 2 : ℝ) • e0 := by simp [c]
  have hc1 : c 1 = (2 : ℝ) • e0 := by simp [c]
  have hcne : ∀ i, c i ≠ 0 := by
    intro i
    fin_cases i
    · simpa [hc0] using hhalf_ne
    · simpa [hc1] using htwo_ne
  have hcinj : Function.Injective c := by
    intro i j h
    have hc := congrArg (fun z : E4 => z 0) h
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · simp [hi, hj]
    · exfalso
      have hc' : (1 / 2 : ℝ) = 2 := by
        simpa [c, e0, hi, hj] using hc
      norm_num at hc'
    · exfalso
      have hc' : (2 : ℝ) = 1 / 2 := by
        simpa [c, e0, hi, hj] using hc
      norm_num at hc'
    · have hi1 : i = 1 := by
        fin_cases i <;> simp_all
      have hj1 : j = 1 := by
        fin_cases j
        · exact absurd rfl hj
        · rfl
      rw [hi1, hj1]
  let f : Fin 2 → ({u 0}ᶜ : Set M) := fun i =>
    ⟨u (c i), fun h => hcne i (hu.isEmbedding.injective h)⟩
  have hfval : ∀ i, (f i : M) = u (c i) := fun i => rfl
  have hfinj : Function.Injective f := by
    intro i j h
    exact hcinj (hu.isEmbedding.injective (by simpa [hfval i, hfval j] using congrArg Subtype.val h))
  have hfLF : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))) :=
    locallyFinite_of_finite _
  have hbadfin : {i : Fin 2 | (f i : M) ∉ u '' ball 0 1}.Finite :=
    finite_bad_centers u hu f hfLF 1 (by norm_num)
  have hf1 : (f 1 : M) = u ((2 : ℝ) • e0) := by simp [f, hc1]
  have hbad1 : (1 : Fin 2) ∈ {i : Fin 2 | (f i : M) ∉ u '' ball 0 1} := by
    intro hmem
    rcases hmem with ⟨y, hy, huy⟩
    have hy2 : y = (2 : ℝ) • e0 := hu.isEmbedding.injective (by simpa [hf1] using huy)
    rw [mem_ball_zero_iff, hy2, htwo_norm] at hy
    norm_num at hy
  have hf0 : (f 0 : M) = u ((1 / 2 : ℝ) • e0) := by simp [f, hc0]
  have hinside : ∀ i, (f i : M) ∈ u '' ball 0 3 := by
    intro i
    fin_cases i
    · exact ⟨(1 / 2 : ℝ) • e0, by rw [mem_ball_zero_iff, hhalf_norm]; norm_num, hf0.symm⟩
    · exact ⟨(2 : ℝ) • e0, by rw [mem_ball_zero_iff, htwo_norm]; norm_num, hf1.symm⟩
  obtain ⟨q, hqmap, hqinj, hqLF, hqnorm, hqfin⟩ :=
    exists_lift_coordinates u hu f hfinj hfLF 3 (by norm_num) hinside
  have hqval0 : (q 0 : E4) = (1 / 2 : ℝ) • e0 := by
    apply hu.isEmbedding.injective
    have h := congrArg (fun z : ({u 0}ᶜ : Set M) => (z : M)) (hqmap 0)
    simpa [hf0, punctureMap_val] using h
  have hqval1 : (q 1 : E4) = (2 : ℝ) • e0 := by
    apply hu.isEmbedding.injective
    have h := congrArg (fun z : ({u 0}ᶜ : Set M) => (z : M)) (hqmap 1)
    simpa [hf1, punctureMap_val] using h
  exact ⟨f, q, hfinj, hfLF, hbadfin, hbad1, hinside, hqmap, hqinj, hqLF, hqnorm, hqfin,
    fun i => by
      fin_cases i
      · simpa [hqval0]
      · simpa [hqval1]⟩

/-- Empty-index boundary for the arbitrary-index statements: the empty original
family is locally finite, its bad-center set is finite, and the coordinate
terminal applies vacuously with an empty coordinate family.  This is a genuine
instantiation of the same `f`-family and puncture terminals, not a separate
finite-only wrapper. -/
theorem calibration_empty_index
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    (u : E4 → M) (hu : Topology.IsOpenEmbedding u) :
    let f : Empty → ({u 0}ᶜ : Set M) := fun i => i.elim
    LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))) ∧
    {i : Empty | (f i : M) ∉ u '' ball 0 1}.Finite ∧
    ∃ q : Empty → ({0}ᶜ : Set E4),
      (∀ i, punctureMap u hu (q i) = f i) ∧
      Function.Injective q ∧
      LocallyFinite (fun i => ({q i} : Set ({0}ᶜ : Set E4))) ∧
      (∀ i, ‖(q i : E4)‖ < 3) ∧
      (∀ ε : ℝ, 0 < ε → {i : Empty | ε ≤ ‖(q i : E4)‖}.Finite) := by
  let f : Empty → ({u 0}ᶜ : Set M) := fun i => i.elim
  have hfLF : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))) :=
    locallyFinite_of_finite _
  have hfin : {i : Empty | (f i : M) ∉ u '' ball 0 1}.Finite :=
    finite_bad_centers u hu f hfLF 1 (by norm_num)
  have hinside : ∀ i : Empty, (f i : M) ∈ u '' ball 0 3 := fun i => i.elim
  obtain ⟨q, hqmap, hqinj, hqLF, hqnorm, hqfin⟩ :=
    exists_lift_coordinates u hu f (fun i j _ => i.elim) hfLF 3 (by norm_num) hinside
  exact ⟨hfLF, hfin, q, hqmap, hqinj, hqLF, hqnorm, hqfin⟩

end DSEndCenterControl
