import DesignCompactCore

/-!
# The compact core: agreement near the boundary, support, and the ambient extension up to closedness

Author work in the §7–8 lane, after CL-003-DESIGNCOMPACT (`71ba8030`), addressing two of the three residuals recorded
there. For a design tree `D` in a root chart `e` with `he : solidTorus 2 ⊆ e.source`, `C = D.stage e 0`,
`π = D.designQuotMap e he`, `πc = restrictPiece π C`:

* generic: `DefiningSequenceData.shift`, `ShrinksInside.shift`: the stages from depth `m` on are again a defining
  sequence, and their shrinking homeomorphisms also fix every point off `T m`;
  `nearHomeomorphismRel_restrictPiece_off`: the compact-core conclusion with fixed set `A ∪ (T m)ᶜ`;
* geometry: every depth-one torus lies in `e '' {‖p.2‖ < 2}`, hence in the interior of `C`
  (`stage_one_subset_interior`); the boundary circle `e '' (relPlane ∩ {‖p.2‖ = 2})` of the root disk lies in
  `frontier C` (`mem_frontier_of_norm_eq`);
* `lemma81_root_disk`: **Freedman's Lemma 8.1 form at the root disk `d`**: `πc` is approximated by homeomorphisms
  `C ≃ₜ π '' C` that agree with `πc` on `d` and on an open neighbourhood `U` of `frontier C ⊇ ∂d`;
* `nearHomeomorphismRel_core_frontier`: agreement on `frontier C`; `supportedIn_core : SupportedIn π C`;
* `nearHomeomorphism_designQuotMap_of_isClosedMap`: **conditional** ambient statement: if `π` is a closed map, then
  `π` is a near-homeomorphism on all of `X` (Localization's `nearHomeomorphism_of_nearHomeomorphismRel_subtype`).
  `IsClosedMap π` is an explicit hypothesis in this file. It did not follow from the statement of
  `exists_finiteCollapse` as of `a9d37700` (`design-compact-core-build/HANDOFF.md`, residual 3). After the
  lower-bound repair (`6a29c34a`) it is proved as `DesignTree.isClosedMap_designQuotMap` in
  `DesignProperQuotient.lean`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

section Shift

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Weakening the fixed set. -/
theorem NearHomeomorphismRel.mono_set {f : X → Y} {A B : Set X} (h : NearHomeomorphismRel f A) (hBA : B ⊆ A) :
    NearHomeomorphismRel f B := fun ε hε =>
  let ⟨e, h1, h2⟩ := h ε hε
  ⟨e, h1, fun x hx => h2 x (hBA hx)⟩

/-- The stages from depth `m` on are again a defining sequence. -/
theorem DefiningSequenceData.shift {π : X → Y} {T : ℕ → Set X} (hT : DefiningSequenceData π T)
    (hnest : ∀ i, T (i + 1) ⊆ T i) (m : ℕ) : DefiningSequenceData π (fun i => T (max i m)) where
  fibre_subset i x hx := hT.fibre_subset (max i m) x hx
  singleton_of_notMem i x hx := hT.singleton_of_notMem (max i m) x hx
  small ε hε := by
    have hanti : Antitone T := antitone_nat_of_succ_le hnest
    obtain ⟨i, hi⟩ := hT.small ε hε
    exact ⟨i, fun x hx x' hx' => hi x (hanti (le_max_left i m) hx) x'
      (connectedComponentIn_mono x (hanti (le_max_left i m)) hx')⟩

omit [MetricSpace Y] in
/-- The shrinking homeomorphisms of the stages from depth `m` on also fix every point off `T m`. -/
theorem ShrinksInside.shift {T : ℕ → Set X} {A : Set X} (hsh : ShrinksInside T A) (hnest : ∀ i, T (i + 1) ⊆ T i)
    (m : ℕ) : ShrinksInside (fun i => T (max i m)) (A ∪ (T m)ᶜ) := by
  have hanti : Antitone T := antitone_nat_of_succ_le hnest
  intro i ε hε
  obtain ⟨j, h, hA, hsupp, hcomp, hsmall⟩ := hsh (max i m) ε hε
  refine ⟨j, h, ?_, hsupp, hcomp, ?_⟩
  · rintro x (hx | hx)
    · exact hA x hx
    · exact hsupp x fun h' => hx (hanti (le_max_right i m) h')
  · intro x hx x' hx'
    exact hsmall x (hanti (le_max_left j m) hx) x' (connectedComponentIn_mono x (hanti (le_max_left j m)) hx')

/-- **Compact core, with agreement off a stage.** -/
theorem nearHomeomorphismRel_restrictPiece_off {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) (hnest : ∀ i, T (i + 1) ⊆ T i) {A : Set X} (hsh : ShrinksInside T A)
    {C : Set X} (hCc : IsCompact C) (hTC : ∀ i, T i ⊆ C) (m : ℕ) :
    NearHomeomorphismRel (restrictPiece π C) {x : C | (x : X) ∈ A ∨ (x : X) ∉ T m} :=
  nearHomeomorphismRel_restrictPiece hπ (hT.shift hnest m) (hsh.shift hnest m) hCc (fun i => hTC (max i m))

end Shift

namespace Whitehead

/-- A placed sub-torus of a point of `solidTorus 1` stays strictly inside `solidTorus 2`. -/
theorem norm_subTorus_lt {v : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hv : ‖v‖ + 2 * ρ ≤ 2) {p : Ambient}
    (hp : p ∈ solidTorus 1) : ‖(subTorus v ρ hρ.ne' p).2‖ < 2 := by
  have hp' : ‖p.2‖ ≤ 1 := hp
  show ‖((p.2.1, v + (ρ : ℂ) * p.2.2) : ℝ × ℂ)‖ < 2
  rw [Prod.norm_def, max_lt_iff]
  refine ⟨((_root_.norm_fst_le p.2).trans hp').trans_lt (by norm_num), ?_⟩
  have h2 := (_root_.norm_snd_le p.2).trans hp'
  calc ‖v + (ρ : ℂ) * p.2.2‖ ≤ ‖v‖ + ‖(ρ : ℂ) * p.2.2‖ := norm_add_le _ _
    _ = ‖v‖ + ρ * ‖p.2.2‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    _ ≤ ‖v‖ + ρ * 1 := by gcongr
    _ < 2 := by linarith

namespace DesignTree

variable (D : DesignTree) {X : Type*} [MetricSpace X] (e : OpenPartialHomeomorph Ambient X)
  (he : solidTorus 2 ⊆ e.source)

theorem place_norm_lt (k : ℕ) (a : D.N k) (j : Fin (D.r k a)) {p : Ambient} (hp : p ∈ solidTorus 1) :
    ‖(D.place k a j p).2‖ < 2 := by
  rw [place_apply]
  exact norm_subTorus_lt (ρPos_pos (Fin.pos j)) (norm_vPos_add j.2) (signMap_mem_solidTorus _ hp)

/-- Every depth-one torus lies in `e '' {‖p.2‖ < 2}`. -/
theorem stage_one_subset : D.stage e 1 ⊆ e '' {q : Ambient | ‖q.2‖ < 2} := by
  intro x hx
  obtain ⟨a', p, hp, rfl⟩ := mem_iUnion.1 hx
  refine ⟨D.χ 1 a' p, ?_, rfl⟩
  change ‖(D.place 0 (D.parent 0 a').1.1 (D.parent 0 a').1.2 (childD (lvlC (D.parent 0 a').2) p)).2‖ < 2
  exact D.place_norm_lt 0 _ _ (relLocalTube_subset (childD_mem_relLocalTube _ hp))

/-- The depth-zero stage is the image of the model torus. -/
theorem stage_zero_eq : D.stage e 0 = e '' solidTorus 2 := by
  ext x
  constructor
  · intro hx
    obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact mem_iUnion.2 ⟨D.uniq.default, q, hq, rfl⟩

include he

/-- **The depth-one stage lies in the interior of the core.** -/
theorem stage_one_subset_interior : D.stage e 1 ⊆ interior (D.stage e 0) := by
  have hopen : IsOpen {q : Ambient | ‖q.2‖ < 2} := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hsub : {q : Ambient | ‖q.2‖ < 2} ⊆ solidTorus 2 := fun q (hq : ‖q.2‖ < 2) => show ‖q.2‖ ≤ 2 from hq.le
  refine (D.stage_one_subset e).trans (interior_maximal ?_ (e.isOpen_image_of_subset_source hopen (hsub.trans he)))
  rw [D.stage_zero_eq e]
  exact image_mono hsub

theorem notMem_stage_one_of_mem_frontier {x : X} (hx : x ∈ frontier (D.stage e 0)) : x ∉ D.stage e 1 :=
  fun h1 => hx.2 (D.stage_one_subset_interior e he h1)

/-- The boundary circle of the root disk lies in the frontier of the core: points with `‖p.2‖ = 2`. -/
theorem mem_frontier_of_norm_eq {p : Ambient} (hp : ‖p.2‖ = 2) : e p ∈ frontier (D.stage e 0) := by
  rw [D.stage_zero_eq e]
  have hpS : p ∈ solidTorus 2 := hp.le
  refine ⟨subset_closure ⟨p, hpS, rfl⟩, fun hint => ?_⟩
  have hopen : IsOpen (e.source ∩ e ⁻¹' interior (e '' solidTorus 2)) := e.isOpen_inter_preimage isOpen_interior
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen p ⟨he hpS, hint⟩
  set t : ℝ := r / 4 with ht
  have htpos : 0 < t := by positivity
  set q : Ambient := (p.1, (1 + t) • p.2) with hq
  have hdist : dist q p = 2 * t := by
    rw [hq, Prod.dist_eq, dist_self, dist_eq_norm, show (1 + t) • p.2 - p.2 = t • p.2 by
      rw [add_smul, one_smul, add_sub_cancel_left], norm_smul, Real.norm_eq_abs, abs_of_pos htpos, hp]
    rw [max_eq_right (by positivity)]
    ring
  have hqb : q ∈ ball p r := by
    rw [mem_ball, hdist, ht]
    linarith
  obtain ⟨hqsrc, hqint⟩ := hball hqb
  obtain ⟨s, hs, hsq⟩ := interior_subset hqint
  have hseq : s = q := e.injOn (he hs) hqsrc hsq
  have hs' : ‖s.2‖ ≤ 2 := hs
  rw [hseq, hq] at hs'
  have : ‖(1 + t) • p.2‖ = (1 + t) * 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hp]
  change ‖(1 + t) • p.2‖ ≤ 2 at hs'
  rw [this] at hs'
  linarith

/-- **Lemma 8.1 at the root disk `d = e '' (relPlane ∩ solidTorus 2)`** (Freedman 1982, p. 427): the restriction
`πc : C → π '' C` of the actual design quotient map is approximated by homeomorphisms which agree with `πc` on `d` and
on an open neighbourhood `U` of the frontier of `C`, which contains the boundary circle of `d`. -/
theorem lemma81_root_disk : ∃ U : Set X, IsOpen U ∧ frontier (D.stage e 0) ⊆ U ∧
    e '' (relPlane ∩ {p : Ambient | ‖p.2‖ = 2}) ⊆ U ∧
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ e '' (relPlane ∩ solidTorus 2) ∨ (x : X) ∈ U} := by
  refine ⟨(D.stage e 1)ᶜ, (D.isCompact_stage e he 1).isClosed.isOpen_compl,
    fun x hx => D.notMem_stage_one_of_mem_frontier e he hx, ?_, ?_⟩
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    exact D.notMem_stage_one_of_mem_frontier e he (D.mem_frontier_of_norm_eq e he hp)
  · exact nearHomeomorphismRel_restrictPiece_off (D.continuous_designQuotMap e he)
      (D.definingSequenceData_designQuotMap e he) (D.stage_succ_subset e) (D.shrinksInside_rel_stage e he)
      (D.isCompact_stage e he 0) (D.stage_subset_stage_zero e) 1

/-- Agreement on the frontier of the core (the input of `nearHomeomorphism_of_nearHomeomorphismRel_subtype`). -/
theorem nearHomeomorphismRel_core_frontier :
    NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
      {x : D.stage e 0 | (x : X) ∈ frontier (D.stage e 0)} := by
  obtain ⟨U, -, hU, -, hrel⟩ := D.lemma81_root_disk e he
  exact hrel.mono_set fun x hx => Or.inr (hU hx)

/-- The decomposition is supported in the core. -/
theorem supportedIn_core : SupportedIn (D.designQuotMap e he) (D.stage e 0) where
  isCompact := D.isCompact_stage e he 0
  saturated x hx x' hx' := by
    rcases (D.designQuotMap_eq_iff e he x' x).1 hx' with rfl | hk
    · exact hx
    · obtain ⟨a, ha, -⟩ := hk 0
      exact mem_iUnion.2 ⟨a, ha⟩
  singleton_of_notMem x hx x' hx' := by
    rcases (D.designQuotMap_eq_iff e he x' x).1 hx' with h | hk
    · exact h
    · obtain ⟨a, -, ha⟩ := hk 0
      exact absurd (mem_iUnion.2 ⟨a, ha⟩) hx

/-- **Conditional ambient extension.** IF the actual design quotient map is a closed map, it is a near-homeomorphism
on all of `X` (no compactness of `X`). `hclosed` is an explicit, unproved hypothesis. -/
theorem nearHomeomorphism_designQuotMap_of_isClosedMap (hclosed : IsClosedMap (D.designQuotMap e he)) :
    NearHomeomorphism (D.designQuotMap e he) :=
  nearHomeomorphism_of_nearHomeomorphismRel_subtype _ (D.continuous_designQuotMap e he)
    (D.surjective_designQuotMap e he) hclosed (D.supportedIn_core e he) (D.nearHomeomorphismRel_core_frontier e he)

end DesignTree

end Whitehead

#print axioms Poincare4D.BingShrinking.nearHomeomorphismRel_restrictPiece_off
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.stage_one_subset_interior
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.mem_frontier_of_norm_eq
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.lemma81_root_disk
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphismRel_core_frontier
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.supportedIn_core
#print axioms Poincare4D.BingShrinking.Whitehead.DesignTree.nearHomeomorphism_designQuotMap_of_isClosedMap

end Poincare4D.BingShrinking
