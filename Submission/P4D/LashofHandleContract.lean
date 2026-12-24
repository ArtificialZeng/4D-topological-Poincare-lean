import Submission.P4D.Port436
import Submission.P4D.Poincare4D.BasicTopology
import Submission.P4D.Poincare4D.Freedman.Smoothing.Microbundle.ParametricOpenEmbedding
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# An explicitly conditional first attached-handle contract

Lashof, Aarhus 1970, pp.291--292, 312--321. See CONSUMER_CONTRACT.md.
The two declarations ending in `Input` are definitions of unproved propositions.
No theorem here proves B, C, their implication, or the immersion theorem.
The parameter pair below is the cube/front-face pair, not the full boundary.
Comparison with simplicial horns is the named gap GAP-KAN in the document.
-/

noncomputable section
set_option autoImplicit false

namespace LashofHandleContract
open Set Topology Metric Function Poincare4D
open scoped ContinuousMap

/-- Regularity is a property of the actual total parameter product. -/
structure RegularFamily (P M Q : Type*) [TopologicalSpace P]
    [TopologicalSpace M] [TopologicalSpace Q] where
  eval : C(P × M, Q)
  regular : IsLocalHomeomorph (fun z : P × M => (z.1, eval z))

namespace RegularFamily
variable {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]

def total (f : RegularFamily P M Q) : C(P × M, P × Q) :=
  ⟨fun z => (z.1, f.eval z), continuous_fst.prodMk f.eval.continuous⟩

/-- This operation claims continuity only, not unproved base-change regularity. -/
def along (f : RegularFamily P M Q) (r : C(P', P)) : C(P' × M, Q) :=
  f.eval.comp ⟨fun z => (r z.1, z.2),
    (r.continuous.comp continuous_fst).prodMk continuous_snd⟩

def identity (P M : Type*) [TopologicalSpace P] [TopologicalSpace M] :
    RegularFamily P M M where
  eval := ContinuousMap.snd
  regular := (Homeomorph.refl (P × M)).isLocalHomeomorph

/-- Actual open spatial restriction; the parameter is unchanged. -/
def restrict (f : RegularFamily P M Q) (U : TopologicalSpace.Opens M) :
    RegularFamily P U Q where
  eval := f.eval.comp ⟨fun z => (z.1, z.2.val),
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  regular := by
    have hi := (Homeomorph.refl P).isOpenEmbedding.prodMap
      U.isOpen.isOpenEmbedding_subtypeVal
    exact f.regular.comp hi.isLocalHomeomorph

def inclusion (P : Type*) [TopologicalSpace P] (U : TopologicalSpace.Opens M) :
    RegularFamily P U M := (identity P M).restrict U

@[simp] theorem restrict_eval (f : RegularFamily P M Q)
    (U : TopologicalSpace.Opens M) (p : P) (x : U) :
    (f.restrict U).eval (p, x) = f.eval (p, x.val) := rfl

theorem inclusion_total_injective (U : TopologicalSpace.Opens M) :
    Injective (inclusion P U).total := by
  intro x y he
  change (x.1, x.2.val) = (y.1, y.2.val) at he
  exact Prod.ext (congrArg (fun z : P × M => z.1) he)
    (Subtype.ext (congrArg (fun z : P × M => z.2) he))

theorem isOpenEmbedding_total (f : RegularFamily P M Q)
    (hi : Injective f.total) : IsOpenEmbedding f.total :=
  f.regular.isOpenEmbedding_of_injective hi

/-- The needed regularity adapter on an actual open Euclidean domain.
The native Milnor parametric openness proof, not an interval-notation argument,
supplies openness. No manifold assumption is made on the parameter space. -/
def ofInjectiveEuclidean {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : TopologicalSpace.Opens E) (f : C(P × U, E))
    (hi : ∀ p, Injective (fun x : U => f (p, x))) : RegularFamily P U E := by
  classical
  let D : Set (P × E) := univ ×ˢ (U : Set E)
  have hD : IsOpen D := isOpen_univ.prod U.isOpen
  let j : D → P × U := fun z => (z.val.1, ⟨z.val.2, z.property.2⟩)
  have hj : Continuous j :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let g : P × E → P × E := fun z =>
    if hz : z.2 ∈ U then (z.1, f (z.1, ⟨z.2, hz⟩)) else (z.1, 0)
  have hg : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : D.domRestrict g = fun z : D => ((j z).1, f (j z)) := by
      funext z
      simp [Set.domRestrict_apply, g, j, show z.val.2 ∈ U from z.property.2]
    rw [he]
    exact (continuous_fst.comp hj).prodMk (f.continuous.comp hj)
  have hfst : ∀ z ∈ D, (g z).1 = z.1 := by
    intro z hz
    simp [g, show z.2 ∈ U from hz.2]
  have hinj : ∀ p, InjOn (fun x => (g (p, x)).2) {x | (p, x) ∈ D} := by
    intro p x hx y hy he
    have he' : f (p, ⟨x, hx.2⟩) = f (p, ⟨y, hy.2⟩) := by
      simpa [g, show x ∈ U from hx.2, show y ∈ U from hy.2] using he
    exact congrArg Subtype.val (hi p he')
  have hG := PunctureSmoothing.Microbundle.isOpenEmbedding_restrict_of_fiberwise_injective
    hD hg hfst hinj
  let i : P × U → D := fun z => ⟨(z.1, z.2.val), ⟨mem_univ _, z.2.property⟩⟩
  have hic : Continuous i :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hie : IsOpenEmbedding i := by
    apply hD.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isOpenEmbedding_of_comp _ hic
    exact (Homeomorph.refl P).isOpenEmbedding.prodMap U.isOpen.isOpenEmbedding_subtypeVal
  have he : (D.domRestrict g) ∘ i = fun z : P × U => (z.1, f z) := by
    funext z
    simp [Function.comp_apply, Set.domRestrict_apply, i, g, z.2.property]
  refine ⟨f, ?_⟩
  rw [← he]
  exact (hG.comp hie).isLocalHomeomorph

@[simp] theorem ofInjectiveEuclidean_eval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : TopologicalSpace.Opens E)
    (f : C(P × U, E)) (hi : ∀ p, Injective (fun x : U => f (p, x))) (z : P × U) :
    (ofInjectiveEuclidean U f hi).eval z = f z := rfl

end RegularFamily

section GermEquality
variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace Q]

/-- Equality on one actual common open neighborhood, uniformly in the parameter. -/
def AgreeNear (X : Set M) {U V : TopologicalSpace.Opens M}
    (f : C(P × U, Q)) (g : C(P × V, Q)) : Prop :=
  ∃ (W : TopologicalSpace.Opens M) (_hX : X ⊆ W) (hWU : W ≤ U) (hWV : W ≤ V),
    ∀ (p : P) (x : W), f (p, ⟨x.val, hWU x.property⟩) =
      g (p, ⟨x.val, hWV x.property⟩)

theorem AgreeNear.refl {X : Set M} {U : TopologicalSpace.Opens M}
    (hX : X ⊆ U) (f : C(P × U, Q)) : AgreeNear X f f :=
  ⟨U, hX, le_rfl, le_rfl, fun _ _ => rfl⟩

theorem AgreeNear.symm {X : Set M} {U V : TopologicalSpace.Opens M}
    {f : C(P × U, Q)} {g : C(P × V, Q)} (h : AgreeNear X f g) : AgreeNear X g f := by
  obtain ⟨W, hX, hWU, hWV, he⟩ := h
  exact ⟨W, hX, hWV, hWU, fun p x => (he p x).symm⟩

/-- Intersecting the two actual witnesses proves transitivity of germ equality. -/
theorem AgreeNear.trans {X : Set M} {U V Z : TopologicalSpace.Opens M}
    {f : C(P × U, Q)} {g : C(P × V, Q)} {h : C(P × Z, Q)}
    (hfg : AgreeNear X f g) (hgh : AgreeNear X g h) : AgreeNear X f h := by
  obtain ⟨A, hXA, hAU, hAV, eA⟩ := hfg
  obtain ⟨B, hXB, hBV, hBZ, eB⟩ := hgh
  refine ⟨A ⊓ B, fun x hx => ⟨hXA hx, hXB hx⟩,
    fun _ hx => hAU hx.1, fun _ hx => hBZ hx.2, ?_⟩
  intro p x
  exact (eA p ⟨x.val, x.property.1⟩).trans (eB p ⟨x.val, x.property.2⟩)

end GermEquality

abbrev Cube (k : ℕ) := Fin k → unitInterval

def front (k : ℕ) : C(Cube k, Cube k × unitInterval) :=
  ⟨fun q => (q, 0), continuous_id.prodMk continuous_const⟩

/-- The transverse three-dimensional Euclidean coordinates, not a sup cube. -/
def transverse (x : Euclidean4) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => x i.succ)

theorem continuous_transverse : Continuous transverse :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i : Fin 3 => PiLp.continuous_apply 2 _ i.succ)

def handleCore : Set Euclidean4 := {x | |x 0| ≤ 1 ∧ ‖transverse x‖ ≤ 1}
def attaching : Set Euclidean4 := {x | |x 0| = 1 ∧ ‖transverse x‖ ≤ 1}

def expanded : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | |x 0| < 2 ∧ ‖transverse x‖ < 2},
    (isOpen_lt ((PiLp.continuous_apply 2 _ 0).abs) continuous_const).inter
      (isOpen_lt continuous_transverse.norm continuous_const)⟩

def outerAttaching : Set Euclidean4 := {x | 1 < |x 0| ∧ x ∈ expanded}

/-- The actual sample open collar on p.313, specialized to p=1,n=4. -/
def collar : TopologicalSpace.Opens Euclidean4 :=
  ⟨{x | (1 / 2 : ℝ) < |x 0| ∧ x ∈ expanded},
    ((isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ 0).abs) :
      IsOpen {x : Euclidean4 | (1 / 2 : ℝ) < |x 0|})).inter expanded.isOpen⟩

theorem core_subset_expanded : handleCore ⊆ expanded := by
  intro x hx
  exact ⟨hx.1.trans_lt (by norm_num), hx.2.trans_lt (by norm_num)⟩

theorem attaching_subset_collar : attaching ⊆ collar := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rw [hx.1]
    norm_num
  · exact core_subset_expanded ⟨hx.1.le, hx.2⟩

theorem outer_subset_collar : outerAttaching ⊆ collar := by
  intro x hx
  exact ⟨(by norm_num : (1 / 2 : ℝ) < 1).trans hx.1, hx.2⟩

theorem collar_subset_expanded : (collar : Set Euclidean4) ⊆ expanded := fun _ hx => hx.2

/-- Unproved cubical relative lifting input. This is not asserted as a theorem.
The extension retains all of the prescribed front face and the actual germs.
The closed handle is only a compact subset of the open source `expanded`. -/
def CubicalIndexOneHandleInput : Prop :=
  ∀ (k : ℕ) (U : TopologicalSpace.Opens Euclidean4),
    (U : Set Euclidean4) ⊆ expanded → outerAttaching ⊆ U →
    ∀ (f : RegularFamily (Cube k) expanded Euclidean4)
      (g : RegularFamily (Cube k × unitInterval) U Euclidean4),
      AgreeNear attaching f.eval (g.along (front k)) →
      ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
        (hNE : (N : Set Euclidean4) ⊆ expanded)
        (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
        (∀ (p : Cube k) (x : N), F.eval ((p, 0), x) =
          f.eval (p, ⟨x.val, hNE x.property⟩)) ∧ AgreeNear attaching F.eval g.eval

/-- Unproved normalized Theorem C input for open Euclidean ambient manifolds.
This includes an actual total homeomorphism (hence a continuous inverse), one
common compact support, and one common open agreement neighborhood. It is the
normalized case on pp.318--321; p.312's unnormalized case uses `G_t ∘ h_0`.
There is no proof here of C or of C implying the handle input above. -/
def TheoremCOpenEuclideanInput : Prop :=
  ∀ (k : ℕ) (Ω : TopologicalSpace.Opens Euclidean4) (C : Set Ω), IsCompact C →
    ∀ (U : TopologicalSpace.Opens Ω), C ⊆ U →
    ∀ (h : RegularFamily (Cube k × unitInterval) U Ω), Injective h.total →
      (∀ x : U, h.eval ((0, 0), x) = x.val) →
      ∃ G : ((Cube k × unitInterval) × Ω) ≃ₜ ((Cube k × unitInterval) × Ω),
        (∀ z, (G z).1 = z.1) ∧ (∀ x : Ω, (G ((0, 0), x)).2 = x) ∧
        (∃ K : Set Ω, IsCompact K ∧ ∀ p x, x ∉ K → (G (p, x)).2 = x) ∧
        ∃ (V : TopologicalSpace.Opens Ω) (_hCV : C ⊆ V) (hVU : V ≤ U),
          ∀ (p : Cube k × unitInterval) (x : V), (G (p, x.val)).2 =
            h.eval (p, ⟨x.val, hVU x.property⟩)

/-- Honest inhabited points in the source and attaching set. -/
theorem zero_mem_core : (0 : Euclidean4) ∈ handleCore := by
  have ht : transverse (0 : Euclidean4) = 0 := by ext i; rfl
  change |(0 : Euclidean4) 0| ≤ 1 ∧ ‖transverse (0 : Euclidean4)‖ ≤ 1
  rw [ht]
  norm_num

def attachingPoint : Euclidean4 := EuclideanSpace.single 0 1

theorem attachingPoint_mem : attachingPoint ∈ attaching := by
  have ht : transverse attachingPoint = 0 := by
    ext i
    simp [transverse, attachingPoint, EuclideanSpace.single]
  change |attachingPoint 0| = 1 ∧ ‖transverse attachingPoint‖ ≤ 1
  rw [ht]
  norm_num [attachingPoint, EuclideanSpace.single]

theorem actual_domains_nonempty : Nonempty expanded ∧ Nonempty collar :=
  ⟨⟨⟨0, core_subset_expanded zero_mem_core⟩⟩,
    ⟨⟨attachingPoint, attaching_subset_collar attachingPoint_mem⟩⟩⟩

/-- Real identity/product family and its collar restriction, compatible on an
actual nonempty attaching neighborhood. This witnesses data, not deep lifting. -/
theorem identity_handle_data (k : ℕ) :
    ∃ (f : RegularFamily (Cube k) expanded Euclidean4)
      (g : RegularFamily (Cube k × unitInterval) collar Euclidean4),
      AgreeNear attaching f.eval (g.along (front k)) := by
  refine ⟨RegularFamily.inclusion (Cube k) expanded,
    RegularFamily.inclusion (Cube k × unitInterval) collar,
    collar, attaching_subset_collar, collar_subset_expanded, le_rfl, ?_⟩
  intro p x
  rfl

end LashofHandleContract
