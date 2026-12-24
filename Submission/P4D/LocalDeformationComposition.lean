import Submission.P4D.Port436
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Composition of actual local deformations with changing spaces of fixed maps.
The local deformations are inputs supplied by the handle theorems; this module
constructs their common open parameter neighborhood and concatenated family.
It does not supply the geometric handles or their protected neighborhoods. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyFiniteComposition

open Set Topology ContinuousMap

variable {X Y Z E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace E]

/-- A local deformation from one space of admissible maps into another.
Both spaces map to the same actual ambient mapping space. -/
structure LocalDeformation (iX : C(X,E)) (iY : C(Y,E)) (x₀ : X) (y₀ : Y) where
  domain : TopologicalSpace.Opens X
  base_mem : x₀ ∈ domain
  endpoint : C(domain,Y)
  endpoint_base : endpoint ⟨x₀,base_mem⟩ = y₀
  homotopy : ContinuousMap.Homotopy
    (iX.comp ⟨Subtype.val,continuous_subtype_val⟩) (iY.comp endpoint)
  stationary : ∀ t, homotopy (t,⟨x₀,base_mem⟩) = iX x₀

namespace LocalDeformation

variable {iX : C(X,E)} {iY : C(Y,E)} {iZ : C(Z,E)}
  {x₀ : X} {y₀ : Y} {z₀ : Z}
  (F : LocalDeformation iX iY x₀ y₀) (G : LocalDeformation iY iZ y₀ z₀)

/-- The endpoint preimage is taken in the actual first open parameter space. -/
def transDomain : TopologicalSpace.Opens X :=
  ⟨Subtype.val '' (F.endpoint ⁻¹' (G.domain : Set Y)),
    F.domain.isOpenEmbedding'.isOpenMap _
      (G.domain.isOpen.preimage F.endpoint.continuous)⟩

theorem transDomain_subset : (F.transDomain G : Set X) ⊆ F.domain := by
  rintro x ⟨p,_,rfl⟩
  exact p.property

theorem base_mem_transDomain : x₀ ∈ F.transDomain G := by
  refine ⟨⟨x₀,F.base_mem⟩,?_,rfl⟩
  change F.endpoint ⟨x₀,F.base_mem⟩ ∈ G.domain
  rw [F.endpoint_base]
  exact G.base_mem

def firstParameter : C(F.transDomain G,F.domain) :=
  ⟨fun p => ⟨p.val,F.transDomain_subset G p.property⟩,
    continuous_subtype_val.subtype_mk _⟩

theorem endpoint_mem (p : F.transDomain G) :
    F.endpoint (F.firstParameter G p) ∈ G.domain := by
  obtain ⟨q,hq,heq⟩ := p.property
  have hp : F.firstParameter G p = q := Subtype.ext heq.symm
  rw [hp]
  exact hq

def secondParameter : C(F.transDomain G,G.domain) :=
  ⟨fun p => ⟨F.endpoint (F.firstParameter G p),F.endpoint_mem G p⟩,
    (F.endpoint.continuous.comp (F.firstParameter G).continuous).subtype_mk _⟩

@[simp] theorem firstParameter_base :
    F.firstParameter G ⟨x₀,F.base_mem_transDomain G⟩ = ⟨x₀,F.base_mem⟩ := rfl

@[simp] theorem secondParameter_base :
    F.secondParameter G ⟨x₀,F.base_mem_transDomain G⟩ = ⟨y₀,G.base_mem⟩ :=
  Subtype.ext F.endpoint_base

def firstHomotopy : ContinuousMap.Homotopy
    (iX.comp ⟨Subtype.val,continuous_subtype_val⟩)
    (iY.comp (F.endpoint.comp (F.firstParameter G))) where
  toContinuousMap := F.homotopy.toContinuousMap.comp
    ⟨fun p => (p.1,F.firstParameter G p.2),
      continuous_fst.prodMk ((F.firstParameter G).continuous.comp continuous_snd)⟩
  map_zero_left _ := F.homotopy.map_zero_left _
  map_one_left _ := F.homotopy.map_one_left _

def secondHomotopy : ContinuousMap.Homotopy
    (iY.comp (F.endpoint.comp (F.firstParameter G)))
    (iZ.comp (G.endpoint.comp (F.secondParameter G))) where
  toContinuousMap := G.homotopy.toContinuousMap.comp
    ⟨fun p => (p.1,F.secondParameter G p.2),
      continuous_fst.prodMk ((F.secondParameter G).continuous.comp continuous_snd)⟩
  map_zero_left _ := G.homotopy.map_zero_left _
  map_one_left _ := G.homotopy.map_one_left _

/-- Two actual local deformations concatenate after shrinking only the original
open parameter neighborhood. The intermediate endpoint is not replaced. -/
def trans : LocalDeformation iX iZ x₀ z₀ where
  domain := F.transDomain G
  base_mem := F.base_mem_transDomain G
  endpoint := G.endpoint.comp (F.secondParameter G)
  endpoint_base := by simp only [ContinuousMap.comp_apply,secondParameter_base,G.endpoint_base]
  homotopy := (F.firstHomotopy G).trans (F.secondHomotopy G)
  stationary t := by
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F.stationary _
    · change G.homotopy (_,F.secondParameter G _) = iX x₀
      rw [F.secondParameter_base,G.stationary]
      have he := F.homotopy.map_one_left ⟨x₀,F.base_mem⟩
      change F.homotopy (1,⟨x₀,F.base_mem⟩) = iY (F.endpoint ⟨x₀,F.base_mem⟩) at he
      rw [F.stationary] at he
      simpa only [ContinuousMap.comp_apply,F.endpoint_base] using he.symm

/-- Every point of the concatenation is an actual point of one of the two
original families. This transfers arbitrary common neighborhood constraints,
injectivity predicates, and spatial fixed-value equations. -/
theorem trans_value (p : (F.trans G).domain) (t : unitInterval) :
    (∃ s, (F.trans G).homotopy (t,p) = F.homotopy (s,F.firstParameter G p)) ∨
      ∃ s, (F.trans G).homotopy (t,p) = G.homotopy (s,F.secondParameter G p) := by
  have hv := ContinuousMap.Homotopy.trans_apply (F.firstHomotopy G) (F.secondHomotopy G) (t,p)
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · rw [dite_eq_left ht] at hv
    exact Or.inl ⟨_,hv⟩
  · rw [dite_eq_right ht] at hv
    exact Or.inr ⟨_,hv⟩

theorem trans_preserves (p : (F.trans G).domain) (A : E → Prop)
    (hF : ∀ t, A (F.homotopy (t,F.firstParameter G p)))
    (hG : ∀ t, A (G.homotopy (t,F.secondParameter G p))) (t : unitInterval) :
    A ((F.trans G).homotopy (t,p)) := by
  obtain ⟨s,hs⟩ | ⟨s,hs⟩ := F.trans_value G p t
  · rw [hs]; exact hF s
  · rw [hs]; exact hG s

/-- A relation comparing the deformed map to its original input survives
composition when it is transitive. Equality on a fixed protected set and
equality outside a common compact support are the intended instances. -/
theorem trans_preserves_relation (p : (F.trans G).domain) (R : E → E → Prop)
    (hR : ∀ {a b c : E}, R a b → R b c → R a c)
    (hF : ∀ t, R (F.homotopy (t,F.firstParameter G p)) (iX p.val))
    (hG : ∀ t, R (G.homotopy (t,F.secondParameter G p))
      (iY (F.endpoint (F.firstParameter G p)))) (t : unitInterval) :
    R ((F.trans G).homotopy (t,p)) (iX p.val) := by
  apply F.trans_preserves G p (fun e => R e (iX p.val)) hF
  intro s
  have he := hF 1
  have hend := F.homotopy.map_one_left (F.firstParameter G p)
  change F.homotopy (1,F.firstParameter G p) =
    iY (F.endpoint (F.firstParameter G p)) at hend
  rw [hend] at he
  exact hR (hG s) he

def Controlled (A : E → Prop) (R : E → E → Prop) : Prop :=
  ∀ p : F.domain, ∀ t, A (F.homotopy (t,p)) ∧ R (F.homotopy (t,p)) (iX p.val)

theorem controlled_trans {A : E → Prop} {R : E → E → Prop} (hR : ∀ {a b c : E}, R a b → R b c → R a c)
    (hF : F.Controlled A R) (hG : G.Controlled A R) : (F.trans G).Controlled A R := by
  intro p t
  constructor
  · exact F.trans_preserves G p A (fun s => (hF _ s).1) (fun s => (hG _ s).1) t
  · exact F.trans_preserves_relation G p R hR
      (fun s => (hF _ s).2) (fun s => (hG _ s).2) t

end LocalDeformation

section FiniteComposition

universe u
variable (S : ℕ → Type u) [∀ n, TopologicalSpace (S n)]
  (i : ∀ n, C(S n,E)) (x : ∀ n, S n)

/-- Any nonempty finite chain of actual local deformation steps can be joined
on one open neighborhood of the original parameter. Only the finitely many
steps with index at most n are required. The same ambient constraint and
transitive protected-value relation hold at every intermediate time. -/
theorem exists_finite_controlled_composition (A : E → Prop) (R : E → E → Prop)
    (hR : ∀ {a b c : E}, R a b → R b c → R a c) (n : ℕ)
    (step : ∀ k, k ≤ n → LocalDeformation (i k) (i (k+1)) (x k) (x (k+1)))
    (hstep : ∀ k hk, (step k hk).Controlled A R) :
    ∃ H : LocalDeformation (i 0) (i (n+1)) (x 0) (x (n+1)),
      H.Controlled A R ∧ (H.domain : Set (S 0)) ⊆ (step 0 (Nat.zero_le n)).domain := by
  induction n with
  | zero => exact ⟨step 0 (by omega),hstep 0 _,Subset.rfl⟩
  | succ n ih =>
    let earlier := fun k (hk : k ≤ n) => step k (Nat.le_succ_of_le hk)
    obtain ⟨H,hH,hsub⟩ := ih earlier (fun k hk => hstep k _)
    let last := step (n+1) (by omega)
    refine ⟨H.trans last,H.controlled_trans last hR hH (hstep _ _),?_⟩
    exact (H.transDomain_subset last).trans hsub

end FiniteComposition

section Nonvacuity

/-- A nonconstant actual family witnessing that local composition does not
force the input to be the distinguished inclusion parameter. -/
def realExpansion : LocalDeformation (ContinuousMap.id ℝ) (ContinuousMap.id ℝ) 0 0 where
  domain := ⊤
  base_mem := mem_univ _
  endpoint := ⟨fun p => 2 * p.val,continuous_const.mul continuous_subtype_val⟩
  endpoint_base := mul_zero _
  homotopy :=
    { toFun := fun p => (1+(p.1 : ℝ))*p.2.val
      continuous_toFun := (continuous_const.add
        (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
      map_zero_left := fun p => by simp
      map_one_left := fun p => by norm_num }
  stationary := fun t => mul_zero _

theorem two_expansions_move_one :
    ∃ p : (realExpansion.trans realExpansion).domain,
      p.val = 1 ∧ (realExpansion.trans realExpansion).endpoint p = 4 := by
  have hp : (1 : ℝ) ∈ realExpansion.transDomain realExpansion :=
    ⟨⟨1,mem_univ _⟩,mem_univ _,rfl⟩
  refine ⟨⟨1,hp⟩,rfl,?_⟩
  change (2 : ℝ) * (2 * 1) = 4
  norm_num

end Nonvacuity
end EdwardsKirbyFiniteComposition
